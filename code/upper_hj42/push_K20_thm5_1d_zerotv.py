#!/usr/bin/env python3
"""
push_K20_thm5_1d_zerotv.py --
  Theorem V (Profile-Free Zero-TV 1D-Slice Simplex SDP for HJ_sym^[K](4, 2)):
    Drops the flat-profile restriction of Theorem IV/IVb completely by optimizing
    arbitrary S_4-invariant T_2^(4) gadget measures y_d(v) >= 0 and corner slacks
    r_k(u) >= 0 via C99 1D-slice Danskin Burer-Monteiro Mirror Descent + Cesaro averaging,
    saving compact metadata JSON + compressed `_data.npz` certificates.
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import json
import math
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np
from scipy.linalg import eigh as sp_eigh

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
for _p in (str(HERE), str(ROOT / "code")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from prove_K20_szego_fejer_riesz import Z_int, solve_1d_szego
from prove_K20_thm4b_finite_toeplitz import load_thm3_c99
from solve_classic_dirichlet_sdp import sdp_diag_warm_fast
from solve_simplex_nonparam_hj42 import build_simplex_orbits, get_c99_lib, has_c99_batch

OUT_DIR = ROOT / "certificates" / "hj42_upper"
OUT_DIR.mkdir(parents=True, exist_ok=True)
TGT_TR = 2.0 / 15.0


class Thm5Model:
    """Multi-threaded C99 Theorem V (1D-slice Zero-TV Simplex SDP) for HJ_sym^[K](4, 2)."""

    def __init__(self, n: int, K: int, f_prof: np.ndarray, n_threads: int = 4):
        assert K % 2 == 0 and K < n
        self.n = n
        self.K = K
        self.D = K // 2
        self.n_threads = n_threads
        self.f_prof = f_prof.copy()
        self.c99_s = get_c99_lib()
        self.c99_m = load_thm3_c99()
        assert self.c99_s is not None and has_c99_batch()

        self.cache_M = {}
        for k in range(1, K + 1):
            self._get_M(n - k)

        self.ks_all = list(range(1, K + 1))
        self.n_ks = K
        self.ks_arr = np.array(self.ks_all, dtype=np.int32)

        self.orbsM = [self.cache_M[n - k][0] for k in self.ks_all]
        self.mM_k = [self.cache_M[n - k][1] for k in self.ks_all]
        self.offM = [self.cache_M[n - k][2] for k in self.ks_all]
        self.hM_k = [self.cache_M[n - k][3] for k in self.ks_all]
        self.orbsM_len = np.array([a.shape[0] for a in self.orbsM], dtype=np.int32)
        self.offM_st = np.array([a.shape[1] for a in self.offM], dtype=np.int32)
        self.orbsM_ptrs = np.array([a.ctypes.data for a in self.orbsM], dtype=np.uint64)
        self.offM_ptrs = np.array([a.ctypes.data for a in self.offM], dtype=np.uint64)

        self.nt = self.D
        self.Mb_list = [n - 2 * d for d in range(1, self.D + 1)]
        self.orbsb = [self.cache_M[Mb][0] for Mb in self.Mb_list]
        self.mb_list = [self.cache_M[Mb][1] for Mb in self.Mb_list]
        self.offb = [self.cache_M[Mb][2] for Mb in self.Mb_list]
        self.orbsb_len = np.array([a.shape[0] for a in self.orbsb], dtype=np.int32)
        self.offb_st = np.array([a.shape[1] for a in self.offb], dtype=np.int32)
        self.orbsb_ptrs = np.array([a.ctypes.data for a in self.orbsb], dtype=np.uint64)
        self.offb_ptrs = np.array([a.ctypes.data for a in self.offb], dtype=np.uint64)

        sh_parts, sw_parts, jobs_raw = [], [], []
        cur = 0
        for di in range(self.D):
            d = di + 1
            sh1 = np.array([[0, 0, 0, 0]], dtype=np.int32)
            sw1 = np.array([0.2], dtype=np.float64)
            sh_parts.append(sh1)
            sw_parts.append(sw1)
            jobs_raw.append((di, 2 * d - 1, cur, 1))
            cur += 1
            sh2 = np.array([[d, 0, 0, 0], [0, d, 0, 0], [0, 0, d, 0], [0, 0, 0, d]], dtype=np.int32)
            sw2 = np.array([0.2, 0.2, 0.2, 0.2], dtype=np.float64)
            sh_parts.append(sh2)
            sw_parts.append(sw2)
            jobs_raw.append((di, d - 1, cur, 4))
            cur += 4
        self.all_sh = np.ascontiguousarray(np.vstack(sh_parts), dtype=np.int32)
        self.all_sw = np.ascontiguousarray(np.concatenate(sw_parts), dtype=np.float64)
        self.fwd_buckets = self._make_buckets(jobs_raw, 1, self.n_ks)
        self.bwd_buckets = self._make_buckets(jobs_raw, 0, self.nt)

        s_u2, s_u3, s_mult, v_off = [], [], [], []
        vo = 0
        for u2 in range(n):
            for u3 in range(u2, n - u2):
                s_u2.append(u2)
                s_u3.append(u3)
                s_mult.append(1.0 if u2 == u3 else 2.0)
                v_off.append(vo)
                vo += n - u2 - u3 + 1
        self.n_sl = len(s_u2)
        self.vo = vo
        self.s_u2 = np.array(s_u2, dtype=np.int32)
        self.s_u3 = np.array(s_u3, dtype=np.int32)
        self.s_mult = np.array(s_mult, dtype=np.float64)
        self.v_off = np.array(v_off, dtype=np.int32)

        costs = np.array([(n - u2 - u3 + 1) ** 2 for u2, u3 in zip(s_u2, s_u3)], dtype=np.float64)
        cum = np.cumsum(costs) / float(costs.sum())
        cuts = [0] + [int(np.searchsorted(cum, i / n_threads)) for i in range(1, n_threads)] + [self.n_sl]
        self.slice_ranges = [(cuts[i], cuts[i + 1]) for i in range(n_threads) if cuts[i + 1] > cuts[i]]

        self.P_buf = [np.zeros(self.orbsM_len[i], dtype=np.float64) for i in range(self.n_ks)]
        self.W_buf = [np.zeros(self.orbsM_len[i], dtype=np.float64) for i in range(self.n_ks)]
        self.sig_buf = [np.zeros(self.orbsM_len[i], dtype=np.float64) for i in range(self.n_ks)]
        self.acc_buf = [np.zeros(self.orbsb_len[i], dtype=np.float64) for i in range(self.nt)]
        self.P_ptrs = np.array([a.ctypes.data for a in self.P_buf], dtype=np.uint64)
        self.W_ptrs = np.array([a.ctypes.data for a in self.W_buf], dtype=np.uint64)
        self.sig_ptrs = np.array([a.ctypes.data for a in self.sig_buf], dtype=np.uint64)
        self.acc_ptrs = np.array([a.ctypes.data for a in self.acc_buf], dtype=np.uint64)

        self.th_grad = [[np.zeros(self.orbsM_len[i], dtype=np.float64) for i in range(self.n_ks)] for _ in range(len(self.slice_ranges))]
        self.th_grad_ptrs = [np.array([a.ctypes.data for a in buf], dtype=np.uint64) for buf in self.th_grad]
        self.th_qsc = [np.zeros((n + 1) * (n + 1), dtype=np.float64) for _ in range(len(self.slice_ranges))]
        self.pool = ThreadPoolExecutor(max_workers=n_threads)

    def _get_M(self, M: int):
        if M not in self.cache_M:
            oM, mM, offM = build_simplex_orbits(M)
            raw = self.f_prof[oM[:, 0]] * self.f_prof[oM[:, 1]] * self.f_prof[oM[:, 2]] * self.f_prof[oM[:, 3]]
            hM = raw / float(np.dot(mM, raw))
            self.cache_M[M] = (oM, mM, offM, hM)
        return self.cache_M[M]

    def _make_buckets(self, jobs, key_idx, n_keys):
        cost = [0] * n_keys
        by_key = [[] for _ in range(n_keys)]
        for job in jobs:
            key = job[key_idx]
            c_est = self.orbsM_len[job[1]] * job[3] if key_idx == 1 else self.orbsb_len[job[0]] * job[3]
            cost[key] += int(c_est)
            by_key[key].append(job)
        order = sorted(range(n_keys), key=lambda kk: cost[kk], reverse=True)
        loads = [0] * self.n_threads
        b_jobs = [[] for _ in range(self.n_threads)]
        for kk in order:
            if not by_key[kk]:
                continue
            bi = min(range(self.n_threads), key=lambda b: loads[b])
            loads[bi] += cost[kk]
            b_jobs[bi].extend(by_key[kk])
        out = []
        for bj in b_jobs:
            if not bj:
                continue
            arr = np.asarray(bj, dtype=np.int32)
            out.append((
                len(bj),
                np.ascontiguousarray(arr[:, 0]),
                np.ascontiguousarray(arr[:, 1]),
                np.ascontiguousarray(arr[:, 2]),
                np.ascontiguousarray(arr[:, 3]),
            ))
        return out

    def forward_P(self, M_list: list[np.ndarray]) -> list[np.ndarray]:
        for arr in self.P_buf:
            arr.fill(0.0)
        M_ptrs = np.array([a.ctypes.data for a in M_list], dtype=np.uint64)

        def run_b(b):
            nj, jt, jk, js, jl = b
            self.c99_s.simplex_batch_forward(
                nj, jt.ctypes.data, jk.ctypes.data, js.ctypes.data, jl.ctypes.data,
                self.orbsM_len.ctypes.data, self.offb_st.ctypes.data,
                self.orbsM_ptrs.ctypes.data, self.offb_ptrs.ctypes.data,
                M_ptrs.ctypes.data, self.P_ptrs.ctypes.data,
                self.all_sh.ctypes.data, self.all_sw.ctypes.data,
            )

        list(self.pool.map(run_b, self.fwd_buckets))
        return self.P_buf

    def backward_sig(self) -> list[np.ndarray]:
        for a in self.acc_buf:
            a.fill(0.0)

        def run_b(b):
            nj, jt, jk, js, jl = b
            self.c99_s.simplex_batch_backward(
                nj, jt.ctypes.data, jk.ctypes.data, js.ctypes.data, jl.ctypes.data,
                self.orbsb_len.ctypes.data, self.offM_st.ctypes.data,
                self.orbsb_ptrs.ctypes.data, self.offM_ptrs.ctypes.data,
                self.sig_ptrs.ctypes.data, self.acc_ptrs.ctypes.data,
                self.all_sh.ctypes.data, self.all_sw.ctypes.data,
            )

        list(self.pool.map(run_b, self.bwd_buckets))
        return self.acc_buf

    def mix_and_grad(
        self, M_list, r_list, V_all, d_all, pvals, n_sweeps: int = 18, compute_grad: bool = True
    ) -> float:
        self.forward_P(M_list)
        for i in range(self.n_ks):
            np.add(self.P_buf[i], r_list[i], out=self.W_buf[i])
        r = V_all.shape[1]

        def run_chunk(ti_c):
            a, b = self.slice_ranges[ti_c]
            if compute_grad:
                for arr in self.th_grad[ti_c]:
                    arr.fill(0.0)
            self.c99_m.thm3_batch_mix_and_grad(
                self.n, r, n_sweeps, b - a,
                self.s_u2[a:].ctypes.data, self.s_u3[a:].ctypes.data,
                self.s_mult[a:].ctypes.data, self.v_off[a:].ctypes.data,
                self.n_ks, self.ks_arr.ctypes.data, self.offM_st.ctypes.data,
                self.offM_ptrs.ctypes.data, self.W_ptrs.ctypes.data,
                V_all.ctypes.data, d_all.ctypes.data, pvals[a:].ctypes.data,
                1 if compute_grad else 0,
                self.th_grad_ptrs[ti_c].ctypes.data if compute_grad else 0,
                self.th_qsc[ti_c].ctypes.data,
            )

        list(self.pool.map(run_chunk, range(len(self.slice_ranges))))
        primal_tr = float(pvals.sum())
        if compute_grad:
            for i in range(self.n_ks):
                g_sum = self.th_grad[0][i]
                for ti_c in range(1, len(self.slice_ranges)):
                    g_sum += self.th_grad[ti_c][i]
                np.divide(g_sum, self.mM_k[i], out=self.sig_buf[i])
            self.backward_sig()
        return primal_tr

    def certify_exact_dual(
        self, M_list, r_list, rank: int = 18, n_sweeps: int = 450,
        polish: bool = True, polish_tol: float = 6e-8, polish_iters: int = 45,
    ):
        self.forward_P(M_list)
        for i in range(self.n_ks):
            np.add(self.P_buf[i], r_list[i], out=self.W_buf[i])

        rng = np.random.default_rng(1)
        V_cert = rng.standard_normal((self.vo, rank))
        V_cert /= np.linalg.norm(V_cert, axis=1, keepdims=True)
        V_cert = np.ascontiguousarray(V_cert, dtype=np.float64)
        d_cert = np.zeros(self.vo, dtype=np.float64)
        pvals = np.zeros(self.n_sl, dtype=np.float64)

        def run_mix(ti_c):
            a, b = self.slice_ranges[ti_c]
            self.c99_m.thm3_batch_mix_and_grad(
                self.n, rank, n_sweeps, b - a,
                self.s_u2[a:].ctypes.data, self.s_u3[a:].ctypes.data,
                self.s_mult[a:].ctypes.data, self.v_off[a:].ctypes.data,
                self.n_ks, self.ks_arr.ctypes.data, self.offM_st.ctypes.data,
                self.offM_ptrs.ctypes.data, self.W_ptrs.ctypes.data,
                V_cert.ctypes.data, d_cert.ctypes.data, pvals[a:].ctypes.data,
                0, 0, self.th_qsc[ti_c].ctypes.data,
            )

        list(self.pool.map(run_mix, range(len(self.slice_ranges))))
        primal_tr = float(pvals.sum())
        d_final = np.zeros(self.vo, dtype=np.float64)

        def verify_chunk(ti_c):
            a, b = self.slice_ranges[ti_c]
            tot_tr = 0.0
            for s in range(a, b):
                u2, u3, mult = int(self.s_u2[s]), int(self.s_u3[s]), float(self.s_mult[s])
                m = self.n - u2 - u3
                N = m + 1
                v0 = int(self.v_off[s])
                ds = d_cert[v0 : v0 + N]
                Q = np.zeros((N, N), dtype=np.float64)
                s_edge = 0.0
                for ki, k in enumerate(self.ks_all):
                    if k > m:
                        break
                    u1 = np.arange(m - k + 1, dtype=np.int32)
                    u0 = (m - k) - u1
                    aa, bb = np.minimum(u0, u1), np.maximum(u0, u1)
                    cc = np.full(len(u1), u2, dtype=np.int32)
                    dd = np.full(len(u1), u3, dtype=np.int32)
                    aa, cc = np.minimum(aa, cc), np.maximum(aa, cc)
                    bb, dd = np.minimum(bb, dd), np.maximum(bb, dd)
                    bb, cc = np.minimum(bb, cc), np.maximum(bb, cc)
                    w = self.W_buf[ki][self.offM[ki][aa, bb] + (cc - bb)]
                    Q[u1, u1 + k] = w
                    Q[u1 + k, u1] = w
                    s_edge += float(np.sum(w))
                if s_edge <= 1e-24:
                    continue
                if ds.sum() <= 1e-24:
                    ds_n = np.maximum(np.sum(Q, axis=1), 1e-30)
                else:
                    ds_n = np.maximum(ds, 1e-13 * float(ds.max()))
                ds_n = ds_n / float(ds_n.sum())
                inv = 1.0 / np.sqrt(ds_n)
                lam = max(0.0, -float(sp_eigh((Q * inv[:, None]) * inv[None, :], subset_by_index=[0, 0], eigvals_only=True, driver="evr", check_finite=False)[0]))
                pv_s = float(pvals[s]) / mult
                if polish and (lam - pv_s) * mult > polish_tol and N >= 4:
                    l_pol, d_pol = sdp_diag_warm_fast(Q / s_edge, ds_n, n_iters=polish_iters)
                    if l_pol * s_edge < lam:
                        lam = l_pol * s_edge
                        ds_n = d_pol
                d_s_pad = lam * ds_n + 1e-13 * max(lam, 1e-16) / N
                d_final[v0 : v0 + N] = d_s_pad
                tot_tr += mult * float(d_s_pad.sum())
            return tot_tr

        exact_tr = float(sum(self.pool.map(verify_chunk, range(len(self.slice_ranges)))))
        return primal_tr, exact_tr, d_final

    def close(self):
        self.pool.shutdown(wait=False)


def save_thm5_cert(mod: Thm5Model, M_list, r_list, d_final, exact_tr: float, label: str) -> Path:
    data_name = f"CERT_HJsym42_THM5_1D_K{mod.K}_n{mod.n}_data.npz"
    npz_dict = {f"M_{di}": np.asarray(arr, dtype=np.float64) for di, arr in enumerate(M_list)}
    for ki, arr in enumerate(r_list, 1):
        npz_dict[f"r_{ki}"] = np.asarray(arr, dtype=np.float64)
    npz_dict["d_slices"] = np.asarray(d_final, dtype=np.float64)
    np.savez_compressed(OUT_DIR / data_name, **npz_dict)

    lhs = 0.5 - 0.25 * exact_tr
    cert = {
        "theorem": f"HJ_sym^[{mod.K}](4, 2) <= {mod.n} (Theorem V: Profile-Free Zero-TV 1D-Slice Simplex SDP)",
        "method": "theorem5_profile_free_zerotv_1d_slice_simplex_sdp",
        "label": label,
        "n": mod.n,
        "K": mod.K,
        "D": mod.D,
        "exact_tr_D_float": exact_tr,
        "target_tr": TGT_TR,
        "lhs_float": lhs,
        "rhs": "7/15",
        "margin_float": lhs - 7.0 / 15.0,
        "data_file": data_name,
    }
    cp = OUT_DIR / f"CERT_HJsym42_THM5_1D_K{mod.K}_n{mod.n}.json"
    cp.write_bytes((json.dumps(cert, indent=2) + "\n").encode("utf-8"))
    return cp


def certify_thm5_k20(n: int = 280, n_steps: int = 300, n_threads: int = 4) -> Path | None:
    t0 = time.perf_counter()
    K = 20
    lam_sz, c_v, s_v = solve_1d_szego(n, K)
    Sn = Z_int(n) - (n + 1)
    w_const = s_v / Sn
    mod = Thm5Model(n, K, np.ones(n + 1, dtype=np.float64), n_threads=n_threads)

    M_cur = [np.ascontiguousarray(float(c_v[d]) / Z_int(n - 2 * (d + 1)) * np.ones(mod.orbsb_len[d])) for d in range(mod.D)]
    mod.forward_P(M_cur)
    r_cur = [np.ascontiguousarray(np.maximum(0.0, float(w_const[k - 1]) - mod.P_buf[k - 1])) for k in range(1, K + 1)]

    rng = np.random.default_rng(42)
    V_all = rng.standard_normal((mod.vo, 14))
    V_all /= np.linalg.norm(V_all, axis=1, keepdims=True)
    V_all = np.ascontiguousarray(V_all, dtype=np.float64)
    d_all = np.zeros(mod.vo, dtype=np.float64)
    pvals = np.zeros(mod.n_sl, dtype=np.float64)

    pv0 = mod.mix_and_grad(M_cur, r_cur, V_all, d_all, pvals, n_sweeps=160, compute_grad=True)
    print(f"[Thm5 n={n}] Step 0 Szego={lam_sz:.6f} pv0={pv0:.6f} n_sl={mod.n_sl} [{time.perf_counter()-t0:.1f}s]", flush=True)

    M_avg = [a.copy() for a in M_cur]
    r_avg = [a.copy() for a in r_cur]
    eps_r_floor = [0.05 / (K * Z_int(n - k)) for k in range(1, K + 1)]

    for st in range(1, n_steps + 1):
        frac = st / float(n_steps)
        eta_M = 0.005 + 0.017 * 0.5 * (1.0 + math.cos(math.pi * frac))
        eta_r = 0.016 + 0.052 * 0.5 * (1.0 + math.cos(math.pi * frac))

        mean_acc = sum(float(np.dot(mod.mb_list[a], M_cur[a] * mod.acc_buf[a])) for a in range(mod.nt))
        var_acc = sum(float(np.dot(mod.mb_list[a], M_cur[a] * (mod.acc_buf[a] - mean_acc) ** 2)) for a in range(mod.nt))
        s_acc = max(1e-5, math.sqrt(var_acc))
        Mt = 0.0
        for a in range(mod.nt):
            M_cur[a] = M_cur[a] * np.exp(-eta_M * np.clip((mod.acc_buf[a] - mean_acc) / s_acc, -3.5, 3.5))
            Mt += float(np.dot(mod.mb_list[a], M_cur[a]))
        inv_t = 1.0 / Mt
        for a in range(mod.nt):
            M_cur[a] *= inv_t

        sum_r = 0.0
        for i in range(K):
            ef = eps_r_floor[i]
            r_cur[i] = np.maximum(0.0, (r_cur[i] + ef) * np.exp(-eta_r * np.clip(mod.sig_buf[i], -2.0, 2.0)) - ef)
            sum_r += float(np.dot(mod.mM_k[i], r_cur[i]))
        if sum_r > 0.70:
            sc = 0.70 / sum_r
            for i in range(K):
                r_cur[i] *= sc

        mod.mix_and_grad(M_cur, r_cur, V_all, d_all, pvals, n_sweeps=18, compute_grad=True)

        w_avg = 1.0 if st <= 6 else max(0.030, 2.5 / (st + 2.0))
        for a in range(mod.nt):
            M_avg[a] = (1.0 - w_avg) * M_avg[a] + w_avg * M_cur[a]
        for i in range(K):
            r_avg[i] = (1.0 - w_avg) * r_avg[i] + w_avg * r_cur[i]

        if st % 25 == 0 or st == n_steps:
            pv_avg = mod.mix_and_grad(M_avg, r_avg, V_all.copy(), np.zeros(mod.vo), np.zeros(mod.n_sl), n_sweeps=130, compute_grad=False)
            if pv_avg < TGT_TR - 0.00025 or (st == n_steps and pv_avg < TGT_TR):
                _, tr_avg, d_avg = mod.certify_exact_dual(
                    M_avg, r_avg, rank=18, n_sweeps=450, polish=True, polish_tol=6e-8, polish_iters=45
                )
                if tr_avg < TGT_TR - 2e-5:
                    cp = save_thm5_cert(mod, M_avg, r_avg, d_avg, tr_avg, f"thm5_clean_k20_n{n}_st{st}")
                    mod.close()
                    return cp
    mod.close()
    return None


def main():
    n_target = int(sys.argv[1]) if len(sys.argv) >= 2 and sys.argv[1].isdigit() else 280
    cp = certify_thm5_k20(n_target, n_steps=300, n_threads=4)
    print(f"Finished Theorem V n={n_target} -> {cp}", flush=True)


if __name__ == "__main__":
    main()
