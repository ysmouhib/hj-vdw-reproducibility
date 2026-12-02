#!/usr/bin/env python3
"""
push_hj42_thm3_zerotv.py --
  Theorem III Solver for Unrestricted HJ(4, 2) <= n:
    Profile-Free Zero-TV Exact (u2, u3)-Slice SDP
    + Joint Convex Danskin Global Burer-Monteiro Mirror Descent over (M_a(b), r_k(o) >= 0)
    + Exact C99 Multi-Threaded BM Mixing & Simplex Push/Pull
    + Polyak-Ruppert Cesaro Averaging + Exact Dual Eigvalsh / Cholesky Certification.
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

from prove_K20_thm4b_finite_toeplitz import load_thm3_c99
from solve_classic_dirichlet_sdp import (
    build_tuples_and_tv_est,
    make_f_profile,
    sdp_diag_warm_fast,
    solve_nonparam_clean,
    solve_poolcap_cp_safe,
    solve_poolcap_fourier_lp_safe,
)
from solve_classic_shifted_dirichlet_sdp import compute_exact_sig_proxy
from solve_simplex_nonparam_hj42 import PERMS4, build_simplex_orbits, get_c99_lib, has_c99_batch

OUT_DIR = ROOT / "certificates" / "hj42_upper"
OUT_DIR.mkdir(parents=True, exist_ok=True)
TGT_TR = 2.0 / 45.0


class Thm3Model:
    """Self-contained multi-threaded C99 Theorem III model for unrestricted HJ(4, 2) <= n."""

    def __init__(self, n: int, tuples_list: list[tuple[int, int, int, int]], K_R: int, f_prof: np.ndarray, n_threads: int = 8):
        self.n = n
        self.K_R = K_R
        self.tuples = [tuple(int(x) for x in t) for t in tuples_list]
        self.nt = len(self.tuples)
        self.n_threads = n_threads
        self.f_prof = f_prof.copy()
        self.c99_s = get_c99_lib()
        self.c99_m = load_thm3_c99()
        assert self.c99_s is not None and has_c99_batch()

        self.cache_M = {}
        ks_set = set(range(1, K_R + 1))
        for tup in self.tuples:
            self._get_M(n - sum(tup))
            for mask in range(1, 16):
                k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
                ks_set.add(k)
        for k in ks_set:
            self._get_M(n - k)

        self.ks_all = sorted(ks_set)
        self.n_ks = len(self.ks_all)
        self.k_to_i = {k: i for i, k in enumerate(self.ks_all)}
        self.ks_arr = np.array(self.ks_all, dtype=np.int32)

        self.orbsM = [self.cache_M[n - k][0] for k in self.ks_all]
        self.mM_k = [self.cache_M[n - k][1] for k in self.ks_all]
        self.offM = [self.cache_M[n - k][2] for k in self.ks_all]
        self.hM_k = [self.cache_M[n - k][3] for k in self.ks_all]
        self.orbsM_len = np.array([a.shape[0] for a in self.orbsM], dtype=np.int32)
        self.offM_st = np.array([a.shape[1] for a in self.offM], dtype=np.int32)
        self.orbsM_ptrs = np.array([a.ctypes.data for a in self.orbsM], dtype=np.uint64)
        self.offM_ptrs = np.array([a.ctypes.data for a in self.offM], dtype=np.uint64)

        self.Mb_list = [n - sum(t) for t in self.tuples]
        self.orbsb = [self.cache_M[Mb][0] for Mb in self.Mb_list]
        self.mb_list = [self.cache_M[Mb][1] for Mb in self.Mb_list]
        self.offb = [self.cache_M[Mb][2] for Mb in self.Mb_list]
        self.orbsb_len = np.array([a.shape[0] for a in self.orbsb], dtype=np.int32)
        self.offb_st = np.array([a.shape[1] for a in self.offb], dtype=np.int32)
        self.orbsb_ptrs = np.array([a.ctypes.data for a in self.orbsb], dtype=np.uint64)
        self.offb_ptrs = np.array([a.ctypes.data for a in self.offb], dtype=np.uint64)

        sh_parts, sw_parts, jobs_raw = [], [], []
        cur = 0
        for ti_idx, tup in enumerate(self.tuples):
            for mask in range(1, 16):
                k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
                ki = self.k_to_i[k]
                b = [tup[r] for r in range(4) if not ((mask >> r) & 1)]
                b_pad = b + [0] * (4 - len(b))
                uniq = {}
                for pi in PERMS4:
                    bp = (b_pad[pi[0]], b_pad[pi[1]], b_pad[pi[2]], b_pad[pi[3]])
                    uniq[bp] = uniq.get(bp, 0) + 1
                sh = np.array(list(uniq.keys()), dtype=np.int32)
                sw = np.array(list(uniq.values()), dtype=np.float64) / (15.0 * 24.0)
                sh_parts.append(sh)
                sw_parts.append(sw)
                jobs_raw.append((ti_idx, ki, cur, len(sh)))
                cur += len(sh)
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
        self,
        M_list: list[np.ndarray],
        r_list: list[np.ndarray],
        V_all: np.ndarray,
        d_all: np.ndarray,
        pvals: np.ndarray,
        n_sweeps: int = 22,
        compute_grad: bool = True,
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
        self,
        M_list: list[np.ndarray],
        r_list: list[np.ndarray],
        rank: int = 22,
        n_sweeps: int = 380,
        polish: bool = True,
        full_cholesky: bool = False,
        polish_tol: float = 1.5e-7,
        polish_iters: int = 35,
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
            tot_eps = 0.0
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
                if full_cholesky:
                    lam_pad = lam * (1.0 + 1e-11) + 1e-15
                    inv2 = 1.0 / np.sqrt(ds_n)
                    A_s = (Q * inv2[:, None]) * inv2[None, :]
                    M_s = A_s + lam_pad * np.eye(N)
                    for _ in range(6):
                        try:
                            L = np.linalg.cholesky(M_s)
                            res = np.max(np.sum(np.abs(M_s - L @ L.T), axis=1))
                            lam = lam_pad + float(res)
                            tot_eps += mult * float(res)
                            break
                        except np.linalg.LinAlgError:
                            lam_pad = lam_pad * (1.0 + 1e-7) + 1e-12
                            M_s = A_s + lam_pad * np.eye(N)
                d_final[v0 : v0 + N] = lam * ds_n
                tot_tr += mult * lam
            return tot_tr, tot_eps

        res = list(self.pool.map(verify_chunk, range(len(self.slice_ranges))))
        exact_tr = sum(x[0] for x in res)
        tot_eps = sum(x[1] for x in res)
        return primal_tr, exact_tr, tot_eps, d_final

    def close(self):
        self.pool.shutdown(wait=False)


def save_thm3_cert(
    mod: Thm3Model,
    label: str,
    M_list: list[np.ndarray],
    r_list: list[np.ndarray],
    d_final: np.ndarray,
    exact_tr: float,
    tot_eps: float,
):
    n = mod.n
    lhs = 0.5 - 0.25 * exact_tr
    rhs = 44.0 / 90.0
    mgn = lhs - rhs
    active = []
    npz_dict = {}
    w_tot = 0.0
    for tup, Ma, mb in zip(mod.tuples, M_list, mod.mb_list):
        wa = float(np.dot(mb, Ma))
        if wa <= 1e-13:
            continue
        ga = (Ma / wa).astype(np.float64)
        k_id = len(active)
        active.append({"tuple": list(tup), "weight": wa})
        npz_dict[f"g_{k_id}"] = ga
        w_tot += wa
    for item in active:
        item["weight"] /= w_tot
    for ki, k in enumerate(mod.ks_all):
        if float(r_list[ki].max()) > 0.0:
            npz_dict[f"r_{k}"] = r_list[ki].astype(np.float64)
    npz_dict["d_all"] = d_final.astype(np.float64)
    npz_dict["s_u2"] = mod.s_u2
    npz_dict["s_u3"] = mod.s_u3
    npz_dict["v_off"] = mod.v_off

    data_name = f"CERT_HJ42_THM3_ZEROTV_n{n}_data.npz"
    cert_path = OUT_DIR / f"CERT_HJ42_THM3_ZEROTV_n{n}.json"
    np.savez_compressed(OUT_DIR / data_name, **npz_dict)
    cert = {
        "theorem": f"HJ(4, 2) <= {n} (unrestricted, Theorem III Profile-Free Zero-TV (u2,u3)-Slice SDP)",
        "method": "thm3_zerotv_global_bm_cesaro",
        "label": label,
        "n": n,
        "K_R": mod.K_R,
        "n_active_tuples": len(active),
        "sum_r": float(sum(float(np.dot(mod.mM_k[i], r_list[i])) for i in range(mod.n_ks))),
        "exact_tr_D": exact_tr,
        "target_tr_2_45": TGT_TR,
        "lhs_lower": lhs,
        "rhs_exact": rhs,
        "gershgorin_pad": tot_eps,
        "margin": mgn,
        "active": active,
        "data_file": data_name,
    }
    cert_path.write_bytes((json.dumps(cert, indent=2) + "\n").encode("utf-8"))
    return cert_path


def run_thm3_n(
    n: int,
    n_steps: int = 160,
    eta_M: float = 0.045,
    eta_r: float = 0.08,
    alpha: float = 2.15,
    delta_scale: float = 21.0 / 124.0,
    n_threads: int = 8,
    init_cert_path: Path | None = None,
):
    t0 = time.perf_counter()
    k_r = n - 4
    delta = delta_scale * n
    k_tup = min(80, max(66, int(0.62 * n)))
    label = f"thm3_n{n}_a{alpha:.2f}_d{delta:.1f}"
    print(f"\n================ THEOREM III ZERO-TV UNRESTRICTED PUSH: HJ(4, 2) <= {n} ================", flush=True)

    if init_cert_path is not None:
        cert = json.loads(init_cert_path.read_text(encoding="utf-8"))
        npz_name = cert.get("g_npz") or cert["g_file"]
        npz = np.load(init_cert_path.with_name(npz_name))
        f_prof = np.array(cert["f_profile"], dtype=np.float64)
        t_vec = np.array(cert["t_vec"], dtype=np.float64)
        act_raw = cert["active"]
        tuples_act = [tuple(e["tuple"] if isinstance(e, dict) else e[0]) for e in act_raw]
        weights_act = [float(e["weight"] if isinstance(e, dict) else e[1]) for e in act_raw]
        k_r = int(cert["K_R"])
        mod = Thm3Model(n, tuples_act, k_r, f_prof, n_threads=n_threads)
        M_cur = []
        for idx_a, wt in enumerate(weights_act):
            g = npz[f"g_{idx_a}"].astype(np.float64)
            g /= float(np.dot(mod.mb_list[idx_a], g))
            M_cur.append(np.ascontiguousarray(wt * g))
        mod.forward_P(M_cur)
        r_cur = [
            np.ascontiguousarray(np.maximum(0.0, (float(t_vec[k - 1]) if k <= len(t_vec) else 0.0) * mod.hM_k[i] - mod.P_buf[i]))
            for i, k in enumerate(mod.ks_all)
        ]
    else:
        f_prof = make_f_profile(n, "dirichlet", (alpha, max(0.5, delta)))
        sig_proxy = compute_exact_sig_proxy(n, f_prof)
        tuples, tv_est, P_sp, S2 = build_tuples_and_tv_est(
            n, f_prof, sig_proxy, K_tup=k_tup, K_R=k_r, max_single=26, tv_scale=0.030, wall_wt=0.035,
        )
        act0, t0_vec = solve_poolcap_fourier_lp_safe(
            n, f_prof, sig_proxy, tuples, tv_est, P_sp, S2,
            K_R=k_r, c_damp=0.09, large_cap=0.00090, large_thresh=4,
        )
        if act0 is None:
            return -1.0, None
        act_best, t_best = solve_poolcap_cp_safe(
            n, f_prof, tuples, tv_est, P_sp, S2,
            K_R=k_r, large_cap=0.00090, large_thresh=4,
        )
        if act_best is None:
            act_best, t_best = act0, t0_vec
        _, _, gs_raw1 = solve_nonparam_clean(n, f_prof, act_best, n_rl=40, n_tvmd=25)
        tuples_act = [tuple(e[0]) for e in act_best]
        weights_act = [float(e[1]) for e in act_best]
        act_set = set(tuples_act)
        extra_tups = []
        for idx_t in np.argsort(tv_est):
            tp = tuple(tuples[int(idx_t)])
            if tp not in act_set and sum(tp) <= n - 2:
                extra_tups.append(tp)
                act_set.add(tp)
                if len(extra_tups) >= 650:
                    break
        prior_mass = 0.015 if extra_tups else 0.0
        w_scale = 1.0 - prior_mass
        mod = Thm3Model(n, tuples_act + extra_tups, k_r, f_prof, n_threads=n_threads)
        M_cur = []
        for idx_a, wt in enumerate(weights_act):
            g = gs_raw1[idx_a].astype(np.float64)
            g /= float(np.dot(mod.mb_list[idx_a], g))
            M_cur.append(np.ascontiguousarray((w_scale * wt) * g))
        for j_e in range(len(extra_tups)):
            idx_a = len(weights_act) + j_e
            h_e = mod.cache_M[mod.Mb_list[idx_a]][3]
            M_cur.append(np.ascontiguousarray((prior_mass / len(extra_tups)) * h_e))
        mod.forward_P(M_cur)
        r_cur = [
            np.ascontiguousarray(np.maximum(0.0, (float(t_best[k - 1]) if k <= len(t_best) else 0.0) * mod.hM_k[i] - mod.P_buf[i]))
            for i, k in enumerate(mod.ks_all)
        ]

    rng = np.random.default_rng(7)
    V_all = rng.standard_normal((mod.vo, 18))
    V_all /= np.linalg.norm(V_all, axis=1, keepdims=True)
    V_all = np.ascontiguousarray(V_all, dtype=np.float64)
    d_all = np.zeros(mod.vo, dtype=np.float64)
    pvals = np.zeros(mod.n_sl, dtype=np.float64)

    pv0 = mod.mix_and_grad(M_cur, r_cur, V_all, d_all, pvals, n_sweeps=220, compute_grad=True)
    eul_M = sum(float(np.dot(mod.mb_list[a], M_cur[a] * mod.acc_buf[a])) for a in range(mod.nt))
    eul_r = sum(float(np.dot(mod.mM_k[i], r_cur[i] * mod.sig_buf[i])) for i in range(mod.n_ks))
    assert abs((eul_M + eul_r) - pv0) < 1e-8

    if pv0 < TGT_TR - 2.0e-4:
        _, ex_c, eps_c, df_c = mod.certify_exact_dual(M_cur, r_cur, rank=22, n_sweeps=380, polish=True, full_cholesky=True)
        mgn_c = 0.5 - 0.25 * ex_c - 44.0 / 90.0
        if mgn_c > 2e-5:
            cp = save_thm3_cert(mod, label, M_cur, r_cur, df_c, ex_c, eps_c)
            mod.close()
            return mgn_c, cp

    M_avg = [a.copy() for a in M_cur]
    r_avg = [a.copy() for a in r_cur]
    avg_cnt = 0
    burn = 10
    eps_r_floor = [0.03 * mod.hM_k[i] / max(1, mod.n_ks) for i in range(mod.n_ks)]
    best_exact = (1e9, None, None, None, 0.0)
    cur_eta_M, cur_eta_r, prev_pv = eta_M, eta_r, pv0

    for st in range(1, n_steps + 1):
        mean_acc = sum(float(np.dot(mod.mb_list[a], M_cur[a] * mod.acc_buf[a])) for a in range(mod.nt))
        var_acc = sum(float(np.dot(mod.mb_list[a], M_cur[a] * (mod.acc_buf[a] - mean_acc) ** 2)) for a in range(mod.nt))
        s_acc = max(1e-4, math.sqrt(var_acc))
        M_tot = 0.0
        for a in range(mod.nt):
            g_norm = np.clip((mod.acc_buf[a] - mean_acc) / s_acc, -4.0, 4.0)
            M_cur[a] *= np.exp(-cur_eta_M * g_norm)
            M_tot += float(np.dot(mod.mb_list[a], M_cur[a]))
        inv_tot = 1.0 / M_tot
        for a in range(mod.nt):
            M_cur[a] *= inv_tot

        sum_r = 0.0
        for i in range(mod.n_ks):
            sg = np.clip(mod.sig_buf[i], -2.0, 2.0)
            ef = eps_r_floor[i]
            r_new = (r_cur[i] + ef) * np.exp(-cur_eta_r * sg) - ef
            np.maximum(r_new, 0.0, out=r_cur[i])
            sum_r += float(np.dot(mod.mM_k[i], r_cur[i]))
        if sum_r > 0.55:
            sc = 0.55 / sum_r
            for i in range(mod.n_ks):
                r_cur[i] *= sc

        if st >= burn:
            avg_cnt += 1
            wt_a = max(0.06, 1.0 / avg_cnt)
            for a in range(mod.nt):
                M_avg[a] = (1.0 - wt_a) * M_avg[a] + wt_a * M_cur[a]
            for i in range(mod.n_ks):
                r_avg[i] = (1.0 - wt_a) * r_avg[i] + wt_a * r_cur[i]
        else:
            for a in range(mod.nt):
                M_avg[a][:] = M_cur[a]
            for i in range(mod.n_ks):
                r_avg[i][:] = r_cur[i]

        pv = mod.mix_and_grad(M_cur, r_cur, V_all, d_all, pvals, n_sweeps=26, compute_grad=True)
        if pv < prev_pv:
            cur_eta_M = min(0.075, cur_eta_M * 1.015)
            cur_eta_r = min(0.14, cur_eta_r * 1.015)
        else:
            cur_eta_M = max(0.008, cur_eta_M * 0.96)
            cur_eta_r = max(0.015, cur_eta_r * 0.96)
        prev_pv = pv

        if st % 20 == 0 or st == n_steps:
            pv_a, ex_a, _, df_a = mod.certify_exact_dual(M_avg, r_avg, rank=20, n_sweeps=320, polish=True, full_cholesky=False)
            mgn_a = 0.5 - 0.25 * ex_a - 44.0 / 90.0
            print(f"  [Thm3 st {st:3d}/{n_steps}] pv={pv:.7f} avg_ex={ex_a:.7f} mgn={mgn_a:+.7f} [{time.perf_counter()-t0:.1f}s]", flush=True)
            if ex_a < best_exact[0]:
                best_exact = (ex_a, [a.copy() for a in M_avg], [a.copy() for a in r_avg], df_a.copy(), 0.0)
            if mgn_a > 2.5e-5:
                _, ex_f, eps_f, df_f = mod.certify_exact_dual(M_avg, r_avg, rank=22, n_sweeps=420, polish=True, full_cholesky=True)
                mgn_f = 0.5 - 0.25 * ex_f - 44.0 / 90.0
                if mgn_f > 1.5e-5:
                    cp = save_thm3_cert(mod, label, M_avg, r_avg, df_f, ex_f, eps_f)
                    mod.close()
                    return mgn_f, cp

    if best_exact[1] is not None and (0.5 - 0.25 * best_exact[0] - 44.0 / 90.0) > 5e-6:
        _, ex_f, eps_f, df_f = mod.certify_exact_dual(best_exact[1], best_exact[2], rank=24, n_sweeps=480, polish=True, full_cholesky=True)
        mgn_f = 0.5 - 0.25 * ex_f - 44.0 / 90.0
        if mgn_f > 5e-6:
            cp = save_thm3_cert(mod, label, best_exact[1], best_exact[2], df_f, ex_f, eps_f)
            mod.close()
            return mgn_f, cp

    mgn_out = 0.5 - 0.25 * best_exact[0] - 44.0 / 90.0
    mod.close()
    return mgn_out, None


def main():
    n_target = int(sys.argv[1]) if len(sys.argv) >= 2 and sys.argv[1].isdigit() else 95
    mgn, p = run_thm3_n(n_target, n_steps=160, n_threads=8)
    print(f"n={n_target}: margin={mgn:+.9e}, cert={p}", flush=True)


if __name__ == "__main__":
    main()
