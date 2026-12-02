#!/usr/bin/env python3
"""
prove_K20_thm4b_finite_toeplitz.py --
  Theorem IVb (Exact Zero-Excess Flat-Profile Finite-m Toeplitz SDP for HJ_sym^[20](4, 2)):
    Sharpens Theorem IV (<= 483) to <= 448 by replacing the infinite-circle Szego bound
    with exact finite-m Toeplitz diagonal matrices D_m (m = 1..n) and 90-bit integer Cholesky.
"""
from __future__ import annotations

import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import ctypes
import hashlib
import json
import math
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.linalg import eigh as sp_eigh

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from prove_K20_szego_fejer_riesz import Z_int, solve_1d_szego
from solve_classic_dirichlet_sdp import sdp_diag_warm_fast

ROOT = HERE.parent.parent
OUT_DIR = ROOT / "certificates" / "hj42_upper"
OUT_DIR.mkdir(parents=True, exist_ok=True)
TGT_TR = 2.0 / 15.0


def load_thm3_c99():
    """Compile (into temp dir) and load `code/upper_hj42/c99_thm3_1d_mixing.c`."""
    c_src = HERE / "c99_thm3_1d_mixing.c"
    if not c_src.exists():
        raise FileNotFoundError(f"Missing C99 kernel source: {c_src}")
    cc = shutil.which("clang") or shutil.which("gcc")
    if cc is None:
        elan_cc = (
            Path.home()
            / ".elan"
            / "toolchains"
            / "leanprover--lean4---v4.35.0"
            / "bin"
            / ("clang.exe" if os.name == "nt" else "clang")
        )
        if elan_cc.exists():
            cc = str(elan_cc)
    if cc is None:
        raise RuntimeError("No C compiler (clang/gcc) found to compile c99_thm3_1d_mixing.c")
    ext = ".dll" if os.name == "nt" else ".so"
    src_hash = hashlib.sha256(c_src.read_bytes()).hexdigest()[:12]
    out_lib = Path(tempfile.gettempdir()) / f"hj_thm3_mix_{src_hash}{ext}"
    if not out_lib.exists():
        flags = ["-O3", "-fno-builtin", "-shared"]
        if os.name == "nt" and "clang" in Path(cc).name.lower():
            flags.append("-nostdlib")
        subprocess.run([cc] + flags + [str(c_src), "-o", str(out_lib)], check=True)
    lib = ctypes.CDLL(str(out_lib))
    lib.bm_mix_1d_slice.argtypes = [
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
    ]
    lib.bm_mix_1d_slice.restype = None
    lib.thm3_batch_mix_and_grad.argtypes = [
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p,
    ]
    lib.thm3_batch_mix_and_grad.restype = None
    return lib


def build_toeplitz_Q(m: int, s_v: np.ndarray, scale: float) -> np.ndarray:
    N = m + 1
    Q = np.zeros((N, N), dtype=np.float64)
    K = min(len(s_v), m)
    for k in range(1, K + 1):
        val = float(s_v[k - 1]) * scale
        if val != 0.0:
            idx = np.arange(N - k)
            Q[idx, idx + k] = val
            Q[idx + k, idx] = val
    return Q


def eval_finite_toeplitz_and_grad(
    lib, n: int, s_v: np.ndarray, V_list: list[np.ndarray], n_sweeps: int = 30, compute_grad: bool = True
):
    Sn = float(Z_int(n) - (n + 1))
    K = len(s_v)
    r = V_list[0].shape[1]
    grad_s = np.zeros(K, dtype=np.float64)
    tot_pv = 0.0
    d_list = []
    for m in range(1, n + 1):
        N = m + 1
        mult = float(n - m + 1) / Sn
        Q = build_toeplitz_Q(m, s_v, 1.0)
        Vm = V_list[m - 1]
        dm = np.zeros(N, dtype=np.float64)
        pv_c = ctypes.c_double(0.0)
        lib.bm_mix_1d_slice(N, r, n_sweeps, Q.ctypes.data, Vm.ctypes.data, dm.ctypes.data, ctypes.byref(pv_c))
        tot_pv += mult * pv_c.value
        d_list.append(mult * dm)
        if compute_grad:
            Ke = min(K, m)
            for k in range(1, Ke + 1):
                dots = float(np.sum(Vm[: N - k] * Vm[k:]))
                grad_s[k - 1] += (-2.0 * mult) * dots
    return tot_pv, grad_s, d_list


def certify_dual_finite_toeplitz(lib, n: int, s_v: np.ndarray, rank: int = 18, n_sweeps: int = 450, polish: bool = True):
    Sn = float(Z_int(n) - (n + 1))
    rng = np.random.default_rng(7)
    V_list = []
    for m in range(1, n + 1):
        V = rng.standard_normal((m + 1, rank))
        V /= np.linalg.norm(V, axis=1, keepdims=True)
        V_list.append(np.ascontiguousarray(V, dtype=np.float64))
    pv, _, d_raw = eval_finite_toeplitz_and_grad(lib, n, s_v, V_list, n_sweeps=n_sweeps, compute_grad=False)

    d_final = []
    tot_tr = 0.0
    for m in range(1, n + 1):
        N = m + 1
        mult = float(n - m + 1) / Sn
        Q = build_toeplitz_Q(m, s_v, mult)
        s_edge = float(np.sum(Q)) * 0.5
        if s_edge <= 1e-24:
            d_final.append(np.zeros(N, dtype=np.float64))
            continue
        ds = d_raw[m - 1]
        ds_n = np.maximum(ds, 1e-13 * max(float(ds.max()), 1e-30))
        ds_n /= float(ds_n.sum())
        inv = 1.0 / np.sqrt(ds_n)
        lam = max(0.0, -float(sp_eigh((Q * inv[:, None]) * inv[None, :], subset_by_index=[0, 0], eigvals_only=True, driver="evr", check_finite=False)[0]))
        if polish and N >= 4:
            l_pol, d_pol = sdp_diag_warm_fast(Q / s_edge, ds_n, n_iters=45)
            if l_pol * s_edge < lam:
                lam = l_pol * s_edge
                ds_n = d_pol
        d_s = lam * ds_n + 1e-13 * max(lam, 1e-16) / N
        d_final.append(d_s)
        tot_tr += float(d_s.sum())
    return pv, tot_tr, d_final


def optimize_finite_toeplitz_n(lib, n: int, n_steps: int = 50):
    K, D = 20, 10
    Sn = Z_int(n) - (n + 1)
    lam_sz, c_v, s_v = solve_1d_szego(n, K)
    P_mat = np.zeros((K, D), dtype=np.float64)
    for d in range(1, D + 1):
        P_mat[d - 1, d - 1] = 0.8 * Sn / Z_int(n - 2 * d)
        P_mat[2 * d - 1, d - 1] = 0.2 * Sn / Z_int(n - 2 * d)
    c_cur = c_v.copy()
    r_cur = np.maximum(0.0, s_v - P_mat @ c_cur)

    rng = np.random.default_rng(1)
    V_list = []
    for m in range(1, n + 1):
        V = rng.standard_normal((m + 1, 14))
        V /= np.linalg.norm(V, axis=1, keepdims=True)
        V_list.append(np.ascontiguousarray(V, dtype=np.float64))

    s_cur = P_mat @ c_cur + r_cur
    pv0, g_s, _ = eval_finite_toeplitz_and_grad(lib, n, s_cur, V_list, n_sweeps=180, compute_grad=True)
    best_pv = pv0
    c_best, r_best = c_cur.copy(), r_cur.copy()
    c_avg, r_avg = c_cur.copy(), r_cur.copy()
    ef = 0.002
    eta_c, eta_r = 0.006, 0.010

    for st in range(1, n_steps + 1):
        g_c = P_mat.T @ g_s
        mean_c = float(np.dot(c_cur, g_c))
        std_c = max(1e-5, math.sqrt(float(np.dot(c_cur, (g_c - mean_c) ** 2))))
        c_try = c_cur * np.exp(-eta_c * np.clip((g_c - mean_c) / std_c, -3.0, 3.0))
        c_try /= float(c_try.sum())
        r_try = np.maximum(0.0, (r_cur + ef) * np.exp(-eta_r * np.clip(g_s, -2.0, 2.0)) - ef)
        s_try = P_mat @ c_try + r_try
        pv, g_try, _ = eval_finite_toeplitz_and_grad(lib, n, s_try, V_list, n_sweeps=30, compute_grad=True)
        if pv < best_pv + 0.0005:
            c_cur, r_cur, g_s = c_try, r_try, g_try
            if pv < best_pv:
                best_pv = pv
                c_best, r_best = c_cur.copy(), r_cur.copy()
            wa = 2.0 / (st + 2.0)
            c_avg = (1.0 - wa) * c_avg + wa * c_cur
            r_avg = (1.0 - wa) * r_avg + wa * r_cur
        else:
            eta_c *= 0.6
            eta_r *= 0.6
            c_cur, r_cur = c_best.copy(), r_best.copy()
            _, g_s, _ = eval_finite_toeplitz_and_grad(lib, n, P_mat @ c_cur + r_cur, V_list, n_sweeps=40, compute_grad=True)

    cands = [(c_v, np.maximum(0.0, s_v - P_mat @ c_v)), (c_best, r_best), (c_avg, r_avg)]
    best_cand = None
    for cc, rr in cands:
        ss = P_mat @ cc + rr
        pv_c, _, _ = eval_finite_toeplitz_and_grad(lib, n, ss, [v.copy() for v in V_list], n_sweeps=220, compute_grad=False)
        if best_cand is None or pv_c < best_cand[0]:
            best_cand = (pv_c, cc, rr, ss)
    _, c_win, r_win, s_win = best_cand
    pv_d, exact_tr, d_final = certify_dual_finite_toeplitz(lib, n, s_win, rank=18, n_sweeps=480, polish=True)
    return lam_sz, pv0, pv_d, exact_tr, c_win, r_win, s_win, d_final


def audit_zero_float_thm4b(n: int, c_fl: np.ndarray, r_fl: np.ndarray, d_final: list[np.ndarray], n_threads: int = 2) -> tuple[bool, Fraction, Path | None]:
    t0 = time.perf_counter()
    K, D = 20, 10
    Sn = Z_int(n) - (n + 1)
    C_DEN = 10 ** 12
    R_DEN = 10 ** 12
    c_int = [max(0, int(round(float(x) * C_DEN))) for x in c_fl]
    c_int[int(np.argmax(c_int))] += C_DEN - sum(c_int)
    assert sum(c_int) == C_DEN and all(x >= 0 for x in c_int)
    r_int = [max(0, int(round(float(x) * R_DEN))) for x in r_fl]
    assert all(x >= 0 for x in r_int)

    w_rat = []
    for k in range(1, K + 1):
        val = Fraction(r_int[k - 1], R_DEN * Sn)
        if k % 2 == 0 and (k // 2) <= D:
            val += Fraction(c_int[k // 2 - 1], 5 * C_DEN * Z_int(n - k))
        if k <= D:
            val += Fraction(4 * c_int[k - 1], 5 * C_DEN * Z_int(n - 2 * k))
        w_rat.append(val)

    Q_SHIFT = 90
    L_SHIFT = 45
    L_SCALE = float(1 << L_SHIFT)
    HALF_SH = 22
    MASK_LO = (1 << HALF_SH) - 1

    def audit_m_list(m_list):
        sub_tr = 0
        sub_err = 0
        for m in m_list:
            m = int(m)
            N = m + 1
            mult = n - m + 1
            Q_lo = np.zeros((N, N), dtype=object)
            Q_hi = np.zeros((N, N), dtype=object)
            Q_fl = np.zeros((N, N), dtype=np.float64)
            Ke = min(K, m)
            has_nz = False
            for k in range(1, Ke + 1):
                wr = w_rat[k - 1]
                if wr == 0:
                    continue
                has_nz = True
                num_sh = wr.numerator << Q_SHIFT
                den = wr.denominator
                qlo = num_sh // den
                qhi = (num_sh + den - 1) // den
                qfl = float(wr)
                idx = np.arange(N - k)
                Q_lo[idx, idx + k] = qlo
                Q_lo[idx + k, idx] = qlo
                Q_hi[idx, idx + k] = qhi
                Q_hi[idx + k, idx] = qhi
                Q_fl[idx, idx + k] = qfl
                Q_fl[idx + k, idx] = qfl
            if not has_nz:
                continue
            ds_fl = np.maximum(0.0, d_final[m - 1] / float(mult))
            pad = max(1e-18, float(np.max(Q_fl)) * 1e-10)
            ds_fl = ds_fl * (1.0 + 1e-9) + pad
            M_fl = Q_fl.copy()
            M_fl[np.arange(N), np.arange(N)] += ds_fl
            L_fl = None
            for _ in range(8):
                try:
                    L_fl = np.linalg.cholesky(M_fl)
                    break
                except np.linalg.LinAlgError:
                    ds_fl = ds_fl * (1.0 + 1e-6) + max(1e-15, float(np.max(Q_fl)) * 1e-6)
                    M_fl = Q_fl.copy()
                    M_fl[np.arange(N), np.arange(N)] += ds_fl
            assert L_fl is not None, f"Cholesky failed at m={m}"

            L_i64 = np.rint(L_fl * L_SCALE).astype(np.int64)
            assert int(np.min(np.diag(L_i64))) > 0
            L_lo = L_i64 & MASK_LO
            L_hi = L_i64 >> HALF_SH
            assert bool(np.all(((L_hi << HALF_SH) + L_lo) == L_i64))
            max_hi = int(np.max(np.abs(L_hi)))
            assert N * max_hi * max_hi < (1 << 62)
            assert N * max_hi * MASK_LO < (1 << 62)
            assert N * MASK_LO * MASK_LO < (1 << 62)

            G_hh = (L_hi @ L_hi.T).astype(object)
            G_hl = L_hi @ L_lo.T
            G_mid = (G_hl + G_hl.T).astype(object)
            G_ll = (L_lo @ L_lo.T).astype(object)
            LLT_90 = (G_hh << (2 * HALF_SH)) + (G_mid << HALF_SH) + G_ll

            D_int90 = [int(LLT_90[i, i]) for i in range(N)]
            T_lo = Q_lo.copy()
            T_hi = Q_hi.copy()
            for i in range(N):
                T_lo[i, i] = D_int90[i]
                T_hi[i, i] = D_int90[i]
            err_mat = np.maximum(np.abs(LLT_90 - T_lo), np.abs(LLT_90 - T_hi))
            s_err = sum(int(x) for x in np.sum(err_mat, axis=1))
            sub_tr += mult * (sum(D_int90) + s_err)
            sub_err += mult * s_err
        return sub_tr, sub_err

    chunks = np.array_split(np.arange(1, n + 1), n_threads)
    with ThreadPoolExecutor(max_workers=n_threads) as ex:
        res = list(ex.map(audit_m_list, chunks))
    tot_tr_int = sum(x[0] for x in res)
    tot_err_int = sum(x[1] for x in res)
    tr_ex = Fraction(tot_tr_int, 1 << Q_SHIFT)
    err_ex = Fraction(tot_err_int, 1 << Q_SHIFT)
    lhs_ex = Fraction(1, 2) - Fraction(1, 4) * tr_ex
    mgn_ex = lhs_ex - Fraction(7, 15)
    ok = (15 * tot_tr_int < (2 << Q_SHIFT)) and (mgn_ex > 0)
    if not ok:
        return False, mgn_ex, None

    cert = {
        "theorem": f"HJ_sym^[20](4, 2) <= {n} (Theorem IVb: Zero-Excess Flat-Profile Exact Finite-m Toeplitz SDP)",
        "method": "theorem4b_zero_excess_finite_m_toeplitz_90bit_cholesky",
        "n": n,
        "K": K,
        "D": D,
        "C_DEN": C_DEN,
        "c_int": c_int,
        "R_DEN": R_DEN,
        "r_int": r_int,
        "exact_tr_D_float": float(tr_ex),
        "gersh_pad_90bit": float(err_ex),
        "lhs_exact_float": float(lhs_ex),
        "rhs_exact": "7/15",
        "exact_Q_margin": float(mgn_ex),
        "zero_excess_verified": True,
        "zero_float_Q_verified": True,
        "d_by_m": [[float(x) for x in arr] for arr in d_final],
    }
    cp = OUT_DIR / f"CERT_HJsym42_THM4B_FINITE_TOEP_K20_n{n}.json"
    cp.write_bytes((json.dumps(cert) + "\n").encode("utf-8"))
    print(f"Theorem IVb zero-float 90-bit audit passed: HJ_sym^[20](4, 2) <= {n}, margin=+{float(mgn_ex):.12e} [{time.perf_counter()-t0:.1f}s] -> {cp.name}", flush=True)
    return True, mgn_ex, cp


def main():
    lib = load_thm3_c99()
    best = None
    fail_n = 350
    for n_try in (445, 430, 415, 400, 385):
        lam_sz, pv0, pv_d, tr, c_a, r_a, _, d_f = optimize_finite_toeplitz_n(lib, n_try, n_steps=45)
        print(f"[Thm4b scout n={n_try}] Szego={lam_sz:.6f} pv0={pv0:.6f} pv={pv_d:.6f} tr={tr:.6f}", flush=True)
        if tr < TGT_TR - 8e-6:
            best = (n_try, c_a, r_a, d_f, tr)
        else:
            fail_n = n_try
            break
    lo, hi = (446, 482) if best is None else (fail_n + 1, best[0] - 1)
    while lo <= hi:
        mid = (lo + hi) // 2
        lam_sz, pv0, pv_d, tr, c_a, r_a, _, d_f = optimize_finite_toeplitz_n(lib, mid, n_steps=50)
        print(f"[Thm4b binsearch n={mid}] Szego={lam_sz:.6f} pv0={pv0:.6f} pv={pv_d:.6f} tr={tr:.6f}", flush=True)
        if tr < TGT_TR - 6e-6:
            best = (mid, c_a, r_a, d_f, tr)
            hi = mid - 1
        else:
            lo = mid + 1
    assert best is not None
    n_b, c_b, r_b, d_b, _ = best
    ok, _, _ = audit_zero_float_thm4b(n_b, c_b, r_b, d_b, n_threads=2)
    assert ok


if __name__ == "__main__":
    main()
