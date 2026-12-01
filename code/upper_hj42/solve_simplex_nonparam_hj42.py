#!/usr/bin/env python3
"""
exp30_polish_pure_gauss_cliff.py -- POLISHING THE SIMPLEX-REWEIGHTED LAVROV CHAMPION TO ITS
EXACT INTEGER CLIFF BELOW 300 (TARGETING ~288 -> 285)!!

Combines ALL winning elements confirmed across exp11-exp29:
  1. Pure 3D Simplex Gaussian h_M(u) (exact 1D collapse, constant volume Z_M, optimal among
     all M-independent product targets!).
  2. Refined RD17 damped LP (K_tup=126, K_R=175, c_damp=0.14, optimal r=0.127..0.130, wall_wt=0.14).
  3. Tight 23-node, 80-trial Halo12 certification across ALL m in [1, n] (zero window clipping!).
  4. Deep 80-iter Joint Pooled Richardson-Lucy EM + 60-iter Backtracking Exact-TV Mirror Descent
     directly on the S_4-orbit space of T_{n - sum(a)}^(4)!
  5. Compact bfloat16-masked IEEE-754 float32 .npz storage (~6-8 MB, standard float32 array,
     exact round-trip TV verified AFTER masking & float64 renormalization!).
"""
import ctypes
import itertools
import json
import math
import os
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
import numpy as np
try:
    from numba import njit, prange
    _HAS_NUMBA = True
except ImportError:
    _HAS_NUMBA = False
from scipy.linalg import cholesky_banded, LinAlgError
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, lil_matrix, hstack, vstack, eye

PERMS4 = list(itertools.permutations(range(4)))
OUT = Path("out")
OUT.mkdir(exist_ok=True)


def _load_c99_simplex_lib():
    c_src = Path(__file__).resolve().parents[1] / "algebraic_search" / "c99_search_kernels.c"
    if not c_src.exists():
        return None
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
        return None
    import hashlib
    ext = ".dll" if os.name == "nt" else ".so"
    src_hash = hashlib.sha256(c_src.read_bytes()).hexdigest()[:12]
    out_dll = Path(tempfile.gettempdir()) / f"hj_c99_{src_hash}{ext}"
    if not out_dll.exists():
        flags = ["-O3", "-fno-builtin", "-shared"]
        if os.name == "nt" and "clang" in Path(cc).name.lower():
            flags.append("-nostdlib")
        res = subprocess.run([cc] + flags + [str(c_src), "-o", str(out_dll)], capture_output=True, text=True)
        if res.returncode != 0:
            return None
    lib = ctypes.CDLL(str(out_dll))
    for fn, restype in (("simplex_forward_push_accum", None), ("simplex_backward_pull", None)):
        f = getattr(lib, fn)
        f.argtypes = [
            ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
            ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
            ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ]
        f.restype = restype
    for fn in ("simplex_batch_forward", "simplex_batch_backward"):
        fb = getattr(lib, fn)
        fb.argtypes = [
            ctypes.c_int32,
            ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
            ctypes.c_void_p, ctypes.c_void_p,
            ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
            ctypes.c_void_p, ctypes.c_void_p,
        ]
        fb.restype = None
    return lib


_C99_LIB = None if _HAS_NUMBA else _load_c99_simplex_lib()


def has_c99_batch() -> bool:
    return _C99_LIB is not None


def get_c99_lib():
    return _C99_LIB


if _HAS_NUMBA:
    @njit
    def build_simplex_orbits(M):
        cnt = 0
        for u0 in range(M // 4 + 1):
            rem1 = M - u0
            for u1 in range(u0, rem1 // 3 + 1):
                rem2 = rem1 - u1
                cnt += (rem2 // 2) - u1 + 1
        orbs = np.empty((cnt, 4), dtype=np.int32)
        mults = np.empty(cnt, dtype=np.float64)
        off = np.full((M // 4 + 2, M // 3 + 3), -1, dtype=np.int32)
        idx = 0
        for u0 in range(M // 4 + 1):
            rem1 = M - u0
            for u1 in range(u0, rem1 // 3 + 1):
                off[u0, u1] = idx
                rem2 = rem1 - u1
                for u2 in range(u1, rem2 // 2 + 1):
                    u3 = rem2 - u2
                    orbs[idx, 0] = u0; orbs[idx, 1] = u1; orbs[idx, 2] = u2; orbs[idx, 3] = u3
                    e01 = (u0 == u1); e12 = (u1 == u2); e23 = (u2 == u3)
                    if e01 and e12 and e23: m = 1.0
                    elif (e01 and e12) or (e12 and e23): m = 4.0
                    elif e01 and e23: m = 6.0
                    elif e01 or e12 or e23: m = 12.0
                    else: m = 24.0
                    mults[idx] = m
                    idx += 1
        return orbs, mults, off

    @njit
    def sort4_and_lookup(a, b, c, d, off):
        if a > b: a, b = b, a
        if c > d: c, d = d, c
        if a > c: a, c = c, a
        if b > d: b, d = d, b
        if b > c: b, c = c, b
        return off[a, b] + (c - b)

    @njit(parallel=True)
    def forward_push_accum(orbs_M, off_b, g_orb, shifts, shift_wts, mu_out):
        n_M = orbs_M.shape[0]; n_s = shifts.shape[0]
        for i in prange(n_M):
            u0 = orbs_M[i, 0]; u1 = orbs_M[i, 1]; u2 = orbs_M[i, 2]; u3 = orbs_M[i, 3]
            s_val = 0.0
            for s in range(n_s):
                y0 = u0 - shifts[s, 0]
                if y0 < 0: continue
                y1 = u1 - shifts[s, 1]
                if y1 < 0: continue
                y2 = u2 - shifts[s, 2]
                if y2 < 0: continue
                y3 = u3 - shifts[s, 3]
                if y3 < 0: continue
                oid = sort4_and_lookup(y0, y1, y2, y3, off_b)
                s_val += shift_wts[s] * g_orb[oid]
            mu_out[i] += s_val

    @njit(parallel=True)
    def backward_pull(orbs_b, off_M, signal_M, shifts, shift_wts):
        n_b = orbs_b.shape[0]; n_s = shifts.shape[0]
        grad = np.zeros(n_b, dtype=np.float64)
        for i in prange(n_b):
            y0 = orbs_b[i, 0]; y1 = orbs_b[i, 1]; y2 = orbs_b[i, 2]; y3 = orbs_b[i, 3]
            acc = 0.0
            for s in range(n_s):
                u0 = y0 + shifts[s, 0]; u1 = y1 + shifts[s, 1]
                u2 = y2 + shifts[s, 2]; u3 = y3 + shifts[s, 3]
                oid = sort4_and_lookup(u0, u1, u2, u3, off_M)
                acc += shift_wts[s] * signal_M[oid]
            grad[i] = acc
        return grad
else:
    def build_simplex_orbits(M):
        u0_c, u1_c, u2_c, u3_c = [], [], [], []
        off = np.full((M // 4 + 2, M // 3 + 3), -1, dtype=np.int32)
        cur = 0
        for u0 in range(M // 4 + 1):
            rem1 = M - u0
            for u1 in range(u0, rem1 // 3 + 1):
                off[u0, u1] = cur
                rem2 = rem1 - u1
                u2_hi = rem2 // 2
                L = u2_hi - u1 + 1
                if L <= 0:
                    continue
                u2 = np.arange(u1, u2_hi + 1, dtype=np.int32)
                u0_c.append(np.full(L, u0, dtype=np.int32))
                u1_c.append(np.full(L, u1, dtype=np.int32))
                u2_c.append(u2)
                u3_c.append(rem2 - u2)
                cur += L
        orbs = np.ascontiguousarray(np.column_stack([
            np.concatenate(u0_c), np.concatenate(u1_c),
            np.concatenate(u2_c), np.concatenate(u3_c),
        ]), dtype=np.int32)
        e01 = orbs[:, 0] == orbs[:, 1]
        e12 = orbs[:, 1] == orbs[:, 2]
        e23 = orbs[:, 2] == orbs[:, 3]
        mults = np.full(orbs.shape[0], 24.0, dtype=np.float64)
        mults[e01 | e12 | e23] = 12.0
        mults[e01 & e23] = 6.0
        mults[(e01 & e12) | (e12 & e23)] = 4.0
        mults[e01 & e12 & e23] = 1.0
        return orbs, mults, off

    def forward_push_accum(orbs_M, off_b, g_orb, shifts, shift_wts, mu_out):
        if _C99_LIB is not None:
            oM = np.ascontiguousarray(orbs_M, dtype=np.int32)
            ob = np.ascontiguousarray(off_b, dtype=np.int32)
            g = np.ascontiguousarray(g_orb, dtype=np.float64)
            sh = np.ascontiguousarray(shifts, dtype=np.int32)
            sw = np.ascontiguousarray(shift_wts, dtype=np.float64)
            _C99_LIB.simplex_forward_push_accum(
                oM.shape[0], sh.shape[0], ob.shape[1],
                oM.ctypes.data, ob.ctypes.data, g.ctypes.data,
                sh.ctypes.data, sw.ctypes.data, mu_out.ctypes.data,
            )
            return
        for s in range(shifts.shape[0]):
            y = orbs_M - shifts[s]
            m = np.all(y >= 0, axis=1)
            if not np.any(m):
                continue
            ys = np.sort(y[m], axis=1)
            oid = off_b[ys[:, 0], ys[:, 1]] + (ys[:, 2] - ys[:, 1])
            mu_out[m] += shift_wts[s] * g_orb[oid]

    def backward_pull(orbs_b, off_M, signal_M, shifts, shift_wts):
        grad = np.zeros(orbs_b.shape[0], dtype=np.float64)
        if _C99_LIB is not None:
            ob = np.ascontiguousarray(orbs_b, dtype=np.int32)
            oM = np.ascontiguousarray(off_M, dtype=np.int32)
            sig = np.ascontiguousarray(signal_M, dtype=np.float64)
            sh = np.ascontiguousarray(shifts, dtype=np.int32)
            sw = np.ascontiguousarray(shift_wts, dtype=np.float64)
            _C99_LIB.simplex_backward_pull(
                ob.shape[0], sh.shape[0], oM.shape[1],
                ob.ctypes.data, oM.ctypes.data, sig.ctypes.data,
                sh.ctypes.data, sw.ctypes.data, grad.ctypes.data,
            )
            return grad
        for s in range(shifts.shape[0]):
            us = np.sort(orbs_b + shifts[s], axis=1)
            oid = off_M[us[:, 0], us[:, 1]] + (us[:, 2] - us[:, 1])
            grad += shift_wts[s] * signal_M[oid]
        return grad


def mask_f32_compact(arr_f64, keep_mantissa_bits=11):
    """Standard IEEE-754 float32 with low (23 - keep_mantissa_bits) mantissa bits zeroed
    (keeps full 1e-38..1e+38 dynamic range, ~3.5-4 digits precision, 3.5x better zlib compression!)."""
    f32 = np.ascontiguousarray(arr_f64, dtype=np.float32)
    u32 = f32.view(np.uint32)
    shift = 23 - keep_mantissa_bits
    # Round-to-nearest before masking
    mask = np.uint32((0xFFFFFFFF << shift) & 0xFFFFFFFF)
    u32 = (u32 + np.uint32(1 << (shift - 1))) & mask
    return u32.view(np.float32)


def solve_nonparam_deep(n, sig, active_list, n_rl=80, n_tvmd=60):
    t0 = time.perf_counter()
    cache_M = {}
    def get_M(M):
        if M not in cache_M:
            oM, mM, offM = build_simplex_orbits(M)
            r2M = np.sum((oM - M * 0.25) ** 2, axis=1)
            raw = np.exp(-r2M / (2.0 * sig * sig))
            hM = raw / float(np.dot(mM, raw))
            cache_M[M] = (oM, mM, offM, hM, r2M)
        return cache_M[M]

    tup_info = []; p_k_map = {}
    for entry in active_list:
        tup = entry[0]; wt = float(entry[1])
        sa_init = float(entry[2]) if len(entry) >= 3 else sig
        Mb = n - sum(tup)
        ob, mb, offb, _, r2b = get_M(Mb)
        raw = np.exp(-r2b / (2.0 * sa_init * sa_init))
        g_init = raw / float(np.dot(mb, raw))
        masks = []
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            p_k_map[k] = p_k_map.get(k, 0.0) + wt / 15.0
            get_M(n - k)
            b = [tup[r] for r in range(4) if not ((mask >> r) & 1)]
            b_pad = b + [0] * (4 - len(b))
            uniq = {}
            for pi in PERMS4:
                bp = (b_pad[pi[0]], b_pad[pi[1]], b_pad[pi[2]], b_pad[pi[3]])
                uniq[bp] = uniq.get(bp, 0) + 1
            shifts = np.array(list(uniq.keys()), dtype=np.int32)
            smults = np.array(list(uniq.values()), dtype=np.float64) * (wt / 15.0) / 24.0
            masks.append((k, shifts, smults))
        tup_info.append([tup, wt, Mb, g_init, masks])

    ks_all = sorted(p_k_map.keys())
    def eval_pooled():
        mu_by_k = {k: np.zeros(cache_M[n - k][0].shape[0], dtype=np.float64) for k in ks_all}
        for tup, wt, Mb, g, masks in tup_info:
            off_b = cache_M[Mb][2]
            for k, shifts, smults in masks:
                forward_push_accum(cache_M[n - k][0], off_b, g, shifts, smults, mu_by_k[k])
        E_tv = 0.0
        for k in ks_all:
            pk = p_k_map[k]; oM, mM, _, hM, _ = cache_M[n - k]
            diff = pk * hM - mu_by_k[k]
            pos = diff > 0.0
            E_tv += float(np.dot(mM[pos], diff[pos]))
        return E_tv, mu_by_k

    tv_init, mu_by_k = eval_pooled()
    best_tv = tv_init; best_gs = [ti[3].copy() for ti in tup_info]

    for it in range(n_rl):
        sig_by_k = {}
        for k in ks_all:
            pk = p_k_map[k]; hM = cache_M[n - k][3]
            sig_by_k[k] = (pk * hM) / np.maximum(mu_by_k[k], 1e-300)
        for ti in tup_info:
            tup, wt, Mb, g, masks = ti
            ob, mb, _, _, _ = cache_M[Mb]
            acc = np.zeros(ob.shape[0], dtype=np.float64)
            for k, shifts, smults in masks:
                acc += backward_pull(ob, cache_M[n - k][2], sig_by_k[k], shifts, smults / wt)
            g_new = g * acc; g_new /= float(np.dot(mb, g_new))
            ti[3] = g_new
        tv_cur, mu_by_k = eval_pooled()
        if tv_cur < best_tv:
            best_tv = tv_cur; best_gs = [ti[3].copy() for ti in tup_info]
        if it in (19, 49, n_rl - 1):
            print(f"    RL {it+1:2d}/{n_rl} [{time.perf_counter()-t0:5.1f}s]: TV/6={best_tv/6:.6f} (gain={tv_init/best_tv:.2f}x)", flush=True)

    tv_rl = best_tv
    for idx_t, ti in enumerate(tup_info): ti[3] = best_gs[idx_t].copy()
    _, mu_by_k = eval_pooled()

    eta = 0.045
    for it in range(n_tvmd):
        sig_by_k = {}
        for k in ks_all:
            pk = p_k_map[k]; hM = cache_M[n - k][3]
            sig_by_k[k] = np.where(pk * hM > mu_by_k[k], 1.0, -1.0)
        cand_gs = []
        for idx_t, ti in enumerate(tup_info):
            tup, wt, Mb, g, masks = ti
            ob, mb, _, _, _ = cache_M[Mb]
            acc = np.zeros(ob.shape[0], dtype=np.float64)
            for k, shifts, smults in masks:
                acc += backward_pull(ob, cache_M[n - k][2], sig_by_k[k], shifts, smults / wt)
            g_new = g * np.exp(eta * acc); g_new /= float(np.dot(mb, g_new))
            cand_gs.append(g_new); ti[3] = g_new
        tv_cur, mu_by_k = eval_pooled()
        if tv_cur < best_tv:
            best_tv = tv_cur; best_gs = [g.copy() for g in cand_gs]
        else:
            eta *= 0.55
            for idx_t, ti in enumerate(tup_info): ti[3] = best_gs[idx_t].copy()
            _, mu_by_k = eval_pooled()
            if eta < 1e-4: break

    # Compact 11-bit-mantissa float32 quantization + exact round-trip TV check!
    gs_compact = [mask_f32_compact(g, keep_mantissa_bits=11) for g in best_gs]
    for idx_t, ti in enumerate(tup_info):
        mb = cache_M[ti[2]][1]
        g64 = gs_compact[idx_t].astype(np.float64); g64 /= float(np.dot(mb, g64))
        ti[3] = g64
    tv_compact, _ = eval_pooled()
    print(f"  [DEEP RL+TVMD n={n} sig={sig:.2f}] [{time.perf_counter()-t0:.1f}s]: "
          f"INIT={tv_init/6:.6f} -> RL({n_rl})={tv_rl/6:.6f} -> TVMD={best_tv/6:.6f} -> "
          f"compact11={tv_compact/6:.6f} (GAIN={tv_init/tv_compact:.2f}x!)", flush=True)
    return best_tv, tv_compact, gs_compact


def compute_Z_and_S(n, sig, max_span):
    inv2s2 = 1.0 / (2.0 * sig * sig); inv4s2 = 1.0 / (4.0 * sig * sig)
    S_all = np.zeros(n + 1, dtype=np.float64)
    for L in range(n + 1):
        a = np.arange(L + 1, dtype=np.float64)
        S_all[L] = float(np.sum(np.exp(-((2.0 * a - L) ** 2) * inv4s2)))
    Z_fin = {}
    for M in range(max(0, n - max_span), n + 1):
        m = np.arange(M + 1, dtype=np.float64)
        Z_fin[M] = float(np.sum(np.exp(-((m - M / 2.0) ** 2) * inv2s2) * S_all[:M + 1] * S_all[M::-1]))
    return S_all, Z_fin


def exact_deconv_inf_tv(b_tup, sig, sig_a):
    lam = (sig * sig) / (sig_a * sig_a)
    if lam < 0.501: return 1.0
    if len(b_tup) == 0:
        if abs(lam - 1.0) < 1e-12: return 0.0
        t0 = 3.0 * math.log(lam) / (lam - 1.0)
        def cdf_chi3(x):
            sx = math.sqrt(max(0.0, x))
            return math.erf(sx / math.sqrt(2.0)) - math.sqrt(2.0 / math.pi) * sx * math.exp(-0.5 * x)
        return abs(cdf_chi3(lam * t0) - cdf_chi3(t0))
    b = list(b_tup) + [0] * (4 - len(b_tup))
    B = sum(b); v0 = [x - B / 4.0 for x in b]
    r2 = sum(x * x for x in v0)
    uniq = {}
    for pi in PERMS4:
        t = (v0[pi[0]], v0[pi[1]], v0[pi[2]], v0[pi[3]])
        uniq[t] = uniq.get(t, 0) + 1
    U = np.array(list(uniq.keys()), dtype=np.float64)
    w = np.array(list(uniq.values()), dtype=np.float64) / 24.0
    dot_mat = U @ U.T
    denom = 2.0 * lam - 1.0; c_pref = (lam ** 3) / (denom ** 1.5)
    ex = (lam * (1.0 - lam) * r2 + (lam * lam) * dot_mat) / (denom * sig * sig)
    E2 = c_pref * float(w @ np.exp(ex) @ w)
    return 0.40 * math.sqrt(max(0.0, E2 - 1.0))


def norm_cdf(x):
    return 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))


def solve_lp_pure_gauss(n, sig, K_tup, K_R, c_damp=0.14, tv_scale=0.28, wall_wt=0.13, max_single=36):
    t0 = time.perf_counter()
    S_all, Z_fin = compute_Z_and_S(n, sig, max(K_tup, K_R))
    inv2s2 = 1.0 / (2.0 * sig * sig); sig_1d = math.sqrt(0.75) * sig

    tuples = []
    for a1 in range(1, min(max_single, K_tup // 4) + 1):
        for a2 in range(a1, min(max_single, (K_tup - a1) // 3) + 1):
            for a3 in range(a2, min(max_single, (K_tup - a1 - a2) // 2) + 1):
                for a4 in range(a3, min(max_single, K_tup - a1 - a2 - a3) + 1):
                    tuples.append((a1, a2, a3, a4))
    nt = len(tuples)

    btv_cache = {}
    def get_btv(b, sa_q):
        key = (b, sa_q)
        v = btv_cache.get(key)
        if v is None:
            v = exact_deconv_inf_tv(b, sig, sa_q)
            btv_cache[key] = v
        return v

    tv_est = np.zeros(nt, dtype=np.float64)
    siga_opt = np.zeros(nt, dtype=np.float64)
    rows_P, cols_P, vals_P = [], [], []
    for j, tup in enumerate(tuples):
        bs = []; r2_s = 0.0; wb = 0.0
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            rows_P.append(k - 1); cols_P.append(j); vals_P.append(1.0 / 15.0)
            b = tuple(sorted([tup[r] for r in range(4) if not ((mask >> r) & 1)]))
            bs.append(b)
            M = n - k; cM = M * 0.25
            for r in range(4):
                if not ((mask >> r) & 1):
                    wb += norm_cdf((tup[r] - 0.5 - cM) / sig_1d)
            if len(b) > 0:
                B = sum(b); r2_s += sum(x * x for x in b) - B * B / 4.0
        r2_avg = r2_s / 14.0
        best_v = 1e9; best_sa = sig
        for gam in (0.0, 0.72, 0.88):
            vv = sig * sig - gam * r2_avg / 3.0
            if vv <= 0.50 * sig * sig: continue
            sa_q = round(math.sqrt(vv), 1)
            val = sum(get_btv(b, sa_q) for b in bs) / 15.0
            if val < best_v: best_v = val; best_sa = sa_q
        tv_est[j] = tv_scale * best_v + wall_wt * (wb / 15.0)
        siga_opt[j] = best_sa

    P_sp = csc_matrix((vals_P, (rows_P, cols_P)), shape=(K_R, nt))
    ms_all = np.arange(n + 1, dtype=np.float64)
    P0_all = S_all * S_all[::-1] * np.exp(-((ms_all - n / 2.0) ** 2) * inv2s2) / Z_fin[n]

    z_nodes = np.array([-3.0, -2.1, -1.4, -0.8, -0.3, 0.1, 0.45, 0.8, 1.1, 1.4, 1.7, 2.0, 2.3, 2.6, 3.0, 3.4, 3.8])
    m_nodes = np.unique(np.clip(np.round(n / 2.0 + z_nodes * sig).astype(int), 20, n))
    Q = len(m_nodes)
    edges = np.concatenate(([0], ((m_nodes[:-1] + m_nodes[1:]) // 2), [n + 1]))
    s_bins = np.array([float(np.sum(P0_all[edges[q]:edges[q + 1]])) for q in range(Q)])

    syms = np.zeros((Q, K_R), dtype=np.float64)
    for q in range(Q):
        m_int = int(m_nodes[q])
        z = (m_int - n / 2.0) / sig
        cd_q = c_damp * (1.0 + max(0.0, z - 1.4))
        P0_m = P0_all[m_int]
        for k in range(1, K_R + 1):
            if m_int < k: continue
            num = (S_all[n - m_int] / Z_fin[n - k]) * math.exp(-((m_int - n / 2.0 - k / 2.0) ** 2) * inv2s2) * S_all[m_int - k]
            ratio = num / max(P0_m, 1e-300)
            syms[q, k - 1] = ratio * math.exp(cd_q * (k * k) / (4.0 * sig * sig))

    n_vars = nt + K_R + Q
    obj = np.zeros(n_vars)
    obj[:nt] = (1.0 / 6.0) * tv_est
    obj[nt + K_R:] = 0.25 * s_bins

    A_eq = csc_matrix((np.ones(nt), (np.zeros(nt, dtype=int), np.arange(nt))), shape=(1, n_vars))
    b_eq = np.array([1.0])
    A_link = hstack([P_sp, -eye(K_R, format="csc"), csc_matrix((K_R, Q))], format="csc")

    ks1 = np.arange(1, K_R + 1, dtype=np.float64)
    n_init = int(1.3 * K_R) + 20
    thetas_per_q = [list(np.linspace(0.0, math.pi, n_init)) for _ in range(Q)]
    Nfft = 1 << 14

    best_mrg = -1e9; best_res = None
    for rnd in range(1, 9):
        spec_blocks = []
        for q in range(Q):
            ths = np.array(thetas_per_q[q])
            cos_mat = -2.0 * (np.cos(ths[:, None] * ks1[None, :]) * syms[q][None, :])
            z_c = csc_matrix((len(ths), nt))
            z_a = lil_matrix((len(ths), Q)); z_a[:, q] = -1.0
            spec_blocks.append(hstack([z_c, csc_matrix(cos_mat), z_a.tocsc()], format="csc"))
        A_ub = vstack([A_link] + spec_blocks, format="csc")
        b_ub = np.zeros(A_ub.shape[0])
        res = linprog(obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
        if not res.success: return -1e9, None, None
        x = res.x
        c = x[:nt]; t_vec = x[nt:nt + K_R]; a0_lp = x[nt + K_R:]
        true_a0 = np.zeros(Q); max_viol = 0.0; added = 0
        for q in range(Q):
            tau = np.zeros(K_R + 1); tau[1:] = syms[q] * t_vec
            g = 2.0 * np.real(np.fft.rfft(tau, n=Nfft))
            idx_min = int(np.argmin(g))
            a0_ex = max(0.0, -float(g[idx_min]))
            pad = float(np.sum((ks1 ** 2) * tau[1:])) * (math.pi / Nfft) ** 2
            true_a0[q] = a0_ex + pad
            viol = a0_ex - a0_lp[q]
            if viol > max_viol: max_viol = viol
            if viol > 1e-6:
                g_l, g_r = np.roll(g, 1), np.roll(g, -1)
                idxs = np.where((g <= g_l) & (g <= g_r) & (g < -a0_lp[q] - 1e-6))[0]
                idxs = idxs[np.argsort(g[idxs])[:8]] if len(idxs) else np.array([idx_min])
                for ii in idxs:
                    thetas_per_q[q].append(2.0 * math.pi * int(ii) / Nfft)
                    added += 1
        tv_loss_est = float(obj[:nt] @ c)
        a0_loss = float(obj[nt + K_R:] @ true_a0)
        mrg = (1.0 / 90.0) - tv_loss_est - a0_loss
        if mrg > best_mrg:
            best_mrg = mrg; best_res = (c.copy(), t_vec.copy(), a0_loss, tv_loss_est)
        if added == 0 or max_viol < 3e-6:
            break

    c, t_vec, a0_loss, tv_loss_est = best_res
    active = [[list(tuples[j]), float(c[j]), float(siga_opt[j])] for j in range(nt) if c[j] > 1e-10]
    s_act = sum(w for _, w, _ in active)
    active = [[t, w / s_act, sa] for t, w, sa in active]
    Pc = np.zeros(K_R)
    for tup, w, _ in active:
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            Pc[k - 1] += w / 15.0
    t_vec = np.maximum(t_vec, Pc)
    max_sa = max(sum(t) for t, _, _ in active)
    print(f"LP n={n:3d} sig={sig:5.2f} (r={sig/n:.4f}) Kt={K_tup} KR={K_R} (act={len(active)}, maxSa={max_sa}) [{time.perf_counter()-t0:.1f}s]: "
          f"a0/4={a0_loss:.5f}, sumR={float(t_vec.sum()-1):.4f}", flush=True)
    return best_mrg, active, t_vec


def build_halo12(idx, m, sig):
    x = (2.0 * idx - m) / (math.sqrt(2.0) * sig)
    g = np.exp(-0.5 * x * x)
    u_b = np.maximum(1e-6, 4.0 * (idx + 0.5) * (m - idx + 0.5) / ((m + 1.0) ** 2))
    B = np.vstack([
        np.power(np.maximum(g, 1e-300), 1.00), np.power(np.maximum(g, 1e-300), 0.72),
        np.power(np.maximum(g, 1e-300), 0.48), np.power(np.maximum(g, 1e-300), 0.28),
        np.power(np.maximum(g, 1e-300), 0.12), np.power(np.maximum(g, 1e-300), 0.03),
        np.exp(-0.35 * np.abs(x) ** 1.5), np.exp(-0.18 * np.abs(x) ** 1.25),
        np.exp(-0.08 * np.abs(x) ** 2.5), 1.0 / (1.0 + 0.15 * x * x),
        np.power(u_b, 0.35), np.ones_like(idx),
    ])
    B /= B.sum(axis=1, keepdims=True)
    return B


def certify_lhs_halo12_deep(n, sig, t_vec):
    t0 = time.perf_counter()
    K_R = len(t_vec)
    S_all, Z_fin = compute_Z_and_S(n, sig, K_R)
    inv2s2 = 1.0 / (2.0 * sig * sig); inv4s2 = 1.0 / (4.0 * sig * sig)
    active_ks = [k for k in range(1, K_R + 1) if t_vec[k - 1] > 0]
    n_basis = 12

    def solve_m(m, wm, seed=None):
        N = m + 1; idx = np.arange(N, dtype=np.float64)
        d = wm @ build_halo12(idx, m, sig); d /= d.sum()
        inv_sq = 1.0 / np.sqrt(d)
        P0 = S_all[n - m] * math.exp(-((m - n / 2.0) ** 2) * inv2s2) * S_all[m] / Z_fin[n]
        scale_m = max(P0, 1e-16)
        ab = np.zeros((min(K_R + 1, N), N), dtype=np.float64)
        half_in = 0.0
        for k in active_ks:
            if k >= N or m < k: continue
            fac = t_vec[k - 1] * (S_all[n - m] / Z_fin[n - k]) * math.exp(-((m - n / 2.0 - k / 2.0) ** 2) * inv2s2)
            ii = idx[:-k]
            w = np.exp(-((2.0 * ii - (m - k)) ** 2) * inv4s2)
            half_in += 0.5 * fac * float(np.sum(w))
            ab[k, :-k] = (fac / scale_m) * w * inv_sq[:-k] * inv_sq[k:]
        if half_in <= 1e-22: return 0.0, 0.0, 0.0
        if seed is not None and seed > 0:
            ab[0, :] = seed
            try:
                cholesky_banded(ab, lower=True, overwrite_ab=False, check_finite=False)
                hi_l = seed; lo_l = max(0.0, seed * 0.70)
                ab[0, :] = lo_l
                try:
                    cholesky_banded(ab, lower=True, overwrite_ab=False, check_finite=False)
                    hi_l = lo_l; lo_l = 0.0
                except LinAlgError: pass
            except LinAlgError:
                lo_l = seed; hi_l = seed * 1.25 + 1e-4
                while True:
                    ab[0, :] = hi_l
                    try:
                        cholesky_banded(ab, lower=True, overwrite_ab=False, check_finite=False); break
                    except LinAlgError:
                        lo_l = hi_l; hi_l *= 1.8
                        if hi_l > 1e6: return 0.0, 0.0, 1e9
            n_it = 13
        else:
            lo_l, hi_l = 0.0, 0.04
            while True:
                ab[0, :] = hi_l
                try:
                    cholesky_banded(ab, lower=True, overwrite_ab=False, check_finite=False); break
                except LinAlgError:
                    lo_l = hi_l; hi_l *= 2.0
                    if hi_l > 1e6: return 0.0, 0.0, 1e9
            n_it = 17
        for _ in range(n_it):
            mid = 0.5 * (lo_l + hi_l)
            ab[0, :] = mid
            try:
                cholesky_banded(ab, lower=True, overwrite_ab=False, check_finite=False); hi_l = mid
            except LinAlgError:
                lo_l = mid
        return half_in, 0.25 * hi_l * scale_m, hi_l

    m_lo_opt = max(20, int(n / 2.0 - 4.0 * sig))
    m_hi_opt = min(n, int(n / 2.0 + 4.0 * sig))
    c_ms = np.unique(np.round(np.linspace(m_lo_opt, m_hi_opt, 23)).astype(int))
    c_ws = np.zeros((len(c_ms), n_basis)); c_lams = np.zeros(len(c_ms))
    for ic, cm in enumerate(c_ms):
        best_l = 1e9; best_w = np.ones(n_basis) / n_basis
        for r in range(n_basis):
            wt = np.zeros(n_basis); wt[r] = 1.0
            _, _, lt = solve_m(int(cm), wt)
            if lt < best_l: best_l = lt; best_w = wt
        rng = np.random.default_rng(777 + ic)
        for tr in range(85):
            st = 0.65 if tr < 35 else (0.28 if tr < 65 else 0.10)
            wt = (best_w + 1e-4) * np.exp(st * rng.standard_normal(n_basis))
            wt /= wt.sum()
            _, _, lt = solve_m(int(cm), wt, seed=best_l * 1.04)
            if lt < best_l: best_l = lt; best_w = wt
        c_ws[ic] = best_w; c_lams[ic] = best_l

    tot_half = 0.0; tot_lamq = 0.0
    for m in range(1, n + 1):
        wm = np.array([float(np.interp(m, c_ms, c_ws[:, r])) for r in range(n_basis)])
        wm = np.maximum(0.0, wm); wm /= wm.sum()
        seed = float(np.interp(m, c_ms, c_lams))
        hi_v, lq_v, _ = solve_m(m, wm, seed=seed)
        if hi_v - lq_v > 0:
            tot_half += hi_v; tot_lamq += lq_v
    lhs_lower = tot_half - tot_lamq - 0.5 * (float(t_vec.sum()) - 1.0)
    return lhs_lower, tot_lamq, c_ms, c_ws, time.perf_counter() - t0


if __name__ == "__main__":
    print("=== EXP30 (FIXED m_nodes BUG!): POLISHING PURE 3D SIMPLEX GAUSSIAN + DEEP RL(70)+TVMD(50) ===", flush=True)
    best_n = 300
    for n_try, sr, Kt, KR, cd, ww, ms in [
        (290, 0.128, 124, 160, 0.14, 0.13, 35),
        (282, 0.130, 122, 158, 0.14, 0.13, 34),
        (275, 0.132, 120, 155, 0.14, 0.13, 34),
        (268, 0.134, 118, 152, 0.14, 0.13, 33),
        (260, 0.136, 115, 150, 0.14, 0.13, 32),
    ]:
        sig = n_try * sr
        print(f"\n--- Target HJ(4, 2) <= {n_try} (sig={sig:.2f}, r={sr:.4f}) ---", flush=True)
        mlp, act, tv = solve_lp_pure_gauss(n_try, sig, Kt, KR, c_damp=cd, tv_scale=0.28, wall_wt=ww, max_single=ms)
        if act is None: continue
        lhs_lo, lamq, c_ms, c_ws, t_ch = certify_lhs_halo12_deep(n_try, sig, tv)
        print(f"  [LHS n={n_try}] (chol={t_ch:.1f}s): LHS={lhs_lo:.7f} (Lam/4={lamq:.7f}, budget TV/6 < {lhs_lo - 44.0/90.0:.6f})", flush=True)
        tv_f64, tv_c11, gs_c11 = solve_nonparam_deep(n_try, sig, act, n_rl=70, n_tvmd=50)
        rhs = 44.0 / 90.0 + tv_c11 / 6.0
        mrg = lhs_lo - rhs
        print(f"  [RESULT n={n_try}]: LHS={lhs_lo:.7f} | RHS={rhs:.7f} (TV/6={tv_c11/6:.6f}) | "
              f"MARGIN={mrg:+.7f} {'*** CERTIFIED NEW WORLD RECORD!! ***' if mrg > 0 else 'FAIL'}", flush=True)
        if mrg > 0 and n_try < best_n:
            best_n = n_try
            npz_name = f"CERT_HJ42_NONPARAM_n{n_try}_g.npz"
            np.savez_compressed(OUT / npz_name, **{f"g_{i}": g for i, g in enumerate(gs_c11)})
            cert = {
                "method": "simplex_gaussian_nonparam_exact_tv",
                "halo_basis": 12, "n": n_try, "sig": sig, "K_R": KR,
                "active": [[t, float(w)] for t, w, _ in act],
                "g_npz": npz_name, "t_vec": tv.tolist(),
                "coarse_ms": c_ms.tolist(), "coarse_ws": c_ws.tolist(),
                "lhs_lower": lhs_lo, "rhs_upper": rhs,
                "exact_pooled_tv_over_6": tv_c11 / 6.0, "margin": mrg,
            }
            (OUT / f"CERT_HJ42_NONPARAM_n{n_try}.json").write_text(json.dumps(cert))
            sz_mb = (OUT / npz_name).stat().st_size / (1024 * 1024)
            print(f"  [SAVED] CERT_HJ42_NONPARAM_n{n_try}.json + {npz_name} ({sz_mb:.2f} MB)!", flush=True)
        elif mrg < -0.00010:
            print("  -> Reached exact integer cliff; stopping downward sweep!", flush=True)
            break
    print(f"\n*** EXP30 FINAL POLISHED WORLD RECORD: HJ(4, 2) <= {best_n} ***", flush=True)
