#!/usr/bin/env python3
"""Certified classic unrestricted HJ(4, 2) <= 199 (and sub-199) solver using
PoolCap Fourier LP + exact Newton 1-coordinate CSR Shift DAG (Richardson-Lucy +
adaptive TV Mirror Descent) + full-dense Cholesky/Gershgorin SDP certification.

Pure NumPy + SciPy HiGHS (zero numba dependency).
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import multiprocessing as mp
import os
import time
from collections import defaultdict
from pathlib import Path

# Single-threaded BLAS before importing numpy/scipy in child workers too
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

import numpy as np
from scipy.linalg import eigh as sp_eigh
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, csr_matrix, eye, hstack, lil_matrix, vstack

PERMS4 = list(itertools.permutations(range(4)))


def build_simplex_orbits(M: int):
    """Enumerate sorted 4-tuples u0 <= u1 <= u2 <= u3 summing to M with S_4 multiplicities and O(1) lookup table."""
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
    orbs = np.column_stack(
        [np.concatenate(u0_c), np.concatenate(u1_c), np.concatenate(u2_c), np.concatenate(u3_c)]
    )
    e01 = orbs[:, 0] == orbs[:, 1]
    e12 = orbs[:, 1] == orbs[:, 2]
    e23 = orbs[:, 2] == orbs[:, 3]
    mults = np.full(orbs.shape[0], 24.0, dtype=np.float64)
    mults[e01 | e12 | e23] = 12.0
    mults[e01 & e23] = 6.0
    mults[(e01 & e12) | (e12 & e23)] = 4.0
    mults[e01 & e12 & e23] = 1.0
    return orbs, mults, off


def sort4_vec(a: np.ndarray, b: np.ndarray, c: np.ndarray, d: np.ndarray):
    a, b = np.minimum(a, b), np.maximum(a, b)
    c, d = np.minimum(c, d), np.maximum(c, d)
    a, c = np.minimum(a, c), np.maximum(a, c)
    b, d = np.minimum(b, d), np.maximum(b, d)
    b, c = np.minimum(b, c), np.maximum(b, c)
    return a, b, c, d


def mask_f32_compact(arr: np.ndarray, keep_mantissa_bits: int = 11) -> np.ndarray:
    f32 = arr.astype(np.float32)
    u32 = f32.view(np.uint32)
    drop = 23 - keep_mantissa_bits
    if drop > 0:
        half = np.uint32(1 << (drop - 1))
        mask = np.uint32(0xFFFFFFFF ^ ((1 << drop) - 1))
        u32 = (u32 + half) & mask
    return u32.view(np.float32)


def make_gen_dirichlet(n: int, alpha: float, delta: float = 0.5, beta: float = 0.0, mu_frac: float = 0.25) -> np.ndarray:
    u = np.arange(n + 1, dtype=np.float64)
    c = 0.25 * n
    f = np.power((u + delta) / c, alpha)
    if beta != 0.0:
        f = f * np.exp(-beta * (((u - mu_frac * n) / n) ** 2))
    f /= float(np.max(f))
    return f


def exact_deconv_inf_tv(b_tup: tuple[int, ...], sig: float, sig_a: float) -> float:
    lam = (sig * sig) / (sig_a * sig_a)
    if lam < 0.501:
        return 1.0
    if len(b_tup) == 0:
        if abs(lam - 1.0) < 1e-12:
            return 0.0
        t0 = 3.0 * math.log(lam) / (lam - 1.0)

        def cdf_chi3(x: float) -> float:
            sx = math.sqrt(max(0.0, x))
            return math.erf(sx / math.sqrt(2.0)) - math.sqrt(2.0 / math.pi) * sx * math.exp(-0.5 * x)

        return abs(cdf_chi3(lam * t0) - cdf_chi3(t0))
    b = list(b_tup) + [0] * (4 - len(b_tup))
    B = sum(b)
    v0 = [x - B / 4.0 for x in b]
    r2 = sum(x * x for x in v0)
    uniq = {}
    for pi in PERMS4:
        t = (v0[pi[0]], v0[pi[1]], v0[pi[2]], v0[pi[3]])
        uniq[t] = uniq.get(t, 0) + 1
    U = np.array(list(uniq.keys()), dtype=np.float64)
    w = np.array(list(uniq.values()), dtype=np.float64) / 24.0
    dot_mat = U @ U.T
    denom = 2.0 * lam - 1.0
    c_pref = (lam ** 3) / (denom ** 1.5)
    ex = (lam * (1.0 - lam) * r2 + (lam * lam) * dot_mat) / (denom * sig * sig)
    E2 = c_pref * float(w @ np.exp(ex) @ w)
    return 0.40 * math.sqrt(max(0.0, E2 - 1.0))


def build_tuples_and_tv_est(
    n: int,
    f_prof: np.ndarray,
    sig_proxy: float,
    K_tup: int,
    K_R: int,
    max_single: int,
    tv_scale: float,
    wall_wt: float,
):
    S2 = np.convolve(f_prof, f_prof)[: n + 1]
    S3 = np.convolve(S2, f_prof)[: n + 1]
    wall_cdf_cache = {}

    def get_wc(M: int) -> np.ndarray:
        v = wall_cdf_cache.get(M)
        if v is None:
            marg = f_prof[: M + 1] * S3[M::-1]
            marg /= float(np.sum(marg))
            v = np.cumsum(marg)
            wall_cdf_cache[M] = v
        return v

    tuples = [
        (a1, a2, a3, a4)
        for a1 in range(1, min(max_single, K_tup // 4) + 1)
        for a2 in range(a1, min(max_single, (K_tup - a1) // 3) + 1)
        for a3 in range(a2, min(max_single, (K_tup - a1 - a2) // 2) + 1)
        for a4 in range(a3, min(max_single, K_tup - a1 - a2 - a3) + 1)
    ]
    nt = len(tuples)
    btv_cache = {}

    def get_btv(b: tuple[int, ...], sa_q: float) -> float:
        v = btv_cache.get((b, sa_q))
        if v is None:
            v = exact_deconv_inf_tv(b, sig_proxy, sa_q)
            btv_cache[(b, sa_q)] = v
        return v

    tv_est = np.zeros(nt, dtype=np.float64)
    rows_P, cols_P, vals_P = [], [], []
    for j, tup in enumerate(tuples):
        bs = []
        r2_s = 0.0
        wb = 0.0
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            rows_P.append(k - 1)
            cols_P.append(j)
            vals_P.append(1.0 / 15.0)
            b = tuple(sorted([tup[r] for r in range(4) if not ((mask >> r) & 1)]))
            bs.append(b)
            wc = get_wc(n - k)
            for r in range(4):
                if not ((mask >> r) & 1) and tup[r] > 0:
                    wb += float(wc[min(tup[r] - 1, len(wc) - 1)])
            if b:
                B = sum(b)
                r2_s += sum(x * x for x in b) - B * B / 4.0
        r2_avg = r2_s / 14.0
        best_v = 1e9
        for gam in (0.0, 0.72, 0.88):
            vv = sig_proxy * sig_proxy - gam * r2_avg / 3.0
            if vv <= 0.50 * sig_proxy * sig_proxy:
                continue
            val = sum(get_btv(b, round(math.sqrt(vv), 1)) for b in bs) / 15.0
            if val < best_v:
                best_v = val
        tv_est[j] = tv_scale * best_v + wall_wt * (wb / 15.0)
    P_sp = csc_matrix((vals_P, (rows_P, cols_P)), shape=(K_R, nt))
    return tuples, tv_est, P_sp, S2


def solve_poolcap_fourier_lp(
    n: int,
    f_prof: np.ndarray,
    sig_proxy: float,
    tuples: list[tuple[int, int, int, int]],
    tv_est: np.ndarray,
    P_sp: csc_matrix,
    S2: np.ndarray,
    K_R: int,
    c_damp: float = 0.10,
    large_cap: float | None = 0.00135,
    large_thresh: int = 5,
    sym_cap: float = 2000.0,
    cp_rounds: int = 7,
):
    t0 = time.perf_counter()
    nt = len(tuples)
    Z_fin = {M: float(np.dot(S2[: M + 1], S2[M::-1])) for M in range(max(0, n - K_R), n + 1)}
    P0_all = S2 * S2[::-1] / Z_fin[n]
    z_nodes = np.array([-3.0, -2.1, -1.4, -0.8, -0.3, 0.1, 0.45, 0.8, 1.1, 1.4, 1.7, 2.0, 2.3, 2.6, 3.0, 3.4, 3.8])
    m_nodes = np.unique(np.clip(np.round(n / 2.0 + z_nodes * sig_proxy).astype(int), 20, n - 5))
    Q = len(m_nodes)
    edges = np.concatenate(([0], ((m_nodes[:-1] + m_nodes[1:]) // 2), [n + 1]))
    s_bins = np.array([float(np.sum(P0_all[edges[q] : edges[q + 1]])) for q in range(Q)])

    syms = np.zeros((Q, K_R), dtype=np.float64)
    for q in range(Q):
        m = int(m_nodes[q])
        z = (m - n / 2.0) / sig_proxy
        cd_q = c_damp * (1.0 + max(0.0, z - 1.4))
        P0_m = max(P0_all[m], 1e-300)
        s2_nm = S2[n - m]
        for k in range(1, min(K_R, m) + 1):
            num = (s2_nm / Z_fin[n - k]) * float(np.dot(f_prof[: m - k + 1], f_prof[m - k :: -1]))
            raw_s = (num / P0_m) * math.exp(cd_q * (k * k) / (4.0 * sig_proxy * sig_proxy))
            syms[q, k - 1] = min(sym_cap, raw_s)

    nv = nt + K_R + Q
    obj = np.zeros(nv, dtype=np.float64)
    obj[:nt] = (1.0 / 6.0) * tv_est
    obj[nt + K_R :] = 0.25 * s_bins
    A_eq = csc_matrix((np.ones(nt), (np.zeros(nt, dtype=int), np.arange(nt))), shape=(1, nv))
    A_link = hstack([P_sp, -eye(K_R, format="csc"), csc_matrix((K_R, Q))], format="csc")
    if large_cap is not None:
        bounds = [(0.0, large_cap if sum(tuples[j]) >= large_thresh else None) for j in range(nt)] + [(0.0, None)] * (K_R + Q)
    else:
        bounds = (0.0, None)

    ks1 = np.arange(1, K_R + 1, dtype=np.float64)
    ths_q = [list(np.linspace(0.0, math.pi, int(1.25 * K_R) + 16)) for _ in range(Q)]
    Nfft = 1 << 14
    best_mrg = -1e9
    best_res = None

    for rnd in range(cp_rounds):
        blocks = []
        for q in range(Q):
            ths = np.array(ths_q[q])
            cm = -2.0 * (np.cos(ths[:, None] * ks1[None, :]) * syms[q][None, :])
            za = lil_matrix((len(ths), Q), dtype=np.float64)
            za[:, q] = -1.0
            blocks.append(hstack([csc_matrix((len(ths), nt)), csc_matrix(cm), za.tocsc()], format="csc"))
        A_ub = vstack([A_link] + blocks, format="csc")
        res = linprog(
            obj,
            A_ub=A_ub,
            b_ub=np.zeros(A_ub.shape[0]),
            A_eq=A_eq,
            b_eq=np.array([1.0]),
            bounds=bounds,
            method="highs-ipm",
            options={"dual_feasibility_tolerance": 1e-6, "primal_feasibility_tolerance": 1e-7},
        )
        if not res.success or res.x is None:
            res = linprog(
                obj,
                A_ub=A_ub,
                b_ub=np.zeros(A_ub.shape[0]),
                A_eq=A_eq,
                b_eq=np.array([1.0]),
                bounds=bounds,
                method="highs",
            )
        if not res.success or res.x is None:
            print(f"    [LP round {rnd} failed: status={res.status} {res.message}]", flush=True)
            break

        x = res.x
        c = np.maximum(0.0, x[:nt])
        c /= c.sum()
        t_vec = np.maximum(0.0, x[nt : nt + K_R])
        a0_lp = x[nt + K_R :]

        true_a0 = np.zeros(Q, dtype=np.float64)
        max_viol = 0.0
        added = 0
        for q in range(Q):
            tau = np.zeros(K_R + 1, dtype=np.float64)
            tau[1:] = syms[q] * t_vec
            g = 2.0 * np.real(np.fft.rfft(tau, n=Nfft))
            idx_min = int(np.argmin(g))
            a0_ex = max(0.0, -float(g[idx_min]))
            pad = float(np.sum((ks1 ** 2) * tau[1:])) * (math.pi / Nfft) ** 2
            true_a0[q] = a0_ex + pad
            viol = a0_ex - a0_lp[q]
            if viol > max_viol:
                max_viol = viol
            if viol > 1e-6:
                gl, gr = np.roll(g, 1), np.roll(g, -1)
                idxs = np.where((g <= gl) & (g <= gr) & (g < -a0_lp[q] - 1e-6))[0]
                idxs = idxs[np.argsort(g[idxs])[:6]] if len(idxs) else np.array([idx_min])
                for ii in idxs:
                    ths_q[q].append(2.0 * math.pi * int(ii) / Nfft)
                    added += 1
        mrg = (1.0 / 90.0) - float(obj[:nt] @ c) - float(obj[nt + K_R :] @ true_a0)
        if mrg > best_mrg:
            best_mrg = mrg
            best_res = (c.copy(), t_vec.copy())
        if added == 0 or max_viol < 5e-6:
            break

    if best_res is None:
        return None, None
    c, t_vec = best_res
    act = [[list(tuples[j]), float(c[j])] for j in range(nt) if c[j] > 1e-9]
    sw = sum(w for _, w in act)
    act = [[t, w / sw] for t, w in act]
    Pc = np.zeros(K_R, dtype=np.float64)
    for tup, w in act:
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            Pc[k - 1] += w / 15.0
    t_vec = np.maximum(t_vec, Pc)
    print(
        f"    [PoolCap-LP cap={large_cap}] act={len(act)}, maxSa={max(sum(t) for t, _ in act)}, "
        f"sumR={float(t_vec.sum() - 1.0):.4f}, proxy={best_mrg:+.5f} [{time.perf_counter() - t0:.1f}s]",
        flush=True,
    )
    return act, t_vec


def sdp_diag_warm_fast(Q_s: np.ndarray, d_init: np.ndarray, n_iters: int = 65):
    N = Q_s.shape[0]
    d = np.maximum(d_init.copy(), 1e-12)
    d /= d.sum()
    inv_sq = 1.0 / np.sqrt(d)
    A0 = (Q_s * inv_sq[:, None]) * inv_sq[None, :]
    k_sub = min(N - 1, 5)
    ev0, vc0 = sp_eigh(A0, subset_by_index=[0, k_sub], driver="evr", check_finite=False)
    best_lam = max(0.0, -float(ev0[0]))
    best_d = d.copy()
    evals, evecs = ev0, vc0
    for it in range(n_iters):
        gap = evals - evals[0]
        T = max(1e-5, 0.0020 / (1.0 + 0.14 * it))
        w_ev = np.exp(-gap / T)
        w_ev /= w_ev.sum()
        v2 = (evecs ** 2) @ w_ev
        eta = 0.55 / math.sqrt(1.0 + 0.18 * it)
        d = (1.0 - eta) * d + eta * np.maximum(v2, 1e-12)
        d /= d.sum()
        inv_sq = 1.0 / np.sqrt(d)
        A = (Q_s * inv_sq[:, None]) * inv_sq[None, :]
        evals, evecs = sp_eigh(A, subset_by_index=[0, k_sub], driver="evr", check_finite=False)
        lam = max(0.0, -float(evals[0]))
        if lam < best_lam:
            best_lam = lam
            best_d = d.copy()
    return best_lam, best_d


def certify_lhs_exact_sdp_product(
    n: int,
    f_prof: np.ndarray,
    t_vec: np.ndarray,
    stride: int = 3,
    key_iters: int = 80,
    neighbor_iters: int = 22,
    full_cholesky_audit: bool = False,
):
    t0 = time.perf_counter()
    K_R = len(t_vec)
    S2 = np.convolve(f_prof, f_prof)[: n + 1]
    Z_fin = {M: float(np.dot(S2[: M + 1], S2[M::-1])) for M in range(max(0, n - K_R), n + 1)}
    active_ks = [k for k in range(1, K_R + 1) if t_vec[k - 1] > 1e-15]
    tot_half = tot_half_all = tot_lam_q = tot_eps_q = 0.0
    d_vecs = {}
    prev_d = None
    for m in range(1, n + 1):
        s2_nm = S2[n - m]
        if s2_nm <= 0.0:
            continue
        N = m + 1
        Q = np.zeros((N, N), dtype=np.float64)
        half_in = 0.0
        for k in active_ks:
            if k > m:
                continue
            fac = t_vec[k - 1] * (s2_nm / Z_fin[n - k])
            w = fac * f_prof[: m - k + 1] * f_prof[m - k :: -1]
            sw = float(np.sum(w))
            if sw <= 0.0:
                continue
            half_in += 0.5 * sw
            ar = np.arange(N - k)
            Q[ar, ar + k] = w
            Q[ar + k, ar] = w
        tot_half_all += half_in
        if half_in <= 1e-22:
            continue
        Q_s = Q / half_in
        rsum = np.sum(Q_s, axis=1)
        rn = np.maximum(rsum / max(float(np.max(rsum)), 1e-30), 1e-12)
        d_nat = np.maximum(f_prof[:N] * f_prof[m::-1], 1e-30)
        d_nat = np.maximum(d_nat / max(float(np.max(d_nat)), 1e-30), 1e-12)
        cands = [d_nat, d_nat ** 0.72, d_nat ** 0.48, d_nat ** 1.25, d_nat ** 1.55, rn, rn ** 1.4, np.ones(N)]
        cands = [c / c.sum() for c in cands]
        if prev_d is not None:
            dp = np.interp(np.linspace(0.0, 1.0, N), np.linspace(0.0, 1.0, len(prev_d)), prev_d)
            dp = np.maximum(dp, 1e-12)
            dp /= dp.sum()
            cands.append(dp)
        best_l0 = 1e9
        d_init = cands[0]
        for dc in cands:
            inv_sq = 1.0 / np.sqrt(dc)
            A = (Q_s * inv_sq[:, None]) * inv_sq[None, :]
            l0 = max(
                0.0,
                -float(sp_eigh(A, subset_by_index=[0, 0], eigvals_only=True, driver="evr", check_finite=False)[0]),
            )
            if l0 < best_l0:
                best_l0 = l0
                d_init = dc
        if half_in > 1e-5:
            iters = key_iters if (m % stride == 0 or m == n) else neighbor_iters
            lam_s, d_opt = sdp_diag_warm_fast(Q_s, d_init, n_iters=iters)
            if lam_s > best_l0:
                lam_s, d_opt = best_l0, d_init
            prev_d = d_opt
        else:
            lam_s, d_opt = best_l0, d_init
        eps_s = 0.0
        if full_cholesky_audit:
            inv_sq = 1.0 / np.sqrt(d_opt)
            A_d = (Q_s * inv_sq[:, None]) * inv_sq[None, :]
            hi = lam_s * (1.0 + 1e-11) + 1e-13
            ar = np.arange(N)
            while True:
                A_d[ar, ar] = hi
                try:
                    L = np.linalg.cholesky(A_d)
                    break
                except np.linalg.LinAlgError:
                    hi = hi * 1.0001 + 1e-11
            eps_s = float(np.max(np.sum(np.abs(L @ L.T - A_d), axis=1)))
            lam_s = hi
        lam_q = 0.25 * (lam_s + eps_s) * half_in
        if half_in - lam_q > 0.0:
            tot_half += half_in
            tot_lam_q += lam_q
            tot_eps_q += 0.25 * eps_s * half_in
            d_vecs[m] = (d_opt, float(lam_s * half_in))
    sum_R = float(t_vec.sum()) - 1.0
    lhs = tot_half - tot_lam_q - 0.5 * sum_R
    return lhs, tot_lam_q, tot_eps_q, d_vecs, time.perf_counter() - t0


# ---------------- Stage-Batched Zero-Copy Newton 1-Coordinate CSR DAG ----------------
from concurrent.futures import ThreadPoolExecutor
import gc


def _build_P_csr(M: int, s: int, cache_M: dict, dtype=np.float32) -> csr_matrix:
    ob, mb, _ = cache_M[M]
    o2, m2, off2 = cache_M[M + s]
    ar = np.arange(len(ob), dtype=np.int32)
    rows_p, cols_p, vals_p = [], [], []
    for r in range(4):
        y = [ob[:, j].copy() for j in range(4)]
        y[r] += s
        s0, s1, s2, _ = sort4_vec(*y)
        oid = off2[s0, s1] + (s2 - s1)
        rows_p.append(oid)
        cols_p.append(ar)
        vals_p.append((0.25 * mb / m2[oid]).astype(dtype, copy=False))
    rr = np.concatenate(rows_p)
    cc = np.concatenate(cols_p)
    return csr_matrix((np.concatenate(vals_p), (rr, cc)), shape=(len(o2), len(ob)), dtype=dtype)


def _compile_tuple_plans(tups: list[tuple[int, int, int, int]], wts: list[float], n: int):
    """Precompile deduplicated per-tuple Shift DAG plans alongside operator edges and needed M's."""
    pairs = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
    triples = ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3))
    pair_idx_map = {p: idx_p for idx_p, p in enumerate(pairs)}
    plans = []
    needed_Ms = set()
    pairs_set = set()

    for j, tup in enumerate(tups):
        Mb = n - sum(tup)
        needed_Ms.add(Mb)
        needed_Ms.add(n - Mb)

        s0_set = set()
        for r in range(4):
            s0_set.add(tup[r])
            needed_Ms.add(Mb + tup[r])
        for i, l in pairs:
            s0_set.add(tup[i] + tup[l])
            needed_Ms.add(Mb + tup[i] + tup[l])
        for i, l, m in triples:
            s0_set.add(tup[i] + tup[l] + tup[m])
            needed_Ms.add(Mb + tup[i] + tup[l] + tup[m])
        s0_list = sorted(s0_set)
        for s in s0_list:
            pairs_set.add((Mb, s))

        s1_edges = {}
        phk = []
        for i, l in pairs:
            k_edge = (tup[l], tup[i])
            if k_edge not in s1_edges:
                s1_edges[k_edge] = len(s1_edges)
                pairs_set.add((Mb + k_edge[0], k_edge[1]))
                needed_Ms.add(Mb + k_edge[0] + k_edge[1])
            phk.append(s1_edges[k_edge])

        tti = []
        for i, l, m in triples:
            p_lm_idx = pair_idx_map[(l, m)]
            src_lm = tup[l] + tup[m]
            pairs_set.add((Mb + src_lm, tup[i]))
            needed_Ms.add(Mb + src_lm + tup[i])
            e1 = (tup[i] + tup[m], tup[l])
            e2 = (tup[i] + tup[l], tup[m])
            for src_s, step_s in (e1, e2):
                k_edge = (src_s, step_s)
                if k_edge not in s1_edges:
                    s1_edges[k_edge] = len(s1_edges)
                    pairs_set.add((Mb + src_s, step_s))
                    needed_Ms.add(Mb + src_s + step_s)
            tti.append((p_lm_idx, src_lm, tup[i], tup[i] + tup[l] + tup[m], s1_edges[e1], s1_edges[e2]))

        s1_sorted = [None] * len(s1_edges)
        for k_edge, slot in s1_edges.items():
            s1_sorted[slot] = k_edge
        plans.append((Mb, tup, float(wts[j] / 15.0), s0_list, s1_sorted, phk, tti))

    return plans, sorted(needed_Ms), sorted(pairs_set)


def _tuple_push_eval(
    plans,
    gs: list[np.ndarray],
    P_ops: dict,
    n: int,
    ks_all: list[int],
    m_len_by_M: dict[int, int],
    ex: ThreadPoolExecutor | None,
    workers: int,
):
    dtype = gs[0].dtype
    is32 = dtype == np.float32
    f43 = np.float32(4.0 / 3.0) if is32 else (4.0 / 3.0)
    f13 = np.float32(1.0 / 3.0) if is32 else (1.0 / 3.0)
    f23 = np.float32(2.0 / 3.0) if is32 else (2.0 / 3.0)
    f20 = np.float32(2.0) if is32 else 2.0
    pairs = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))

    def push_chunk(ic):
        acc = {}
        for j in ic:
            Mb, tup, w15, s0_list, s1_sorted, phk, tti = plans[j]
            g = gs[j]
            k0 = n - Mb
            term0 = w15 * g
            acc[k0] = (acc[k0] + term0) if k0 in acc else term0
            x0 = {s: P_ops[(Mb, s)] @ g for s in s0_list}
            for r in range(4):
                kr = n - Mb - tup[r]
                term = w15 * x0[tup[r]]
                acc[kr] = (acc[kr] + term) if kr in acc else term
            y1 = [P_ops[(Mb + src, step)] @ x0[src] for src, step in s1_sorted]
            v2 = []
            for idx_p, (i, l) in enumerate(pairs):
                v = f43 * y1[phk[idx_p]] - f13 * x0[tup[i] + tup[l]]
                v2.append(v)
                kp = n - Mb - tup[i] - tup[l]
                term = w15 * v
                acc[kp] = (acc[kp] + term) if kp in acc else term
            for p_lm, src_lm, step_i, s_ilm, c1, c2 in tti:
                z2 = P_ops[(Mb + src_lm, step_i)] @ v2[p_lm]
                wt_v = f20 * z2 - f23 * (y1[c1] + y1[c2]) + f13 * x0[s_ilm]
                kt = n - Mb - s_ilm
                term = w15 * wt_v
                acc[kt] = (acc[kt] + term) if kt in acc else term
        return acc

    w_eff = max(1, min(workers, len(plans)))
    chunks = [list(range(i, len(plans), w_eff)) for i in range(w_eff)] if plans else []
    parts = list(ex.map(push_chunk, chunks)) if (ex is not None and w_eff > 1) else [push_chunk(list(range(len(plans))))]
    mu_by_k = {k: np.zeros(m_len_by_M[n - k], dtype=np.float64) for k in ks_all}
    for acc in parts:
        for k, vec in acc.items():
            mu_by_k[k] += vec
    return mu_by_k


def _tuple_pull(
    plans,
    sig_by_k: dict[int, np.ndarray],
    PT_ops: dict,
    m_map: dict[int, np.ndarray],
    m_len_by_M: dict[int, int],
    n: int,
    ks_all: list[int],
    ex: ThreadPoolExecutor | None,
    workers: int,
):
    first_k = ks_all[0]
    dtype = sig_by_k[first_k].dtype
    is32 = dtype == np.float32
    inv15 = np.float32(1.0 / 15.0) if is32 else (1.0 / 15.0)
    f43 = np.float32(4.0 / 3.0) if is32 else (4.0 / 3.0)
    f13 = np.float32(1.0 / 3.0) if is32 else (1.0 / 3.0)
    f23 = np.float32(2.0 / 3.0) if is32 else (2.0 / 3.0)
    f20 = np.float32(2.0) if is32 else 2.0
    pairs = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))

    sig_m = {k: m_map[n - k] * sig_by_k[k] for k in ks_all}

    def pull_chunk(ic):
        out = []
        for j in ic:
            Mb, tup, _, s0_list, s1_sorted, phk, tti = plans[j]
            g_adj = (inv15 * sig_by_k[n - Mb]).copy()
            dx0 = {s: np.zeros(m_len_by_M[Mb + s], dtype=dtype) for s in s0_list}
            for r in range(4):
                dx0[tup[r]] += inv15 * sig_by_k[n - Mb - tup[r]]
            dv2 = [inv15 * sig_by_k[n - Mb - tup[i] - tup[l]].copy() for i, l in pairs]
            dy1 = [None] * len(s1_sorted)
            for p_lm, src_lm, step_i, s_ilm, c1, c2 in tti:
                k_t = n - Mb - s_ilm
                s3 = inv15 * sig_by_k[k_t]
                s3_m = inv15 * sig_m[k_t]
                dv2[p_lm] += f20 * ((PT_ops[(Mb + src_lm, step_i)] @ s3_m) / m_map[Mb + src_lm])
                dx0[s_ilm] += f13 * s3
                t_neg = -f23 * s3
                dy1[c1] = t_neg if dy1[c1] is None else (dy1[c1] + t_neg)
                dy1[c2] = t_neg if dy1[c2] is None else (dy1[c2] + t_neg)
            for idx_p, (i, l) in enumerate(pairs):
                dv = dv2[idx_p]
                slot = phk[idx_p]
                t1 = f43 * dv
                dy1[slot] = t1 if dy1[slot] is None else (dy1[slot] + t1)
                dx0[tup[i] + tup[l]] -= f13 * dv
            for slot, (src, step) in enumerate(s1_sorted):
                dx0[src] += (PT_ops[(Mb + src, step)] @ (m_map[Mb + src + step] * dy1[slot])) / m_map[Mb + src]
            for s in s0_list:
                g_adj += (PT_ops[(Mb, s)] @ (m_map[Mb + s] * dx0[s])) / m_map[Mb]
            out.append((j, g_adj))
        return out

    w_eff = max(1, min(workers, len(plans)))
    chunks = [list(range(i, len(plans), w_eff)) for i in range(w_eff)] if plans else []
    parts = list(ex.map(pull_chunk, chunks)) if (ex is not None and w_eff > 1) else [pull_chunk(list(range(len(plans))))]
    g_adjs = [None] * len(plans)
    for part in parts:
        for j, g_adj in part:
            g_adjs[j] = g_adj
    return g_adjs


def startup_dag_selftest(n: int = 40):
    """Exactness check comparing deduplicated tuple-by-tuple CSR engine against direct 24-perm enumeration."""
    tups = [(3, 5, 7, 9), (2, 2, 5, 5), (1, 1, 1, 2)]
    wts = [0.37, 0.41, 0.22]
    plans, needed_Ms, pairs_all = _compile_tuple_plans(tups, wts, n)
    ks_set = {sum(t[r] for r in range(4) if (m >> r) & 1) for t in tups for m in range(1, 16)}
    Ms_all = sorted(set(needed_Ms) | {n - k for k in ks_set})
    cache_M = {M: build_simplex_orbits(M) for M in Ms_all}
    m_map = {M: cache_M[M][1] for M in Ms_all}
    m_len = {M: len(cache_M[M][0]) for M in Ms_all}
    P_ops = {ms: _build_P_csr(ms[0], ms[1], cache_M, dtype=np.float64) for ms in pairs_all}
    PT_ops = {ms: P.T for ms, P in P_ops.items()}

    rng = np.random.default_rng(123)
    gs = []
    for t in tups:
        ob, mb, _ = cache_M[n - sum(t)]
        g = rng.random(len(ob))
        g /= float(np.dot(mb, g))
        gs.append(g)

    ks_all = sorted(ks_set)
    mu_dag = _tuple_push_eval(plans, gs, P_ops, n, ks_all, m_len, None, 1)

    mu_ref = {k: np.zeros(m_len[n - k], dtype=np.float64) for k in ks_all}
    for tup, wt, g in zip(tups, wts, gs):
        Mb = n - sum(tup)
        offb = cache_M[Mb][2]
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            b = [tup[r] for r in range(4) if not ((mask >> r) & 1)]
            b_pad = b + [0] * (4 - len(b))
            oM = cache_M[n - k][0]
            for pi in PERMS4:
                bp = (b_pad[pi[0]], b_pad[pi[1]], b_pad[pi[2]], b_pad[pi[3]])
                ok = (oM[:, 0] >= bp[0]) & (oM[:, 1] >= bp[1]) & (oM[:, 2] >= bp[2]) & (oM[:, 3] >= bp[3])
                if np.any(ok):
                    sub = oM[ok]
                    s0, s1, s2, _ = sort4_vec(sub[:, 0] - bp[0], sub[:, 1] - bp[1], sub[:, 2] - bp[2], sub[:, 3] - bp[3])
                    mu_ref[k][ok] += (wt / 15.0 / 24.0) * g[offb[s0, s1] + (s2 - s1)]

    max_push_diff = max(float(np.max(np.abs(mu_dag[k] - mu_ref[k]))) for k in ks_all)
    sig_by_k = {k: rng.random(m_len[n - k]) for k in ks_all}
    lhs_inner = sum(float(np.dot(m_map[n - k] * sig_by_k[k], mu_dag[k])) for k in ks_all)
    g_adjs = _tuple_pull(plans, sig_by_k, PT_ops, m_map, m_len, n, ks_all, None, 1)
    rhs_inner = sum(wt * float(np.dot(m_map[n - sum(tup)] * g, ga)) for tup, wt, g, ga in zip(tups, wts, gs, g_adjs))
    adj_diff = abs(lhs_inner - rhs_inner)
    print(f"[Tuple-CSR DAG Self-Test (3 multi-tuples)] push max_diff={max_push_diff:.3e}, adjoint diff={adj_diff:.3e}", flush=True)
    assert max_push_diff < 1e-12, f"Push DAG mismatch: {max_push_diff}"
    assert adj_diff < 1e-12, f"Adjoint DAG mismatch: {adj_diff}"


def solve_nonparam_newton_csr(
    n: int,
    f_prof: np.ndarray,
    active_list: list[tuple[list[int], float]],
    n_rl: int = 120,
    n_tvmd: int = 120,
    workers: int = 8,
    tv_target_over_6: float | None = None,
):
    t0 = time.perf_counter()
    tups = [tuple(t) for t, _ in active_list]
    wts = [float(w) for _, w in active_list]
    p_k_map: dict[int, float] = {}
    for tup, wt in zip(tups, wts):
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            p_k_map[k] = p_k_map.get(k, 0.0) + wt / 15.0

    plans, dag_Ms, pairs_all = _compile_tuple_plans(tups, wts, n)
    ks_all = sorted(p_k_map.keys())
    all_Ms = sorted(set(dag_Ms) | {n - k for k in ks_all})
    print(
        f"    [Zero-Swap Tuple-CSR] n_tups={len(tups)}, |edges|={len(pairs_all)}, threads={workers}",
        flush=True,
    )

    cache_M = {}
    m_map64, m_map32, h_map64, h_map32, m_len = {}, {}, {}, {}, {}
    for M in all_Ms:
        oM, mM, offM = build_simplex_orbits(M)
        raw = f_prof[oM[:, 0]] * f_prof[oM[:, 1]] * f_prof[oM[:, 2]] * f_prof[oM[:, 3]]
        hM = raw / float(np.dot(mM, raw))
        cache_M[M] = (oM, mM, offM)
        m_map64[M] = mM
        m_map32[M] = mM.astype(np.float32)
        h_map64[M] = hM
        h_map32[M] = hM.astype(np.float32)
        m_len[M] = len(mM)

    P_ops = {ms: _build_P_csr(ms[0], ms[1], cache_M, dtype=np.float32) for ms in pairs_all}
    PT_ops = {ms: P.T for ms, P in P_ops.items()}  # zero-copy CSC view!
    edge_bytes = sum(P.data.nbytes + P.indices.nbytes + P.indptr.nbytes for P in P_ops.values())
    print(f"    [Zero-Swap Tuple-CSR] Built {len(P_ops)} float32 CSR matrices ({edge_bytes / 1e6:.1f} MB) in {time.perf_counter() - t0:.1f}s", flush=True)

    del cache_M
    gc.collect()

    gs = [h_map32[n - sum(tup)].copy() for tup in tups]
    best_gs = [g.copy() for g in gs]

    with ThreadPoolExecutor(max_workers=max(1, workers)) as ex:
        def eval_pooled(cur_gs):
            mu_by_k = _tuple_push_eval(plans, cur_gs, P_ops, n, ks_all, m_len, ex, workers)
            E_tv = 0.0
            for k in ks_all:
                pk = p_k_map[k]
                diff = pk * h_map64[n - k] - mu_by_k[k]
                pos = diff > 0.0
                if np.any(pos):
                    E_tv += float(np.dot(m_map64[n - k][pos], diff[pos]))
            return E_tv, mu_by_k

        tv_init, mu_by_k = eval_pooled(gs)
        best_tv = tv_init

        for it in range(n_rl):
            # Bounded ratio [0, 1e8] prevents float32 inf/NaN on zero-support orbits!
            sig_by_k = {
                k: np.clip((p_k_map[k] * h_map64[n - k]) / np.maximum(mu_by_k[k], 1e-300), 0.0, 1e8).astype(np.float32)
                for k in ks_all
            }
            g_adjs = _tuple_pull(plans, sig_by_k, PT_ops, m_map32, m_len, n, ks_all, ex, workers)
            for j, acc in enumerate(g_adjs):
                mMb = m_map32[n - sum(tups[j])]
                g_new = np.maximum(np.float32(0.0), gs[j] * acc)
                s = float(np.dot(mMb, g_new))
                if s > 0.0 and np.isfinite(s):
                    gs[j] = (g_new / np.float32(s)).astype(np.float32, copy=False)
            tv_cur, mu_by_k = eval_pooled(gs)
            if tv_cur < best_tv:
                best_tv = tv_cur
                best_gs = [g.copy() for g in gs]
            if it in (0, 2, 19, 49, 89, n_rl - 1):
                print(f"    RL {it + 1:3d}/{n_rl} [{time.perf_counter() - t0:6.1f}s]: TV/6={best_tv / 6.0:.6f}", flush=True)

        gs = [g.copy() for g in best_gs]
        _, mu_by_k = eval_pooled(gs)
        eta = 0.08
        for it_md in range(n_tvmd):
            sig_by_k = {k: np.where(p_k_map[k] * h_map64[n - k] > mu_by_k[k], np.float32(1.0), np.float32(-1.0)) for k in ks_all}
            g_adjs = _tuple_pull(plans, sig_by_k, PT_ops, m_map32, m_len, n, ks_all, ex, workers)
            cand_gs = []
            for j, acc in enumerate(g_adjs):
                mMb = m_map32[n - sum(tups[j])]
                ea = np.float32(eta) * acc
                ea -= np.max(ea)
                g_new = gs[j] * np.exp(ea)
                s = float(np.dot(mMb, g_new))
                cand_gs.append((g_new / np.float32(s)).astype(np.float32, copy=False))
            tv_cur, mu_cur = eval_pooled(cand_gs)
            if tv_cur < best_tv:
                best_tv = tv_cur
                best_gs = [g.copy() for g in cand_gs]
                gs = cand_gs
                mu_by_k = mu_cur
                eta = min(0.12, eta * 1.03)
            else:
                eta *= 0.65
                if eta < 1.5e-4:
                    break
            if it_md in (19, 34, 59, 84, n_tvmd - 1):
                print(f"    TVMD {it_md + 1:3d}/{n_tvmd} [{time.perf_counter() - t0:6.1f}s]: TV/6={best_tv / 6.0:.6f} (eta={eta:.4f})", flush=True)
            if tv_target_over_6 is not None and it_md >= 34 and (best_tv / 6.0) <= tv_target_over_6:
                print(f"    [Early Exit] TV/6={best_tv / 6.0:.6f} <= target={tv_target_over_6:.6f} at TVMD iter {it_md + 1}", flush=True)
                break

    del P_ops, PT_ops
    gc.collect()

    gs_compact = [mask_f32_compact(g, keep_mantissa_bits=11) for g in best_gs]
    orbits_64 = {M: build_simplex_orbits(M) for M in {n - sum(t) for t in tups} | {n - k for k in ks_all}}
    mu64 = {k: np.zeros(len(orbits_64[n - k][0]), dtype=np.float64) for k in ks_all}
    for tup, wt, gc11 in zip(tups, wts, gs_compact):
        Mb = n - sum(tup)
        mb = orbits_64[Mb][1]
        g64 = gc11.astype(np.float64)
        g64 /= float(np.dot(mb, g64))
        mg = mb * g64
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            b = [tup[r] for r in range(4) if not ((mask >> r) & 1)]
            b_pad = b + [0] * (4 - len(b))
            uniq = {}
            for pi in PERMS4:
                bp = (b_pad[pi[0]], b_pad[pi[1]], b_pad[pi[2]], b_pad[pi[3]])
                uniq[bp] = uniq.get(bp, 0) + 1
            ob = orbits_64[Mb][0]
            oM, mM, offM = orbits_64[n - k]
            acc = np.zeros(len(oM), dtype=np.float64)
            for bp, cnt in uniq.items():
                s0, s1, s2, _ = sort4_vec(ob[:, 0] + bp[0], ob[:, 1] + bp[1], ob[:, 2] + bp[2], ob[:, 3] + bp[3])
                oid = offM[s0, s1] + (s2 - s1)
                acc += np.bincount(oid, weights=(cnt / 24.0) * mg, minlength=len(oM))
            mu64[k] += (wt / 15.0) * (acc / mM)

    tv_c11 = 0.0
    for k in ks_all:
        pk = p_k_map[k]
        mM = orbits_64[n - k][1]
        hM = h_map64[n - k]
        diff = pk * hM - mu64[k]
        pos = diff > 0.0
        if np.any(pos):
            tv_c11 += float(np.dot(mM[pos], diff[pos]))

    print(
        f"  [Batched Newton-CSR RL({n_rl})+TVMD({n_tvmd}) n={n}] [{time.perf_counter() - t0:.1f}s]: "
        f"INIT={tv_init / 6.0:.6f} -> BEST={best_tv / 6.0:.6f} -> exact64_c11={tv_c11 / 6.0:.6f}",
        flush=True,
    )
    return best_tv, tv_c11, gs_compact


def save_product_sdp_cert(
    out_dir: Path,
    n: int,
    kind_label: str,
    f_prof: np.ndarray,
    K_R: int,
    act_list,
    t_vec: np.ndarray,
    d_vecs: dict,
    gs_c11,
    lhs_a: float,
    rhs_a: float,
    tv_c11: float,
    eps_a: float,
):
    out_dir.mkdir(parents=True, exist_ok=True)
    npz_name = f"CERT_HJ42_CLASSIC_SDP_n{n}_g.npz"
    save_dict = {f"g_{i}": g for i, g in enumerate(gs_c11)}
    for m, (dv, _) in d_vecs.items():
        save_dict[f"d_{m}"] = dv.astype(np.float64)
    np.savez_compressed(out_dir / npz_name, **save_dict)
    cert = {
        "method": "simplex_product_nonparam_exact_sdp",
        "kind": kind_label,
        "n": n,
        "K_R": K_R,
        "f_profile": f_prof.tolist(),
        "active": [[t, float(w)] for t, w in act_list],
        "g_npz": npz_name,
        "t_vec": t_vec.tolist(),
        "slice_lams": {str(m): lam_m for m, (_, lam_m) in d_vecs.items()},
        "lhs_lower": lhs_a,
        "rhs_upper": rhs_a,
        "exact_pooled_tv_over_6": tv_c11 / 6.0,
        "margin": lhs_a - rhs_a,
        "gershgorin_pad": eps_a,
    }
    json_path = out_dir / f"CERT_HJ42_CLASSIC_SDP_n{n}.json"
    json_path.write_text(json.dumps(cert), encoding="utf-8", newline="\n") if False else None
    with open(json_path, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(cert, fh)
    sz_mb = (out_dir / npz_name).stat().st_size / (1024 * 1024)
    print(
        f"  *** SAVED CLASSIC HJ(4, 2) <= {n} [{kind_label}]!! (MGN={lhs_a - rhs_a:+.8f}, Gersh={eps_a:.2e}, npz={sz_mb:.2f} MB) ***",
        flush=True,
    )
    return json_path


def run_single_n(args) -> float:
    alpha, delta = args.alpha, args.delta
    sp = math.sqrt(3.0 / (16.0 * (4.0 * alpha + 5.0))) * args.n
    f_prof = make_gen_dirichlet(args.n, alpha, delta)
    K_tup = min(114, int(args.k_tup_frac * args.n))
    K_R = min(185, int(args.k_r_frac * args.n))
    max_s = min(30, int(args.max_s_frac * args.n))
    print(
        f"\n=== CLASSIC HJ(4,2) @ n={args.n} (a={alpha}, d={delta}, K_tup={K_tup}, K_R={K_R}, max_s={max_s}, cap={args.cap}, th={args.th}) ===",
        flush=True,
    )
    tuples, tv_est, P_sp, S2 = build_tuples_and_tv_est(
        args.n, f_prof, sp, K_tup=K_tup, K_R=K_R, max_single=max_s, tv_scale=args.tv_scale, wall_wt=args.wall_wt
    )
    act, t_vec = solve_poolcap_fourier_lp(
        args.n, f_prof, sp, tuples, tv_est, P_sp, S2, K_R=K_R, c_damp=args.c_damp, large_cap=args.cap, large_thresh=args.th
    )
    if act is None:
        return -1.0
    lhs, _, _, _, dt_s = certify_lhs_exact_sdp_product(args.n, f_prof, t_vec, stride=3, key_iters=80, neighbor_iters=22)
    print(f"    [Fast SDP] LHS={lhs:.7f} (budget TV/6 < {lhs - 44.0 / 90.0:.6f}) [{dt_s:.1f}s]", flush=True)
    if args.screen_only:
        return lhs - 44.0 / 90.0
    _, tv_c11, gs_c11 = solve_nonparam_newton_csr(
        args.n,
        f_prof,
        act,
        n_rl=args.n_rl,
        n_tvmd=args.n_tvmd,
        workers=args.workers,
        tv_target_over_6=(lhs - 44.0 / 90.0) - 0.00011,
    )
    rhs = 44.0 / 90.0 + tv_c11 / 6.0
    mgn = lhs - rhs
    print(f"  >>> [n={args.n}] Fast LHS={lhs:.7f} | RHS={rhs:.7f} (TV/6={tv_c11 / 6.0:.6f}) | MGN={mgn:+.7f} <<<", flush=True)
    if mgn > -5e-5 or args.force_audit:
        lhs_a, _, eps_a, dv_a, dt_a = certify_lhs_exact_sdp_product(
            args.n, f_prof, t_vec, stride=2, key_iters=110, neighbor_iters=35, full_cholesky_audit=True
        )
        mgn_a = lhs_a - rhs
        print(f"    [Full Cholesky Audit] LHS={lhs_a:.8f} | RHS={rhs:.8f} | MGN={mgn_a:+.8f} | Gersh={eps_a:.2e} [{dt_a:.1f}s]", flush=True)
        if mgn_a > 1e-6:
            save_product_sdp_cert(
                Path(args.out_dir),
                args.n,
                args.label,
                f_prof,
                len(t_vec),
                act,
                t_vec,
                dv_a,
                gs_c11,
                lhs_a,
                rhs,
                tv_c11,
                eps_a,
            )
        return mgn_a
    return mgn


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=199)
    ap.add_argument("--alpha", type=float, default=1.75)
    ap.add_argument("--delta", type=float, default=0.50)
    ap.add_argument("--cap", type=float, default=0.00135)
    ap.add_argument("--th", type=int, default=5)
    ap.add_argument("--tv-scale", type=float, default=0.080)
    ap.add_argument("--wall-wt", type=float, default=0.050)
    ap.add_argument("--c-damp", type=float, default=0.10)
    ap.add_argument("--k-tup-frac", type=float, default=0.47)
    ap.add_argument("--k-r-frac", type=float, default=0.78)
    ap.add_argument("--max-s-frac", type=float, default=0.128)
    ap.add_argument("--n-rl", type=int, default=150)
    ap.add_argument("--n-tvmd", type=int, default=150)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--label", type=str, default="dir_a1.75_tv08_cap00135_th5")
    ap.add_argument("--out-dir", type=str, default=r"c:\Users\youne\Desktop\Research\hj-vdw-reproducibility\certificates\hj42_upper")
    ap.add_argument("--screen-only", action="store_true")
    ap.add_argument("--force-audit", action="store_true")
    ap.add_argument("--self-test-only", action="store_true")
    args = ap.parse_args()

    startup_dag_selftest(n=40)
    if args.self_test_only:
        return
    run_single_n(args)


if __name__ == "__main__":
    main()
