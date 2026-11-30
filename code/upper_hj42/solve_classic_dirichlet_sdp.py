#!/usr/bin/env python3
"""
solve_classic_dirichlet_sdp.py --
  Dirichlet Product-Target + Flat-Cap Bridge-Pooling Cutting-Plane LP + Exact Per-Slice
  Diagonal SDP + Nonparametric S_4-Orbit RL/TVMD Solver for Unrestricted Classic HJ(4, 2) <= 150.

  Reproduces `certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n150.json` (+ `_g.npz`),
  which is verified independently (sharing zero code with this solver) by
  `code/independent_audit_classic_hj42_sdp.py`.
"""
from __future__ import annotations

import argparse
import json
import math
import sys
import time
from pathlib import Path

import numpy as np
from scipy.linalg import eigh as sp_eigh
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, eye, hstack, lil_matrix, vstack

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from solve_simplex_nonparam_hj42 import (
    PERMS4,
    backward_pull,
    build_simplex_orbits,
    exact_deconv_inf_tv,
    forward_push_accum,
    get_c99_lib,
    has_c99_batch,
    mask_f32_compact,
)


def sdp_diag_warm_fast(Q_s: np.ndarray, d_init: np.ndarray, n_iters: int = 65) -> tuple[float, np.ndarray]:
    """Exact per-slice diagonal SDP warm-started from `d_init`."""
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


def make_f_profile(n: int, kind: str, param) -> np.ndarray:
    u = np.arange(n + 1, dtype=np.float64)
    c = n * 0.25
    if kind == "gauss":
        sig = param * n
        f = np.exp(-((u - c) ** 2) / (2.0 * sig * sig))
    elif kind == "supergauss":
        p, r = param
        sig = r * n
        f = np.exp(-(np.abs(u - c) ** p) / (p * (sig ** p)))
    elif kind == "dirichlet":
        alpha, delta = param
        f = np.power((u + delta) / c, alpha)
    elif kind == "dirgauss":
        alpha, r = param
        sig = r * n
        f = np.power((u + 0.5) / c, alpha) * np.exp(-((u - c) ** 2) / (2.0 * sig * sig))
    else:
        raise ValueError(f"Unknown profile kind: {kind}")
    f /= np.max(f)
    return f


def certify_lhs_exact_sdp_product(
    n: int,
    f_prof: np.ndarray,
    t_vec: np.ndarray,
    stride: int = 4,
    key_iters: int = 65,
    neighbor_iters: int = 18,
    full_cholesky_audit: bool = False,
):
    t0 = time.perf_counter()
    K_R = len(t_vec)
    S2 = np.convolve(f_prof, f_prof)[: n + 1]
    Z_fin = {M: float(np.dot(S2[: M + 1], S2[M::-1])) for M in range(max(0, n - K_R), n + 1)}
    active_ks = [k for k in range(1, K_R + 1) if t_vec[k - 1] > 1e-15]

    tot_half = 0.0
    tot_half_all = 0.0
    tot_lam_q = 0.0
    tot_eps_q = 0.0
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
        rm = max(float(np.max(rsum)), 1e-30)
        rn = np.maximum(rsum / rm, 1e-12)
        d_nat = np.maximum(f_prof[:N] * f_prof[m::-1], 1e-30)
        d_nat /= max(float(np.max(d_nat)), 1e-30)
        d_nat = np.maximum(d_nat, 1e-12)
        cands = [
            d_nat,
            d_nat ** 0.72,
            d_nat ** 0.48,
            d_nat ** 1.25,
            d_nat ** 1.55,
            rn,
            rn ** 1.40,
            np.ones(N, dtype=np.float64),
        ]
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
    assert abs(tot_half_all - 0.5 * float(t_vec.sum())) < 1e-10
    lhs = tot_half - tot_lam_q - 0.5 * sum_R
    return lhs, tot_lam_q, tot_eps_q, d_vecs, time.perf_counter() - t0


def build_tuples_and_tv_est(
    n: int,
    f_prof: np.ndarray,
    sig_proxy: float,
    K_tup: int = 81,
    K_R: int = 126,
    max_single: int = 24,
    tv_scale: float = 0.075,
    wall_wt: float = 0.048,
):
    S2 = np.convolve(f_prof, f_prof)[: n + 1]
    S3 = np.convolve(S2, f_prof)[: n + 1]
    wall_cdf_cache = {}

    def get_wall_cdf(M: int) -> np.ndarray:
        v = wall_cdf_cache.get(M)
        if v is None:
            marg = f_prof[: M + 1] * S3[M::-1]
            marg /= float(np.sum(marg))
            v = np.cumsum(marg)
            wall_cdf_cache[M] = v
        return v

    tuples = []
    for a1 in range(1, min(max_single, K_tup // 4) + 1):
        for a2 in range(a1, min(max_single, (K_tup - a1) // 3) + 1):
            for a3 in range(a2, min(max_single, (K_tup - a1 - a2) // 2) + 1):
                for a4 in range(a3, min(max_single, K_tup - a1 - a2 - a3) + 1):
                    tuples.append((a1, a2, a3, a4))
    nt = len(tuples)

    btv_cache = {}

    def get_btv(b, sa_q):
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
            wcdf = get_wall_cdf(n - k)
            for r in range(4):
                if not ((mask >> r) & 1):
                    br = tup[r]
                    if br > 0:
                        wb += float(wcdf[min(br - 1, len(wcdf) - 1)])
            if len(b) > 0:
                B = sum(b)
                r2_s += sum(x * x for x in b) - B * B / 4.0
        r2_avg = r2_s / 14.0
        best_v = 1e9
        for gam in (0.0, 0.72, 0.88):
            vv = sig_proxy * sig_proxy - gam * r2_avg / 3.0
            if vv <= 0.50 * sig_proxy * sig_proxy:
                continue
            sa_q = round(math.sqrt(vv), 1)
            val = sum(get_btv(b, sa_q) for b in bs) / 15.0
            if val < best_v:
                best_v = val
        tv_est[j] = tv_scale * best_v + wall_wt * (wb / 15.0)
    P_sp = csc_matrix((vals_P, (rows_P, cols_P)), shape=(K_R, nt))
    return tuples, tv_est, P_sp, S2


def solve_poolcap_fourier_lp_safe(
    n: int,
    f_prof: np.ndarray,
    sig_proxy: float,
    tuples,
    tv_est: np.ndarray,
    P_sp: csc_matrix,
    S2: np.ndarray,
    K_R: int = 126,
    c_damp: float = 0.09,
    large_cap: float = 0.00072,
    large_thresh: int = 4,
):
    """CDF-quantile well-conditioned Fourier LP with flat box cap `w_j <= large_cap` for `sum(a) >= large_thresh`."""
    nt = len(tuples)
    Z_fin = {M: float(np.dot(S2[: M + 1], S2[M::-1])) for M in range(max(0, n - K_R), n + 1)}
    P0_all = S2 * S2[::-1] / Z_fin[n]
    cdf = np.cumsum(P0_all)
    qs = np.array([0.004, 0.015, 0.04, 0.08, 0.14, 0.22, 0.32, 0.43, 0.54, 0.65, 0.75, 0.84, 0.91, 0.96, 0.985, 0.996, 0.999])
    m_nodes = np.unique(np.clip(np.searchsorted(cdf, qs), 16, n - 1))
    m_nodes = np.array([m for m in m_nodes if P0_all[m] >= 1e-5], dtype=int)
    Q = len(m_nodes)
    edges = np.concatenate(([0], ((m_nodes[:-1] + m_nodes[1:]) // 2), [n + 1]))
    s_bins = np.array([float(np.sum(P0_all[edges[q] : edges[q + 1]])) for q in range(Q)])

    syms = np.zeros((Q, K_R), dtype=np.float64)
    for q in range(Q):
        m = int(m_nodes[q])
        z = (m - n / 2.0) / sig_proxy
        cd_q = c_damp * (1.0 + max(0.0, z - 1.4))
        P0_m = P0_all[m]
        s2_nm = S2[n - m]
        for k in range(1, min(K_R, m) + 1):
            num = (s2_nm / Z_fin[n - k]) * float(np.dot(f_prof[: m - k + 1], f_prof[m - k :: -1]))
            val = (num / P0_m) * math.exp(cd_q * (k * k) / (4.0 * sig_proxy * sig_proxy))
            syms[q, k - 1] = min(val, 25.0)

    nv = nt + K_R + Q
    obj = np.zeros(nv)
    obj[:nt] = (1.0 / 6.0) * tv_est
    obj[nt + K_R :] = 0.25 * s_bins
    A_eq = csc_matrix((np.ones(nt), (np.zeros(nt, dtype=int), np.arange(nt))), shape=(1, nv))
    A_link = hstack([P_sp, -eye(K_R, format="csc"), csc_matrix((K_R, Q))], format="csc")
    bounds = [(0.0, large_cap if sum(tuples[j]) >= large_thresh else None) for j in range(nt)] + [(0.0, None)] * (K_R + Q)

    ks1 = np.arange(1, K_R + 1, dtype=np.float64)
    thetas_per_q = [list(np.linspace(0.0, math.pi, int(1.25 * K_R) + 16)) for _ in range(Q)]
    Nfft = 1 << 14

    best_mrg = -1e9
    best_res = None
    for _ in range(8):
        blocks = []
        for q in range(Q):
            ths = np.array(thetas_per_q[q])
            cos_mat = -2.0 * (np.cos(ths[:, None] * ks1[None, :]) * syms[q][None, :])
            z_c = csc_matrix((len(ths), nt))
            z_a = lil_matrix((len(ths), Q))
            z_a[:, q] = -1.0
            blocks.append(hstack([z_c, csc_matrix(cos_mat), z_a.tocsc()], format="csc"))
        A_ub = vstack([A_link] + blocks, format="csc")
        res = linprog(
            obj,
            A_ub=A_ub,
            b_ub=np.zeros(A_ub.shape[0]),
            A_eq=A_eq,
            b_eq=np.array([1.0]),
            bounds=bounds,
            method="highs",
        )
        if not res.success:
            break
        x = res.x
        c = x[:nt]
        t_vec = x[nt : nt + K_R]
        a0_lp = x[nt + K_R :]
        true_a0 = np.zeros(Q)
        max_viol = 0.0
        added = 0
        for q in range(Q):
            tau = np.zeros(K_R + 1)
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
                g_l, g_r = np.roll(g, 1), np.roll(g, -1)
                idxs = np.where((g <= g_l) & (g <= g_r) & (g < -a0_lp[q] - 1e-6))[0]
                idxs = idxs[np.argsort(g[idxs])[:6]] if len(idxs) else np.array([idx_min])
                for ii in idxs:
                    thetas_per_q[q].append(2.0 * math.pi * int(ii) / Nfft)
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
    Pc = np.zeros(K_R)
    for tup, w in act:
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            Pc[k - 1] += w / 15.0
    t_vec = np.maximum(t_vec, Pc)
    return act, t_vec


def solve_poolcap_cp_safe(
    n: int,
    f_prof: np.ndarray,
    tuples,
    tv_est: np.ndarray,
    P_sp: csc_matrix,
    S2: np.ndarray,
    d_vecs: dict,
    act_init,
    K_R: int,
    large_cap: float = 0.00072,
    large_thresh: int = 4,
    top_k_global: int = 4200,
    per_sum_keep: int = 45,
    max_sum_t: float = 1.16,
    cp_rounds: int = 10,
):
    """Stratified finite-slice eigenvector cutting-plane LP with flat box cap."""
    act_set = {tuple(t) for t, _ in act_init}
    order = np.argsort(tv_est)
    keep = set(int(j) for j in order[:top_k_global])
    by_sum: dict[int, list[int]] = {}
    for j in order:
        jj = int(j)
        sa = sum(tuples[jj])
        lst = by_sum.get(sa)
        if lst is None:
            by_sum[sa] = [jj]
            keep.add(jj)
        elif len(lst) < per_sum_keep:
            lst.append(jj)
            keep.add(jj)
    for j, tup in enumerate(tuples):
        if tup in act_set:
            keep.add(j)
    keep_idx = sorted(keep)
    nt_s = len(keep_idx)
    sub_tups = [tuples[j] for j in keep_idx]
    sub_tv = tv_est[keep_idx]
    P_sub = P_sp[:, keep_idx].tocsc()

    Z_fin = {M: float(np.dot(S2[: M + 1], S2[M::-1])) for M in range(max(0, n - K_R), n + 1)}
    P0_all = S2 * S2[::-1] / Z_fin[n]
    cdf = np.cumsum(P0_all)
    qs = np.array([0.004, 0.015, 0.04, 0.08, 0.14, 0.22, 0.32, 0.43, 0.54, 0.65, 0.75, 0.84, 0.91, 0.96, 0.985, 0.996, 0.999])
    m_nodes = np.unique(np.clip(np.searchsorted(cdf, qs), 16, n - 1))
    m_nodes = np.array([m for m in m_nodes if (m in d_vecs and P0_all[m] >= 1e-5)], dtype=int)
    Q = len(m_nodes)
    edges = np.concatenate(([0], ((m_nodes[:-1] + m_nodes[1:]) // 2), [n + 1]))
    bin_scale = np.array([float(np.sum(P0_all[edges[q] : edges[q + 1]])) / P0_all[m_nodes[q]] for q in range(Q)])

    slice_bases = []
    for q in range(Q):
        m = int(m_nodes[q])
        N = m + 1
        s2_nm = S2[n - m]
        wm = {k: (s2_nm / Z_fin[n - k]) * f_prof[: m - k + 1] * f_prof[m - k :: -1] for k in range(1, min(K_R, m) + 1)}
        slice_bases.append((m, N, d_vecs[m][0], wm))

    nv = nt_s + K_R + Q
    obj = np.zeros(nv)
    obj[:nt_s] = (1.0 / 6.0) * sub_tv
    obj[nt_s : nt_s + K_R] = 2e-5
    obj[nt_s + K_R :] = 0.25 * bin_scale

    A_eq = csc_matrix((np.ones(nt_s), (np.zeros(nt_s, dtype=int), np.arange(nt_s))), shape=(1, nv))
    A_link = hstack([P_sub, -eye(K_R, format="csc"), csc_matrix((K_R, Q))], format="csc")
    A_cap = csc_matrix((np.ones(K_R), (np.zeros(K_R, dtype=int), np.arange(nt_s, nt_s + K_R))), shape=(1, nv))
    bounds = [(0.0, large_cap if sum(sub_tups[j]) >= large_thresh else None) for j in range(nt_s)] + [(0.0, None)] * (K_R + Q)

    n_modes = min(175, int(1.20 * K_R) + 12)
    ths_init = np.linspace(0.015, math.pi, n_modes)
    cut_rows = []
    for q in range(Q):
        _, N, d_vec, wm = slice_bases[q]
        idx = np.arange(N, dtype=np.float64)
        cos_M = np.cos(ths_init[:, None] * idx[None, :])
        norms = np.sqrt(np.maximum(1e-24, (cos_M ** 2) @ d_vec))
        U = cos_M / norms[:, None]
        C_q = np.zeros((n_modes, K_R), dtype=np.float64)
        for k, wv in wm.items():
            C_q[:, k - 1] = -2.0 * ((U[:, : N - k] * U[:, k:]) @ wv)
        for ri in range(n_modes):
            cut_rows.append((q, C_q[ri]))

    w_best, t_best = None, None
    for _ in range(cp_rounds):
        nc = len(cut_rows)
        C_t = np.vstack([r[1] for r in cut_rows])
        C_l = lil_matrix((nc, Q), dtype=np.float64)
        for ri, (qi, _) in enumerate(cut_rows):
            C_l[ri, qi] = -1.0
        A_cuts = hstack([csc_matrix((nc, nt_s)), csc_matrix(C_t), C_l.tocsc()], format="csc")
        A_ub = vstack([A_link, A_cap, A_cuts], format="csc")
        b_ub = np.zeros(A_ub.shape[0])
        b_ub[K_R] = max_sum_t
        res = linprog(obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=np.array([1.0]), bounds=bounds, method="highs")
        if not res.success:
            break
        x = res.x
        w = x[:nt_s]
        t_vec = x[nt_s : nt_s + K_R]
        lam_lp = x[nt_s + K_R :]
        added = 0
        max_viol = 0.0
        for q in range(Q):
            _, N, d_vec, wm = slice_bases[q]
            inv_sq = 1.0 / np.sqrt(d_vec)
            Qmat = np.zeros((N, N), dtype=np.float64)
            for k, wv in wm.items():
                tk = t_vec[k - 1]
                if tk <= 1e-15:
                    continue
                wk = tk * wv
                ar = np.arange(N - k)
                Qmat[ar, ar + k] = wk
                Qmat[ar + k, ar] = wk
            A = (Qmat * inv_sq[:, None]) * inv_sq[None, :]
            evals, evecs = sp_eigh(A, subset_by_index=[0, min(N - 1, 3)], driver="evr", check_finite=False)
            lam_true = max(0.0, -float(evals[0]))
            viol = (lam_true - lam_lp[q]) * bin_scale[q]
            if viol > max_viol:
                max_viol = viol
            if viol > 2e-6:
                for je in range(min(3, len(evals))):
                    if (-float(evals[je]) - lam_lp[q]) * bin_scale[q] > 2e-6:
                        u = evecs[:, je] * inv_sq
                        coeffs = np.zeros(K_R, dtype=np.float64)
                        for k, wv in wm.items():
                            coeffs[k - 1] = -2.0 * float(np.dot(wv, u[: N - k] * u[k:]))
                        cut_rows.append((q, coeffs))
                        added += 1
        w_best = np.maximum(0.0, w)
        w_best /= w_best.sum()
        t_best = np.maximum(t_vec, P_sub @ w_best)
        if added == 0 or max_viol < 5e-6:
            break
    if w_best is None:
        return None, None
    act_new = [[list(sub_tups[j]), float(w_best[j])] for j in range(nt_s) if w_best[j] > 1e-8]
    sw = sum(w for _, w in act_new)
    act_new = [[t, w / sw] for t, w in act_new]
    Pc = np.zeros(K_R)
    for tup, w in act_new:
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            Pc[k - 1] += w / 15.0
    t_best = np.maximum(t_best, Pc)
    return act_new, t_best


def solve_nonparam_clean(n: int, f_prof: np.ndarray, active_list, n_rl: int = 105, n_tvmd: int = 110):
    """Richardson-Lucy + adaptive TV mirror descent on S_4-invariant orbit densities g_a."""
    cache_M = {}

    def get_M(M: int):
        if M not in cache_M:
            oM, mM, offM = build_simplex_orbits(M)
            raw = f_prof[oM[:, 0]] * f_prof[oM[:, 1]] * f_prof[oM[:, 2]] * f_prof[oM[:, 3]]
            hM = raw / float(np.dot(mM, raw))
            cache_M[M] = (oM, mM, offM, hM)
        return cache_M[M]

    tup_info = []
    p_k_map = {}
    for entry in active_list:
        tup = entry[0]
        wt = float(entry[1])
        Mb = n - sum(tup)
        _, _, _, hMb = get_M(Mb)
        g_init = hMb.copy()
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
    c99_lib = get_c99_lib() if has_c99_batch() else None

    if c99_lib is not None:
        import os
        from concurrent.futures import ThreadPoolExecutor

        nt = len(tup_info)
        n_ks = len(ks_all)
        k_to_idx = {k: i for i, k in enumerate(ks_all)}
        n_threads = min(8, max(1, (os.cpu_count() or 4)))

        orbsM_list = [cache_M[n - k][0] for k in ks_all]
        offM_list = [cache_M[n - k][2] for k in ks_all]
        orbsM_len = np.array([a.shape[0] for a in orbsM_list], dtype=np.int32)
        offM_stride = np.array([a.shape[1] for a in offM_list], dtype=np.int32)
        orbsM_ptrs = np.array([a.ctypes.data for a in orbsM_list], dtype=np.uint64)
        offM_ptrs = np.array([a.ctypes.data for a in offM_list], dtype=np.uint64)

        orbsb_list = [cache_M[ti[2]][0] for ti in tup_info]
        offb_list = [cache_M[ti[2]][2] for ti in tup_info]
        orbsb_len = np.array([a.shape[0] for a in orbsb_list], dtype=np.int32)
        offb_stride = np.array([a.shape[1] for a in offb_list], dtype=np.int32)
        orbsb_ptrs = np.array([a.ctypes.data for a in orbsb_list], dtype=np.uint64)
        offb_ptrs = np.array([a.ctypes.data for a in offb_list], dtype=np.uint64)

        all_sh_parts = []
        all_sw_parts = []
        all_sw_div_parts = []
        sh_cursor = 0
        jobs_raw = []
        for ti_idx, (_, wt, _, _, masks) in enumerate(tup_info):
            for k, shifts, smults in masks:
                ki = k_to_idx[k]
                n_s = shifts.shape[0]
                all_sh_parts.append(shifts)
                all_sw_parts.append(smults)
                all_sw_div_parts.append(smults / wt)
                jobs_raw.append((ti_idx, ki, sh_cursor, n_s))
                sh_cursor += n_s
        all_shifts = np.ascontiguousarray(np.vstack(all_sh_parts), dtype=np.int32)
        all_smults = np.ascontiguousarray(np.concatenate(all_sw_parts), dtype=np.float64)
        all_smults_div = np.ascontiguousarray(np.concatenate(all_sw_div_parts), dtype=np.float64)

        def make_buckets(jobs, key_idx, n_keys):
            cost = [0] * n_keys
            by_key = [[] for _ in range(n_keys)]
            for job in jobs:
                key = job[key_idx]
                c_est = orbsM_len[job[1]] * job[3] if key_idx == 1 else orbsb_len[job[0]] * job[3]
                cost[key] += int(c_est)
                by_key[key].append(job)
            order = sorted(range(n_keys), key=lambda kk: cost[kk], reverse=True)
            loads = [0] * n_threads
            b_jobs = [[] for _ in range(n_threads)]
            for kk in order:
                if not by_key[kk]:
                    continue
                bi = min(range(n_threads), key=lambda b: loads[b])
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

        fwd_buckets = make_buckets(jobs_raw, 1, n_ks)
        bwd_buckets = make_buckets(jobs_raw, 0, nt)
        mu_by_k_buf = {k: np.zeros(orbsM_len[k_to_idx[k]], dtype=np.float64) for k in ks_all}
        sig_by_k_buf = {k: np.zeros(orbsM_len[k_to_idx[k]], dtype=np.float64) for k in ks_all}
        acc_list = [np.zeros(orbsb_len[ti_idx], dtype=np.float64) for ti_idx in range(nt)]
        g_ptrs = np.array([ti[3].ctypes.data for ti in tup_info], dtype=np.uint64)
        mu_ptrs = np.array([mu_by_k_buf[k].ctypes.data for k in ks_all], dtype=np.uint64)
        sig_ptrs = np.array([sig_by_k_buf[k].ctypes.data for k in ks_all], dtype=np.uint64)
        acc_ptrs = np.array([a.ctypes.data for a in acc_list], dtype=np.uint64)
        pool = ThreadPoolExecutor(max_workers=n_threads)

        def eval_pooled():
            for k in ks_all:
                mu_by_k_buf[k].fill(0.0)
            for ti_idx in range(nt):
                g_ptrs[ti_idx] = tup_info[ti_idx][3].ctypes.data
            def run_b(b):
                nj, jt, jk, js, jl = b
                c99_lib.simplex_batch_forward(
                    nj, jt.ctypes.data, jk.ctypes.data, js.ctypes.data, jl.ctypes.data,
                    orbsM_len.ctypes.data, offb_stride.ctypes.data,
                    orbsM_ptrs.ctypes.data, offb_ptrs.ctypes.data, g_ptrs.ctypes.data, mu_ptrs.ctypes.data,
                    all_shifts.ctypes.data, all_smults.ctypes.data,
                )
            list(pool.map(run_b, fwd_buckets))
            E_tv = 0.0
            for k in ks_all:
                pk = p_k_map[k]
                _, mM, _, hM = cache_M[n - k]
                diff = pk * hM - mu_by_k_buf[k]
                pos = diff > 0.0
                E_tv += float(np.dot(mM[pos], diff[pos]))
            return E_tv, mu_by_k_buf

        def run_backward_all():
            for a in acc_list:
                a.fill(0.0)
            def run_b(b):
                nj, jt, jk, js, jl = b
                c99_lib.simplex_batch_backward(
                    nj, jt.ctypes.data, jk.ctypes.data, js.ctypes.data, jl.ctypes.data,
                    orbsb_len.ctypes.data, offM_stride.ctypes.data,
                    orbsb_ptrs.ctypes.data, offM_ptrs.ctypes.data, sig_ptrs.ctypes.data, acc_ptrs.ctypes.data,
                    all_shifts.ctypes.data, all_smults_div.ctypes.data,
                )
            list(pool.map(run_b, bwd_buckets))

        t_np0 = time.perf_counter()
        tv_init, mu_by_k = eval_pooled()
        best_tv = tv_init
        best_gs = [ti[3].copy() for ti in tup_info]

        for it in range(n_rl):
            for k in ks_all:
                np.divide(p_k_map[k] * cache_M[n - k][3], np.maximum(mu_by_k[k], 1e-300), out=sig_by_k_buf[k])
            run_backward_all()
            for ti_idx, ti in enumerate(tup_info):
                mb = cache_M[ti[2]][1]
                g_new = ti[3] * acc_list[ti_idx]
                g_new /= float(np.dot(mb, g_new))
                ti[3] = g_new
            tv_cur, mu_by_k = eval_pooled()
            if tv_cur < best_tv:
                best_tv = tv_cur
                best_gs = [ti[3].copy() for ti in tup_info]
            if (it + 1) % 30 == 0 or it == n_rl - 1:
                print(f"    [C99 {n_threads}T] RL {it+1}/{n_rl} TV/6={best_tv/6:.6f} [{time.perf_counter()-t_np0:.1f}s]", flush=True)

        for idx_t, ti in enumerate(tup_info):
            ti[3] = best_gs[idx_t].copy()
        _, mu_by_k = eval_pooled()
        eta = 0.08
        for it in range(n_tvmd):
            for k in ks_all:
                sig_by_k_buf[k][:] = np.where(p_k_map[k] * cache_M[n - k][3] > mu_by_k[k], 1.0, -1.0)
            run_backward_all()
            cand_gs = []
            for ti_idx, ti in enumerate(tup_info):
                mb = cache_M[ti[2]][1]
                g_new = ti[3] * np.exp(eta * acc_list[ti_idx])
                g_new /= float(np.dot(mb, g_new))
                cand_gs.append(g_new)
                ti[3] = g_new
            tv_cur, mu_by_k = eval_pooled()
            if tv_cur < best_tv:
                best_tv = tv_cur
                best_gs = [g.copy() for g in cand_gs]
                eta = min(0.12, eta * 1.03)
            else:
                eta *= 0.65
                for idx_t, ti in enumerate(tup_info):
                    ti[3] = best_gs[idx_t].copy()
                _, mu_by_k = eval_pooled()
                if eta < 1.5e-4:
                    break
            if (it + 1) % 30 == 0 or it == n_tvmd - 1:
                print(f"    [C99 {n_threads}T] TVMD {it+1}/{n_tvmd} TV/6={best_tv/6:.6f} [{time.perf_counter()-t_np0:.1f}s]", flush=True)

        gs_compact = [mask_f32_compact(g, keep_mantissa_bits=11) for g in best_gs]
        for idx_t, ti in enumerate(tup_info):
            mb = cache_M[ti[2]][1]
            g64 = gs_compact[idx_t].astype(np.float64)
            g64 /= float(np.dot(mb, g64))
            ti[3] = g64
        tv_compact, _ = eval_pooled()
        pool.shutdown(wait=True)
        return best_tv, tv_compact, gs_compact

    def eval_pooled():
        mu_by_k = {k: np.zeros(cache_M[n - k][0].shape[0], dtype=np.float64) for k in ks_all}
        for _, _, Mb, g, masks in tup_info:
            off_b = cache_M[Mb][2]
            for k, shifts, smults in masks:
                forward_push_accum(cache_M[n - k][0], off_b, g, shifts, smults, mu_by_k[k])
        E_tv = 0.0
        for k in ks_all:
            pk = p_k_map[k]
            _, mM, _, hM = cache_M[n - k]
            diff = pk * hM - mu_by_k[k]
            pos = diff > 0.0
            E_tv += float(np.dot(mM[pos], diff[pos]))
        return E_tv, mu_by_k

    tv_init, mu_by_k = eval_pooled()
    best_tv = tv_init
    best_gs = [ti[3].copy() for ti in tup_info]

    for _ in range(n_rl):
        sig_by_k = {k: (p_k_map[k] * cache_M[n - k][3]) / np.maximum(mu_by_k[k], 1e-300) for k in ks_all}
        for ti in tup_info:
            _, wt, Mb, g, masks = ti
            ob, mb, _, _ = cache_M[Mb]
            acc = np.zeros(ob.shape[0], dtype=np.float64)
            for k, shifts, smults in masks:
                acc += backward_pull(ob, cache_M[n - k][2], sig_by_k[k], shifts, smults / wt)
            g_new = g * acc
            g_new /= float(np.dot(mb, g_new))
            ti[3] = g_new
        tv_cur, mu_by_k = eval_pooled()
        if tv_cur < best_tv:
            best_tv = tv_cur
            best_gs = [ti[3].copy() for ti in tup_info]

    for idx_t, ti in enumerate(tup_info):
        ti[3] = best_gs[idx_t].copy()
    _, mu_by_k = eval_pooled()
    eta = 0.08
    for _ in range(n_tvmd):
        sig_by_k = {k: np.where(p_k_map[k] * cache_M[n - k][3] > mu_by_k[k], 1.0, -1.0) for k in ks_all}
        cand_gs = []
        for ti in tup_info:
            _, wt, Mb, g, masks = ti
            ob, mb, _, _ = cache_M[Mb]
            acc = np.zeros(ob.shape[0], dtype=np.float64)
            for k, shifts, smults in masks:
                acc += backward_pull(ob, cache_M[n - k][2], sig_by_k[k], shifts, smults / wt)
            g_new = g * np.exp(eta * acc)
            g_new /= float(np.dot(mb, g_new))
            cand_gs.append(g_new)
            ti[3] = g_new
        tv_cur, mu_by_k = eval_pooled()
        if tv_cur < best_tv:
            best_tv = tv_cur
            best_gs = [g.copy() for g in cand_gs]
            eta = min(0.12, eta * 1.03)
        else:
            eta *= 0.65
            for idx_t, ti in enumerate(tup_info):
                ti[3] = best_gs[idx_t].copy()
            _, mu_by_k = eval_pooled()
            if eta < 1.5e-4:
                break

    gs_compact = [mask_f32_compact(g, keep_mantissa_bits=11) for g in best_gs]
    for idx_t, ti in enumerate(tup_info):
        mb = cache_M[ti[2]][1]
        g64 = gs_compact[idx_t].astype(np.float64)
        g64 /= float(np.dot(mb, g64))
        ti[3] = g64
    tv_compact, _ = eval_pooled()
    return best_tv, tv_compact, gs_compact


def save_product_sdp_cert(
    out_dir: Path,
    n: int,
    kind_label: str,
    f_prof: np.ndarray,
    K_R: int,
    act_list,
    t_vec: np.ndarray,
    d_vecs: dict,
    gs_c11: list[np.ndarray],
    lhs_a: float,
    rhs_a: float,
    tv_c11: float,
    eps_a: float,
) -> Path:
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
    json_path.write_bytes(json.dumps(cert).encode("utf-8"))
    return json_path


def run_dirichlet_sdp(
    n: int,
    out_dir: Path,
    label: str = "fc_a0.95_c72",
    alpha: float = 0.95,
    delta: float = 0.5,
    c_damp: float = 0.09,
    tv_scale: float = 0.075,
    wall_wt: float = 0.048,
    large_cap: float = 0.00072,
    large_thresh: int = 4,
    n_rl: int = 105,
    n_tvmd: int = 110,
) -> float:
    sp = math.sqrt(3.0 / (16.0 * (4.0 * alpha + 5.0))) * n
    f_prof = make_f_profile(n, "dirichlet", (alpha, delta))
    K_tup = min(110, max(24, int(0.54 * n)))
    K_R = min(n - 18, int(0.84 * n))
    max_s = min(25, max(10, int(0.160 * n)))
    tuples, tv_est, P_sp, S2 = build_tuples_and_tv_est(
        n, f_prof, sp, K_tup=K_tup, K_R=K_R, max_single=max_s, tv_scale=tv_scale, wall_wt=wall_wt
    )
    act0, t0 = solve_poolcap_fourier_lp_safe(
        n,
        f_prof,
        sp,
        tuples,
        tv_est,
        P_sp,
        S2,
        K_R=K_R,
        c_damp=c_damp,
        large_cap=large_cap,
        large_thresh=large_thresh,
    )
    if act0 is None:
        return -1.0
    lhs0, _, _, dv0, _ = certify_lhs_exact_sdp_product(n, f_prof, t0, stride=3, key_iters=75, neighbor_iters=20)
    best = (lhs0, act0, t0, dv0)
    act_c, dv_c = act0, dv0
    for _ in (1, 2):
        act_r, t_r = solve_poolcap_cp_safe(
            n,
            f_prof,
            tuples,
            tv_est,
            P_sp,
            S2,
            dv_c,
            act_c,
            K_R=K_R,
            large_cap=large_cap,
            large_thresh=large_thresh,
            top_k_global=4200,
            per_sum_keep=45,
            max_sum_t=1.16,
            cp_rounds=10,
        )
        if act_r is None:
            break
        lhs_r, _, _, dv_r, _ = certify_lhs_exact_sdp_product(n, f_prof, t_r, stride=3, key_iters=85, neighbor_iters=25)
        if lhs_r > best[0]:
            best = (lhs_r, act_r, t_r, dv_r)
        act_c, dv_c = act_r, dv_r

    lhs, act, t_vec, _ = best
    _, tv_c11, gs_c11 = solve_nonparam_clean(n, f_prof, act, n_rl=n_rl, n_tvmd=n_tvmd)
    rhs = 44.0 / 90.0 + tv_c11 / 6.0
    mgn = lhs - rhs
    print(f"[{label} @ n={n}] LHS={lhs:.7f} | RHS={rhs:.7f} (TV/6={tv_c11/6:.6f}) | MGN={mgn:+.7f}", flush=True)
    if -0.00018 < mgn <= 1e-6 and (n_rl < 140 or n_tvmd < 150):
        _, tv_c11, gs_c11 = solve_nonparam_clean(n, f_prof, act, n_rl=150, n_tvmd=160)
        rhs = 44.0 / 90.0 + tv_c11 / 6.0
        mgn = lhs - rhs
        print(f"[DEEP {label} @ n={n}] LHS={lhs:.7f} | RHS={rhs:.7f} (TV/6={tv_c11/6:.6f}) | MGN={mgn:+.7f}", flush=True)
    if mgn > 1e-6:
        lhs_a, _, eps_a, dv_a, _ = certify_lhs_exact_sdp_product(
            n, f_prof, t_vec, stride=2, key_iters=115, neighbor_iters=35, full_cholesky_audit=True
        )
        if lhs_a - rhs > 1e-6:
            p = save_product_sdp_cert(
                out_dir, n, label, f_prof, len(t_vec), act, t_vec, dv_a, gs_c11, lhs_a, rhs, tv_c11, eps_a
            )
            print(f"Saved certified classic HJ(4, 2) <= {n} to {p} (MGN={lhs_a - rhs:+.8f}, Gersh={eps_a:.2e})")
            return lhs_a - rhs
    return mgn


def main() -> None:
    ap = argparse.ArgumentParser(description="Dirichlet + Flat-Cap Bridge-Pooling + Exact Per-Slice SDP solver for HJ(4, 2) <= 150.")
    ap.add_argument("--n", type=int, default=150, help="Target dimension n to certify (default: 150).")
    ap.add_argument("--out-dir", type=Path, default=Path("out_classic_sdp"), help="Output directory for JSON + NPZ.")
    ap.add_argument("--alpha", type=float, default=0.95, help="Dirichlet exponent alpha (default: 0.95).")
    ap.add_argument("--cap", type=float, default=0.00072, help="Flat pooling box cap on w_j (default: 0.00072).")
    ap.add_argument("--thresh", type=int, default=4, help="Tuple sum threshold for box cap (default: 4).")
    args = ap.parse_args()
    run_dirichlet_sdp(
        args.n,
        args.out_dir,
        label=f"fc_a{args.alpha:.2f}_c{int(round(args.cap * 1e5))}",
        alpha=args.alpha,
        large_cap=args.cap,
        large_thresh=args.thresh,
    )


if __name__ == "__main__":
    main()
