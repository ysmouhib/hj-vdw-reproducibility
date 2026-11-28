#!/usr/bin/env python3
"""
solve_classic_dirichlet_sdp.py --
  Dirichlet Product-Target + Pooling-Cap Fourier LP + Exact Per-Slice Diagonal SDP
  + Nonparametric S_4-Orbit RL/TVMD Solver for Unrestricted Classic HJ(4, 2) <= 220.

  Reproduces `certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n220.json` (+ `_g.npz`),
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
    K_tup: int = 122,
    K_R: int = 172,
    max_single: int = 35,
    tv_scale: float = 0.26,
    wall_wt: float = 0.13,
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


def solve_poolcap_fourier_lp(
    n: int,
    f_prof: np.ndarray,
    sig_proxy: float,
    tuples,
    tv_est: np.ndarray,
    P_sp: csc_matrix,
    S2: np.ndarray,
    K_R: int = 180,
    c_damp: float = 0.10,
    large_cap: float | None = None,
    large_thresh: int = 25,
):
    """Dirichlet 1D Fourier cutting-plane LP with optional box cap `w_j <= large_cap` for `sum(a) >= large_thresh`."""
    nt = len(tuples)
    Z_fin = {M: float(np.dot(S2[: M + 1], S2[M::-1])) for M in range(max(0, n - K_R), n + 1)}
    P0_all = S2 * S2[::-1] / Z_fin[n]
    z_nodes = np.array([-3.0, -2.1, -1.4, -0.8, -0.3, 0.1, 0.45, 0.8, 1.1, 1.4, 1.7, 2.0, 2.3, 2.6, 3.0, 3.4, 3.8])
    m_nodes = np.unique(np.clip(np.round(n / 2.0 + z_nodes * sig_proxy).astype(int), 20, n))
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
            syms[q, k - 1] = (num / P0_m) * math.exp(cd_q * (k * k) / (4.0 * sig_proxy * sig_proxy))

    nv = nt + K_R + Q
    obj = np.zeros(nv)
    obj[:nt] = (1.0 / 6.0) * tv_est
    obj[nt + K_R :] = 0.25 * s_bins
    A_eq = csc_matrix((np.ones(nt), (np.zeros(nt, dtype=int), np.arange(nt))), shape=(1, nv))
    A_link = hstack([P_sp, -eye(K_R, format="csc"), csc_matrix((K_R, Q))], format="csc")

    if large_cap is not None:
        bounds = [(0.0, large_cap if sum(tuples[j]) >= large_thresh else None) for j in range(nt)] + [
            (0.0, None)
        ] * (K_R + Q)
    else:
        bounds = (0.0, None)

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


def solve_nonparam_clean(n: int, f_prof: np.ndarray, active_list, n_rl: int = 110, n_tvmd: int = 140):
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
    label: str = "dir_a1.75_tv14_cap0025_th8",
    alpha: float = 1.75,
    delta: float = 0.5,
    c_damp: float = 0.10,
    tv_scale: float = 0.14,
    wall_wt: float = 0.080,
    large_cap: float = 0.0025,
    large_thresh: int = 8,
    n_rl: int = 110,
    n_tvmd: int = 110,
) -> float:
    sp = math.sqrt(3.0 / (16.0 * (4.0 * alpha + 5.0))) * n
    f_prof = make_f_profile(n, "dirichlet", (alpha, delta))
    K_tup = min(114, int(0.425 * n))
    K_R = min(185, int(0.680 * n))
    max_s = min(30, int(0.115 * n))
    tuples, tv_est, P_sp, S2 = build_tuples_and_tv_est(
        n, f_prof, sp, K_tup=K_tup, K_R=K_R, max_single=max_s, tv_scale=tv_scale, wall_wt=wall_wt
    )
    act, t_vec = solve_poolcap_fourier_lp(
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
    if act is None:
        return -1.0
    lhs, _, _, _, _ = certify_lhs_exact_sdp_product(n, f_prof, t_vec, stride=3, key_iters=80, neighbor_iters=22)
    _, tv_c11, gs_c11 = solve_nonparam_clean(n, f_prof, act, n_rl=n_rl, n_tvmd=n_tvmd)
    rhs = 44.0 / 90.0 + tv_c11 / 6.0
    mgn = lhs - rhs
    print(f"[{label} @ n={n}] LHS={lhs:.7f} | RHS={rhs:.7f} (TV/6={tv_c11/6:.6f}) | MGN={mgn:+.7f}", flush=True)
    if mgn > 1e-6:
        lhs_a, _, eps_a, dv_a, _ = certify_lhs_exact_sdp_product(
            n, f_prof, t_vec, stride=2, key_iters=110, neighbor_iters=35, full_cholesky_audit=True
        )
        if lhs_a - rhs > 1e-6:
            p = save_product_sdp_cert(
                out_dir, n, label, f_prof, len(t_vec), act, t_vec, dv_a, gs_c11, lhs_a, rhs, tv_c11, eps_a
            )
            print(f"Saved certified classic HJ(4, 2) <= {n} to {p} (MGN={lhs_a - rhs:+.8f}, Gersh={eps_a:.2e})")
            return lhs_a - rhs
    return mgn


def main() -> None:
    ap = argparse.ArgumentParser(description="Dirichlet + Pooling-Cap + Exact Per-Slice SDP solver for HJ(4, 2).")
    ap.add_argument("--n", type=int, default=220, help="Target dimension n to certify (default: 220).")
    ap.add_argument("--out-dir", type=Path, default=Path("out_classic_sdp"), help="Output directory for JSON + NPZ.")
    ap.add_argument("--alpha", type=float, default=1.75, help="Dirichlet exponent alpha (default: 1.75).")
    ap.add_argument("--cap", type=float, default=0.0025, help="Pooling box cap on w_j (default: 0.0025).")
    ap.add_argument("--thresh", type=int, default=8, help="Tuple sum threshold for box cap (default: 8).")
    args = ap.parse_args()
    run_dirichlet_sdp(
        args.n,
        args.out_dir,
        label=f"dir_a{args.alpha}_tv14_cap{args.cap}_th{args.thresh}",
        alpha=args.alpha,
        large_cap=args.cap,
        large_thresh=args.thresh,
    )


if __name__ == "__main__":
    main()
