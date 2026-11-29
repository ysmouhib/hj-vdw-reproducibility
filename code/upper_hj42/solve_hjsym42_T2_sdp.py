#!/usr/bin/env python3
"""
solve_hjsym42_T2_sdp.py --
  Self-contained Solver for Symmetric / One-Weight HJ_sym(4, 2) <= 49 and HJ_sym^[K](4, 2)
  using the 4-Line Mod-4 Parity Theorem on T_2^(4) (gap 1/30), Exact Finite-Slice Eigenvector
  Cutting-Plane LP, Per-Slice Diagonal SDP, and Exact Sparse-LP Nonparametric Pooled TV.

  Reproduces `certificates/hj42_upper/CERT_HJsym42_T2_FINSDP_n49.json` (+ `_g.npz`) and
  bracket certificates `CERT_HJsym42_BRACKET_K{30_n72,35_n56,40_n56}.json`, audited
  independently by `code/independent_audit_hjsym42_T2.py`.
"""
from __future__ import annotations

import argparse
import json
import math
import time
import warnings
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, eye, hstack, lil_matrix, vstack


def build_orbits(M: int):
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


def sort4_vec(a, b, c, d):
    a, b = np.minimum(a, b), np.maximum(a, b)
    c, d = np.minimum(c, d), np.maximum(c, d)
    a, c = np.minimum(a, c), np.maximum(a, c)
    b, d = np.minimum(b, d), np.maximum(b, d)
    b, c = np.minimum(b, c), np.maximum(b, c)
    return a, b, c, d


def sdp_optimal_diagonal(Q: np.ndarray, n_iters: int = 60) -> tuple[float, np.ndarray]:
    N = Q.shape[0]
    rsum = np.sum(np.abs(Q), axis=1)
    if float(rsum.sum()) <= 1e-30:
        return 0.0, np.ones(N) / N
    d = 0.85 * (rsum / rsum.sum()) + 0.15 / N
    best_lam = 1e30
    best_d = d.copy()

    for it in range(n_iters):
        inv_sq = 1.0 / np.sqrt(d)
        M = -(Q * inv_sq[:, None]) * inv_sq[None, :]
        w, V = eigh(M)
        lam = float(w[-1])
        if lam <= 0.0:
            return 0.0, d.copy()
        if lam < best_lam:
            best_lam = lam
            best_d = d.copy()
        mask = w >= lam - max(2e-3 * lam, 1e-6)
        v2 = np.mean(V[:, mask] ** 2, axis=1)
        v2 = np.maximum(v2, 1e-12)
        v2 /= v2.sum()
        eta = 0.55 / ((1.0 + 0.18 * it) ** 0.75)
        d = (1.0 - eta) * d + eta * v2
        d = np.maximum(d, 1e-12)
        d /= d.sum()
    return best_lam, best_d


def make_profile(n: int, c_r: float, sig_r: float, left_pow: float = 0.0) -> np.ndarray:
    u = np.arange(n + 1, dtype=np.float64)
    f = np.exp(-0.5 * ((u - c_r * n) / (sig_r * n)) ** 2)
    if left_pow > 0.0:
        f = f * (((u + 1.0) / (n + 1.0)) ** left_pow)
    f /= float(f.max())
    return np.maximum(f, 1e-300)


def make_dirichlet_profile(n: int, alpha: float, delta: float = 0.5, beta: float = 0.0, mu_frac: float = 0.25) -> np.ndarray:
    u = np.arange(n + 1, dtype=np.float64)
    f = np.power((u + delta) / (0.25 * n), alpha)
    if beta != 0.0:
        f = f * np.exp(-beta * (((u - mu_frac * n) / n) ** 2))
    f /= float(f.max())
    return np.maximum(f, 1e-300)


def fast_rl_tvmd_tv(
    n: int, f_prof: np.ndarray, c: np.ndarray, n_rl: int = 60, n_tvmd: int = 60
) -> tuple[float, np.ndarray]:
    """~0.9s RL + TVMD pooled-TV evaluator for outer cutting-plane rounds (exact LP runs at final audit)."""
    D = len(c)
    active_ds = [d for d in range(1, D + 1) if c[d - 1] > 1e-12]
    if not active_ds:
        return 1e9, np.ones(D, dtype=np.float64)
    cache = {}

    def get_M(M: int):
        if M not in cache:
            orbs, mults, off = build_orbits(M)
            raw = f_prof[orbs[:, 0]] * f_prof[orbs[:, 1]] * f_prof[orbs[:, 2]] * f_prof[orbs[:, 3]]
            hM = raw / float(np.dot(mults, raw))
            cache[M] = (orbs, mults, off, hM)
        return cache[M]

    p_k = {}
    smaps = {}
    for d in active_ds:
        p_k[d] = p_k.get(d, 0.0) + 0.8 * c[d - 1]
        p_k[2 * d] = p_k.get(2 * d, 0.0) + 0.2 * c[d - 1]
        o1, _, _, _ = get_M(n - d)
        _, _, off2, _ = get_M(n - 2 * d)
        get_M(n - 2 * d)
        pre = np.full((o1.shape[0], 4), -1, dtype=np.int32)
        for r in range(4):
            ok = o1[:, r] >= d
            if np.any(ok):
                y = [o1[ok, j].copy() for j in range(4)]
                y[r] -= d
                s0, s1, s2, _ = sort4_vec(*y)
                pre[ok, r] = off2[s0, s1] + (s2 - s1)
        smaps[d] = pre

    gs = {d: get_M(n - 2 * d)[3].copy() for d in active_ds}
    best_gs = {d: g.copy() for d, g in gs.items()}

    def eval_pooled(cur_gs):
        mu = {k: np.zeros(len(get_M(n - k)[0]), dtype=np.float64) for k in p_k}
        for d in active_ds:
            gd = cur_gs[d]
            mu[2 * d] += 0.2 * c[d - 1] * gd
            pre = smaps[d]
            acc = np.zeros(len(pre), dtype=np.float64)
            for r in range(4):
                ok = pre[:, r] >= 0
                acc[ok] += gd[pre[ok, r]]
            mu[d] += 0.2 * c[d - 1] * acc
        tv = 0.0
        for k, pk in p_k.items():
            _, mM, _, hM = get_M(n - k)
            diff = pk * hM - mu[k]
            pos = diff > 0.0
            if np.any(pos):
                tv += float(np.dot(mM[pos], diff[pos]))
        return tv, mu

    best_tv, mu = eval_pooled(gs)
    for _ in range(n_rl):
        sig = {k: np.clip((p_k[k] * get_M(n - k)[3]) / np.maximum(mu[k], 1e-300), 0.0, 1e8) for k in p_k}
        for d in active_ds:
            _, m2, _, _ = get_M(n - 2 * d)
            _, m1, _, _ = get_M(n - d)
            pull = 0.2 * sig[2 * d].copy()
            pre = smaps[d]
            s1 = sig[d]
            for r in range(4):
                ok = pre[:, r] >= 0
                if np.any(ok):
                    pull += np.bincount(pre[ok, r], weights=0.2 * m1[ok] * s1[ok] / m2[pre[ok, r]], minlength=len(m2))
            g_new = np.maximum(0.0, gs[d] * pull)
            s = float(np.dot(m2, g_new))
            if s > 0.0 and np.isfinite(s):
                gs[d] = g_new / s
        tv_cur, mu = eval_pooled(gs)
        if tv_cur < best_tv:
            best_tv = tv_cur
            best_gs = {d: g.copy() for d, g in gs.items()}

    gs = {d: g.copy() for d, g in best_gs.items()}
    _, mu = eval_pooled(gs)
    eta = 0.08
    for _ in range(n_tvmd):
        sig = {k: np.where(p_k[k] * get_M(n - k)[3] > mu[k], 1.0, -1.0) for k in p_k}
        cand = {}
        for d in active_ds:
            _, m2, _, _ = get_M(n - 2 * d)
            _, m1, _, _ = get_M(n - d)
            pull = 0.2 * sig[2 * d].copy()
            pre = smaps[d]
            s1 = sig[d]
            for r in range(4):
                ok = pre[:, r] >= 0
                if np.any(ok):
                    pull += np.bincount(pre[ok, r], weights=0.2 * m1[ok] * s1[ok] / m2[pre[ok, r]], minlength=len(m2))
            ea = eta * pull
            ea -= float(np.max(ea))
            g_new = gs[d] * np.exp(ea)
            cand[d] = g_new / float(np.dot(m2, g_new))
        tv_cur, mu_cur = eval_pooled(cand)
        if tv_cur < best_tv:
            best_tv = tv_cur
            best_gs = {d: g.copy() for d, g in cand.items()}
            gs = cand
            mu = mu_cur
            eta = min(0.12, eta * 1.03)
        else:
            eta *= 0.65
            if eta < 2e-4:
                break

    per_d_tv = np.zeros(D, dtype=np.float64)
    for d in range(1, D + 1):
        if d in best_gs:
            gd = best_gs[d]
            _, m2, _, h2 = get_M(n - 2 * d)
            _, m1, _, h1 = get_M(n - d)
            d2 = np.maximum(0.0, h2 - gd)
            pre = smaps[d]
            acc = np.zeros(len(m1), dtype=np.float64)
            for r in range(4):
                ok = pre[:, r] >= 0
                acc[ok] += gd[pre[ok, r]]
            d1 = np.maximum(0.0, h1 - 0.25 * acc)
            per_d_tv[d - 1] = 0.2 * float(np.dot(m2, d2)) + 0.8 * float(np.dot(m1, d1))
        else:
            _, m2, _, h2 = get_M(n - 2 * d)
            _, m1, _, h1 = get_M(n - d)
            per_d_tv[d - 1] = 0.8 * float(np.sum(m1 * np.maximum(0.0, h1 - 0.25)))
    return best_tv, per_d_tv


def exact_lp_nonparam_tv(n: int, f_prof: np.ndarray, c: np.ndarray, return_g: bool = False):
    """Exact HiGHS sparse LP minimizing pooled S_4-orbit TV over distributions g_d on T_{n-2d}^(4)."""
    D = len(c)
    active_ds = [d for d in range(1, D + 1) if c[d - 1] > 1e-12]
    cache = {}

    def get_M(M: int):
        if M not in cache:
            orbs, mults, off = build_orbits(M)
            raw = f_prof[orbs[:, 0]] * f_prof[orbs[:, 1]] * f_prof[orbs[:, 2]] * f_prof[orbs[:, 3]]
            hM = raw / float(np.dot(mults, raw))
            cache[M] = (orbs, mults, off, hM)
        return cache[M]

    p_k = {}
    for d in active_ds:
        p_k[d] = p_k.get(d, 0.0) + 0.8 * c[d - 1]
        p_k[2 * d] = p_k.get(2 * d, 0.0) + 0.2 * c[d - 1]
        get_M(n - d)
        get_M(n - 2 * d)

    smaps = {}
    for d in active_ds:
        o1, _, _, _ = get_M(n - d)
        _, _, off2, _ = get_M(n - 2 * d)
        pre = np.full((o1.shape[0], 4), -1, dtype=np.int32)
        for r in range(4):
            ok = o1[:, r] >= d
            if not np.any(ok):
                continue
            y0, y1, y2, y3 = o1[ok, 0].copy(), o1[ok, 1].copy(), o1[ok, 2].copy(), o1[ok, 3].copy()
            if r == 0:
                y0 -= d
            elif r == 1:
                y1 -= d
            elif r == 2:
                y2 -= d
            else:
                y3 -= d
            s0, s1, s2, _ = sort4_vec(y0, y1, y2, y3)
            pre[ok, r] = off2[s0, s1] + (s2 - s1)
        smaps[d] = pre

    g_off = {}
    nv = 0
    for d in active_ds:
        g_off[d] = nv
        nv += get_M(n - 2 * d)[0].shape[0]
    s_off = {}
    for k in sorted(p_k):
        s_off[k] = nv
        nv += get_M(n - k)[0].shape[0]

    obj = np.zeros(nv, dtype=np.float64)
    for k in sorted(p_k):
        mM = get_M(n - k)[1]
        obj[s_off[k] : s_off[k] + len(mM)] = mM

    rows, cols, vals = [], [], []
    b_ub = []
    ridx = 0
    for k in sorted(p_k):
        oM, _, _, hM = get_M(n - k)
        nm = oM.shape[0]
        ar = np.arange(nm)
        rows.extend((ridx + ar).tolist())
        cols.extend((s_off[k] + ar).tolist())
        vals.extend([-1.0] * nm)
        if k % 2 == 0 and (k // 2) in g_off:
            d = k // 2
            w = 0.2 * c[d - 1]
            go = g_off[d]
            rows.extend((ridx + ar).tolist())
            cols.extend((go + ar).tolist())
            vals.extend([w] * nm)
        if k in g_off:
            d = k
            w = 0.8 * c[d - 1] * 0.25
            go = g_off[d]
            pre = smaps[d]
            for r in range(4):
                ok = np.where(pre[:, r] >= 0)[0]
                rows.extend((ridx + ok).tolist())
                cols.extend((go + pre[ok, r]).tolist())
                vals.extend([w] * len(ok))
        b_ub.extend((p_k[k] * hM).tolist())
        ridx += nm

    A_ub = csc_matrix((vals, (rows, cols)), shape=(ridx, nv))
    er, ec, ev = [], [], []
    for idx_d, d in enumerate(active_ds):
        m2 = get_M(n - 2 * d)[1]
        go = g_off[d]
        er.extend([idx_d] * len(m2))
        ec.extend(range(go, go + len(m2)))
        ev.extend(m2.tolist())
    A_eq = csc_matrix((ev, (er, ec)), shape=(len(active_ds), nv))

    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        res = linprog(
            obj,
            A_ub=A_ub,
            b_ub=np.array(b_ub),
            A_eq=A_eq,
            b_eq=np.ones(len(active_ds)),
            bounds=(0, None),
            method="highs-ipm",
            options={"run_crossover": "off"},
        )
    if not res.success:
        return 1e9, None, None

    x = res.x
    g_map = {}
    for d in active_ds:
        _, m2, _, _ = get_M(n - 2 * d)
        gd = np.maximum(0.0, x[g_off[d] : g_off[d] + len(m2)])
        gd /= float(np.dot(m2, gd))
        g_map[d] = gd

    mu_k = {k: np.zeros(get_M(n - k)[0].shape[0], dtype=np.float64) for k in p_k}
    for d in active_ds:
        gd = g_map[d]
        mu_k[2 * d] += 0.2 * c[d - 1] * gd
        pre = smaps[d]
        acc = np.zeros(pre.shape[0], dtype=np.float64)
        for r in range(4):
            ok = pre[:, r] >= 0
            acc[ok] += gd[pre[ok, r]]
        mu_k[d] += 0.8 * c[d - 1] * 0.25 * acc
    exact_tv = 0.0
    for k, pk in p_k.items():
        _, mM, _, hM = get_M(n - k)
        diff = mu_k[k] - pk * hM
        pos = diff > 0.0
        if np.any(pos):
            exact_tv += float(np.dot(mM[pos], diff[pos]))

    per_d_tv = np.zeros(D, dtype=np.float64)
    for d in range(1, D + 1):
        if d in g_map:
            gd = g_map[d]
            _, m2, _, h2 = get_M(n - 2 * d)
            _, m1, _, h1 = get_M(n - d)
            d2 = np.maximum(0.0, gd - h2)
            pre = smaps[d]
            acc = np.zeros(len(m1), dtype=np.float64)
            for r in range(4):
                ok = pre[:, r] >= 0
                acc[ok] += gd[pre[ok, r]]
            d1 = np.maximum(0.0, 0.25 * acc - h1)
            per_d_tv[d - 1] = 0.2 * float(np.dot(m2, d2)) + 0.8 * float(np.dot(m1, d1))
    return exact_tv, per_d_tv, (g_map if return_g else None)


def solve_rd17_lp(n: int, f_prof: np.ndarray, D: int, K_R: int, tv_est=None, c_damp: float = 0.0, tv_scale: float = 0.55):
    S2 = np.convolve(f_prof, f_prof)[: n + 1]
    Z_fin = {M: float(np.dot(S2[: M + 1], S2[M::-1])) for M in range(max(0, n - max(2 * D, K_R)), n + 1)}
    P0_all = S2 * S2[::-1] / Z_fin[n]
    if n <= 65:
        m_nodes = np.arange(1, n + 1, dtype=int)
        s_bins = P0_all[1 : n + 1].copy()
        keep = s_bins > 1e-12
        m_nodes = m_nodes[keep]
        s_bins = s_bins[keep]
    else:
        cdf = np.cumsum(P0_all)
        qs = np.linspace(0.005, 0.995, 22)
        m_nodes = np.unique(np.clip(np.searchsorted(cdf, qs), max(2, K_R // 2), n))
        edges = np.concatenate(([0], ((m_nodes[:-1] + m_nodes[1:]) // 2), [n + 1]))
        s_bins = np.array([float(np.sum(P0_all[edges[q] : edges[q + 1]])) for q in range(len(m_nodes))])
    Q = len(m_nodes)

    u = np.arange(n + 1, dtype=np.float64)
    p_u = f_prof / f_prof.sum()
    mu_u = float(np.dot(p_u, u))
    sig_eff = math.sqrt(max(1.0, float(np.dot(p_u, (u - mu_u) ** 2))))

    syms = np.zeros((Q, K_R), dtype=np.float64)
    for q in range(Q):
        m_int = int(m_nodes[q])
        P0_m = P0_all[m_int]
        for k in range(1, min(K_R, m_int) + 1):
            num = (S2[n - m_int] / Z_fin[n - k]) * S2[m_int - k]
            ratio = num / max(P0_m, 1e-300)
            syms[q, k - 1] = ratio * math.exp(c_damp * (k * k) / (4.0 * sig_eff * sig_eff))

    rows_P, cols_P, vals_P = [], [], []
    for d in range(1, D + 1):
        rows_P.append(d - 1)
        cols_P.append(d - 1)
        vals_P.append(0.8)
        rows_P.append(2 * d - 1)
        cols_P.append(d - 1)
        vals_P.append(0.2)
    P_sp = csc_matrix((vals_P, (rows_P, cols_P)), shape=(K_R, D))

    if tv_est is None:
        tv_est = np.array([tv_scale * 0.8 * 0.30 * (d / sig_eff) for d in range(1, D + 1)])

    n_vars = D + K_R + Q
    obj = np.zeros(n_vars)
    obj[:D] = (1.0 / 6.0) * tv_est
    obj[D + K_R :] = 0.25 * s_bins
    A_eq = csc_matrix((np.ones(D), (np.zeros(D, dtype=int), np.arange(D))), shape=(1, n_vars))
    A_link = hstack([P_sp, -eye(K_R, format="csc"), csc_matrix((K_R, Q))], format="csc")

    ks1 = np.arange(1, K_R + 1, dtype=np.float64)
    n_th = min(100, int(1.3 * K_R) + 12)
    thetas_per_q = [list(np.linspace(0.0, math.pi, n_th)) for _ in range(Q)]
    Nfft = 1 << 13
    best_res = None
    best_mrg = -1e9
    for _ in range(7):
        spec_blocks = []
        for q in range(Q):
            ths = np.array(thetas_per_q[q])
            cos_mat = -2.0 * (np.cos(ths[:, None] * ks1[None, :]) * syms[q][None, :])
            z_a = lil_matrix((len(ths), Q))
            z_a[:, q] = -1.0
            spec_blocks.append(hstack([csc_matrix((len(ths), D)), csc_matrix(cos_mat), z_a.tocsc()], format="csc"))
        A_ub = vstack([A_link] + spec_blocks, format="csc")
        res = linprog(
            obj,
            A_ub=A_ub,
            b_ub=np.zeros(A_ub.shape[0]),
            A_eq=A_eq,
            b_eq=np.array([1.0]),
            bounds=(0, None),
            method="highs",
        )
        if not res.success:
            return None, None
        x = res.x
        c = x[:D]
        t_vec = x[D : D + K_R]
        a0_lp = x[D + K_R :]
        true_a0 = np.zeros(Q)
        added = 0
        max_viol = 0.0
        for q in range(Q):
            tau = np.zeros(K_R + 1)
            tau[1:] = syms[q] * t_vec
            g = 2.0 * np.real(np.fft.rfft(tau, n=Nfft))
            idx_min = int(np.argmin(g))
            a0_ex = max(0.0, -float(g[idx_min]))
            true_a0[q] = a0_ex + float(np.sum((ks1 ** 2) * tau[1:])) * (math.pi / Nfft) ** 2
            viol = a0_ex - a0_lp[q]
            if viol > max_viol:
                max_viol = viol
            if viol > 2e-6:
                g_l, g_r = np.roll(g, 1), np.roll(g, -1)
                idxs = np.where((g <= g_l) & (g <= g_r) & (g < -a0_lp[q] - 2e-6))[0]
                idxs = idxs[np.argsort(g[idxs])[:6]] if len(idxs) else np.array([idx_min])
                for ii in idxs:
                    thetas_per_q[q].append(2.0 * math.pi * int(ii) / Nfft)
                    added += 1
        mrg = (1.0 / 30.0) - float(obj[:D] @ c) - float(obj[D + K_R :] @ true_a0)
        if mrg > best_mrg:
            best_mrg = mrg
            best_res = (c.copy(), t_vec.copy())
        if added == 0 or max_viol < 5e-6:
            break
    if best_res is None:
        return None, None
    c, t_vec = best_res
    c = np.maximum(0.0, c)
    c /= c.sum()
    t_vec = np.maximum(t_vec, P_sp @ c)
    return c, t_vec


def eval_sdp_lhs(n: int, f_prof: np.ndarray, c: np.ndarray, t_vec: np.ndarray, sdp_iters: int = 60, full_audit: bool = False):
    K_R = len(t_vec)
    D = len(c)
    S2 = np.convolve(f_prof, f_prof)[: n + 1]
    Z_fin = {M: float(np.dot(S2[: M + 1], S2[M::-1])) for M in range(max(0, n - max(2 * D, K_R)), n + 1)}
    active_ks = [k for k in range(1, K_R + 1) if t_vec[k - 1] > 1e-15]
    tot_half = 0.0
    tot_half_all = 0.0
    tot_lam_q = 0.0
    tot_eps_q = 0.0
    d_vecs = {}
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
            half_in += 0.5 * float(np.sum(w))
            ar = np.arange(N - k)
            Q[ar, ar + k] = w
            Q[ar + k, ar] = w
        tot_half_all += half_in
        if half_in <= 1e-22:
            continue
        Q_s = Q / half_in
        lam_s, d_vec = sdp_optimal_diagonal(Q_s, n_iters=sdp_iters)
        eps_s = 0.0
        if full_audit:
            inv_sq = 1.0 / np.sqrt(d_vec)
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
            d_vecs[m] = (d_vec.tolist(), float(lam_s * half_in))
    sum_R = float(t_vec.sum()) - 1.0
    assert abs(tot_half_all - 0.5 * float(t_vec.sum())) < 1e-10
    lhs = tot_half - tot_lam_q - 0.5 * sum_R
    return lhs, d_vecs, tot_eps_q


def precompute_slice_bases(n: int, f_prof: np.ndarray, K_R: int):
    S2 = np.convolve(f_prof, f_prof)[: n + 1]
    Z_fin = {M: float(np.dot(S2[: M + 1], S2[M::-1])) for M in range(max(0, n - K_R), n + 1)}
    bases = {}
    for m in range(1, n + 1):
        s2_nm = S2[n - m]
        if s2_nm <= 0.0:
            continue
        wm = {}
        for k in range(1, min(K_R, m) + 1):
            fac = s2_nm / Z_fin[n - k]
            wm[k] = fac * f_prof[: m - k + 1] * f_prof[m - k :: -1]
        bases[m] = wm
    return bases


def optimize_finite_sdp_joint(
    n: int,
    f_prof: np.ndarray,
    D: int,
    K_R: int,
    outer_rounds: int = 4,
    cp_rounds: int = 12,
    tv_weight: float = 0.80,
):
    bases = precompute_slice_bases(n, f_prof, K_R)
    ms = sorted(bases.keys())
    M_cnt = len(ms)
    m_to_idx = {m: i for i, m in enumerate(ms)}

    rows_P, cols_P, vals_P = [], [], []
    for d in range(1, D + 1):
        rows_P.append(d - 1)
        cols_P.append(d - 1)
        vals_P.append(0.8)
        rows_P.append(2 * d - 1)
        cols_P.append(d - 1)
        vals_P.append(0.2)
    P_sp = csc_matrix((vals_P, (rows_P, cols_P)), shape=(K_R, D))

    c, t_vec = solve_rd17_lp(n, f_prof, D, K_R, c_damp=0.0, tv_scale=0.45)
    if c is None:
        return -1e9, None

    best_mgn = -1e9
    best_state = None
    for out_r in range(outer_rounds):
        d_map = {}
        init_cuts = []
        tot_half = 0.0
        tot_lam = 0.0
        for m in ms:
            N = m + 1
            Q = np.zeros((N, N), dtype=np.float64)
            half_in = 0.0
            for k, w in bases[m].items():
                tk = t_vec[k - 1]
                if tk <= 1e-15:
                    continue
                wk = tk * w
                half_in += 0.5 * float(np.sum(wk))
                ar = np.arange(N - k)
                Q[ar, ar + k] = wk
                Q[ar + k, ar] = wk
            if half_in <= 1e-20:
                d_vec = np.ones(N, dtype=np.float64) / N
            else:
                lam_s, d_vec = sdp_optimal_diagonal(Q / half_in, n_iters=60)
                lam_q = 0.25 * lam_s * half_in
                if half_in - lam_q > 0:
                    tot_half += half_in
                    tot_lam += lam_q
            d_map[m] = d_vec
            inv_sq = 1.0 / np.sqrt(d_vec)
            A = (Q * inv_sq[:, None]) * inv_sq[None, :]
            evals, evecs = np.linalg.eigh(A)
            for j_ev in range(min(3, N)):
                if evals[j_ev] < -1e-12 or j_ev == 0:
                    u = evecs[:, j_ev] * inv_sq
                    coeffs = np.zeros(K_R, dtype=np.float64)
                    for k, w in bases[m].items():
                        coeffs[k - 1] = -2.0 * float(np.dot(w, u[: N - k] * u[k:]))
                    init_cuts.append((m_to_idx[m], coeffs))

        sum_R = float(t_vec.sum()) - 1.0
        lhs_cur = tot_half - tot_lam - 0.5 * sum_R
        tv_cur, per_d = fast_rl_tvmd_tv(n, f_prof, c, n_rl=60, n_tvmd=60)
        mgn_cur = lhs_cur - (7.0 / 15.0 + tv_cur / 6.0)
        if mgn_cur > best_mgn:
            best_mgn = mgn_cur
            best_state = (lhs_cur, tv_cur, c.copy(), t_vec.copy())
        if out_r == outer_rounds - 1:
            break

        nv = D + K_R + M_cnt
        obj = np.zeros(nv, dtype=np.float64)
        obj[:D] = (1.0 / 6.0) * tv_weight * per_d
        obj[D : D + K_R] = 1e-6
        obj[D + K_R :] = 0.25
        A_eq = csc_matrix((np.ones(D), (np.zeros(D, dtype=int), np.arange(D))), shape=(1, nv))
        A_link = hstack([P_sp, -eye(K_R, format="csc"), csc_matrix((K_R, M_cnt))], format="csc")
        cut_rows = list(init_cuts)

        for _ in range(cp_rounds):
            nc = len(cut_rows)
            C_t = np.zeros((nc, K_R), dtype=np.float64)
            C_l = lil_matrix((nc, M_cnt), dtype=np.float64)
            for r_i, (mi, coeffs) in enumerate(cut_rows):
                C_t[r_i] = coeffs
                C_l[r_i, mi] = -1.0
            A_cuts = hstack([csc_matrix((nc, D)), csc_matrix(C_t), C_l.tocsc()], format="csc")
            A_ub = vstack([A_link, A_cuts], format="csc")
            res = linprog(
                obj,
                A_ub=A_ub,
                b_ub=np.zeros(A_ub.shape[0]),
                A_eq=A_eq,
                b_eq=np.array([1.0]),
                bounds=(0, None),
                method="highs",
            )
            if not res.success:
                break
            x = res.x
            c_new = x[:D]
            t_new = x[D : D + K_R]
            lam_lp = x[D + K_R :]
            added = 0
            max_viol = 0.0
            for m in ms:
                mi = m_to_idx[m]
                N = m + 1
                inv_sq = 1.0 / np.sqrt(d_map[m])
                Q = np.zeros((N, N), dtype=np.float64)
                for k, w in bases[m].items():
                    tk = t_new[k - 1]
                    if tk <= 1e-15:
                        continue
                    wk = tk * w
                    ar = np.arange(N - k)
                    Q[ar, ar + k] = wk
                    Q[ar + k, ar] = wk
                A = (Q * inv_sq[:, None]) * inv_sq[None, :]
                evals, evecs = np.linalg.eigh(A)
                lam_true = max(0.0, -float(evals[0]))
                viol = lam_true - lam_lp[mi]
                if viol > max_viol:
                    max_viol = viol
                if viol > 1e-5:
                    for j_ev in range(min(2, N)):
                        if -float(evals[j_ev]) > lam_lp[mi] + 1e-5:
                            u = evecs[:, j_ev] * inv_sq
                            coeffs = np.zeros(K_R, dtype=np.float64)
                            for k, w in bases[m].items():
                                coeffs[k - 1] = -2.0 * float(np.dot(w, u[: N - k] * u[k:]))
                            cut_rows.append((mi, coeffs))
                            added += 1
            c = np.maximum(0.0, c_new)
            c /= c.sum()
            t_vec = np.maximum(t_new, P_sp @ c)
            if added == 0 or max_viol < 2e-5:
                break
    return best_mgn, best_state


def try_profile_and_audit(n: int, K_R: int, D: int, label: str, f_prof: np.ndarray, out_dir: Path | None = None, audit_thresh: float = -3e-4):
    t0 = time.perf_counter()
    mgn_fast, st = optimize_finite_sdp_joint(n, f_prof, D=D, K_R=K_R, outer_rounds=4, cp_rounds=12, tv_weight=0.80)
    if st is None:
        return -1.0, None
    _, _, c_opt, t_opt = st
    if mgn_fast < audit_thresh:
        print(f"  [fast n={n}, K={K_R}, D={D}, {label}] fast_mgn={mgn_fast:+.6f} [{time.perf_counter()-t0:.1f}s]", flush=True)
        return mgn_fast, None
    lhs_a, d_a, eps_a = eval_sdp_lhs(n, f_prof, c_opt, t_opt, sdp_iters=120, full_audit=True)
    tv_a, _, g_a = exact_lp_nonparam_tv(n, f_prof, c_opt, return_g=True)
    mgn_a = lhs_a - (7.0 / 15.0 + tv_a / 6.0)
    print(
        f"  [AUDIT n={n}, K={K_R}, D={D}, {label}] LHS={lhs_a:.8f}, RHS={7/15+tv_a/6:.8f} "
        f"(TV={tv_a:.6f}), MARGIN={mgn_a:+.8f}, Gersh={eps_a:.2e} [{time.perf_counter()-t0:.1f}s]",
        flush=True,
    )
    if mgn_a > 1e-6 and out_dir is not None:
        out_dir.mkdir(parents=True, exist_ok=True)
        stem = f"CERT_HJsym42_T2_FINSDP_n{n}" if K_R == n else f"CERT_HJsym42_BRACKET_K{K_R}_n{n}"
        cert = {
            "method": "symmetric_T2_finite_sdp_cp_exactLP",
            "kind": label,
            "n": n,
            "D": D,
            "K_R": K_R,
            "f_profile": f_prof.tolist(),
            "c": c_opt.tolist(),
            "t_vec": t_opt.tolist(),
            "lhs_lower": lhs_a,
            "rhs_upper": 7.0 / 15.0 + tv_a / 6.0,
            "exact_pooled_tv": tv_a,
            "margin": mgn_a,
            "gershgorin_pad": eps_a,
            "d_vecs": {str(k): v for k, v in d_a.items()},
        }
        with open(out_dir / f"{stem}.json", "w", encoding="utf-8", newline="\n") as fh:
            json.dump(cert, fh)
        np.savez_compressed(out_dir / f"{stem}_g.npz", **{f"g_{d}": arr for d, arr in g_a.items()})
        print(f"  *** SAVED {out_dir / f'{stem}.json'} (MARGIN={mgn_a:+.8f}) ***", flush=True)
        return mgn_a, out_dir / f"{stem}.json"
    return mgn_a, None


def run_sweep(out_dir: Path) -> None:
    def profiles(n: int):
        return [
            ("gauss(c=0.30,sig=0.55,lp=0.0)", make_profile(n, 0.30, 0.55, 0.0)),
            ("gauss(c=0.28,sig=0.50,lp=0.15)", make_profile(n, 0.28, 0.50, 0.15)),
            ("gauss(c=0.26,sig=0.45,lp=0.30)", make_profile(n, 0.26, 0.45, 0.30)),
            ("gauss(c=0.32,sig=0.60,lp=0.0)", make_profile(n, 0.32, 0.60, 0.0)),
            ("dirichlet(a=1.1,d=0.6)", make_dirichlet_profile(n, 1.1, 0.6)),
            ("dirichlet(a=1.4,d=0.6)", make_dirichlet_profile(n, 1.4, 0.6)),
            ("dirichlet(a=1.75,d=0.6)", make_dirichlet_profile(n, 1.75, 0.6)),
        ]

    # 1. Push full HJ_sym(4,2) below 49
    for n in (48, 47, 46):
        print(f"\n=== SWEEP FULL HJ_sym(4,2) <= {n} ===", flush=True)
        found = False
        for D in sorted({min(n // 2, max(10, int(round(0.42 * n)))), n // 2}):
            for lbl, fp in profiles(n):
                mgn, saved = try_profile_and_audit(n, n, D, lbl, fp, out_dir=out_dir)
                if saved is not None:
                    found = True
                    break
            if found:
                break
        if not found:
            print(f"Stopping full sweep at n={n} (not certified).", flush=True)
            break

    # 2. Push symmetric brackets K = 40 (base 56), 35 (base 56), 30 (base 72)
    bracket_targets = [
        (40, [55, 54, 53, 52, 51]),
        (35, [55, 54, 53, 52]),
        (30, [71, 70, 68, 66, 64, 62]),
    ]
    for K_R, n_list in bracket_targets:
        D = K_R // 2
        for n in n_list:
            print(f"\n=== SWEEP BRACKET K={K_R}, n={n} (D={min(D, n // 2)}) ===", flush=True)
            found = False
            for lbl, fp in profiles(n):
                _, saved = try_profile_and_audit(n, K_R, min(D, n // 2), lbl, fp, out_dir=out_dir)
                if saved is not None:
                    found = True
                    break
            if not found:
                break


def main() -> None:
    ap = argparse.ArgumentParser(description="Finite-slice SDP + exact LP TV solver for HJ_sym(4, 2) and brackets.")
    ap.add_argument("--n", type=int, default=48, help="Target dimension n (default: 48).")
    ap.add_argument("--K", type=int, default=None, help="Optional bracket scale cap K_R = K (default: n).")
    ap.add_argument("--D", type=int, default=None, help="Optional max dilation D.")
    ap.add_argument("--c-r", type=float, default=0.30, help="Gaussian center ratio (default: 0.30).")
    ap.add_argument("--sig-r", type=float, default=0.55, help="Gaussian width ratio (default: 0.55).")
    ap.add_argument("--left-pow", type=float, default=0.0, help="Left-skew exponent (default: 0.0).")
    ap.add_argument("--out-dir", type=Path, default=Path("out_sym42_sdp"), help="Output directory.")
    ap.add_argument("--sweep", action="store_true", help="Sweep tighter n < 49 and K=40,35,30 brackets.")
    args = ap.parse_args()

    if args.sweep:
        run_sweep(args.out_dir)
        return

    n = args.n
    K_R = args.K if args.K is not None else n
    D = args.D if args.D is not None else (16 if (n == 48 and K_R == 48) else min(K_R // 2, n // 2, max(10, int(round(0.40 * n)))))
    f_prof = make_profile(n, c_r=args.c_r, sig_r=args.sig_r, left_pow=args.left_pow)
    lbl = f"gauss(c={args.c_r:.2f},sig={args.sig_r:.2f},lp={args.left_pow:.2f})"
    _, saved = try_profile_and_audit(n, K_R, D, lbl, f_prof, out_dir=args.out_dir, audit_thresh=-1.0)
    if saved is None:
        print(f"Did not certify n={n}, K_R={K_R} with positive margin.", flush=True)


if __name__ == "__main__":
    main()
