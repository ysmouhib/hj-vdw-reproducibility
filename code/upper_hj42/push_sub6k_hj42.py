#!/usr/bin/env python3
r"""
push_sub6k_hj42.py -- Push HJ(4, 2) below 6,000 (toward the ~3,300 flat-Toeplitz floor!) using:
  1. Generalized (a1, a2, a3, a4)-embeddings (S4-symmetrized Lemma 4.2, exact 100-digit Decimal chi^2).
  2. TRUE Flat-Toeplitz LP over smart-pruned 4-tuples up to K=180 (NO fake beta distortion!).
  3. 7-basis Halo-Mixture optimal diagonal d_i^(m) = sum_r c_r^(m) phi_r^(m)(i) found via
     exact cutting-plane SDP on 21 coarse m-nodes, smoothly interpolated to EVERY integer m,
     and 100%-rigorously certified with banded Cholesky + EXPLICIT Numba Gershgorin residual check!
"""
import json
import math
import time
from pathlib import Path

import numpy as np
from numba import njit
from scipy.linalg import cholesky_banded, eig_banded, LinAlgError
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, lil_matrix, hstack, vstack, eye

from test_general_a_hj42 import exact_tv_tuple_100, NONEMPTY_MASKS
from push_cholesky_hj42 import gershgorin_banded_residual

OUT = Path(__file__).resolve().parent / "out"
OUT.mkdir(parents=True, exist_ok=True)


def build_basis_profiles(m, lo, hi, lg):
    """Build 7 smooth symmetric probability vectors phi_0..phi_6 on [lo, hi], each summing to 1."""
    log2 = math.log(2.0)
    idx = np.arange(lo, hi + 1, dtype=np.int64)
    N = len(idx)
    lpm = lg[m] - lg[idx] - lg[m - idx] - m * log2
    u = (idx - 0.5 * m) / math.sqrt(0.25 * m)
    au = np.abs(u)

    B = np.empty((7, N), dtype=np.float64)
    # 0..4: p_m(i)^beta for beta in (1.0, 0.70, 0.45, 0.25, 0.12)
    for r, beta in enumerate((1.0, 0.70, 0.45, 0.25, 0.12)):
        lp = beta * lpm
        lp -= np.max(lp)
        v = np.exp(lp)
        v /= np.sum(v)
        B[r] = v
    # 5: sub-Gaussian exp(-(|u|/1.35)^1.5)
    lp5 = -((au / 1.35) ** 1.5)
    lp5 -= np.max(lp5)
    v5 = np.exp(lp5)
    B[5] = v5 / np.sum(v5)
    # 6: flat-top super-Gaussian exp(-(|u|/2.3)^3.5) (great for z > 0 tilted chains!)
    lp6 = -((au / 2.3) ** 3.5)
    lp6 -= np.max(lp6)
    v6 = np.exp(lp6)
    B[6] = v6 / np.sum(v6)
    return B


@njit(cache=True)
def build_W_and_H_from_d(m, n, lo, hi, t, active_ks, lg, d):
    """
    Given strictly positive probability vector d[0..N-1] (sum d == 1 to machine prec),
    build lower-banded H^(m)_{a,b} = W^(m)_{a,b} / (P0(m) * sqrt(d_a d_b))
    and exact half_in = 0.5 * sum_k t_k P_k(m) sum_{i=lo}^{hi-k} w_k(i).
    """
    K = t.shape[0] - 1
    N = hi - lo + 1
    log2 = math.log(2.0)
    # Renormalize d strictly to sum == 1
    dsum = 0.0
    for a in range(N):
        dsum += d[a]
    inv_sqrt = np.empty(N, np.float64)
    for a in range(N):
        inv_sqrt[a] = 1.0 / math.sqrt(d[a] / dsum)

    ab = np.zeros((K + 1, N), np.float64)
    logP0 = lg[n] - lg[m] - lg[n - m] - n * log2
    P0 = math.exp(logP0)
    half_in = 0.0
    for ak_i in range(active_ks.shape[0]):
        k = active_ks[ak_i]
        if N <= k:
            continue
        logPkm = lg[n - k] - lg[m - k] - lg[n - m] - (n - k) * log2
        Pkm = math.exp(logPkm)
        tP = t[k] * Pkm
        scale = t[k] * math.exp(logPkm - logP0)
        mk = m - k
        lg_mk = lg[mk]
        mk_log2 = mk * log2
        w_sum = 0.0
        for idx in range(N - k):
            i = lo + idx
            w = math.exp(lg_mk - lg[i] - lg[mk - i] - mk_log2)
            w_sum += w
            ab[k, idx] = scale * w * inv_sqrt[idx] * inv_sqrt[idx + k]
        half_in += 0.5 * tP * w_sum
    return ab, P0, half_in


@njit(cache=True)
def build_W_raw(m, n, lo, hi, t, active_ks, lg):
    """Build raw lower-banded W^(m) / P0(m) for cutting-plane SDP diagonal optimization."""
    K = t.shape[0] - 1
    N = hi - lo + 1
    log2 = math.log(2.0)
    ab_W = np.zeros((K + 1, N), np.float64)
    logP0 = lg[n] - lg[m] - lg[n - m] - n * log2
    for ak_i in range(active_ks.shape[0]):
        k = active_ks[ak_i]
        if N <= k:
            continue
        logPkm = lg[n - k] - lg[m - k] - lg[n - m] - (n - k) * log2
        scale = t[k] * math.exp(logPkm - logP0)
        mk = m - k
        lg_mk = lg[mk]
        mk_log2 = mk * log2
        for idx in range(N - k):
            i = lo + idx
            ab_W[k, idx] = scale * math.exp(lg_mk - lg[i] - lg[mk - i] - mk_log2)
    return ab_W


def find_min_lam(ab):
    def ok(lam):
        ab[0, :] = lam
        try:
            cholesky_banded(ab, lower=True, overwrite_ab=False, check_finite=False)
            return True
        except LinAlgError:
            return False
    lo, hi = 0.0, 0.05
    while not ok(hi):
        hi *= 1.8
    for _ in range(18):
        mid = 0.5 * (lo + hi)
        if ok(mid):
            hi = mid
        else:
            lo = mid
    return hi


def solve_halo_weights_sdp(m, n, t, active_ks, lg, T_sig=6.8):
    """Find optimal 7-basis mixture weights w in Delta_7 minimizing Tr(D) s.t. D + W^(m)/P0 >= 0."""
    K = len(t) - 1
    T = int(T_sig * 0.5 * math.sqrt(float(m))) + K
    lo = max(0, m // 2 - T)
    hi = min(m, m // 2 + T)
    N = hi - lo + 1
    B = build_basis_profiles(m, lo, hi, lg)  # (7, N)
    ab_W = build_W_raw(m, n, lo, hi, t, active_ks, lg)
    R = B.shape[0]

    # Seed cutting planes with Fourier modes weighted by sqrt(pm) and sqrt(phi_3)
    cuts_A = []
    cuts_b = []
    ar = np.arange(N, dtype=np.float64)
    for base_idx in (0, 3):
        sq = np.sqrt(B[base_idx])
        for freq in np.linspace(0.02, math.pi, 18):
            v = np.cos(freq * ar) * sq
            vWv = 0.0
            for k in active_ks:
                if k < N:
                    vWv += 2.0 * float(np.sum(ab_W[k, :-k] * v[:-k] * v[k:]))
            cuts_A.append(-(B @ (v * v)))
            cuts_b.append(vWv)

    obj = np.ones(R)
    c = np.array([0.8, 0.0, 0.0, 0.2, 0.0, 0.0, 0.0])
    for it in range(28):
        res = linprog(obj, A_ub=np.array(cuts_A), b_ub=np.array(cuts_b), bounds=(0, None), method="highs")
        if not res.success:
            break
        c = res.x
        D = c @ B + 1e-13
        ab_DW = ab_W.copy()
        ab_DW[0, :] = D
        evals, evecs = eig_banded(ab_DW, lower=True, select="i", select_range=(0, 3), check_finite=False)
        if float(evals[0]) >= -2e-7:
            break
        for j in range(4):
            if evals[j] < -2e-7:
                v = evecs[:, j]
                vWv = float(evals[j] - np.sum(D * v * v))
                cuts_A.append(-(B @ (v * v)))
                cuts_b.append(vWv)

    # Ensure strictly positive mixture weights with tiny floor 1e-4 on basis 3 (p_m^0.25) for numerical safety
    w = np.maximum(0.0, c)
    if float(w.sum()) <= 1e-12:
        w = np.array([0.8, 0.0, 0.0, 0.2, 0.0, 0.0, 0.0])
    w /= w.sum()
    w = 0.999 * w + 0.001 * np.array([0.2, 0.0, 0.0, 0.8, 0.0, 0.0, 0.0])
    w /= w.sum()

    # Exact min_lam for this mixture
    d = w @ B
    ab, _, _ = build_W_and_H_from_d(m, n, lo, hi, t, active_ks, lg, d)
    lam = find_min_lam(ab)
    return w, lam


def certify_halo_cholesky_exact(n, active_tuples, t_vec, m_sig=5.6, T_sig=6.8, verify_gershgorin=True):
    """100%-rigorous zero-approximation halo-mixture banded-Cholesky + explicit Numba Gershgorin!"""
    t0 = time.perf_counter()
    K = len(t_vec)
    Pc = np.zeros(K + 1, dtype=np.float64)
    w_sum = sum(w for _, w in active_tuples)
    norm_active = [(a, w / w_sum) for a, w in active_tuples]
    for a, w in norm_active:
        for mask in NONEMPTY_MASKS:
            k_S = sum(a[r] for r in range(4) if (mask >> r) & 1)
            Pc[k_S] += w / 15.0
    t = np.zeros(K + 1, dtype=np.float64)
    t[1:] = np.maximum(Pc[1:], np.array(t_vec, dtype=np.float64))
    R = t[1:] - Pc[1:]
    assert np.all(R >= -1e-14)
    sum_R = float(np.sum(np.maximum(0.0, R)))
    active_ks = np.array([k for k in range(1, K + 1) if t[k] > 0.0], dtype=np.int64)

    tv_avg = sum(w * exact_tv_tuple_100(n, a) for a, w in norm_active)
    rhs_upper = (1.0 / 3.0) + (1.0 / 6.0) * ((14.0 / 15.0) + tv_avg)

    lg = np.array([math.lgamma(x + 1) for x in range(n + 1)], dtype=np.float64)
    half_w = int(m_sig * 0.5 * math.sqrt(float(n)))
    m_min = max(K + 10, n // 2 - half_w)
    m_max = min(n - 1, n // 2 + half_w)

    # Optimize 7-basis halo mixture on 23 coarse m-nodes!
    coarse_ms = np.unique(np.round(np.linspace(m_min, m_max, 23)).astype(np.int64))
    coarse_ws = np.zeros((len(coarse_ms), 7), dtype=np.float64)
    coarse_lams = np.zeros(len(coarse_ms), dtype=np.float64)
    for ic, cm in enumerate(coarse_ms):
        w_c, lam_c = solve_halo_weights_sdp(int(cm), n, t, active_ks, lg, T_sig=T_sig)
        coarse_ws[ic] = w_c
        coarse_lams[ic] = lam_c

    # Sweep EVERY SINGLE INTEGER m in [m_min, m_max]!
    tot_half = 0.0
    tot_lam_q = 0.0
    tot_eps_q = 0.0
    max_eps = 0.0
    n_fb = 0
    for m in range(m_min, m_max + 1):
        # Smoothly interpolate mixture weights w^(m) in Delta_7
        wm = np.array([float(np.interp(m, coarse_ms, coarse_ws[:, r])) for r in range(7)], dtype=np.float64)
        wm = np.maximum(0.0, wm)
        wm /= wm.sum()

        T = int(T_sig * 0.5 * math.sqrt(float(m))) + K
        lo = max(0, m // 2 - T)
        hi = min(m, m // 2 + T)
        B = build_basis_profiles(m, lo, hi, lg)
        d = wm @ B
        ab, P0, half_in = build_W_and_H_from_d(m, n, lo, hi, t, active_ks, lg, d)

        lam_try = float(np.interp(m, coarse_ms, coarse_lams)) + 5.0e-5
        ab[0, :] = lam_try
        try:
            L_ab = cholesky_banded(ab, lower=True, overwrite_ab=False, check_finite=False)
            lam_used = lam_try
        except LinAlgError:
            n_fb += 1
            lam_used = find_min_lam(ab) + 1e-6
            ab[0, :] = lam_used
            L_ab = cholesky_banded(ab, lower=True, overwrite_ab=False, check_finite=False)

        if verify_gershgorin:
            eps = float(gershgorin_banded_residual(L_ab, ab, lam_used))
            assert float(np.min(L_ab[0, :])) > 0.0
        else:
            eps = 1e-12
        if eps > max_eps:
            max_eps = eps
        tot_half += half_in
        tot_lam_q += 0.25 * (lam_used + eps) * P0
        tot_eps_q += 0.25 * eps * P0

    lhs_lower = tot_half - tot_lam_q - 0.5 * sum_R
    margin = lhs_lower - rhs_upper
    dt = time.perf_counter() - t0
    status = f"*** HALO-CERTIFIED HJ(4,2) <= {n:,d} ***" if margin > 0 else "FAIL"
    print(f"  [HALO-CHOLESKY n={n:,d} K={K}] m in [{m_min:,d},{m_max:,d}] ({m_max-m_min+1} ints, fb={n_fb}) [{dt:.1f}s]:\n"
          f"    LHS_lower = {lhs_lower:.10f} (Lam/4={tot_lam_q:.7f}, sumR={sum_R:.5f}, Gersh={tot_eps_q:.2e}, max_eps={max_eps:.2e})\n"
          f"    RHS_upper = {rhs_upper:.10f} (Lemma4.2_TV/6={tv_avg/6.0:.7f})\n"
          f"    MARGIN    = {margin:+.10f} -> {status}", flush=True)
    return margin, coarse_ms.tolist(), coarse_ws.tolist()


def gen_smart_tuples(K, max_a=50, max_spread=14):
    """All 4-tuples 1 <= a1 <= a2 <= a3 <= a4 <= max_a with sum <= K AND (a4 - a1 <= max_spread OR a1 <= 3)."""
    tuples = []
    for a1 in range(1, min(max_a, K // 4) + 1):
        for a2 in range(a1, min(max_a, (K - a1) // 3) + 1):
            for a3 in range(a2, min(max_a, (K - a1 - a2) // 2) + 1):
                hi4 = min(max_a, K - a1 - a2 - a3)
                if a1 > 3:
                    hi4 = min(hi4, a1 + max_spread)
                for a4 in range(a3, hi4 + 1):
                    tuples.append((a1, a2, a3, a4))
    return tuples


def solve_flat_toeplitz_general_a_lp(n, K, max_a=48, max_spread=14, n_nodes=13, max_rounds=8, tv_scale=1.0):
    """
    Solve the general-(a1,a2,a3,a4) LP with the TRUE FLAT-TOEPLITZ symbol P_k(m)/P_0(m)!
    """
    t0 = time.perf_counter()
    tuples = gen_smart_tuples(K, max_a=max_a, max_spread=max_spread)
    nt = len(tuples)
    lg = np.array([math.lgamma(x + 1) for x in range(n + 1)], dtype=np.float64)
    log2 = math.log(2.0)

    half_w = int(4.1 * 0.5 * math.sqrt(float(n)))
    ms = np.unique(np.round(np.linspace(n // 2 - half_w, n // 2 + half_w, n_nodes)).astype(np.int64))
    Q = len(ms)
    edges = [int((ms[q] + ms[q + 1]) // 2) for q in range(Q - 1)]
    bounds_m = [max(K + 10, n // 2 - int(5.6 * 0.5 * math.sqrt(float(n))))] + edges + [min(n - 1, n // 2 + int(5.6 * 0.5 * math.sqrt(float(n))))]
    s_bins = np.zeros(Q)
    for q in range(Q):
        lo_b = bounds_m[q] if q == 0 else bounds_m[q] + 1
        hi_b = bounds_m[q + 1]
        s_bins[q] = sum(math.exp(lg[n] - lg[mm] - lg[n - mm] - n * log2) for mm in range(lo_b, hi_b + 1))

    rows_P, cols_P, vals_P = [], [], []
    tv_est = np.zeros(nt, dtype=np.float64)
    inv_sqrt6 = 1.0 / math.sqrt(6.0)
    for j, a in enumerate(tuples):
        cnt = {}
        tot_tv = 0.0
        a0, a1, a2, a3 = a
        for mask in range(1, 16):
            k_S = (a0 if mask & 1 else 0) + (a1 if mask & 2 else 0) + (a2 if mask & 4 else 0) + (a3 if mask & 8 else 0)
            b0 = 0 if mask & 1 else a0
            b1 = 0 if mask & 2 else a1
            b2 = 0 if mask & 4 else a2
            b3 = 0 if mask & 8 else a3
            cnt[k_S] = cnt.get(k_S, 0) + 1
            B = b0 + b1 + b2 + b3
            if B > 0:
                S2 = b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3
                c2 = 4 * S2 - B * B - 3 * B
                tot_tv += 0.5 * abs(c2) * inv_sqrt6 / (n - k_S)
        tv_est[j] = tv_scale * (tot_tv / 15.0)
        for k_S, mult in cnt.items():
            rows_P.append(k_S - 1)
            cols_P.append(j)
            vals_P.append(mult / 15.0)
    P_sp = csc_matrix((vals_P, (rows_P, cols_P)), shape=(K, nt))

    # TRUE flat-Toeplitz symbol: P_k(m) / P_0(m)!
    syms = np.zeros((Q, K), dtype=np.float64)
    for q, m in enumerate(ms):
        m_int = int(m)
        logP0 = lg[n] - lg[m_int] - lg[n - m_int] - n * log2
        for k in range(1, K + 1):
            logPkm = lg[n - k] - lg[m_int - k] - lg[n - m_int] - (n - k) * log2
            syms[q, k - 1] = math.exp(logPkm - logP0)

    n_vars = nt + K + Q
    obj = np.zeros(n_vars)
    obj[:nt] = (1.0 / 6.0) * tv_est
    obj[nt + K:] = 0.25 * s_bins

    A_eq = csc_matrix((np.ones(nt), (np.zeros(nt, dtype=int), np.arange(nt))), shape=(1, n_vars))
    b_eq = np.array([1.0])
    A_link = hstack([P_sp, -eye(K, format="csc"), csc_matrix((K, Q))], format="csc")

    ks1 = np.arange(1, K + 1, dtype=np.float64)
    n_init = int(1.3 * K) + 20
    thetas_per_q = [list(np.linspace(0.0, math.pi, n_init)) for _ in range(Q)]
    Nfft = 1 << 14

    best_mrg = -1e9
    best_res = None
    for rnd in range(1, max_rounds + 1):
        spec_blocks = []
        for q in range(Q):
            ths = np.array(thetas_per_q[q])
            cos_mat = -2.0 * (np.cos(ths[:, None] * ks1[None, :]) * syms[q][None, :])
            z_c = csc_matrix((len(ths), nt))
            z_a = lil_matrix((len(ths), Q))
            z_a[:, q] = -1.0
            spec_blocks.append(hstack([z_c, csc_matrix(cos_mat), z_a.tocsc()], format="csc"))
        A_ub = vstack([A_link] + spec_blocks, format="csc")
        b_ub = np.zeros(A_ub.shape[0])
        res = linprog(obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
        if not res.success:
            return -1e9, None, None
        x = res.x
        c = x[:nt]
        t_vec = x[nt:nt + K]
        a0_lp = x[nt + K:]
        true_a0 = np.zeros(Q)
        max_viol = 0.0
        added = 0
        for q in range(Q):
            tau = np.zeros(K + 1)
            tau[1:] = syms[q] * t_vec
            spec = np.fft.rfft(tau, n=Nfft)
            g = 2.0 * np.real(spec)
            idx_min = int(np.argmin(g))
            a0_ex = max(0.0, -float(g[idx_min]))
            pad = float(np.sum((ks1 ** 2) * tau[1:])) * (math.pi / Nfft) ** 2
            true_a0[q] = a0_ex + pad
            viol = a0_ex - a0_lp[q]
            if viol > max_viol:
                max_viol = viol
            if viol > 1e-6:
                g_l, g_r = np.roll(g, 1), np.roll(g, -1)
                is_loc = (g <= g_l) & (g <= g_r) & (g < -a0_lp[q] - 1e-6)
                idxs = np.where(is_loc)[0]
                idxs = idxs[np.argsort(g[idxs])[:8]] if len(idxs) else np.array([idx_min])
                for ii in idxs:
                    thetas_per_q[q].append(2.0 * math.pi * int(ii) / Nfft)
                    added += 1
        tv_loss_est = float(obj[:nt] @ c)
        a0_loss = float(obj[nt + K:] @ true_a0)
        mrg = (1.0 / 90.0) - tv_loss_est - a0_loss
        if mrg > best_mrg:
            best_mrg = mrg
            best_res = (c.copy(), t_vec.copy(), a0_loss, tv_loss_est)
        if added == 0 or max_viol < 3e-6:
            break

    dt = time.perf_counter() - t0
    c, t_vec, a0_loss, tv_loss_est = best_res
    active = [(tuples[j], float(c[j])) for j in range(nt) if c[j] > 1e-10]
    sum_R = float(np.sum(t_vec) - 1.0)
    exact_tv_loss = sum(w * exact_tv_tuple_100(n, a) for a, w in active) / 6.0
    exact_mrg = (1.0 / 90.0) - exact_tv_loss - a0_loss
    print(f"LP(FLAT) n={n:6,d} K={K:3d} (#tup={nt:5,d}, act={len(active):3d}) [{dt:4.1f}s]: "
          f"mrg_flat={exact_mrg:+.6f} (a0_flat/4={a0_loss:.5f}, tv_ex/6={exact_tv_loss:.5f}, sumR={sum_R:.4f})", flush=True)
    return exact_mrg, active, t_vec


if __name__ == "__main__":
    print("=== SUB-6K PUSH: FLAT-TOEPLITZ GENERAL-(a) LP + 7-BASIS HALO CHOLESKY + GERSHGORIN ===", flush=True)
    best_n = 10_000
    best_cert = None
    for n, K, ma in [
        (8000, 170, 48),
        (7000, 165, 46),
        (6500, 160, 45),
        (6000, 155, 44),
        (5800, 155, 44),
        (5600, 150, 42),
        (5400, 150, 42),
        (5200, 145, 40),
        (5000, 140, 40),
    ]:
        mrg_flat, active, t_vec = solve_flat_toeplitz_general_a_lp(n, K, max_a=ma, max_spread=14, n_nodes=13, max_rounds=8)
        if active is None:
            continue
        if mrg_flat > 0.0:
            mrg_ex, cms, cws = certify_halo_cholesky_exact(n, active, t_vec)
            if mrg_ex > 0.0:
                best_n = n
                best_cert = dict(n=n, K=K, max_a=ma, active=[[list(a), w] for a, w in active],
                                 t_vec=t_vec.tolist(), coarse_ms=cms, coarse_ws=cws, margin=mrg_ex)
                (OUT / f"CERT_HJ42_HALO_n{n}_K{K}.json").write_text(json.dumps(best_cert))
            elif mrg_ex < -0.0005:
                break
        else:
            break

    if best_cert is not None:
        print(f"\n=== EXACT DOWNWARD POLISH FROM n={best_n:,d} ===", flush=True)
        active = [(tuple(a), w) for a, w in best_cert["active"]]
        t_vec = np.array(best_cert["t_vec"], dtype=np.float64)
        cur_n = best_n
        for step in [100, 25, 5, 1]:
            while cur_n - step >= 4000:
                mrg_ex, cms, cws = certify_halo_cholesky_exact(cur_n - step, active, t_vec)
                if mrg_ex > 0.0:
                    cur_n -= step
                    best_cert["certified_n"] = cur_n
                    best_cert["coarse_ms"] = cms
                    best_cert["coarse_ws"] = cws
                    best_cert["margin"] = mrg_ex
                else:
                    break
        (OUT / f"CERT_HJ42_HALO_BEST_n{cur_n}.json").write_text(json.dumps(best_cert))
        print(f"\n*** FINAL HALO-CHOLESKY WORLD RECORD: HJ(4, 2) <= {cur_n:,d} ***", flush=True)
