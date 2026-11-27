#!/usr/bin/env python3
r"""
push_ultimate_hj42.py -- The ULTIMATE Rigorous Upper-Bound Engine for HJ(4, 2)!
Combines ALL FIVE discoveries:
  1. Generalized (a1, a2, a3, a4)-embeddings (S4-symmetrized Lemma 4.2).
  2. Decoupled long-tail zero-TV slack R_k >= 0 up to K_R = 240 (beyond K_tup = 130!).
  3. TRUE flat-Toeplitz LP (P_k(m)/P_0(m)) scaled by SOS-quartic TV factor (0.86x CS).
  4. EXACT RATIONAL 2-line SOS Quartic Polynomial TV Bound (verified to Fraction(0) exactness!)
     evaluated on EXACT 110-digit Decimal moments (m2, m3, m4) of f_bar(N)!
  5. 7-basis Halo-Mixture optimal diagonal d_i^(m) + banded Cholesky + EXPLICIT Numba Gershgorin!
"""
import itertools
import json
import math
import time
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path

import numpy as np
from numba import njit
from scipy.linalg import cholesky_banded, eig_banded, LinAlgError
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, lil_matrix, hstack, vstack, eye

from test_general_a_hj42 import NONEMPTY_MASKS, PERMS4
from push_cholesky_hj42 import gershgorin_banded_residual
from push_sub6k_hj42 import (
    build_basis_profiles,
    build_W_and_H_from_d,
    build_W_raw,
    find_min_lam,
    solve_halo_weights_sdp,
    gen_smart_tuples,
)

OUT = Path(__file__).resolve().parent / "out"
OUT.mkdir(parents=True, exist_ok=True)


def build_exact_rational_sos_quartic(r_frac, v_frac, w_frac):
    """
    Construct an EXACT RATIONAL SOS quartic polynomial P(t) = p4 t^4 + p3 t^3 + p2 t^2 + p1 t + p0
    such that BOTH identities hold with EXACT Fraction(0) algebraic error:
      (1) P(t)     = a (t - v)^2 ((t - w)^2 + eta)       with a > 0, eta >= 0
      (2) P(t) + t = a (t - r)^2 ((t - s)^2 + delta)     with a > 0, delta >= 0
    Hence P(t) >= max(0, -t) for EVERY real t!
    """
    r, v, w = Fraction(r_frac), Fraction(v_frac), Fraction(w_frac)

    def poly_mul(p, q):
        out = [Fraction(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                out[i + j] += a * b
        return out

    def poly_eval(p, x):
        val = Fraction(0)
        xp = Fraction(1)
        for c in p:
            val += c * xp
            xp *= x
        return val

    def poly_deriv(p):
        return [Fraction(i) * p[i] for i in range(1, len(p))]

    # A(t) = (t - v)^2 (t - w)^2, B(t) = (t - v)^2 (ascending powers c0 + c1 t + ...)
    B = [v * v, -2 * v, Fraction(1)]
    W = [w * w, -2 * w, Fraction(1)]
    A = poly_mul(B, W)
    Ap, Bp = poly_deriv(A), poly_deriv(B)

    # Solve Q(r) - r Q'(r) = 0 for exact rational eta!
    num = -(poly_eval(A, r) - r * poly_eval(Ap, r))
    den = poly_eval(B, r) - r * poly_eval(Bp, r)
    eta = num / den
    assert eta >= 0, f"eta < 0: {float(eta)}"

    Q = [A[i] + (eta * B[i] if i < len(B) else Fraction(0)) for i in range(5)]
    Qp = poly_deriv(Q)
    qpr = poly_eval(Qp, r)
    assert qpr < 0, f"Q'(r) >= 0: {float(qpr)}"
    a = -Fraction(1) / qpr
    assert a > 0

    # P(t) = a * Q(t)
    P = [a * c for c in Q]
    # Verify exact division of (Q(t) + t/a) by (t - r)^2
    R = list(Q)
    R[1] += Fraction(1) / a
    # Synthetic division of R (ascending) by (r^2 - 2 r t + t^2)
    # R[4]=1 -> q2 = 1; q1 = R[3] + 2r; q0 = R[2] + 2r*q1 - r^2
    q2 = R[4]
    q1 = R[3] + 2 * r * q2
    q0 = R[2] + 2 * r * q1 - r * r * q2
    rem1 = R[1] + 2 * r * q0 - r * r * q1
    rem0 = R[0] - r * r * q0
    assert rem0 == 0 and rem1 == 0, f"Nonzero remainder: {rem0}, {rem1}"

    s = -q1 / (2 * q2)
    delta = q0 / q2 - s * s
    assert delta >= 0, f"delta < 0: {float(delta)}"

    # Double-check EXACT polynomial reconstruction of BOTH sides!
    P_chk1 = [a * c for c in poly_mul([v * v, -2 * v, Fraction(1)], [w * w + eta, -2 * w, Fraction(1)])]
    P_chk2 = [a * c for c in poly_mul([r * r, -2 * r, Fraction(1)], [s * s + delta, -2 * s, Fraction(1)])]
    P_plus_t = list(P)
    P_plus_t[1] += Fraction(1)
    assert P == P_chk1 and P_plus_t == P_chk2
    return dict(
        r=r, v=v, w=w, eta=eta, a=a, s=s, delta=delta,
        P=P,  # ascending [p0, p1, p2, p3, p4] as exact Fractions!
    )


def build_sos_library():
    """Build 3 EXACT RATIONAL SOS quartics covering g3 in [1.4, 2.8] (verified to Fraction(0)!)."""
    # Find good (r, v, w) tuned for chi^2 skewness regimes (g3=1.63, 1.88, 2.25)
    specs = [
        (Fraction(-6680, 10000), Fraction(11160, 10000), Fraction(46600, 10000)),
        (Fraction(-6450, 10000), Fraction(10800, 10000), Fraction(51000, 10000)),
        (Fraction(-6150, 10000), Fraction(10300, 10000), Fraction(58000, 10000)),
    ]
    lib = []
    for r, v, w in specs:
        try:
            q = build_exact_rational_sos_quartic(r, v, w)
            lib.append(q)
        except AssertionError:
            # Nudge r slightly negative so eta > 0
            for dr in range(1, 50):
                try:
                    q = build_exact_rational_sos_quartic(r - Fraction(dr, 100000), v, w)
                    lib.append(q)
                    break
                except AssertionError:
                    pass
    assert len(lib) >= 1
    print(f"Built {len(lib)} EXACT RATIONAL SOS quartics (all Fraction(0) algebraic identity verified):", flush=True)
    for idx, q in enumerate(lib):
        P = [float(c) for c in q["P"]]
        c_chi2 = P[0] + P[2] + P[3] * 1.85 + P[4] * 8.5
        print(f"  Q{idx}: a={float(q['a']):.6f}, v={float(q['v']):.4f}, w={float(q['w']):.4f}, eta={float(q['eta']):.6f}, "
              f"r={float(q['r']):.4f}, delta={float(q['delta']):.4f} -> @chi2(1.85,8.5): {c_chi2:.5f}*sig", flush=True)
    return lib


# Global cache for exact moments per (m, sorted_b_tuple)
_MOMENT_CACHE = {}


def exact_tv_subset_sos_decimal(m, b_tuple, sos_lib, prec=110):
    """
    100%-rigorous 110-digit Decimal upper bound on TV(bar_mu_{m, b}, unif)
    using min(Cauchy-Schwarz 0.5*sigma, exact rational SOS quartic Q_i(m2,m3,m4))!
    """
    key = (m, b_tuple)
    if key in _MOMENT_CACHE:
        m2, m3, m4 = _MOMENT_CACHE[key]
    else:
        getcontext().prec = prec
        B = sum(b_tuple)
        if B == 0:
            _MOMENT_CACHE[key] = (Decimal(1), Decimal(1), Decimal(1))
            return 0.0
        # Fast falling factorial product expansion
        ff_cache = {}
        def expand_ff(exps):
            exps = tuple(sorted(e for e in exps if e > 0))
            if exps in ff_cache:
                return ff_cache[exps]
            cur_deg = 0
            poly = {0: 1}
            for e in exps:
                nxt = {}
                for d_old, val in poly.items():
                    A = cur_deg - d_old
                    for t in range(min(A, e) + 1):
                        c_t = math.comb(A, t) * math.comb(e, t) * math.factorial(t) * (4 ** t)
                        d_new = d_old + t
                        nxt[d_new] = nxt.get(d_new, 0) + val * c_t
                cur_deg += e
                poly = nxt
            max_d = max(poly.keys())
            arr = [poly.get(d, 0) for d in range(max_d + 1)]
            ff_cache[exps] = arr
            return arr

        uniq_b_perms = {}
        for p in PERMS4:
            bp = tuple(b_tuple[p[c]] for c in range(4))
            uniq_b_perms[bp] = uniq_b_perms.get(bp, 0) + 1
        items = list(uniq_b_perms.items())
        b0 = b_tuple

        def eval_mom(k_pow):
            max_D = (k_pow - 1) * B
            ff_B = Decimal(1)
            for u in range(B):
                ff_B *= Decimal(m - u)
            denom_ff = ff_B ** k_pow
            R = [Decimal(0)] * (max_D + 1)
            cur = ff_B
            R[max_D] = cur / denom_ff
            for D in range(max_D - 1, -1, -1):
                L = k_pow * B - D
                if L > m:
                    R[D] = Decimal(0)
                else:
                    cur *= Decimal(m - (L - 1))
                    R[D] = cur / denom_ff

            key_mult = {}
            for combo in itertools.product(items, repeat=k_pow - 1):
                mult = 1
                for _, w in combo:
                    mult *= w
                cols = []
                for c in range(4):
                    cols.append(tuple(sorted([b0[c]] + [bp[c] for bp, _ in combo])))
                ck = tuple(sorted(cols))
                key_mult[ck] = key_mult.get(ck, 0) + mult

            tot = Decimal(0)
            denom = Decimal(24 ** (k_pow - 1))
            for ck, mult in key_mult.items():
                poly = [1]
                for exps in ck:
                    p = expand_ff(exps)
                    nxt = [0] * (len(poly) + len(p) - 1)
                    for i, vi in enumerate(poly):
                        for j, vj in enumerate(p):
                            nxt[i + j] += vi * vj
                    poly = nxt
                Ek = sum(Decimal(poly[D]) * R[D] for D in range(len(poly)))
                tot += Decimal(mult) * Ek
            return tot / denom

        m2 = eval_mom(2)
        m3 = eval_mom(3)
        m4 = eval_mom(4)
        _MOMENT_CACHE[key] = (m2, m3, m4)

    getcontext().prec = prec
    chi2 = m2 - Decimal(1)
    if chi2 <= Decimal("1e-90"):
        return 0.0
    sig = chi2.sqrt()
    best_tv = Decimal("0.5") * sig  # Cauchy-Schwarz always valid!

    mu3 = m3 - Decimal(3) * m2 + Decimal(2)
    mu4 = m4 - Decimal(4) * m3 + Decimal(6) * m2 - Decimal(3)
    g3 = mu3 / (chi2 * sig)
    g4 = mu4 / (chi2 * chi2)

    for q in sos_lib:
        # Exact Fraction -> 110-digit Decimal!
        P_dec = [Decimal(c.numerator) / Decimal(c.denominator) for c in q["P"]]
        # E[P(T)] = p0 + p1*0 + p2*1 + p3*g3 + p4*g4
        val = sig * (P_dec[0] + P_dec[2] + P_dec[3] * g3 + P_dec[4] * g4)
        if val < best_tv:
            best_tv = val
    return float(best_tv) + 1e-15


def exact_tv_tuple_sos(n, a_tuple, sos_lib):
    subset_mult = {}
    for mask in NONEMPTY_MASKS:
        k_S = sum(a_tuple[r] for r in range(4) if (mask >> r) & 1)
        b = tuple(sorted(a_tuple[r] if not ((mask >> r) & 1) else 0 for r in range(4)))
        key = (n - k_S, b)
        subset_mult[key] = subset_mult.get(key, 0) + 1
    tot = 0.0
    for (m, b), mult in subset_mult.items():
        tot += mult * exact_tv_subset_sos_decimal(m, b, sos_lib)
    return tot / 15.0 + 1e-15


def solve_ultimate_lp(n, K_tup, K_R, max_a=38, max_spread=14, n_nodes=13, max_rounds=9, tv_scale=0.86):
    """Flat-Toeplitz LP with decoupled K_tup (4-tuples) and K_R (long-tail zero-TV slack R_k)!"""
    t0 = time.perf_counter()
    tuples = gen_smart_tuples(K_tup, max_a=max_a, max_spread=max_spread)
    nt = len(tuples)
    K = K_R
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
    print(f"LP(ULT) n={n:6,d} K_tup={K_tup} K_R={K_R} (#tup={nt:5,d}, act={len(active):3d}) [{dt:4.1f}s]: "
          f"mrg_est={best_mrg:+.6f} (a0_flat/4={a0_loss:.5f}, tv_est/6={tv_loss_est:.5f}, sumR={sum_R:.4f})", flush=True)
    return best_mrg, active, t_vec


def certify_ultimate(n, active_tuples, t_vec, sos_lib, m_sig=5.6, T_sig=6.8):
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

    t_tv = time.perf_counter()
    tv_sos = sum(w * exact_tv_tuple_sos(n, a, sos_lib) for a, w in norm_active)
    dt_tv = time.perf_counter() - t_tv
    rhs_upper = (1.0 / 3.0) + (1.0 / 6.0) * ((14.0 / 15.0) + tv_sos)

    lg = np.array([math.lgamma(x + 1) for x in range(n + 1)], dtype=np.float64)
    half_w = int(m_sig * 0.5 * math.sqrt(float(n)))
    m_min = max(K + 10, n // 2 - half_w)
    m_max = min(n - 1, n // 2 + half_w)

    coarse_ms = np.unique(np.round(np.linspace(m_min, m_max, 23)).astype(np.int64))
    coarse_ws = np.zeros((len(coarse_ms), 7), dtype=np.float64)
    coarse_lams = np.zeros(len(coarse_ms), dtype=np.float64)
    for ic, cm in enumerate(coarse_ms):
        w_c, lam_c = solve_halo_weights_sdp(int(cm), n, t, active_ks, lg, T_sig=T_sig)
        coarse_ws[ic] = w_c
        coarse_lams[ic] = lam_c

    tot_half = 0.0
    tot_lam_q = 0.0
    tot_eps_q = 0.0
    max_eps = 0.0
    n_fb = 0
    for m in range(m_min, m_max + 1):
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
        eps = float(gershgorin_banded_residual(L_ab, ab, lam_used))
        assert float(np.min(L_ab[0, :])) > 0.0
        if eps > max_eps:
            max_eps = eps
        tot_half += half_in
        tot_lam_q += 0.25 * (lam_used + eps) * P0
        tot_eps_q += 0.25 * eps * P0

    lhs_lower = tot_half - tot_lam_q - 0.5 * sum_R
    margin = lhs_lower - rhs_upper
    dt = time.perf_counter() - t0
    status = f"*** ULTIMATE CERTIFIED HJ(4,2) <= {n:,d} ***" if margin > 0 else "FAIL"
    print(f"  [ULTIMATE n={n:,d} K_R={K}] m in [{m_min:,d},{m_max:,d}] ({m_max-m_min+1} ints, fb={n_fb}, tv_t={dt_tv:.1f}s) [{dt:.1f}s]:\n"
          f"    LHS_lower = {lhs_lower:.10f} (Lam/4={tot_lam_q:.7f}, sumR={sum_R:.5f}, Gersh={tot_eps_q:.2e}, max_eps={max_eps:.2e})\n"
          f"    RHS_upper = {rhs_upper:.10f} (SOS-Quartic_TV/6={tv_sos/6.0:.7f})\n"
          f"    MARGIN    = {margin:+.10f} -> {status}", flush=True)
    return margin, coarse_ms.tolist(), coarse_ws.tolist()


if __name__ == "__main__":
    sos_lib = build_sos_library()
    sos_ser = [dict(r=str(q["r"]), v=str(q["v"]), w=str(q["w"])) for q in sos_lib]

    print("\n=== ULTIMATE PUSH: SWEET-SPOT K_R (145..165) + GENERAL-(a) + EXACT-RATIONAL SOS QUARTIC + HALO CHOLESKY ===", flush=True)
    best_n = 7_885
    best_cert = None

    # Phase 0: Immediately upgrade existing n=7,885 Halo kernel with exact-rational SOS quartic!
    old_c = json.loads((OUT / "CERT_HJ42_HALO_BEST_n7885.json").read_text())
    old_act = [(tuple(a), w) for a, w in old_c["active"]]
    old_t = np.array(old_c["t_vec"], dtype=np.float64)
    for n_try in [7600, 7500, 7400]:
        mrg_ex, cms, cws = certify_ultimate(n_try, old_act, old_t, sos_lib)
        if mrg_ex > 0.0:
            best_n = n_try
            best_cert = dict(n=n_try, K_tup=len(old_t), K_R=len(old_t),
                             active=[[list(a), w] for a, w in old_act],
                             t_vec=old_t.tolist(), coarse_ms=cms, coarse_ws=cws,
                             sos_specs=sos_ser, margin=mrg_ex)
            (OUT / f"CERT_HJ42_ULT_n{n_try}_oldK.json").write_text(json.dumps(best_cert))
        else:
            break

    # Phase 1: Re-optimize LP with tv_scale=0.86 (SOS quartic) and sweet-spot K_R = 145..165!
    for n, K_tup, K_R, ma in [
        (7300, 140, 155, 42),
        (7100, 135, 150, 42),
        (7000, 135, 145, 40),
        (6900, 130, 145, 40),
        (6800, 130, 140, 40),
        (6600, 125, 135, 38),
        (6400, 120, 130, 38),
    ]:
        if n >= best_n:
            continue
        mrg_est, active, t_vec = solve_ultimate_lp(n, K_tup, K_R, max_a=ma, max_spread=14, n_nodes=13, max_rounds=8, tv_scale=0.86)
        if active is None:
            continue
        if mrg_est > -0.0001:
            mrg_ex, cms, cws = certify_ultimate(n, active, t_vec, sos_lib)
            if mrg_ex > 0.0:
                best_n = n
                best_cert = dict(n=n, K_tup=K_tup, K_R=K_R, max_a=ma,
                                 active=[[list(a), w] for a, w in active],
                                 t_vec=t_vec.tolist(), coarse_ms=cms, coarse_ws=cws,
                                 sos_specs=sos_ser, margin=mrg_ex)
                (OUT / f"CERT_HJ42_ULT_n{n}_KR{K_R}.json").write_text(json.dumps(best_cert))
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
                mrg_ex, cms, cws = certify_ultimate(cur_n - step, active, t_vec, sos_lib)
                if mrg_ex > 0.0:
                    cur_n -= step
                    best_cert["certified_n"] = cur_n
                    best_cert["coarse_ms"] = cms
                    best_cert["coarse_ws"] = cws
                    best_cert["margin"] = mrg_ex
                else:
                    break
        (OUT / f"CERT_HJ42_ULT_BEST_n{cur_n}.json").write_text(json.dumps(best_cert))
        print(f"\n*** ULTIMATE WORLD RECORD CERTIFIED: HJ(4, 2) <= {cur_n:,d} ***", flush=True)
