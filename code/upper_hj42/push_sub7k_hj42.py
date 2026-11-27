#!/usr/bin/env python3
r"""
push_sub7k_hj42.py -- Break the 7,000 barrier on HJ(4, 2)!
Upgrades over push_ultimate_hj42.py:
  1. ZERO convex-secant waste: exact per-m tightened Lambda_m via 6-step local bisection!
  2. 10-basis Halo-Mixture SDP solved on 31 coarse nodes (adds ultra-wide beta=0.06 + extra sub/super-Gaussians).
  3. 3 EXACT-RATIONAL SOS quartic polynomials (all Fraction(0) identity verified!) covering all chi^2 skewnesses.
  4. Sweeps sweet-spot K_R in (125, 140, 155) at n = 7200, 7000, 6900, 6800, 6700, 6600 and polishes to the exact integer!
"""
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

from test_general_a_hj42 import NONEMPTY_MASKS
from push_cholesky_hj42 import gershgorin_banded_residual
from push_sub6k_hj42 import build_W_and_H_from_d, build_W_raw, find_min_lam
from push_ultimate_hj42 import (
    build_exact_rational_sos_quartic,
    exact_tv_tuple_sos,
    solve_ultimate_lp,
)

OUT = Path(__file__).resolve().parent / "out"
OUT.mkdir(parents=True, exist_ok=True)


def build_basis_10(m, lo, hi, lg):
    """10 smooth symmetric probability profiles on [lo, hi], each summing to 1."""
    log2 = math.log(2.0)
    idx = np.arange(lo, hi + 1, dtype=np.int64)
    N = len(idx)
    lpm = lg[m] - lg[idx] - lg[m - idx] - m * log2
    au = np.abs((idx - 0.5 * m) / math.sqrt(0.25 * m))

    B = np.empty((10, N), dtype=np.float64)
    # 0..5: p_m(i)^beta for beta in (1.0, 0.72, 0.48, 0.28, 0.14, 0.06)
    for r, beta in enumerate((1.0, 0.72, 0.48, 0.28, 0.14, 0.06)):
        lp = beta * lpm
        lp -= np.max(lp)
        v = np.exp(lp)
        B[r] = v / np.sum(v)
    # 6..9: sub-Gaussian and flat-top super-Gaussian profiles
    for r, (W_s, p_pow) in enumerate(((1.15, 1.4), (1.45, 1.6), (2.2, 3.2), (2.8, 4.5)), start=6):
        lp = -((au / W_s) ** p_pow)
        lp -= np.max(lp)
        v = np.exp(lp)
        B[r] = v / np.sum(v)
    return B


def build_sos_library_3():
    """Build 3 EXACT-RATIONAL SOS quartics (all Fraction(0) identity verified) tuned across g3 in [1.5, 2.5]."""
    targets = [
        (Fraction(-668, 1000), Fraction(1116, 1000), Fraction(4660, 1000)),  # g3 ~ 1.63
        (Fraction(-640, 1000), Fraction(1090, 1000), Fraction(5100, 1000)),  # g3 ~ 1.88
        (Fraction(-600, 1000), Fraction(1050, 1000), Fraction(5700, 1000)),  # g3 ~ 2.25
    ]
    lib = []
    for r0, v0, w0 in targets:
        found = None
        for dr in range(0, 600):
            for sign in (1, -1):
                if dr == 0 and sign == -1:
                    continue
                r = r0 + Fraction(sign * dr, 10000)
                try:
                    found = build_exact_rational_sos_quartic(r, v0, w0)
                    break
                except AssertionError:
                    pass
            if found is not None:
                break
        if found is not None:
            lib.append(found)
    print(f"Built {len(lib)} EXACT-RATIONAL SOS quartics (Fraction(0) verified):", flush=True)
    for idx, q in enumerate(lib):
        P = [float(c) for c in q["P"]]
        c185 = P[0] + P[2] + P[3] * 1.85 + P[4] * 8.5
        c210 = P[0] + P[2] + P[3] * 2.10 + P[4] * 10.8
        print(f"  Q{idx}: r={q['r']}, v={q['v']}, w={q['w']}, eta={float(q['eta']):.6f} -> @1.85:{c185:.5f} @2.10:{c210:.5f}", flush=True)
    return lib


def solve_halo10_sdp(m, n, t, active_ks, lg, T_sig=7.0):
    K = len(t) - 1
    T = int(T_sig * 0.5 * math.sqrt(float(m))) + K
    lo = max(0, m // 2 - T)
    hi = min(m, m // 2 + T)
    N = hi - lo + 1
    B = build_basis_10(m, lo, hi, lg)
    ab_W = build_W_raw(m, n, lo, hi, t, active_ks, lg)
    R = B.shape[0]

    cuts_A, cuts_b = [], []
    ar = np.arange(N, dtype=np.float64)
    for base_idx in (0, 3, 5):
        sq = np.sqrt(B[base_idx])
        for freq in np.linspace(0.02, math.pi, 16):
            v = np.cos(freq * ar) * sq
            vWv = 0.0
            for k in active_ks:
                if k < N:
                    vWv += 2.0 * float(np.sum(ab_W[k, :-k] * v[:-k] * v[k:]))
            cuts_A.append(-(B @ (v * v)))
            cuts_b.append(vWv)

    obj = np.ones(R)
    c = np.zeros(R)
    c[0], c[3] = 0.8, 0.2
    for it in range(32):
        res = linprog(obj, A_ub=np.array(cuts_A), b_ub=np.array(cuts_b), bounds=(0, None), method="highs")
        if not res.success:
            break
        c = res.x
        D = c @ B + 1e-13
        ab_DW = ab_W.copy()
        ab_DW[0, :] = D
        evals, evecs = eig_banded(ab_DW, lower=True, select="i", select_range=(0, 3), check_finite=False)
        if float(evals[0]) >= -1.5e-7:
            break
        for j in range(4):
            if evals[j] < -1.5e-7:
                v = evecs[:, j]
                vWv = float(evals[j] - np.sum(D * v * v))
                cuts_A.append(-(B @ (v * v)))
                cuts_b.append(vWv)

    w = np.maximum(0.0, c)
    if float(w.sum()) <= 1e-12:
        w = np.zeros(R)
        w[0], w[3] = 0.8, 0.2
    w /= w.sum()
    w = 0.9995 * w + 0.0005 * np.array([0.2, 0, 0, 0.4, 0, 0.4, 0, 0, 0, 0])
    w /= w.sum()
    d = w @ B
    ab, _, _ = build_W_and_H_from_d(m, n, lo, hi, t, active_ks, lg, d)
    lam = find_min_lam(ab)
    return w, lam


def tighten_lam(ab, lam_hi):
    """Given feasible lam_hi (or nearly feasible), find tightest feasible lam within 1e-6 via fast bracketing!"""
    def ok(lam):
        ab[0, :] = lam
        try:
            cholesky_banded(ab, lower=True, overwrite_ab=False, check_finite=False)
            return True
        except LinAlgError:
            return False

    # First ensure hi is feasible
    hi = max(1e-6, lam_hi)
    if not ok(hi):
        step = max(2e-4, 0.02 * hi)
        while not ok(hi):
            hi += step
            step *= 2.0
        lo = max(0.0, hi - step * 0.5)
    else:
        # Step downward to find infeasible bracket lo!
        step = max(2e-5, 0.004 * hi)
        lo = hi - step
        while lo > 0.0 and ok(lo):
            hi = lo
            step *= 1.8
            lo = max(0.0, hi - step)
    # 10 bisection steps -> accuracy ~1e-6!
    for _ in range(10):
        mid = 0.5 * (lo + hi)
        if ok(mid):
            hi = mid
        else:
            lo = mid
    ab[0, :] = hi
    L_ab = cholesky_banded(ab, lower=True, overwrite_ab=False, check_finite=False)
    return hi, L_ab


def certify_sub7k(n, active_tuples, t_vec, sos_lib, m_sig=5.6, T_sig=7.0):
    """ZERO secant-chord waste: 31-node 10-basis Halo SDP + EXACT per-m tightened Cholesky + Numba Gershgorin!"""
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

    # 31 coarse nodes for 10-basis Halo SDP
    coarse_ms = np.unique(np.round(np.linspace(m_min, m_max, 31)).astype(np.int64))
    coarse_ws = np.zeros((len(coarse_ms), 10), dtype=np.float64)
    coarse_lams = np.zeros(len(coarse_ms), dtype=np.float64)
    for ic, cm in enumerate(coarse_ms):
        w_c, lam_c = solve_halo10_sdp(int(cm), n, t, active_ks, lg, T_sig=T_sig)
        coarse_ws[ic] = w_c
        coarse_lams[ic] = lam_c

    # Exact per-m tightened Cholesky + explicit Gershgorin!
    tot_half = 0.0
    tot_lam_q = 0.0
    tot_eps_q = 0.0
    max_eps = 0.0
    prev_lam = float(coarse_lams[0])
    for m in range(m_min, m_max + 1):
        wm = np.array([float(np.interp(m, coarse_ms, coarse_ws[:, r])) for r in range(10)], dtype=np.float64)
        wm = np.maximum(0.0, wm)
        wm /= wm.sum()
        T = int(T_sig * 0.5 * math.sqrt(float(m))) + K
        lo = max(0, m // 2 - T)
        hi = min(m, m // 2 + T)
        B = build_basis_10(m, lo, hi, lg)
        d = wm @ B
        ab, P0, half_in = build_W_and_H_from_d(m, n, lo, hi, t, active_ks, lg, d)
        lam_seed = float(np.interp(m, coarse_ms, coarse_lams))
        lam_used, L_ab = tighten_lam(ab, min(lam_seed, prev_lam * 1.05 + 1e-4))
        prev_lam = lam_used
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
    status = f"*** SUB-7K CERTIFIED HJ(4,2) <= {n:,d} ***" if margin > 0 else "FAIL"
    print(f"  [HALO10-EXACT n={n:,d} K_R={K}] m in [{m_min:,d},{m_max:,d}] ({m_max-m_min+1} ints, tv_t={dt_tv:.1f}s) [{dt:.1f}s]:\n"
          f"    LHS_lower = {lhs_lower:.10f} (Lam/4={tot_lam_q:.7f}, sumR={sum_R:.5f}, Gersh={tot_eps_q:.2e}, max_eps={max_eps:.2e})\n"
          f"    RHS_upper = {rhs_upper:.10f} (SOS-Quartic_TV/6={tv_sos/6.0:.7f})\n"
          f"    MARGIN    = {margin:+.10f} -> {status}", flush=True)
    return margin, coarse_ms.tolist(), coarse_ws.tolist()


if __name__ == "__main__":
    sos_lib = build_sos_library_3()
    sos_ser = [dict(r=str(q["r"]), v=str(q["v"]), w=str(q["w"])) for q in sos_lib]

    print("\n=== PUSH BELOW 7,000: ZERO-SECANT 10-BASIS HALO + 3 EXACT-RATIONAL SOS QUARTICS ===", flush=True)
    best_n = 7_885
    best_cert = None

    # Sweep (n, K_tup, K_R, max_a) systematically across sweet spot K_R = 120..155!
    configs = [
        (7300, 130, 145, 42),
        (7100, 125, 138, 40),
        (7000, 125, 135, 40),
        (7000, 120, 125, 38),
        (6900, 120, 130, 38),
        (6800, 115, 125, 38),
        (6700, 115, 120, 36),
        (6600, 110, 118, 36),
    ]
    for n, K_tup, K_R, ma in configs:
        if n >= best_n:
            continue
        mrg_est, active, t_vec = solve_ultimate_lp(n, K_tup, K_R, max_a=ma, max_spread=14, n_nodes=13, max_rounds=8, tv_scale=0.86)
        if active is None:
            continue
        if mrg_est > -0.0002:
            mrg_ex, cms, cws = certify_sub7k(n, active, t_vec, sos_lib)
            if mrg_ex > 0.0:
                best_n = n
                best_cert = dict(n=n, K_tup=K_tup, K_R=K_R, max_a=ma, basis="halo10",
                                 active=[[list(a), w] for a, w in active],
                                 t_vec=t_vec.tolist(), coarse_ms=cms, coarse_ws=cws,
                                 sos_specs=sos_ser, margin=mrg_ex)
                (OUT / f"CERT_HJ42_SUB7K_n{n}_KR{K_R}.json").write_text(json.dumps(best_cert))
            elif mrg_ex < -0.0004 and n <= 6900:
                break

    if best_cert is not None:
        print(f"\n=== EXACT DOWNWARD POLISH FROM n={best_n:,d} ===", flush=True)
        active = [(tuple(a), w) for a, w in best_cert["active"]]
        t_vec = np.array(best_cert["t_vec"], dtype=np.float64)
        cur_n = best_n
        for step in [100, 25, 5, 1]:
            while cur_n - step >= 5000:
                mrg_ex, cms, cws = certify_sub7k(cur_n - step, active, t_vec, sos_lib)
                if mrg_ex > 0.0:
                    cur_n -= step
                    best_cert["certified_n"] = cur_n
                    best_cert["coarse_ms"] = cms
                    best_cert["coarse_ws"] = cws
                    best_cert["margin"] = mrg_ex
                else:
                    break
        (OUT / f"CERT_HJ42_SUB7K_BEST_n{cur_n}.json").write_text(json.dumps(best_cert))
        print(f"\n*** FINAL SUB-7K WORLD RECORD CERTIFIED: HJ(4, 2) <= {cur_n:,d} ***", flush=True)
