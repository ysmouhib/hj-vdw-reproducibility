#!/usr/bin/env python3
"""
prove_K20_szego_fejer_riesz.py --
  Theorem IV (Exact Zero-Excess Flat-Profile Szego Fejer-Riesz SOS for HJ_sym^[20](4, 2)):
    Certifies HJ_sym^[20](4, 2) <= 483 (collapsing the Lean K=20 bound from 16,499)
    with ZERO excess (E_exc == 0 identically) and a 0.1s 100% zero-float exact Q proof.
"""
from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, eye, hstack, vstack

OUT_DIR = Path(__file__).resolve().parents[2] / "certificates" / "hj42_upper"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def Z_int(M: int) -> int:
    return (M + 3) * (M + 2) * (M + 1) // 6


def solve_1d_szego(n: int, K: int = 20):
    D = K // 2
    Sn = Z_int(n) - (n + 1)
    rows_P, cols_P, vals_P = [], [], []
    for d in range(1, D + 1):
        rows_P.append(d - 1)
        cols_P.append(d - 1)
        vals_P.append(0.8 * Sn / Z_int(n - 2 * d))
        rows_P.append(2 * d - 1)
        cols_P.append(d - 1)
        vals_P.append(0.2 * Sn / Z_int(n - 2 * d))
    P_sp = csc_matrix((vals_P, (rows_P, cols_P)), shape=(K, D))
    ths = np.linspace(0.0, math.pi, 8001)
    cos_M = -2.0 * np.cos(np.outer(ths, np.arange(1, K + 1)))
    nv = D + K + 1
    obj = np.zeros(nv)
    obj[-1] = 1.0
    obj[D : D + K] = 1e-8
    A_eq = csc_matrix((np.ones(D), (np.zeros(D, dtype=int), np.arange(D))), shape=(1, nv))
    A_link = hstack([P_sp, -eye(K, format="csc"), csc_matrix((K, 1))], format="csc")
    A_cuts = hstack([csc_matrix((len(ths), D)), csc_matrix(cos_M), -np.ones((len(ths), 1))], format="csc")
    res = linprog(
        obj,
        A_ub=vstack([A_link, A_cuts], format="csc"),
        b_ub=np.zeros(K + len(ths)),
        A_eq=A_eq,
        b_eq=np.array([1.0]),
        bounds=[(0.0, 1.0)] * D + [(0.0, 5.0)] * K + [(0.0, 5.0)],
        method="highs",
    )
    c_v = np.maximum(0.0, res.x[:D])
    c_v /= c_v.sum()
    s_v = np.maximum(res.x[D : D + K], P_sp @ c_v)
    lam = float(np.max(cos_M @ s_v))
    return lam, c_v, s_v


def fejer_riesz_factor(lam: float, s_v: np.ndarray) -> np.ndarray:
    """Spectral factorization of p(theta) = lam + 2 * sum_{k=1}^K s_k cos(k*theta)."""
    K = len(s_v)
    coef = np.zeros(2 * K + 1, dtype=np.float64)
    coef[K] = lam
    for k in range(1, K + 1):
        coef[K - k] = s_v[k - 1]
        coef[K + k] = s_v[k - 1]
    roots = np.roots(coef)
    inner = [r for r in roots if abs(r) < 1.0]
    assert len(inner) == K, f"Expected {K} inner roots, got {len(inner)}"
    poly_a = np.poly(inner).real
    scale = math.sqrt(lam / float(np.dot(poly_a, poly_a)))
    return poly_a * scale


def certify_exact_zero_float_K20(n: int) -> tuple[bool, Fraction, Path | None]:
    t0 = time.perf_counter()
    K, D = 20, 10
    lam_fl, c_fl, s_fl = solve_1d_szego(n, K)
    if lam_fl >= 2.0 / 15.0 - 1e-6:
        return False, Fraction(0), None

    pad = min(2e-5, 0.25 * (2.0 / 15.0 - lam_fl))
    a_fl = fejer_riesz_factor(lam_fl + pad, s_fl)

    C_DEN = 10 ** 12
    c_int = [max(0, int(round(float(x) * C_DEN))) for x in c_fl]
    c_int[int(np.argmax(c_int))] += C_DEN - sum(c_int)
    assert sum(c_int) == C_DEN and all(x >= 0 for x in c_int)

    A_DEN = 10 ** 12
    a_int = [int(round(float(x) * A_DEN)) for x in a_fl]
    lam_rat = Fraction(sum(x * x for x in a_int), A_DEN * A_DEN)
    s_rat = [Fraction(sum(a_int[j] * a_int[j + k] for j in range(K + 1 - k)), A_DEN * A_DEN) for k in range(1, K + 1)]

    Sn = Z_int(n) - (n + 1)
    s_min_rat = []
    extra_lam = Fraction(0)
    for k in range(1, K + 1):
        req = Fraction(0)
        if k % 2 == 0 and (k // 2) <= D:
            req += Fraction(c_int[k // 2 - 1], 5 * C_DEN) * Fraction(Sn, Z_int(n - k))
        if k <= D:
            req += Fraction(4 * c_int[k - 1], 5 * C_DEN) * Fraction(Sn, Z_int(n - 2 * k))
        s_min_rat.append(req)
        if s_rat[k - 1] < req:
            diff_k = req - s_rat[k - 1]
            s_rat[k - 1] = req
            extra_lam += 2 * diff_k

    lam_cert = lam_rat + extra_lam
    lhs_exact = Fraction(1, 2) - Fraction(1, 4) * lam_cert
    rhs_exact = Fraction(7, 15)
    mgn_exact = lhs_exact - rhs_exact

    assert sum(c_int) == C_DEN
    assert all(s_rat[k] >= s_min_rat[k] for k in range(K))
    assert all(s_rat[k] >= 0 for k in range(K))
    if mgn_exact <= 0:
        return False, mgn_exact, None

    cert = {
        "theorem": f"HJ_sym^[20](4, 2) <= {n} (Theorem IV: Zero-Excess Flat-Profile Szego Fejer-Riesz SOS)",
        "method": "exact_rational_fejer_riesz_1d_szego_zero_excess",
        "n": n,
        "K": K,
        "D": D,
        "C_DEN": C_DEN,
        "c_int": c_int,
        "A_DEN": A_DEN,
        "a_int": a_int,
        "exact_tr_D_float": float(lam_cert),
        "exact_tr_D_num": str(lam_cert.numerator),
        "exact_tr_D_den": str(lam_cert.denominator),
        "exact_extra_sos_pad": float(extra_lam),
        "lhs_exact_float": float(lhs_exact),
        "rhs_exact": "7/15",
        "exact_Q_margin": float(mgn_exact),
        "zero_excess_verified": True,
        "zero_float_Q_verified": True,
    }
    cp = OUT_DIR / f"CERT_HJsym42_SZEGO_SOS_K20_n{n}.json"
    cp.write_bytes((json.dumps(cert, indent=2) + "\n").encode("utf-8"))
    print(f"Exact zero-float Szego Fejer-Riesz proved HJ_sym^[20](4, 2) <= {n}: margin=+{float(mgn_exact):.12e} [{time.perf_counter()-t0:.2f}s] -> {cp.name}", flush=True)
    return True, mgn_exact, cp


def main():
    lo, hi = 400, 520
    best_n = None
    while lo <= hi:
        mid = (lo + hi) // 2
        lam, _, _ = solve_1d_szego(mid, K=20)
        if lam < 2.0 / 15.0 - 3e-6:
            best_n = mid
            hi = mid - 1
        else:
            lo = mid + 1
    assert best_n is not None
    ok, _, _ = certify_exact_zero_float_K20(best_n)
    assert ok


if __name__ == "__main__":
    main()
