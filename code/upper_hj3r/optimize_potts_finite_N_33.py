#!/usr/bin/env python3
"""
optimize_potts_finite_N_33.py --
  Direct Finite-N Zero-Boundary Optimization of Multi-Scale Potts Superposition Weights
  (c_{g,d}, R_k, q_j) for Quantitative Bracket Bounds HJ_sym^[K](3, 3) <= N across
  K in {142, 160, 175, 200, 250, 300}, using the 5 verified rainbow gadgets:
    T11_s5 (m=11, s=5, C=230, rb=1),
    T9_s6  (m=9,  s=6, C=155, rb=2),
    T10_s6 (m=10, s=6, C=200, rb=3),
    T9_s7  (m=9,  s=7, C=161, rb=2),
    T11_s8 (m=11, s=8, C=276, rb=7),
  plus 100% zero-float `fractions.Fraction` Fejer-Riesz SOS certification.

Author: Younes Mouhib (ysmouhib@gmail.com)
"""
from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from math import comb
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT_DIR = ROOT / "certificates" / "hj3r_upper"

GADGETS = [
    ("T11_s5", 11, 5, 230, 1),
    ("T9_s6", 9, 6, 155, 2),
    ("T10_s6", 10, 6, 200, 3),
    ("T9_s7", 9, 7, 161, 2),
    ("T11_s8", 11, 8, 276, 7),
]


def cepstral_fejer_riesz(a0: float, t_vec: np.ndarray) -> np.ndarray:
    K = len(t_vec)
    N = 1 << 16
    s_pad = np.zeros(N, dtype=np.float64)
    s_pad[0] = 2.0 * a0
    s_pad[1 : K + 1] = t_vec
    s_pad[N - K :] = t_vec[::-1]
    S = np.real(np.fft.fft(s_pad))
    min_S = float(np.min(S))
    assert min_S > 0.0, f"Polynomial not strictly positive: min_S={min_S}"
    cep = np.fft.ifft(np.log(S))
    h = np.zeros(N, dtype=np.complex128)
    h[0] = 0.5 * cep[0]
    h[1 : N // 2] = cep[1 : N // 2]
    h[N // 2] = 0.5 * cep[N // 2]
    Q_vals = np.exp(np.fft.fft(h))
    return np.real(np.fft.ifft(Q_vals))[: K + 1]


def solve_finite_N_lp(K: int, N_bound: int, Nfft: int = 1 << 17):
    cols_p = []
    bonuses = []
    meta = []
    vN = float((N_bound + 1) * (N_bound + 2) // 2)
    for name, m_tot, mg, Cg, brb in GADGETS:
        D = min(K // mg, N_bound // m_tot)
        for d in range(1, D + 1):
            col = np.zeros(K, dtype=np.float64)
            for s in range(1, mg + 1):
                col[s * d - 1] += comb(m_tot - s + 2, 2) / float(Cg)
            rem = N_bound - m_tot * d
            w_fin = ((rem + 1) * (rem + 2) // 2) / vN
            cols_p.append(col)
            bonuses.append((brb / (2.0 * Cg)) * w_fin)
            meta.append((name, m_tot, mg, Cg, brb, d))
    if not cols_p:
        return -1.0, None, None, None
    P_mat = np.column_stack(cols_p)
    bonuses_arr = np.array(bonuses, dtype=np.float64)
    nc = len(bonuses)
    ks = np.arange(1, K + 1, dtype=np.float64)
    ths = list(np.linspace(0.0, math.pi, max(600, 3 * K)))

    nv = nc + K + 1
    obj = np.zeros(nv)
    obj[:nc] = -bonuses_arr
    obj[nc : nc + K] = 1e-8
    obj[-1] = 1.0
    A_eq = np.zeros((1, nv))
    A_eq[0, :nc] = 1.0
    c_opt = R_opt = None
    net_mgn = -1.0

    for _ in range(12):
        th_arr = np.array(ths)
        cos_M = -np.cos(th_arr[:, None] * ks[None, :])
        A_ub = np.hstack([cos_M @ P_mat, cos_M, -np.ones((len(ths), 1))])
        res = linprog(obj, A_ub=A_ub, b_ub=np.zeros(len(ths)), A_eq=A_eq, b_eq=[1.0], bounds=(0, None), method="highs")
        if not res.success:
            return -1.0, None, None, None
        c_opt = np.maximum(0.0, res.x[:nc])
        c_opt /= c_opt.sum()
        R_opt = np.maximum(0.0, res.x[nc : nc + K])
        lam_lp = float(res.x[-1])
        t_vec = P_mat @ c_opt + R_opt
        tau = np.zeros(K + 1)
        tau[1:] = t_vec
        g = np.real(np.fft.rfft(tau, n=Nfft))
        min_g = float(np.min(g))
        pad2 = 0.5 * ((math.pi / Nfft) ** 2) * float(np.sum((ks ** 2) * t_vec))
        net_mgn = float(bonuses_arr @ c_opt) + min_g - pad2
        if (-min_g) - lam_lp < 1e-9:
            break
        gl, gr = np.roll(g, 1), np.roll(g, -1)
        locs = np.where((g <= gl) & (g <= gr) & (g < -lam_lp - 1e-9))[0]
        locs = locs[np.argsort(g[locs])[:16]] if len(locs) else np.array([int(np.argmin(g))])
        for ii in locs:
            ths.append(2.0 * math.pi * int(ii) / Nfft)

    return net_mgn, c_opt, R_opt, meta


def rationalize_finite_N(K: int, N_bound: int, c_opt: np.ndarray, R_opt: np.ndarray, meta, net_mgn: float):
    Nfft = 1 << 18
    DEN_C = 10**9
    c_int = [max(0, int(round(v * DEN_C))) for v in c_opt]
    diff_c = DEN_C - sum(c_int)
    c_int[int(np.argmax(c_int))] += diff_c
    assert sum(c_int) == DEN_C

    p_frac = [Fraction(0) for _ in range(K)]
    bonus_inf = Fraction(0)
    vN = (N_bound + 1) * (N_bound + 2) // 2
    bonus_fin = Fraction(0)
    for j_col, (_, m_tot, mg, Cg, brb, d) in enumerate(meta):
        cn = c_int[j_col]
        if cn == 0:
            continue
        cf = Fraction(cn, DEN_C)
        bonus_inf += cf * Fraction(brb, 2 * Cg)
        rem = N_bound - m_tot * d
        if rem >= 0:
            bonus_fin += cf * Fraction(brb, 2 * Cg) * Fraction((rem + 1) * (rem + 2) // 2, vN)
        for s in range(1, mg + 1):
            p_frac[s * d - 1] += cf * Fraction(comb(m_tot - s + 2, 2), Cg)

    eps_k = 5e-9
    t_target = np.array([float(p_frac[k]) for k in range(K)]) + R_opt + eps_k
    tau2 = np.zeros(K + 1)
    tau2[1:] = t_target
    g2 = np.real(np.fft.rfft(tau2, n=Nfft))
    a0_target = -float(np.min(g2)) + 0.5 * max(1e-7, float(net_mgn))
    q_float = cepstral_fejer_riesz(a0_target, t_target)

    DEN_Q = 10**11
    q_int = [int(round(v * DEN_Q)) for v in q_float]
    DEN_Q2 = DEN_Q * DEN_Q
    for k in range(1, K + 1):
        conv_k = sum(q_int[j] * q_int[j + k] for j in range(K + 1 - k))
        if Fraction(conv_k, DEN_Q2) - p_frac[k - 1] < 0:
            return None

    a0_frac = Fraction(sum(x * x for x in q_int), 2 * DEN_Q2)
    fin_gap = bonus_fin - a0_frac
    inf_gap = bonus_inf - a0_frac
    if fin_gap <= 0 or inf_gap <= 0:
        return None

    vNm1 = N_bound * (N_bound + 1) // 2
    bonus_m1 = Fraction(0)
    for j_col, (_, m_tot, _, Cg, brb, d) in enumerate(meta):
        cn = c_int[j_col]
        if cn == 0:
            continue
        rem = (N_bound - 1) - m_tot * d
        if rem >= 0:
            bonus_m1 += Fraction(cn * brb, 2 * Cg * DEN_C) * Fraction((rem + 1) * (rem + 2) // 2, vNm1)

    cert = {
        "theorem": f"HJ_sym^[{K}](3, 3) <= {N_bound} (kappa_sym(3,3) <= {K - 1})",
        "author": "Younes Mouhib",
        "K": K,
        "kappa_upper": K - 1,
        "N_upper": N_bound,
        "gadgets": [{"name": g[0], "m": g[1], "s_max": g[2], "corners": g[3], "min_rainbows": g[4]} for g in GADGETS],
        "DEN_C": DEN_C,
        "active_dilations": [
            {"gadget": meta[j][0], "d": meta[j][5], "c_num": c_int[j]}
            for j in range(len(meta)) if c_int[j] > 0
        ],
        "DEN_Q": DEN_Q,
        "q_int": q_int,
        "exact_bonus_num": str(bonus_inf.numerator),
        "exact_bonus_den": str(bonus_inf.denominator),
        "exact_a0_num": str(a0_frac.numerator),
        "exact_a0_den": str(a0_frac.denominator),
        "exact_margin_float": float(inf_gap),
        "exact_margin_str": f"{inf_gap.numerator}/{inf_gap.denominator}",
        "finite_N_gap_float": float(fin_gap),
        "finite_Nm1_gap_float": float(bonus_m1 - a0_frac),
    }
    return cert


def find_min_finite_N(K: int, hi_start: int):
    t0 = time.perf_counter()
    lo, hi = 200, hi_start
    best_cert = None
    while lo < hi:
        mid = (lo + hi) // 2
        mgn, c_opt, R_opt, meta = solve_finite_N_lp(K, mid)
        ok = False
        if mgn > 1.2e-6 and c_opt is not None:
            cert = rationalize_finite_N(K, mid, c_opt, R_opt, meta, mgn)
            if cert is not None:
                ok = True
                best_cert = (mid, cert)
        if ok:
            hi = mid
        else:
            lo = mid + 1
    if best_cert is None or best_cert[0] != lo:
        mgn, c_opt, R_opt, meta = solve_finite_N_lp(K, lo)
        cert = rationalize_finite_N(K, lo, c_opt, R_opt, meta, mgn) if (mgn > 1e-7 and c_opt is not None) else None
        if cert is not None:
            best_cert = (lo, cert)
    assert best_cert is not None, f"Could not certify finite N for K={K} up to {hi_start}"
    return best_cert[0], best_cert[1], time.perf_counter() - t0


def main():
    K_list = [
        (142, 165000),
        (160, 10000),
        (175, 5000),
        (200, 3000),
        (250, 2000),
        (300, 1500),
    ]
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    summary = []
    for K, hi in K_list:
        N_opt, cert, dt = find_min_finite_N(K, hi_start=hi)
        out_p = OUT_DIR / f"CERT_kappa33_MULTISCALE_SOS_FINITE_K{K}_N{N_opt}.json"
        out_p.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
        d_list = [ad["d"] for ad in cert["active_dilations"]]
        by_gad = {}
        for ad in cert["active_dilations"]:
            by_gad[ad["gadget"]] = by_gad.get(ad["gadget"], 0.0) + ad["c_num"] / cert["DEN_C"]
        row = {
            "K": K,
            "kappa_upper": K - 1,
            "HJ_sym_bracket_upper": N_opt,
            "finite_N_gap": cert["finite_N_gap_float"],
            "finite_Nm1_gap": cert["finite_Nm1_gap_float"],
            "asymptotic_margin": cert["exact_margin_float"],
            "d_min": min(d_list),
            "d_max": max(d_list),
            "gadget_shares": {k: round(v, 5) for k, v in sorted(by_gad.items())},
            "certificate_file": out_p.name,
            "seconds": round(dt, 2),
        }
        summary.append(row)
        print(
            f"[K={K:3d}] HJ_sym^[{K}](3,3) <= {N_opt:,d} | fin_gap={cert['finite_N_gap_float']:+.3e} "
            f"| d=[{row['d_min']}..{row['d_max']}] | {out_p.name} [{dt:.1f}s]",
            flush=True,
        )

    curve_path = OUT_DIR / "CERT_HJsym33_zero_boundary_bracket_curve.json"
    curve = {
        "schema": "hjsym33-zero-boundary-potts-curve-v1",
        "author": "Younes Mouhib",
        "prior_records_at_N_inf_opt": {"K=142": 162789, "K=160": 4395},
        "curve": summary,
    }
    curve_path.write_text(json.dumps(curve, indent=2) + "\n", encoding="utf-8")
    print(f"Saved finite-N Potts bracket curve -> {curve_path}", flush=True)


if __name__ == "__main__":
    main()
