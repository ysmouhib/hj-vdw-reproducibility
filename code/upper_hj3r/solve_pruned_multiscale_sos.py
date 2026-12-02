#!/usr/bin/env python3
"""
solve_pruned_multiscale_sos.py --
  Exact Dual Remez Cutting-Plane + Wilson-Newton Fejer-Riesz Factorization & Zero-Float
  Integer SOS Generator for S_3-Orbit-Pruned Multi-Scale Potts Rainbow Superposition (v2.8.0):
    1. K = 138 => kappa_all(3, 3) = kappa_sym(3, 3) <= 137 & HJ_sym^[138](3, 3) <= 51,626
    2. K = 142 => HJ_sym^[142](3, 3) <= 7,578 (21.48x reduction from 162,789)
    3. K = 160 => HJ_sym^[160](3, 3) <= 1,839 (38.6x cumulative reduction from 70,996)

  Verifies every single inequality in exact Python `fractions.Fraction` arithmetic!

Author: Younes Mouhib (ysmouhib@gmail.com)
"""
from __future__ import annotations

import os
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import json
import math
from fractions import Fraction
from functools import reduce
from math import comb
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parents[2]
OUT_DIR = ROOT / "certificates" / "hj3r_upper"

PRUNED_GADGETS = [
    {
        "name": "T8_s6_p", "m": 8, "s_max": 6, "corners": 106, "min_rainbows": 1,
        "scale_counts": {"1": 30, "2": 27, "3": 21, "4": 15, "5": 7, "6": 6},
        "dropped_orbits": [[1, [0, 3, 4]], [2, [2, 2, 2]], [5, [0, 0, 3]]],
    },
    {
        "name": "T9_s6_p", "m": 9, "s_max": 6, "corners": 145, "min_rainbows": 2,
        "scale_counts": {"1": 45, "2": 36, "3": 24, "4": 21, "5": 12, "6": 7},
        "dropped_orbits": [[3, [0, 0, 6]], [3, [2, 2, 2]], [5, [1, 1, 2]], [6, [0, 0, 3]]],
    },
    {
        "name": "T9_s7_p", "m": 9, "s_max": 7, "corners": 142, "min_rainbows": 2,
        "scale_counts": {"1": 42, "2": 36, "3": 16, "4": 21, "5": 15, "6": 6, "7": 6},
        "dropped_orbits": [[1, [0, 4, 4]], [3, [0, 0, 6]], [3, [0, 1, 5]], [3, [0, 3, 3]], [6, [0, 0, 3]], [6, [1, 1, 1]]],
    },
    {
        "name": "T9_s8_p", "m": 9, "s_max": 8, "corners": 164, "min_rainbows": 3,
        "scale_counts": {"1": 45, "2": 36, "3": 28, "4": 21, "5": 15, "6": 10, "7": 6, "8": 3},
        "dropped_orbits": [],
    },
    {
        "name": "T10_s6_p", "m": 10, "s_max": 6, "corners": 200, "min_rainbows": 3,
        "scale_counts": {"1": 55, "2": 45, "3": 36, "4": 28, "5": 21, "6": 15},
        "dropped_orbits": [],
    },
    {
        "name": "T10_s8_p", "m": 10, "s_max": 8, "corners": 216, "min_rainbows": 5,
        "scale_counts": {"1": 55, "2": 45, "3": 36, "4": 28, "5": 21, "6": 15, "7": 10, "8": 6},
        "dropped_orbits": [],
    },
    {
        "name": "T11_s5_p", "m": 11, "s_max": 5, "corners": 166, "min_rainbows": 1,
        "scale_counts": {"1": 63, "2": 46, "3": 33, "4": 12, "5": 12},
        "dropped_orbits": [
            [1, [0, 0, 10]], [2, [0, 0, 9]], [2, [0, 1, 8]],
            [3, [0, 0, 8]], [3, [1, 2, 5]], [3, [2, 3, 3]],
            [4, [0, 0, 7]], [4, [0, 1, 6]], [4, [0, 2, 5]], [4, [0, 3, 4]], [4, [2, 2, 3]],
            [5, [0, 0, 6]], [5, [0, 1, 5]], [5, [0, 2, 4]], [5, [2, 2, 2]],
        ],
    },
    {
        "name": "T11_s6_p", "m": 11, "s_max": 6, "corners": 251, "min_rainbows": 4,
        "scale_counts": {"1": 66, "2": 55, "3": 45, "4": 36, "5": 28, "6": 21},
        "dropped_orbits": [],
    },
    {
        "name": "T11_s8_p", "m": 11, "s_max": 8, "corners": 276, "min_rainbows": 7,
        "scale_counts": {"1": 66, "2": 55, "3": 45, "4": 36, "5": 28, "6": 21, "7": 15, "8": 10},
        "dropped_orbits": [],
    },
]


def _lcm(a: int, b: int) -> int:
    return a * b // math.gcd(a, b)


def solve_dual_and_factor(K: int, target_N: int | None = None, den_c: int = 10**9, den_q: int = 10**11) -> dict:
    cols = []
    bonuses = []
    meta = []
    vN = comb(target_N + 2, 2) if target_N is not None else 1
    for g in PRUNED_GADGETS:
        gn, m, sm, Cg, brb, sc = g["name"], g["m"], g["s_max"], g["corners"], g["min_rainbows"], g["scale_counts"]
        for d in range(1, K // sm + 1):
            if target_N is not None and m * d > target_N:
                continue
            col = np.zeros(K)
            for s in range(1, sm + 1):
                col[s * d - 1] += sc[str(s)] / float(Cg)
            cols.append(col)
            if target_N is None:
                bonuses.append(brb / (2.0 * Cg))
            else:
                bonuses.append((brb / (2.0 * Cg)) * (comb(target_N - m * d + 2, 2) / float(vN)))
            meta.append((gn, m, sm, Cg, brb, sc, g["dropped_orbits"], d))

    P = np.column_stack(cols)
    bonuses_arr = np.array(bonuses)
    nc = len(bonuses_arr)

    ths = np.linspace(0.0, math.pi, 1600)
    ks = np.arange(1, K + 1, dtype=float)
    N_fft_rem = 1 << 17
    res = None
    for _ in range(10):
        C = np.cos(ks[:, None] * ths[None, :])
        A_ub = np.hstack([-(P.T @ C).T, -C.T, -np.ones((len(ths), 1))])
        b_ub = np.zeros(len(ths))
        A_eq = np.zeros((1, nc + K + 1))
        A_eq[0, :nc] = 1.0
        obj = np.concatenate([-bonuses_arr, np.zeros(K), [1.0]])
        bounds = [(0, None)] * (nc + K + 1)
        res = linprog(obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=[1.0], bounds=bounds, method="highs")
        assert res.success, f"LP failed for K={K}"
        t_tmp = P @ np.maximum(0.0, res.x[:nc]) + np.maximum(0.0, res.x[nc : nc + K])
        tau_r = np.zeros(N_fft_rem)
        tau_r[1 : K + 1] = t_tmp
        half_cos = np.real(np.fft.rfft(tau_r, n=N_fft_rem))
        idx_min = np.argsort(half_cos)[:40]
        ths = np.unique(np.concatenate([ths, math.pi * idx_min / float(N_fft_rem // 2)]))
    c_flt = np.maximum(0.0, res.x[:nc])
    R_flt = np.maximum(0.0, res.x[nc : nc + K])

    c_flt[c_flt < 1e-9] = 0.0
    c_flt /= c_flt.sum()
    c_int = np.floor(c_flt * den_c).astype(np.int64)
    c_int[int(np.argmax(c_int))] += den_c - int(c_int.sum())
    assert int(c_int.sum()) == den_c

    Pc_flt = P @ (c_int.astype(float) / float(den_c))
    t_target = Pc_flt + R_flt + 3.0e-9

    N_fft = 1 << 16
    ang = 2.0 * math.pi * np.arange(N_fft) / float(N_fft)
    poly_cos = np.zeros(N_fft)
    for k in range(1, K + 1):
        poly_cos += 2.0 * t_target[k - 1] * np.cos(k * ang)
    tau_0 = max(1e-9, -float(np.min(poly_cos)) + 4.0e-6)
    T_vals = tau_0 + poly_cos
    assert float(np.min(T_vals)) > 0.0

    cep = np.fft.ifft(np.log(T_vals))
    cep_min = np.zeros(N_fft, dtype=np.complex128)
    cep_min[0] = 0.5 * cep[0]
    cep_min[1 : N_fft // 2] = cep[1 : N_fft // 2]
    cep_min[N_fft // 2] = 0.5 * cep[N_fft // 2]
    q_vec = np.real(np.fft.ifft(np.exp(np.fft.fft(cep_min))))[: K + 1].copy()
    tau_vec = np.concatenate([[tau_0], t_target])
    for _ in range(10):
        F = np.array([np.dot(q_vec[: K + 1 - k], q_vec[k:]) - tau_vec[k] for k in range(K + 1)])
        if float(np.max(np.abs(F))) < 1e-15:
            break
        J = np.zeros((K + 1, K + 1))
        for k in range(K + 1):
            for m_i in range(K + 1 - k):
                J[k, m_i] += q_vec[m_i + k]
                J[k, m_i + k] += q_vec[m_i]
        q_vec -= np.linalg.solve(J, F)
    q_int = [int(round(x * den_q)) for x in q_vec]

    active = []
    pk_frac = [Fraction(0)] * K
    inf_bonus = Fraction(0)
    used_gadgets = {}
    for idx, cnt_c in enumerate(c_int):
        if cnt_c <= 0:
            continue
        gn, m, sm, Cg, brb, sc, drop_o, d = meta[idx]
        cnt_c = int(cnt_c)
        active.append({"gadget": gn, "d": d, "c_num": cnt_c})
        used_gadgets[gn] = (m, sm, Cg, brb, sc, drop_o)
        cf = Fraction(cnt_c, den_c)
        inf_bonus += cf * Fraction(brb, 2 * Cg)
        for s in range(1, sm + 1):
            pk_frac[s * d - 1] += cf * Fraction(int(sc[str(s)]), Cg)

    den_q2 = den_q * den_q
    for k in range(1, K + 1):
        conv_k = sum(q_int[j] * q_int[j + k] for j in range(K + 1 - k))
        assert Fraction(conv_k, den_q2) >= pk_frac[k - 1]
    a0 = Fraction(sum(x * x for x in q_int), 2 * den_q2)
    assert inf_bonus > a0

    def fin_gap(N_val: int) -> Fraction:
        v_n = (N_val + 1) * (N_val + 2) // 2
        lhs = Fraction(0)
        for ad in active:
            m, _, Cg, brb, _, _ = used_gadgets[ad["gadget"]]
            rem_n = N_val - m * ad["d"]
            if rem_n >= 0:
                lhs += Fraction(ad["c_num"] * brb, 2 * Cg * den_c) * Fraction((rem_n + 1) * (rem_n + 2) // 2, v_n)
        return lhs - a0

    lo, hi = K, 500_000
    while lo < hi:
        mid = (lo + hi) // 2
        if fin_gap(mid) > 0:
            hi = mid
        else:
            lo = mid + 1
    sharp_N = lo
    assert fin_gap(sharp_N - 1) <= 0 and fin_gap(sharp_N) > 0
    lcm_c = reduce(_lcm, [v[2] for v in used_gadgets.values()])
    print(f"[OK K={K}] kappa <= {K - 1}, sharp N <= {sharp_N:,d} (margin +{float(inf_bonus - a0):.3e})", flush=True)
    return {
        "K": K,
        "kappa_upper": K - 1,
        "sharp_finite_N": sharp_N,
        "LCM_C": lcm_c,
        "gadgets": [
            {
                "name": gn, "m": v[0], "s_max": v[1], "corners": v[2],
                "min_rainbows": v[3], "scale_counts": v[4], "dropped_orbits": v[5],
            }
            for gn, v in sorted(used_gadgets.items())
        ],
        "DEN_C": den_c,
        "active_dilations": active,
        "DEN_Q": den_q,
        "q_int": q_int,
    }


if __name__ == "__main__":
    solve_dual_and_factor(138, target_N=None)
    solve_dual_and_factor(142, target_N=13000)
    c160 = solve_dual_and_factor(160, target_N=3800)
    solve_dual_and_factor(160, target_N=c160["sharp_finite_N"] - 20)
