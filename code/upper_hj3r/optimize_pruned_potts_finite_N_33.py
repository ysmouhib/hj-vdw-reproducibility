#!/usr/bin/env python3
"""
optimize_pruned_potts_finite_N_33.py --
  Direct Finite-N Zero-Boundary Binary-Search LP + Wilson-Newton Fejer-Riesz
  Certification over the 9 Whitelisted S_3-Orbit-Pruned & Unpruned Potts Gadgets
  for HJ_sym^[K](3, 3) <= N across K in {138, 142, 160, 175, 200, 250, 300}.

Author: Younes Mouhib (ysmouhib@gmail.com)
"""
from __future__ import annotations

import os
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import json
import math
import time
from fractions import Fraction
from functools import reduce
from math import comb
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT_DIR = ROOT / "certificates" / "hj3r_upper"

# Exact whitelisted gadget names & dropped S_3 orbits matching independent_audit_kappa_sym33.py
PRUNED_SPECS = [
    (
        "T8_s6_p", 8, 6, 106, 1,
        [[1, [0, 3, 4]], [2, [2, 2, 2]], [5, [0, 0, 3]]],
    ),
    (
        "T9_s6_p", 9, 6, 145, 2,
        [[3, [0, 0, 6]], [3, [2, 2, 2]], [5, [1, 1, 2]], [6, [0, 0, 3]]],
    ),
    (
        "T9_s7_p", 9, 7, 142, 2,
        [[1, [0, 4, 4]], [3, [0, 0, 6]], [3, [0, 1, 5]], [3, [0, 3, 3]], [6, [0, 0, 3]], [6, [1, 1, 1]]],
    ),
    ("T9_s8", 9, 8, 164, 3, []),
    ("T10_s6", 10, 6, 200, 3, []),
    ("T10_s8_p", 10, 8, 216, 5, []),
    (
        "T11_s5_p", 11, 5, 166, 1,
        [
            [1, [0, 0, 10]], [2, [0, 0, 9]], [2, [0, 1, 8]],
            [3, [0, 0, 8]], [3, [1, 2, 5]], [3, [2, 3, 3]],
            [4, [0, 0, 7]], [4, [0, 1, 6]], [4, [0, 2, 5]], [4, [0, 3, 4]], [4, [2, 2, 3]],
            [5, [0, 0, 6]], [5, [0, 1, 5]], [5, [0, 2, 4]], [5, [2, 2, 2]],
        ],
    ),
    ("T11_s6_p", 11, 6, 251, 4, []),
    ("T11_s8_p", 11, 8, 276, 7, []),
]


def _build_gadgets():
    out = []
    for name, m, sm, exp_c, brb, drop_raw in PRUNED_SPECS:
        drop_set = {(s, tuple(sorted(abc))) for s, abc in drop_raw}
        sc = {str(s): 0 for s in range(1, sm + 1)}
        tot = 0
        for s in range(1, sm + 1):
            rem = m - s
            for a in range(rem + 1):
                for b in range(rem + 1 - a):
                    c = rem - a - b
                    if (s, tuple(sorted((a, b, c)))) not in drop_set:
                        sc[str(s)] += 1
                        tot += 1
        assert tot == exp_c, f"{name}: got {tot} != {exp_c}"
        out.append({
            "name": name,
            "m": m,
            "s_max": sm,
            "corners": exp_c,
            "min_rainbows": brb,
            "scale_counts": sc,
            "dropped_orbits": drop_raw,
        })
    return out


PRUNED_GADGETS = _build_gadgets()


def _lcm(a: int, b: int) -> int:
    return a * b // math.gcd(a, b)


def solve_finite_N_lp(K: int, N_bound: int, Nfft: int = 1 << 17):
    cols = []
    bonuses = []
    meta = []
    vN = comb(N_bound + 2, 2)
    for g in PRUNED_GADGETS:
        gn, m, sm, Cg, brb, sc = g["name"], g["m"], g["s_max"], g["corners"], g["min_rainbows"], g["scale_counts"]
        D = min(K // sm, N_bound // m)
        for d in range(1, D + 1):
            col = np.zeros(K, dtype=np.float64)
            for s in range(1, sm + 1):
                col[s * d - 1] += sc[str(s)] / float(Cg)
            rem = N_bound - m * d
            w_fin = comb(rem + 2, 2) / float(vN)
            cols.append(col)
            bonuses.append((brb / (2.0 * Cg)) * w_fin)
            meta.append((gn, m, sm, Cg, brb, sc, g["dropped_orbits"], d))
    if not cols:
        return -1.0, None, None, None
    P = np.column_stack(cols)
    bonuses_arr = np.array(bonuses, dtype=np.float64)
    nc = len(bonuses_arr)

    ths = np.linspace(0.0, math.pi, max(900, 4 * K))
    ks = np.arange(1, K + 1, dtype=np.float64)
    nv = nc + K + 1
    obj = np.zeros(nv)
    obj[:nc] = -bonuses_arr
    obj[nc : nc + K] = 1e-9
    obj[-1] = 1.0
    A_eq = np.zeros((1, nv))
    A_eq[0, :nc] = 1.0

    c_opt = R_opt = None
    net_mgn = -1.0
    for _ in range(12):
        C = np.cos(ks[:, None] * ths[None, :])
        A_ub = np.hstack([-(P.T @ C).T, -C.T, -np.ones((len(ths), 1))])
        b_ub = np.zeros(len(ths))
        res = linprog(obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=[1.0], bounds=(0, None), method="highs")
        if not res.success:
            return -1.0, None, None, None
        c_opt = np.maximum(0.0, res.x[:nc])
        c_sum = float(c_opt.sum())
        if c_sum <= 0.0:
            return -1.0, None, None, None
        c_opt /= c_sum
        R_opt = np.maximum(0.0, res.x[nc : nc + K])
        lam_lp = float(res.x[-1])

        t_vec = P @ c_opt + R_opt
        tau_r = np.zeros(K + 1)
        tau_r[1:] = t_vec
        g = np.real(np.fft.rfft(tau_r, n=Nfft))
        min_g = float(np.min(g))
        pad2 = 0.5 * ((math.pi / Nfft) ** 2) * float(np.sum((ks ** 2) * t_vec))
        net_mgn = float(bonuses_arr @ c_opt) + min_g - pad2
        if (-min_g) - lam_lp < 1e-9:
            break
        gl, gr = np.roll(g, 1), np.roll(g, -1)
        locs = np.where((g <= gl) & (g <= gr) & (g < -lam_lp - 1e-9))[0]
        locs = locs[np.argsort(g[locs])[:24]] if len(locs) else np.array([int(np.argmin(g))])
        extra = math.pi * locs / float(Nfft // 2)
        ths = np.unique(np.concatenate([ths, extra]))

    return net_mgn, c_opt, R_opt, meta


def rationalize_finite_N(K: int, N_bound: int, c_opt: np.ndarray, R_opt: np.ndarray, meta, net_mgn: float):
    den_c = 10**9
    den_q = 10**11
    c_flt = np.maximum(0.0, c_opt.copy())
    c_flt[c_flt < 1e-10] = 0.0
    c_flt /= c_flt.sum()
    c_int = np.floor(c_flt * den_c).astype(np.int64)
    c_int[int(np.argmax(c_int))] += den_c - int(c_int.sum())
    assert int(c_int.sum()) == den_c

    active = []
    pk_frac = [Fraction(0)] * K
    bonus_inf = Fraction(0)
    bonus_fin = Fraction(0)
    vN = comb(N_bound + 2, 2)
    used_gadgets = {}

    for idx, cnt_c in enumerate(c_int):
        cn = int(cnt_c)
        if cn <= 0:
            continue
        gn, m, sm, Cg, brb, sc, drop_o, d = meta[idx]
        active.append({"gadget": gn, "d": d, "c_num": cn})
        used_gadgets[gn] = (m, sm, Cg, brb, sc, drop_o)
        cf = Fraction(cn, den_c)
        bonus_inf += cf * Fraction(brb, 2 * Cg)
        rem = N_bound - m * d
        if rem >= 0:
            bonus_fin += cf * Fraction(brb, 2 * Cg) * Fraction(comb(rem + 2, 2), vN)
        for s in range(1, sm + 1):
            pk_frac[s * d - 1] += cf * Fraction(int(sc[str(s)]), Cg)

    eps_k = 3.0e-9
    t_target = np.array([float(pk_frac[k]) for k in range(K)]) + R_opt + eps_k

    N_fft = 1 << 16
    ang = 2.0 * math.pi * np.arange(N_fft) / float(N_fft)
    ks = np.arange(1, K + 1, dtype=np.float64)
    poly_cos = 2.0 * (np.cos(np.outer(ang, ks)) @ t_target)
    tau_min = -float(np.min(poly_cos))

    # Try tightening bump from 0.5*net_mgn downward/upward for clean Wilson-Newton convergence
    for bump_frac in (0.55, 0.35, 0.70):
        bump = max(1e-8, min(4.0e-6, bump_frac * float(net_mgn)))
        tau_0 = max(1e-9, tau_min + bump)
        T_vals = tau_0 + poly_cos
        if float(np.min(T_vals)) <= 0.0:
            continue
        cep = np.fft.ifft(np.log(T_vals))
        cep_min = np.zeros(N_fft, dtype=np.complex128)
        cep_min[0] = 0.5 * cep[0]
        cep_min[1 : N_fft // 2] = cep[1 : N_fft // 2]
        cep_min[N_fft // 2] = 0.5 * cep[N_fft // 2]
        q_vec = np.real(np.fft.ifft(np.exp(np.fft.fft(cep_min))))[: K + 1].copy()
        tau_vec = np.concatenate([[tau_0], t_target])

        for _ in range(12):
            F = np.array([np.dot(q_vec[: K + 1 - k], q_vec[k:]) - tau_vec[k] for k in range(K + 1)])
            if float(np.max(np.abs(F))) < 1e-15:
                break
            J = np.zeros((K + 1, K + 1))
            for k in range(K + 1):
                for m_i in range(K + 1 - k):
                    J[k, m_i] += q_vec[m_i + k]
                    J[k, m_i + k] += q_vec[m_i]
            try:
                q_vec -= np.linalg.solve(J, F)
            except np.linalg.LinAlgError:
                break

        q_int = [int(round(x * den_q)) for x in q_vec]
        den_q2 = den_q * den_q
        dom_ok = True
        for k in range(1, K + 1):
            conv_k = sum(q_int[j] * q_int[j + k] for j in range(K + 1 - k))
            if Fraction(conv_k, den_q2) < pk_frac[k - 1]:
                dom_ok = False
                break
        if not dom_ok:
            continue

        a0 = Fraction(sum(x * x for x in q_int), 2 * den_q2)
        fin_gap = bonus_fin - a0
        inf_gap = bonus_inf - a0
        if fin_gap <= 0 or inf_gap <= 0:
            continue

        vNm1 = comb(N_bound + 1, 2)
        bonus_m1 = Fraction(0)
        for ad in active:
            m_g, _, Cg, brb, _, _ = used_gadgets[ad["gadget"]]
            rem_m1 = (N_bound - 1) - m_g * ad["d"]
            if rem_m1 >= 0:
                bonus_m1 += Fraction(ad["c_num"] * brb, 2 * Cg * den_c) * Fraction(comb(rem_m1 + 2, 2), vNm1)

        lcm_c = reduce(_lcm, [v[2] for v in used_gadgets.values()])
        return {
            "theorem": f"HJ_sym^[{K}](3, 3) <= {N_bound} (kappa_all(3,3) = kappa_sym(3,3) <= {K - 1})",
            "author": "Younes Mouhib",
            "K": K,
            "kappa_upper": K - 1,
            "sharp_finite_N": N_bound,
            "LCM_C": lcm_c,
            "gadgets": [
                {
                    "name": gn,
                    "m": v[0],
                    "s_max": v[1],
                    "corners": v[2],
                    "min_rainbows": v[3],
                    "scale_counts": v[4],
                    "dropped_orbits": v[5],
                }
                for gn, v in sorted(used_gadgets.items())
            ],
            "DEN_C": den_c,
            "active_dilations": active,
            "DEN_Q": den_q,
            "q_int": q_int,
            "exact_bonus_num": str(bonus_inf.numerator),
            "exact_bonus_den": str(bonus_inf.denominator),
            "exact_a0_num": str(a0.numerator),
            "exact_a0_den": str(a0.denominator),
            "exact_margin_float": float(inf_gap),
            "exact_margin_str": f"{inf_gap.numerator}/{inf_gap.denominator}",
            "finite_N_gap_float": float(fin_gap),
            "finite_Nm1_gap_float": float(bonus_m1 - a0),
        }
    return None


def find_min_finite_N(K: int, hi_start: int):
    t0 = time.perf_counter()
    lo, hi = 180, hi_start
    best = None
    while lo < hi:
        mid = (lo + hi) // 2
        mgn, c_opt, R_opt, meta = solve_finite_N_lp(K, mid)
        cert = None
        if mgn > 2.5e-7 and c_opt is not None:
            cert = rationalize_finite_N(K, mid, c_opt, R_opt, meta, mgn)
        if cert is not None:
            best = (mid, cert)
            hi = mid
        else:
            lo = mid + 1
    if best is None or best[0] != lo:
        mgn, c_opt, R_opt, meta = solve_finite_N_lp(K, lo)
        cert = rationalize_finite_N(K, lo, c_opt, R_opt, meta, mgn) if (mgn > 1e-7 and c_opt is not None) else None
        if cert is not None:
            best = (lo, cert)
    assert best is not None, f"Failed to certify finite N <= {hi_start} at K={K}"

    # Verify strict sharpness of the serialized certificate on its own fixed weights
    N_opt, cert = best
    a0 = Fraction(int(cert["exact_a0_num"]), int(cert["exact_a0_den"]))
    gmap = {g["name"]: g for g in cert["gadgets"]}
    def fixed_gap(Nv: int) -> Fraction:
        vNv = comb(Nv + 2, 2)
        lhs = Fraction(0)
        for ad in cert["active_dilations"]:
            g = gmap[ad["gadget"]]
            rem = Nv - g["m"] * ad["d"]
            if rem >= 0:
                lhs += Fraction(ad["c_num"] * g["min_rainbows"], 2 * g["corners"] * cert["DEN_C"]) * Fraction(comb(rem + 2, 2), vNv)
        return lhs - a0

    assert fixed_gap(N_opt) > 0
    while fixed_gap(N_opt - 1) > 0:
        N_opt -= 1
    cert["sharp_finite_N"] = N_opt
    cert["theorem"] = f"HJ_sym^[{K}](3, 3) <= {N_opt} (kappa_all(3,3) = kappa_sym(3,3) <= {K - 1})"
    cert["finite_N_gap_float"] = float(fixed_gap(N_opt))
    cert["finite_Nm1_gap_float"] = float(fixed_gap(N_opt - 1))
    assert fixed_gap(N_opt - 1) <= 0 < fixed_gap(N_opt)
    return N_opt, cert, time.perf_counter() - t0


def main():
    K_list = [
        (138, 52000),
        (142, 7700),
        (160, 1900),
        (175, 1600),
        (200, 1200),
        (250, 1000),
        (300, 900),
    ]
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    pruned_summary = []
    for K, hi in K_list:
        N_opt, cert, dt = find_min_finite_N(K, hi_start=hi)
        out_p = OUT_DIR / f"CERT_kappa33_PRUNED_FINITE_K{K}_N{N_opt}.json"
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
        pruned_summary.append(row)
        print(
            f"[PRUNED K={K:3d}] HJ_sym^[{K}](3,3) <= {N_opt:,d} | fin_gap={cert['finite_N_gap_float']:+.3e} "
            f"| d=[{row['d_min']}..{row['d_max']}] | {out_p.name} [{dt:.1f}s]",
            flush=True,
        )

    pruned_curve_path = OUT_DIR / "CERT_HJsym33_pruned_zero_boundary_curve.json"
    pruned_curve = {
        "schema": "hjsym33-pruned-zero-boundary-potts-curve-v1",
        "author": "Younes Mouhib",
        "prior_v28_pruned_records": {"K=138": 51626, "K=142": 7578, "K=160": 1839},
        "pruned_9gadget_curve": pruned_summary,
    }
    pruned_curve_path.write_text(json.dumps(pruned_curve, indent=2) + "\n", encoding="utf-8")
    print(f"Saved pruned finite-N curve -> {pruned_curve_path}", flush=True)


if __name__ == "__main__":
    main()
