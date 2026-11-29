#!/usr/bin/env python3
"""
solve_kappa_sym33_rainbow.py --
  Rainbow-Forcing 1D Fourier + 2nd-Order Lipschitz Cutting-Plane LP Solver for kappa_sym(3, 3).

  Supports:
    - Gadget `T11_scales1to8_276_ge7`: T_11^(3) restricted to scales 1..8 (276 corners,
      min_rainbows = 7, bonus = 7 / 552) -> certifies `kappa_sym(3, 3) <= 159` (`K = 160`).
    - Gadget `T10_scales1to8_216_ge5`: T_10^(3) restricted to scales 1..8 (216 corners,
      min_rainbows = 5, bonus = 5 / 432) -> certifies `kappa_sym(3, 3) <= 175` (`K = 176`).
    - Gadget `T10_scales1to9_219_ge5`: T_10^(3) restricted to scales 1..9 (219 corners,
      min_rainbows = 5, bonus = 5 / 438) -> certifies `kappa_sym(3, 3) <= 190` (`K = 191`).
    - Gadget `T9_all165_ge3`: full T_9^(3) (165 corners, min_rainbows = 3, bonus = 3 / 330 = 1/110)
      -> certifies `kappa_sym(3, 3) <= 260` (`K = 261`).

  Reproduces `certificates/hj3r_upper/CERT_kappa_sym_3_3_T11s18_ge7_le_159.json` (and the
  companion T_10 / T_9 certificates), audited independently by `code/independent_audit_kappa_sym33.py`.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


def solve_rainbow_kappa_lp(K: int, gadget: str = "T11_scales1to8_276_ge7"):
    if gadget == "T11_scales1to8_276_ge7":
        m_gad = 8
        sc = {s: (13 - s) * (12 - s) // 2 for s in range(1, 9)}
        min_rb = 7
    elif gadget == "T10_scales1to8_216_ge5":
        m_gad = 8
        sc = {s: (12 - s) * (11 - s) // 2 for s in range(1, 9)}
        min_rb = 5
    elif gadget == "T10_scales1to9_219_ge5":
        m_gad = 9
        sc = {s: (12 - s) * (11 - s) // 2 for s in range(1, 10)}
        min_rb = 5
    elif gadget == "T9_all165_ge3":
        m_gad = 9
        sc = {s: (11 - s) * (10 - s) // 2 for s in range(1, 10)}
        min_rb = 3
    else:
        raise ValueError(f"Unknown gadget: {gadget}")

    C = sum(sc.values())
    bonus = min_rb / (2.0 * C)
    D = K // m_gad
    if D < 1:
        return -1.0, None, 0, m_gad, C, min_rb

    rows, cols, vals = [], [], []
    for d in range(1, D + 1):
        for s, cnt in sc.items():
            if s * d <= K:
                rows.append(s * d - 1)
                cols.append(d - 1)
                vals.append(cnt / float(C))
    P_sp = csc_matrix((vals, (rows, cols)), shape=(K, D))

    nv = D + K + 1
    obj = np.zeros(nv)
    obj[D : D + K] = 1e-6
    obj[D + K] = 1.0
    A_eq = csc_matrix((np.ones(D), (np.zeros(D, dtype=int), np.arange(D))), shape=(1, nv))
    ks = np.arange(1, K + 1, dtype=np.float64)
    ths = list(np.linspace(0.0, math.pi, max(600, 3 * K)))
    Nfft = 1 << 19

    best_mgn = -1e9
    best_sol = None
    for _ in range(18):
        th_arr = np.array(ths)
        cos_M = -np.cos(th_arr[:, None] * ks[None, :])
        A_ub = np.hstack([cos_M @ P_sp.toarray(), cos_M, -np.ones((len(ths), 1))])
        res = linprog(
            obj,
            A_ub=A_ub,
            b_ub=np.zeros(len(ths)),
            A_eq=A_eq,
            b_eq=np.array([1.0]),
            bounds=(0, None),
            method="highs",
        )
        if not res.success:
            return -1.0, None, D, m_gad, C, min_rb
        c = np.maximum(0.0, res.x[:D])
        c /= c.sum()
        R = np.maximum(0.0, res.x[D : D + K])
        lam_lp = float(res.x[D + K])
        t_vec = P_sp @ c + R
        tau = np.zeros(K + 1)
        tau[1:] = t_vec
        g = np.real(np.fft.rfft(tau, n=Nfft))
        min_g = float(np.min(g))
        pad2 = 0.5 * float(np.sum((ks ** 2) * t_vec)) * (math.pi / Nfft) ** 2
        mgn = min_g + bonus - pad2
        if mgn > best_mgn:
            best_mgn = mgn
            best_sol = (c.copy(), R.copy(), min_g, pad2, bonus)
        if (-min_g) - lam_lp < 1e-7:
            break
        g_l = np.roll(g, 1)
        g_r = np.roll(g, -1)
        locs = np.where((g <= g_l) & (g <= g_r) & (g < -lam_lp - 1e-7))[0]
        locs = locs[np.argsort(g[locs])[:16]] if len(locs) else np.array([int(np.argmin(g))])
        for ii in locs:
            ths.append(2.0 * math.pi * int(ii) / Nfft)
    return best_mgn, best_sol, D, m_gad, C, min_rb


def main() -> None:
    ap = argparse.ArgumentParser(description="Rainbow-forcing 1D Fourier LP solver for kappa_sym(3, 3).")
    ap.add_argument("--K", type=int, default=160, help="Bracket threshold K (certifies kappa_sym(3,3) <= K - 1).")
    ap.add_argument(
        "--gadget",
        choices=["T11_scales1to8_276_ge7", "T10_scales1to8_216_ge5", "T10_scales1to9_219_ge5", "T9_all165_ge3"],
        default="T11_scales1to8_276_ge7",
    )
    ap.add_argument("--out", type=Path, default=None, help="Optional path to save certificate JSON.")
    args = ap.parse_args()

    mgn, sol, D, m_gad, C, min_rb = solve_rainbow_kappa_lp(args.K, args.gadget)
    if sol is None:
        raise RuntimeError("LP failed")
    c, R, min_g, pad2, bonus = sol
    print(
        f"[{args.gadget}] K={args.K} (kappa_sym(3,3) <= {args.K - 1}), D={D}: "
        f"min_g={min_g:.8f}, bonus={bonus:.8f}, pad2={pad2:.2e}, MARGIN={mgn:+.8f}"
    )
    if args.out is not None and mgn > 0:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        cert = {
            "gadget": args.gadget,
            "K": args.K,
            "m_gad": m_gad,
            "corners": C,
            "min_rainbows": min_rb,
            "D": D,
            "c": c.tolist(),
            "R": R.tolist(),
            "min_g": min_g,
            "bonus": bonus,
            "pad2": pad2,
            "margin": mgn,
        }
        args.out.write_bytes(json.dumps(cert).encode("utf-8"))
        print(f"Saved certificate to {args.out}")


if __name__ == "__main__":
    main()
