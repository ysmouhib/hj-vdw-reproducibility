#!/usr/bin/env python3
"""
100% Zero-Float Exact Rational (`fractions.Fraction`) Certifier & Verifier for:
  [1] Multi-Scale Potts Superposition + Exact Rational Fejer-Riesz SOS for kappa_all(3,3) = kappa_sym(3,3):
      - Pure-DRUP Zero-Case-Split Theorem (`T11_s5`, `T9_s6`, `T9_s7` -- all 1-shot .drup!)
      - Full Verified Multi-Scale Theorem (`T11_s5`, `T9_s6`, `T10_s6`, `T9_s7`, `T11_s8`)
  [2] Exact 3D Torus Fourier+Slack Theorem proving tau_max(4,2) <= 16 (UNSAT for N in {17, 18, 19, 20})
      verified in 100% zero-float `Fraction` interval arithmetic!
"""
from __future__ import annotations
import json
import math
from fractions import Fraction
from math import comb
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

OUT_DIR = Path(__file__).resolve().parent / "certs_kappa33"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def cepstral_fejer_riesz(a0: float, t_vec: np.ndarray) -> np.ndarray:
    """
    Given strictly positive trigonometric polynomial H(theta) = a0 + sum_{k=1}^K t_k cos(k theta) > 0,
    compute q_0..q_K in R such that (1/2) |sum_{j=0}^K q_j e^{i j theta}|^2 == H(theta), i.e.:
      (1/2) sum_{j=0}^K q_j^2 == a0   and   sum_{j=0}^{K-k} q_j q_{j+k} == t_k (k = 1..K).
    """
    K = len(t_vec)
    N = 1 << 16
    # S(theta) = 2 H(theta) = 2 a0 + sum_{k=1}^K t_k (e^{i k theta} + e^{-i k theta}) > 0
    s_pad = np.zeros(N, dtype=np.float64)
    s_pad[0] = 2.0 * a0
    s_pad[1 : K + 1] = t_vec
    s_pad[N - K :] = t_vec[::-1]
    S = np.real(np.fft.fft(s_pad))
    min_S = float(np.min(S))
    assert min_S > 0.0, f"Polynomial not strictly positive on circle: min_S={min_S}"
    cep = np.fft.ifft(np.log(S))
    h = np.zeros(N, dtype=np.complex128)
    h[0] = 0.5 * cep[0]
    h[1 : N // 2] = cep[1 : N // 2]
    h[N // 2] = 0.5 * cep[N // 2]
    Q_vals = np.exp(np.fft.fft(h))
    q = np.real(np.fft.ifft(Q_vals))[: K + 1]
    return q


def solve_and_certify_sos(gadgets: list[tuple[str, int, int, int, int]], K_start: int, K_end: int, out_name: str):
    """
    gadgets: list of (name, m_tot, s_max, Cg, brb).
    Finds smallest K in [K_end..K_start] admitting a 100% exact zero-float `Fraction` Fejer-Riesz SOS certificate!
    """
    print(f"\n=== SOLVING & ZERO-FLOAT SOS CERTIFYING: {out_name} ===", flush=True)
    Nfft = 1 << 18
    best_cert = None
    for K in range(K_start, K_end - 1, -1):
        cols_p = []
        bonuses = []
        meta = []
        for name, m_tot, mg, Cg, brb in gadgets:
            D = K // mg
            for d in range(1, D + 1):
                col = np.zeros(K, dtype=np.float64)
                for s in range(1, mg + 1):
                    col[s * d - 1] += comb(m_tot - s + 2, 2) / float(Cg)
                cols_p.append(col)
                bonuses.append(brb / (2.0 * Cg))
                meta.append((name, m_tot, mg, Cg, brb, d))
        P_mat = np.column_stack(cols_p)
        bonuses_arr = np.array(bonuses, dtype=np.float64)
        nc = len(bonuses)
        ks = np.arange(1, K + 1, dtype=np.float64)
        ths = list(np.linspace(0.0, math.pi, max(1200, 6 * K)))

        # Cutting-plane LP maximizing bonus.c - a0!
        nv = nc + K + 1
        obj = np.zeros(nv)
        obj[:nc] = -bonuses_arr
        obj[nc : nc + K] = 1e-8
        obj[-1] = 1.0
        A_eq = np.zeros((1, nv))
        A_eq[0, :nc] = 1.0
        c_opt = None; R_opt = None; net_mgn = -1.0
        for _ in range(16):
            th_arr = np.array(ths)
            cos_M = -np.cos(th_arr[:, None] * ks[None, :])
            A_ub = np.hstack([cos_M @ P_mat, cos_M, -np.ones((len(ths), 1))])
            res = linprog(obj, A_ub=A_ub, b_ub=np.zeros(len(ths)), A_eq=A_eq, b_eq=[1.0], bounds=(0, None), method="highs")
            if not res.success:
                break
            c_opt = np.maximum(0.0, res.x[:nc])
            c_opt /= c_opt.sum()
            R_opt = np.maximum(0.0, res.x[nc : nc + K])
            lam_lp = float(res.x[-1])
            t_vec = P_mat @ c_opt + R_opt
            tau = np.zeros(K + 1); tau[1:] = t_vec
            g = np.real(np.fft.rfft(tau, n=Nfft))
            min_g = float(np.min(g))
            pad2 = 0.5 * ((math.pi / Nfft) ** 2) * float(np.sum((ks ** 2) * t_vec))
            bon_val = float(bonuses_arr @ c_opt)
            net_mgn = bon_val + min_g - pad2
            if (-min_g) - lam_lp < 1e-9:
                break
            gl, gr = np.roll(g, 1), np.roll(g, -1)
            locs = np.where((g <= gl) & (g <= gr) & (g < -lam_lp - 1e-9))[0]
            locs = locs[np.argsort(g[locs])[:16]] if len(locs) else np.array([int(np.argmin(g))])
            for ii in locs:
                ths.append(2.0 * math.pi * int(ii) / Nfft)

        print(f"  K={K:3d} (kappa <= {K-1:3d}): float_margin = {net_mgn:+.9f}", flush=True)
        if net_mgn <= 1.5e-6 or c_opt is None:
            print(f"  -> Stopping descent at K={K} (margin <= 1.5e-6).", flush=True)
            break

        # EXACT ZERO-FLOAT RATIONALIZATION + FEJER-RIESZ SOS EXTRACTION!
        DEN_C = 10**9
        c_int = [max(0, int(round(v * DEN_C))) for v in c_opt]
        diff_c = DEN_C - sum(c_int)
        c_int[int(np.argmax(c_int))] += diff_c
        assert sum(c_int) == DEN_C and all(x >= 0 for x in c_int)
        c_frac = [Fraction(x, DEN_C) for x in c_int]

        # Compute exact rational p_k = (P c_frac)_k and exact rational bonus!
        p_frac = [Fraction(0) for _ in range(K)]
        bonus_frac = Fraction(0)
        for j_col, (name, m_tot, mg, Cg, brb, d) in enumerate(meta):
            cj = c_frac[j_col]
            if cj == 0:
                continue
            bonus_frac += cj * Fraction(brb, 2 * Cg)
            for s in range(1, mg + 1):
                p_frac[s * d - 1] += cj * Fraction(comb(m_tot - s + 2, 2), Cg)

        # Pad t_target slightly above p_float + R_opt so rounding q_j to 10^-11 keeps R_k >= 0 strictly!
        eps_k = 5e-9
        t_target = np.array([float(p_frac[k]) for k in range(K)]) + R_opt + eps_k
        tau2 = np.zeros(K + 1); tau2[1:] = t_target
        g2 = np.real(np.fft.rfft(tau2, n=Nfft))
        a0_target = -float(np.min(g2)) + 0.5 * float(net_mgn)
        q_float = cepstral_fejer_riesz(a0_target, t_target)

        DEN_Q = 10**11
        q_int = [int(round(v * DEN_Q)) for v in q_float]
        q_frac = [Fraction(x, DEN_Q) for x in q_int]

        # 100% ZERO-FLOAT EXACT RATIONAL VERIFICATION!
        # Check t_sos[k] = sum_{j=0}^{K-k} q_j * q_{j+k} >= p_frac[k] for all k = 1..K!
        # Since DEN_Q = 10^11, integer convolution of q_int gives exact numerator over DEN_Q^2 = 10^22!
        DEN_Q2 = DEN_Q * DEN_Q
        all_rk_nonneg = True
        min_rk_float = 1e9
        for k in range(1, K + 1):
            conv_k = sum(q_int[j] * q_int[j + k] for j in range(K + 1 - k))
            t_sos_k = Fraction(conv_k, DEN_Q2)
            rk_exact = t_sos_k - p_frac[k - 1]
            if rk_exact < 0:
                all_rk_nonneg = False
                min_rk_float = min(min_rk_float, float(rk_exact))
        a0_sos_frac = Fraction(sum(x * x for x in q_int), 2 * DEN_Q2)
        exact_margin_frac = bonus_frac - a0_sos_frac
        if all_rk_nonneg and exact_margin_frac > 0:
            by_gad = {}
            for j_col, (name, *_) in enumerate(meta):
                if c_int[j_col] > 0:
                    by_gad[name] = by_gad.get(name, 0.0) + c_int[j_col] / DEN_C
            print(
                f"    *** 100% ZERO-FLOAT EXACT RATIONAL SOS CERTIFIED AT K={K} (kappa <= {K-1})!! ***\n"
                f"        exact_margin = {float(exact_margin_frac):+.10e} (exact Q num/den bits = {exact_margin_frac.numerator.bit_length()})\n"
                f"        gadget shares = { {k: round(v, 4) for k, v in by_gad.items()} }",
                flush=True,
            )
            best_cert = {
                "theorem": f"kappa_all(3,3) = kappa_sym(3,3) <= {K - 1}",
                "K": K,
                "kappa_upper": K - 1,
                "gadgets": [{"name": g[0], "m": g[1], "s_max": g[2], "corners": g[3], "min_rainbows": g[4]} for g in gadgets],
                "DEN_C": DEN_C,
                "active_dilations": [
                    {"gadget": meta[j][0], "d": meta[j][5], "c_num": c_int[j]}
                    for j in range(nc) if c_int[j] > 0
                ],
                "DEN_Q": DEN_Q,
                "q_int": q_int,
                "exact_bonus_num": str(bonus_frac.numerator),
                "exact_bonus_den": str(bonus_frac.denominator),
                "exact_a0_num": str(a0_sos_frac.numerator),
                "exact_a0_den": str(a0_sos_frac.denominator),
                "exact_margin_float": float(exact_margin_frac),
                "exact_margin_str": f"{exact_margin_frac.numerator}/{exact_margin_frac.denominator}",
            }
            (OUT_DIR / out_name).write_text(json.dumps(best_cert, indent=2), encoding="utf-8")
        else:
            print(f"    [Rationalization miss at K={K}: all_rk_nonneg={all_rk_nonneg} (min_rk={min_rk_float:.2e}), mgn={float(exact_margin_frac):+.2e}]", flush=True)
            break
    return best_cert


def cos_2pi_r_over_N_interval(r: int, N: int) -> tuple[Fraction, Fraction]:
    """
    100% ZERO-FLOAT rigorous rational interval [lo, hi] containing cos(2*pi*r / N) to < 10^-28 width!
    Uses exact rational enclosure of pi to 35 decimal digits + alternating Taylor series of cos(x)!
    """
    r = r % N
    if r == 0:
        return Fraction(1), Fraction(1)
    if 2 * r == N:
        return Fraction(-1), Fraction(-1)
    if 4 * r == N or 4 * r == 3 * N:
        return Fraction(0), Fraction(0)
    # Reduce to x in (0, pi] by cos(2pi - x) = cos(x), and to (0, pi/2) by cos(pi - x) = -cos(x)!
    if 2 * r > N:
        r = N - r
    negate = False
    if 4 * r > N:
        r = N - 2 * r  # wait: pi - 2*pi*r/N = pi*(N - 2r)/N = 2*pi*(N - 2r)/(2N) -> replace (r, N) by (N - 2r, 2N)!
        N = 2 * N
        negate = True
    # Now 0 < 2*pi*r / N < pi/2!
    # Exact enclosure: 3.14159265358979323846264338327950288 < pi < ...50289
    PI_LO = Fraction(314159265358979323846264338327950288, 10**35)
    PI_HI = Fraction(314159265358979323846264338327950289, 10**35)
    x_lo = Fraction(2 * r, N) * PI_LO
    x_hi = Fraction(2 * r, N) * PI_HI
    # Since cos(x) is strictly decreasing on [0, pi/2]:
    #   cos(x_hi) <= cos(x) <= cos(x_lo)!
    # Alternating series: for y in (0, 2), sum_{j=0}^{2M-1} (-1)^j y^{2j}/(2j)! <= cos(y) <= sum_{j=0}^{2M} (-1)^j y^{2j}/(2j)!
    M = 14  # (pi/2)^28 / 28! < 10^-24!
    def cos_bounds(y: Fraction) -> tuple[Fraction, Fraction]:
        y2 = y * y
        term = Fraction(1)
        s = Fraction(1)
        lo_val = None; hi_val = None
        for k in range(1, 2 * M + 1):
            term = -term * y2 / Fraction((2 * k - 1) * (2 * k))
            s += term
            if k == 2 * M - 1:
                lo_val = s  # odd k => negative last term => lower bound!
            elif k == 2 * M:
                hi_val = s  # even k => positive last term => upper bound!
        assert lo_val is not None and hi_val is not None and lo_val <= hi_val
        return lo_val, hi_val

    c_lo, _ = cos_bounds(x_hi)
    _, c_hi = cos_bounds(x_lo)
    assert c_lo <= c_hi
    if negate:
        return -c_hi, -c_lo
    return c_lo, c_hi


def certify_tau_max_42_zero_float():
    print("\n=== [3] 100% ZERO-FLOAT RATIONAL PROOF OF tau_max(4,2) <= 16 (N = 17, 18, 19, 20 UNSAT) ===", flush=True)
    cert_records = {}
    for N in [17, 18, 19, 20]:
        ds = [d for d in range(1, N) if (2 * d) % N != 0]
        m = len(ds)
        P = np.zeros((N - 1, m))
        for j, d in enumerate(ds):
            P[d - 1, j] += 0.8
            P[((2 * d) % N) - 1, j] += 0.2
        phis = []
        seen = set()
        for x1 in range(N):
            for x2 in range(x1, N):
                for x3 in range(x2, N):
                    if x1 == 0 and x2 == 0 and x3 == 0:
                        continue
                    tup = (0, x1, x2, x3)
                    row = [
                        round(float((abs(sum(np.exp(2j * np.pi * ((k * v) % N) / N) for v in tup)) ** 2 - 4.0) / 12.0), 13)
                        for k in range(1, N)
                    ]
                    key = tuple(row)
                    if key not in seen:
                        seen.add(key)
                        phis.append(row)
        Phi_mat = np.array(phis)
        nv = m + (N - 1) + 1
        obj = np.zeros(nv); obj[-1] = -1.0
        A_ub = np.hstack([-(Phi_mat @ P), -Phi_mat, np.ones((Phi_mat.shape[0], 1))])
        A_eq = np.zeros((1, nv)); A_eq[0, :m] = 1.0
        res = linprog(obj, A_ub=A_ub, b_ub=np.zeros(Phi_mat.shape[0]), A_eq=A_eq, b_eq=[1.0], bounds=[(0, None)] * (m + N - 1) + [(None, None)], method="highs")

        DEN = 10**8
        c_int = [max(0, int(round(v * DEN))) for v in res.x[:m]]
        c_int[int(np.argmax(c_int))] += DEN - sum(c_int)
        R_int = [max(0, int(round(v * DEN))) for v in res.x[m : m + N - 1]]
        c_frac = [Fraction(x, DEN) for x in c_int]
        R_frac = [Fraction(x, DEN) for x in R_int]

        # Exact rational t_k = (P c)_k + R_k for k = 1..N-1!
        t_frac = list(R_frac)
        for j, d in enumerate(ds):
            t_frac[d - 1] += Fraction(4, 5) * c_frac[j]
            t_frac[((2 * d) % N) - 1] += Fraction(1, 5) * c_frac[j]
        assert all(tk >= 0 for tk in t_frac)

        # Precompute rigorous zero-float intervals for cos(2*pi*r / N)!
        cos_iv = [cos_2pi_r_over_N_interval(r, N) for r in range(N)]

        # Check ALL nonzero frequencies (x1, x2, x3) in Z_N^3 \ {0} (up to S_3 sorting x1 <= x2 <= x3)!
        worst_lo = Fraction(10)
        for x1 in range(N):
            for x2 in range(x1, N):
                for x3 in range(x2, N):
                    if x1 == 0 and x2 == 0 and x3 == 0:
                        continue
                    tup = (0, x1, x2, x3)
                    # Phi_k(xi) = (1/6) sum_{0<=a<b<=3} cos(2*pi*k*(xi_b - xi_a) / N)!
                    val_lo = Fraction(0)
                    for k in range(1, N):
                        tk = t_frac[k - 1]
                        if tk == 0:
                            continue
                        pair_sum_lo = Fraction(0)
                        for a_i in range(4):
                            for b_i in range(a_i + 1, 4):
                                r = (k * (tup[b_i] - tup[a_i])) % N
                                pair_sum_lo += cos_iv[r][0]
                        val_lo += tk * (pair_sum_lo / Fraction(6))
                    if val_lo < worst_lo:
                        worst_lo = val_lo
        mgn_frac = worst_lo - Fraction(-1, 15)
        assert mgn_frac > 0, f"Zero-float proof failed at N={N}: mgn={float(mgn_frac)}"
        print(f"  [N={N:2d}] ZERO-FLOAT CERTIFIED UNSAT: min_{'{xi!=0}'} >= {float(worst_lo):+.10f} > -1/15 (exact margin >= {float(mgn_frac):+.10f})", flush=True)
        cert_records[str(N)] = {
            "N": N,
            "ds": ds,
            "DEN": DEN,
            "c_int": c_int,
            "R_int": R_int,
            "min_spectral_lower_bound": float(worst_lo),
            "margin_above_minus_1_15": float(mgn_frac),
        }
    out_p = OUT_DIR / "CERT_tau_max_42_le_16_ZERO_FLOAT.json"
    out_p.write_text(json.dumps(cert_records, indent=2), encoding="utf-8")
    print(f"  Saved {out_p.name}", flush=True)


if __name__ == "__main__":
    # [A] Pure-DRUP Zero-Case-Split Theorem (ONLY 1-shot .drup gadgets!)
    pure_drup_gadgets = [
        ("T11_s5", 11, 5, 230, 1),
        ("T9_s6",   9, 6, 155, 2),
        ("T9_s7",   9, 7, 161, 2),
    ]
    solve_and_certify_sos(pure_drup_gadgets, 210, 190, "CERT_kappa33_PURE_DRUP_SOS.json")

    # [B] Full Verified Multi-Scale Potts Superposition Theorem (including b_10^(6) = 3 & T11_s8 b = 7!)
    full_gadgets = [
        ("T11_s5", 11, 5, 230, 1),
        ("T9_s6",   9, 6, 155, 2),
        ("T10_s6", 10, 6, 200, 3),
        ("T9_s7",   9, 7, 161, 2),
        ("T11_s8", 11, 8, 276, 7),
    ]
    solve_and_certify_sos(full_gadgets, 148, 138, "CERT_kappa33_MULTISCALE_SOS.json")

    # [C] Zero-float proof of tau_max(4,2) <= 16!
    certify_tau_max_42_zero_float()
