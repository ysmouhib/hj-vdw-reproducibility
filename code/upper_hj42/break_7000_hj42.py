#!/usr/bin/env python3
r"""
break_7000_hj42.py -- Laser-targeted sweep to break HJ(4, 2) <= 7,000 (targeting ~6,800..6,950)!
Tests:
  1. Sweet-spot narrower K_R in [105, 115, 125, 135] at n = 7,000.
  2. Empirical finite-m Halo damping exp(+c_damp * k^2 / (2*m)) with c_damp in [0.0, 0.05, 0.10, 0.16]
     in the 17-node right-dense LP so HiGHS does NOT dump R_k mass at large k where z>=+2.5 blows up!
  3. Certifies the winning kernel with ZERO-SECANT per-m tightened Halo10b + explicit Numba Gershgorin
     + 2 exact-Fraction SOS quartics, then polishes downward by 50, 20, 5, 1 to the exact integer!
"""
import json
import math
import time
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, lil_matrix, hstack, vstack, eye

from push_sub6k_hj42 import gen_smart_tuples
from push_sub7k_hj42 import build_sos_library_3
from push_sub6800_hj42 import certify_halo10b_exact

OUT = Path(__file__).resolve().parent / "out"
OUT.mkdir(parents=True, exist_ok=True)


def solve_damped_rd17_lp(n, K_tup, K_R, c_damp=0.08, max_a=40, max_spread=16, max_rounds=8, tv_scale=0.855):
    t0 = time.perf_counter()
    tuples = gen_smart_tuples(K_tup, max_a=max_a, max_spread=max_spread)
    nt = len(tuples)
    K = K_R
    lg = np.array([math.lgamma(x + 1) for x in range(n + 1)], dtype=np.float64)
    log2 = math.log(2.0)

    z_grid = np.array([-3.0, -1.5, -0.5, 0.0, 0.5, 1.0, 1.4, 1.8, 2.15, 2.5, 2.85, 3.2, 3.6, 4.0, 4.5, 5.0])
    ms = np.unique(np.round(n / 2.0 + z_grid * 0.5 * math.sqrt(float(n))).astype(np.int64))
    ms = ms[(ms >= K + 10) & (ms <= n - 1)]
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

    # Damped flat-Toeplitz symbol: (P_k(m)/P_0(m)) * exp(c_damp * k^2 / (2*m))
    # For z <= 2.0, Halo10b matches flat-Toeplitz to 0.2%; finite-m inflation hits mainly at z > 2.0!
    syms = np.zeros((Q, K), dtype=np.float64)
    for q, m in enumerate(ms):
        m_int = int(m)
        z = (m_int - 0.5 * n) / (0.5 * math.sqrt(float(n)))
        # Stronger damping on the right tail where finite-m deviates most from flat-Toeplitz
        cd_q = c_damp * (1.0 + max(0.0, z - 1.5))
        logP0 = lg[n] - lg[m_int] - lg[n - m_int] - n * log2
        for k in range(1, K + 1):
            logPkm = lg[n - k] - lg[m_int - k] - lg[n - m_int] - (n - k) * log2
            syms[q, k - 1] = math.exp((logPkm - logP0) + cd_q * (k * k) / (2.0 * m_int))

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
    print(f"LP(DAMP={c_damp:.2f}) n={n:5,d} Kt={K_tup} KR={K_R} (#t={nt:5,d}, act={len(active):2d}) [{dt:4.1f}s]: "
          f"mrg_lp={best_mrg:+.6f} (a0/4={a0_loss:.5f}, tv/6={tv_loss_est:.5f}, sumR={sum_R:.4f})", flush=True)
    return best_mrg, active, t_vec


if __name__ == "__main__":
    sos_lib = build_sos_library_3()
    sos_ser = [dict(r=str(q["r"]), v=str(q["v"]), w=str(q["w"])) for q in sos_lib]

    print("\n=== SWEEP TO BREAK HJ(4, 2) <= 7,000 ===", flush=True)
    best_mrg_7k = -1e9
    best_7k_cert = None
    # Test sweet-spot (K_tup, K_R, c_damp) at n = 7,000!
    for K_tup, K_R, cd in [
        (115, 115, 0.00),
        (120, 125, 0.05),
        (125, 135, 0.08),
        (125, 140, 0.12),
        (105, 105, 0.00),
        (125, 130, 0.03),
    ]:
        mrg_lp, active, t_vec = solve_damped_rd17_lp(7000, K_tup, K_R, c_damp=cd, max_a=40, max_spread=16, max_rounds=8)
        if active is None:
            continue
        mrg_ex, cms, cws = certify_halo10b_exact(7000, active, t_vec, sos_lib)
        if mrg_ex > best_mrg_7k:
            best_mrg_7k = mrg_ex
            best_7k_cert = dict(n=7000, K_tup=K_tup, K_R=K_R, c_damp=cd, basis="halo10b",
                                active=[[list(a), w] for a, w in active],
                                t_vec=t_vec.tolist(), coarse_ms=cms, coarse_ws=cws,
                                sos_specs=sos_ser, margin=mrg_ex)
            if mrg_ex > 0.0:
                (OUT / f"CERT_HJ42_7000_KR{K_R}_cd{int(cd*100)}.json").write_text(json.dumps(best_7k_cert))

    print(f"\nBest margin at n=7,000: {best_mrg_7k:+.8f} (KR={best_7k_cert['K_R']}, cd={best_7k_cert['c_damp']})", flush=True)

    # Now polish downward from 7,000 (or 7,100 if 7,000 barely missed) using the winning kernel!
    if best_mrg_7k > 0.0:
        # Also re-optimize LP at 6,800 with the winning (K_R, c_damp)!
        win_KR = best_7k_cert["K_R"]
        win_Kt = best_7k_cert["K_tup"]
        win_cd = best_7k_cert["c_damp"]
        cur_cert = best_7k_cert
        cur_n = 7000
        for n_try in [6850, 6700, 6550]:
            _, act2, t2 = solve_damped_rd17_lp(n_try, win_Kt, win_KR, c_damp=win_cd, max_a=40, max_spread=16, max_rounds=8)
            if act2 is not None:
                mrg2, cms2, cws2 = certify_halo10b_exact(n_try, act2, t2, sos_lib)
                if mrg2 > 0.0:
                    cur_n = n_try
                    cur_cert = dict(n=n_try, K_tup=win_Kt, K_R=win_KR, c_damp=win_cd, basis="halo10b",
                                    active=[[list(a), w] for a, w in act2],
                                    t_vec=t2.tolist(), coarse_ms=cms2, coarse_ws=cws2,
                                    sos_specs=sos_ser, margin=mrg2)
                    (OUT / f"CERT_HJ42_SUB7K_n{n_try}.json").write_text(json.dumps(cur_cert))
                else:
                    break
        # Exact integer downward polish!
        active = [(tuple(a), w) for a, w in cur_cert["active"]]
        t_vec = np.array(cur_cert["t_vec"], dtype=np.float64)
        for step in [50, 15, 5, 1]:
            while cur_n - step >= 5500:
                mrg_p, cms_p, cws_p = certify_halo10b_exact(cur_n - step, active, t_vec, sos_lib)
                if mrg_p > 0.0:
                    cur_n -= step
                    cur_cert["certified_n"] = cur_n
                    cur_cert["coarse_ms"] = cms_p
                    cur_cert["coarse_ws"] = cws_p
                    cur_cert["margin"] = mrg_p
                else:
                    break
        (OUT / f"CERT_HJ42_FINAL_BEST_n{cur_n}.json").write_text(json.dumps(cur_cert))
        print(f"\n*** FINAL BREAKTHROUGH WORLD RECORD: HJ(4, 2) <= {cur_n:,d} ***", flush=True)
    else:
        # Polish up from 7,000 to find exact integer threshold < 7,100!
        active = [(tuple(a), w) for a, w in best_7k_cert["active"]]
        t_vec = np.array(best_7k_cert["t_vec"], dtype=np.float64)
        for n_try in [7020, 7040, 7060, 7080]:
            mrg_p, cms_p, cws_p = certify_halo10b_exact(n_try, active, t_vec, sos_lib)
            if mrg_p > 0.0:
                cur_n = n_try
                best_7k_cert["certified_n"] = cur_n
                best_7k_cert["coarse_ms"] = cms_p
                best_7k_cert["coarse_ws"] = cws_p
                best_7k_cert["margin"] = mrg_p
                for step in [5, 1]:
                    while cur_n - step >= 7000:
                        mrg_q, cms_q, cws_q = certify_halo10b_exact(cur_n - step, active, t_vec, sos_lib)
                        if mrg_q > 0.0:
                            cur_n -= step
                            best_7k_cert["certified_n"] = cur_n
                            best_7k_cert["coarse_ms"] = cms_q
                            best_7k_cert["coarse_ws"] = cws_q
                            best_7k_cert["margin"] = mrg_q
                        else:
                            break
                (OUT / f"CERT_HJ42_FINAL_BEST_n{cur_n}.json").write_text(json.dumps(best_7k_cert))
                print(f"\n*** FINAL WORLD RECORD: HJ(4, 2) <= {cur_n:,d} ***", flush=True)
                break
