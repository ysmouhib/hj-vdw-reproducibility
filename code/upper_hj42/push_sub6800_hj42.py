#!/usr/bin/env python3
r"""
push_sub6800_hj42.py -- Smash right past 7,000 into the 6,600..6,900 range on HJ(4, 2)!
Key fix discovered by diag_halo10_gap.py:
  1. Non-uniform 17-node RIGHT-DENSE quadrature in the LP:
       z = [-3.2, -1.6, -0.6, 0.0, 0.5, 1.0, 1.4, 1.8, 2.15, 2.5, 2.85, 3.2, 3.55, 3.9, 4.3, 4.7, 5.1]
     with EXACT integral bin weights s_bins[q], eliminating the +0.00020 upper-tail LP mismatch!
  2. Halo10b basis (beta down to 0.03 + wide flat-top super-Gaussian) to match Flat-Toeplitz even at z >= +3.0!
  3. Exact per-m tightened banded Cholesky + explicit Numba Gershgorin residual check + 2 exact-Fraction SOS quartics!
  4. Clip every integer m at max(0, Q_m) (since q(k,m) >= 0 trivially).
"""
import json
import math
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.linalg import cholesky_banded, eig_banded, LinAlgError
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, lil_matrix, hstack, vstack, eye

from test_general_a_hj42 import NONEMPTY_MASKS
from push_cholesky_hj42 import gershgorin_banded_residual
from push_sub6k_hj42 import build_W_and_H_from_d, build_W_raw, find_min_lam, gen_smart_tuples
from push_ultimate_hj42 import exact_tv_tuple_sos
from push_sub7k_hj42 import build_sos_library_3, tighten_lam

OUT = Path(__file__).resolve().parent / "out"
OUT.mkdir(parents=True, exist_ok=True)


def build_basis_10b(m, lo, hi, lg):
    """10 smooth symmetric probability profiles on [lo, hi], including ultra-wide beta=0.03 for z >= +3!"""
    log2 = math.log(2.0)
    idx = np.arange(lo, hi + 1, dtype=np.int64)
    N = len(idx)
    lpm = lg[m] - lg[idx] - lg[m - idx] - m * log2
    au = np.abs((idx - 0.5 * m) / math.sqrt(0.25 * m))

    B = np.empty((10, N), dtype=np.float64)
    for r, beta in enumerate((1.0, 0.72, 0.48, 0.28, 0.12, 0.03)):
        lp = beta * lpm
        lp -= np.max(lp)
        v = np.exp(lp)
        B[r] = v / np.sum(v)
    for r, (W_s, p_pow) in enumerate(((1.15, 1.4), (1.45, 1.6), (2.4, 3.5), (3.4, 5.0)), start=6):
        lp = -((au / W_s) ** p_pow)
        lp -= np.max(lp)
        v = np.exp(lp)
        B[r] = v / np.sum(v)
    return B


def solve_halo10b_sdp(m, n, t, active_ks, lg, T_sig=7.0):
    K = len(t) - 1
    T = int(T_sig * 0.5 * math.sqrt(float(m))) + K
    lo, hi = max(0, m // 2 - T), min(m, m // 2 + T)
    N = hi - lo + 1
    B = build_basis_10b(m, lo, hi, lg)
    ab_W = build_W_raw(m, n, lo, hi, t, active_ks, lg)
    R = B.shape[0]

    cuts_A, cuts_b = [], []
    ar = np.arange(N, dtype=np.float64)
    for bi in (0, 3, 5):
        sq = np.sqrt(B[bi])
        for freq in np.linspace(0.02, math.pi, 16):
            v = np.cos(freq * ar) * sq
            vWv = sum(2.0 * float(np.sum(ab_W[k, :-k] * v[:-k] * v[k:])) for k in active_ks if k < N)
            cuts_A.append(-(B @ (v * v)))
            cuts_b.append(vWv)

    obj = np.ones(R)
    c = np.zeros(R)
    c[0], c[3] = 0.8, 0.2
    for it in range(34):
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


def solve_right_dense_lp(n, K_tup, K_R, max_a=42, max_spread=16, max_rounds=9, tv_scale=0.855):
    """17-node RIGHT-DENSE Flat-Toeplitz LP capturing the exact z in [+1.5, +5.1] exponential curvature!"""
    t0 = time.perf_counter()
    tuples = gen_smart_tuples(K_tup, max_a=max_a, max_spread=max_spread)
    nt = len(tuples)
    K = K_R
    lg = np.array([math.lgamma(x + 1) for x in range(n + 1)], dtype=np.float64)
    log2 = math.log(2.0)

    z_grid = np.array([-3.2, -1.6, -0.6, 0.0, 0.5, 1.0, 1.4, 1.8, 2.15, 2.5, 2.85, 3.2, 3.55, 3.9, 4.3, 4.7, 5.1])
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
    print(f"LP(RD17) n={n:6,d} K_tup={K_tup} K_R={K_R} (#tup={nt:5,d}, act={len(active):3d}) [{dt:4.1f}s]: "
          f"mrg_est={best_mrg:+.6f} (a0_rd/4={a0_loss:.5f}, tv_est/6={tv_loss_est:.5f}, sumR={sum_R:.4f})", flush=True)
    return best_mrg, active, t_vec


def certify_halo10b_exact(n, active_tuples, t_vec, sos_lib, m_sig=5.6, T_sig=7.0):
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

    # Right-dense 33 coarse nodes for Halo10b SDP!
    z_c = np.concatenate([np.linspace(-m_sig, 1.5, 16, endpoint=False), np.linspace(1.5, m_sig, 17)])
    coarse_ms = np.unique(np.clip(np.round(n / 2.0 + z_c * 0.5 * math.sqrt(float(n))).astype(np.int64), m_min, m_max))
    if coarse_ms[0] > m_min:
        coarse_ms = np.insert(coarse_ms, 0, m_min)
    if coarse_ms[-1] < m_max:
        coarse_ms = np.append(coarse_ms, m_max)

    coarse_ws = np.zeros((len(coarse_ms), 10), dtype=np.float64)
    coarse_lams = np.zeros(len(coarse_ms), dtype=np.float64)
    for ic, cm in enumerate(coarse_ms):
        w_c, lam_c = solve_halo10b_sdp(int(cm), n, t, active_ks, lg, T_sig=T_sig)
        coarse_ws[ic] = w_c
        coarse_lams[ic] = lam_c

    tot_qm = 0.0
    tot_lam_q = 0.0
    tot_eps_q = 0.0
    max_eps = 0.0
    n_clip = 0
    prev_lam = float(coarse_lams[0])
    for m in range(m_min, m_max + 1):
        wm = np.array([float(np.interp(m, coarse_ms, coarse_ws[:, r])) for r in range(10)], dtype=np.float64)
        wm = np.maximum(0.0, wm)
        wm /= wm.sum()
        T = int(T_sig * 0.5 * math.sqrt(float(m))) + K
        lo, hi = max(0, m // 2 - T), min(m, m // 2 + T)
        B = build_basis_10b(m, lo, hi, lg)
        d = wm @ B
        ab, P0, half_in = build_W_and_H_from_d(m, n, lo, hi, t, active_ks, lg, d)
        lam_seed = float(np.interp(m, coarse_ms, coarse_lams))
        lam_used, L_ab = tighten_lam(ab, min(lam_seed, prev_lam * 1.05 + 1e-4))
        prev_lam = lam_used
        eps = float(gershgorin_banded_residual(L_ab, ab, lam_used))
        assert float(np.min(L_ab[0, :])) > 0.0
        if eps > max_eps:
            max_eps = eps
        qm = half_in - 0.25 * (lam_used + eps) * P0
        if qm > 0.0:
            tot_qm += qm
            tot_lam_q += 0.25 * (lam_used + eps) * P0
            tot_eps_q += 0.25 * eps * P0
        else:
            n_clip += 1

    lhs_lower = tot_qm - 0.5 * sum_R
    margin = lhs_lower - rhs_upper
    dt = time.perf_counter() - t0
    status = f"*** RD17+HALO10B CERTIFIED HJ(4,2) <= {n:,d} ***" if margin > 0 else "FAIL"
    print(f"  [HALO10B-RD17 n={n:,d} K_R={K}] m in [{m_min:,d},{m_max:,d}] ({m_max-m_min+1} ints, clip={n_clip}, tv_t={dt_tv:.1f}s) [{dt:.1f}s]:\n"
          f"    LHS_lower = {lhs_lower:.10f} (Lam/4={tot_lam_q:.7f}, sumR={sum_R:.5f}, Gersh={tot_eps_q:.2e}, max_eps={max_eps:.2e})\n"
          f"    RHS_upper = {rhs_upper:.10f} (SOS-Quartic_TV/6={tv_sos/6.0:.7f})\n"
          f"    MARGIN    = {margin:+.10f} -> {status}", flush=True)
    return margin, coarse_ms.tolist(), coarse_ws.tolist()


if __name__ == "__main__":
    sos_lib = build_sos_library_3()
    sos_ser = [dict(r=str(q["r"]), v=str(q["v"]), w=str(q["w"])) for q in sos_lib]

    print("\n=== SMASH BELOW 7,000: 17-NODE RIGHT-DENSE LP + HALO10B + 2 EXACT-RATIONAL SOS QUARTICS ===", flush=True)
    best_n = 7_100
    best_cert = None

    for n, K_tup, K_R, ma in [
        (7000, 130, 165, 42),
        (6900, 128, 160, 42),
        (6800, 125, 155, 40),
        (6700, 125, 155, 40),
        (6600, 120, 150, 40),
    ]:
        mrg_est, active, t_vec = solve_right_dense_lp(n, K_tup, K_R, max_a=ma, max_spread=16, max_rounds=9, tv_scale=0.855)
        if active is None:
            continue
        if mrg_est > -0.0001:
            mrg_ex, cms, cws = certify_halo10b_exact(n, active, t_vec, sos_lib)
            if mrg_ex > 0.0:
                best_n = n
                best_cert = dict(n=n, K_tup=K_tup, K_R=K_R, max_a=ma, basis="halo10b",
                                 active=[[list(a), w] for a, w in active],
                                 t_vec=t_vec.tolist(), coarse_ms=cms, coarse_ws=cws,
                                 sos_specs=sos_ser, margin=mrg_ex)
                (OUT / f"CERT_HJ42_RD17_n{n}_KR{K_R}.json").write_text(json.dumps(best_cert))
            elif mrg_ex < -0.00025:
                break
        else:
            break

    if best_cert is not None:
        print(f"\n=== EXACT DOWNWARD POLISH FROM n={best_n:,d} ===", flush=True)
        active = [(tuple(a), w) for a, w in best_cert["active"]]
        t_vec = np.array(best_cert["t_vec"], dtype=np.float64)
        cur_n = best_n
        for step in [50, 15, 5, 1]:
            while cur_n - step >= 5500:
                mrg_ex, cms, cws = certify_halo10b_exact(cur_n - step, active, t_vec, sos_lib)
                if mrg_ex > 0.0:
                    cur_n -= step
                    best_cert["certified_n"] = cur_n
                    best_cert["coarse_ms"] = cms
                    best_cert["coarse_ws"] = cws
                    best_cert["margin"] = mrg_ex
                else:
                    break
        (OUT / f"CERT_HJ42_RD17_BEST_n{cur_n}.json").write_text(json.dumps(best_cert))
        print(f"\n*** FINAL RD17+HALO10B WORLD RECORD CERTIFIED: HJ(4, 2) <= {cur_n:,d} ***", flush=True)
