#!/usr/bin/env python3
"""
test_mixture_and_floor.py --
1. Compute the EXACT theoretical flat-Toeplitz floor F(n) (with NO Lemma 4.2 TV penalty and
   NO exp(+k^2/2m) penalty, just exact P_k(m) shift across m!) for n = 1000..10000.
2. Compute the EXACT cutting-plane optimal diagonal D = sum c_r phi_r(i) on m=2500, n=5000, K=90
   to see how close optimal D^(m) gets to flat-Toeplitz!
"""
import math
import time
import numpy as np
from scipy.linalg import eig_banded
from scipy.optimize import linprog
from test_optimal_diag_sdp import build_W_banded, min_scale_for_D


def flat_toeplitz_floor(n, K, n_nodes=15):
    lg = np.array([math.lgamma(x + 1) for x in range(n + 1)], dtype=np.float64)
    log2 = math.log(2.0)
    half_w = int(4.2 * 0.5 * math.sqrt(float(n)))
    ms = np.unique(np.round(np.linspace(n // 2 - half_w, n // 2 + half_w, n_nodes)).astype(np.int64))
    Q = len(ms)
    edges = [int((ms[q] + ms[q + 1]) // 2) for q in range(Q - 1)]
    bounds_m = [max(K + 5, n // 2 - int(5.5 * 0.5 * math.sqrt(float(n))))] + edges + [min(n - 1, n // 2 + int(5.5 * 0.5 * math.sqrt(float(n))))]
    s_bins = np.zeros(Q)
    for q in range(Q):
        lo_b = bounds_m[q] if q == 0 else bounds_m[q] + 1
        hi_b = bounds_m[q + 1]
        s_bins[q] = sum(math.exp(lg[n] - lg[mm] - lg[n - mm] - n * log2) for mm in range(lo_b, hi_b + 1))

    # Flat-Toeplitz symbol: JUST P_k(m) / P_0(m)!
    syms = np.zeros((Q, K), dtype=np.float64)
    for q, m in enumerate(ms):
        m_int = int(m)
        logP0 = lg[n] - lg[m_int] - lg[n - m_int] - n * log2
        for k in range(1, K + 1):
            logPkm = lg[n - k] - lg[m_int - k] - lg[n - m_int] - (n - k) * log2
            syms[q, k - 1] = math.exp(logPkm - logP0)

    ks1 = np.arange(1, K + 1, dtype=np.float64)
    n_vars = K + Q
    obj = np.zeros(n_vars)
    obj[K:] = 0.25 * s_bins
    A_eq = np.zeros((1, n_vars))
    A_eq[0, :K] = 1.0
    b_eq = np.array([1.0])

    n_init = int(1.3 * K) + 20
    thetas_per_q = [list(np.linspace(0.0, math.pi, n_init)) for _ in range(Q)]
    Nfft = 1 << 14

    for rnd in range(8):
        rows = []
        for q in range(Q):
            ths = np.array(thetas_per_q[q])
            blk = np.zeros((len(ths), n_vars))
            blk[:, :K] = -2.0 * (np.cos(ths[:, None] * ks1[None, :]) * syms[q][None, :])
            blk[:, K + q] = -1.0
            rows.append(blk)
        res = linprog(obj, A_ub=np.vstack(rows), b_ub=np.zeros(sum(len(r) for r in rows)),
                      A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
        x = res.x
        t_vec = x[:K]
        true_a0 = np.zeros(Q)
        added = 0
        for q in range(Q):
            tau = np.zeros(K + 1)
            tau[1:] = syms[q] * t_vec
            g = 2.0 * np.real(np.fft.rfft(tau, n=Nfft))
            idx_min = int(np.argmin(g))
            a0_ex = max(0.0, -float(g[idx_min]))
            true_a0[q] = a0_ex
            if a0_ex - x[K + q] > 1e-6:
                g_l, g_r = np.roll(g, 1), np.roll(g, -1)
                idxs = np.where((g <= g_l) & (g <= g_r) & (g < -x[K + q] - 1e-6))[0]
                idxs = idxs[np.argsort(g[idxs])[:8]] if len(idxs) else np.array([idx_min])
                for ii in idxs:
                    thetas_per_q[q].append(2.0 * math.pi * int(ii) / Nfft)
                    added += 1
        val = float(obj[K:] @ true_a0)
        if added == 0:
            break
    # Check max active k and mean k
    k_mean = float(np.sum(ks1 * t_vec))
    k_max = int(np.max(np.where(t_vec > 1e-5)[0]) + 1)
    print(f"FLAT-TOEPLITZ FLOOR n={n:6,d} K={K:3d}: min_avg_a0/4 = {val:.6f} (gap vs 1/90={1/90-val:+.6f}) mean_k={k_mean:.1f} max_k={k_max}", flush=True)
    return val, t_vec


def test_cutting_plane_diag(n, m, K):
    lg = np.array([math.lgamma(x + 1) for x in range(n + 1)], dtype=np.float64)
    t = np.zeros(K + 1)
    for k in range(1, K + 1):
        t[k] = K + 1 - k
    t /= t.sum()
    ab_W, pm, P0 = build_W_banded(m, n, t, lg, T_sig=5.5)
    N = ab_W.shape[1]
    u = (np.arange(N) - (N - 1) / 2.0) / math.sqrt(m / 4.0)

    # Basis of 12 smooth symmetric probability distributions on 0..N-1
    basis = []
    for beta in [0.25, 0.4, 0.55, 0.7, 0.85, 1.0]:
        b = pm ** beta
        b /= b.sum()
        basis.append(b)
    for W_s, p in [(1.2, 1.5), (1.5, 1.5), (1.8, 1.5), (2.2, 2.5), (1.8, 4.0), (2.5, 4.0)]:
        lp = -((np.abs(u) / W_s) ** p)
        lp -= lp.max()
        b = np.exp(lp)
        b /= b.sum()
        basis.append(b)
    B = np.array(basis)  # (R, N)
    R = len(basis)

    # Cutting plane LP: min sum c_r s.t. sum c_r (v^T diag(b_r) v) >= -v^T W v!
    # Start with feasible c from beta=0.7!
    cuts_A = []
    cuts_b = []
    # Initial 20 random/Fourier test vectors
    for freq in np.linspace(0.02, math.pi, 25):
        v = np.cos(freq * np.arange(N)) * np.sqrt(pm)
        # Compute v^T W v
        vWv = 0.0
        for k in range(1, K + 1):
            vWv += 2.0 * float(np.sum(ab_W[k, :-k] * v[:-k] * v[k:]))
        cuts_A.append(-(B @ (v * v)))
        cuts_b.append(vWv)  # -sum c_r (b_r . v^2) <= v^T W v  <=> sum c_r (b_r . v^2) >= -v^T W v

    obj = np.ones(R)
    for it in range(30):
        res = linprog(obj, A_ub=np.array(cuts_A), b_ub=np.array(cuts_b), bounds=(0, None), method="highs")
        c = res.x
        D = c @ B + 1e-12
        # Check exact min eigenvalue of D + W (wait: eig_banded works on D + W directly!)
        ab_DW = ab_W.copy()
        ab_DW[0, :] = D
        evals, evecs = eig_banded(ab_DW, lower=True, select="i", select_range=(0, 3), check_finite=False)
        min_ev = float(evals[0])
        if min_ev >= -1e-7:
            break
        for j in range(4):
            if evals[j] < -1e-7:
                v = evecs[:, j]
                # Exact v^T W v = evals[j] - v^T D v!
                vWv = float(evals[j] - np.sum(D * v * v))
                cuts_A.append(-(B @ (v * v)))
                cuts_b.append(vWv)
    D = c @ B
    D /= D.sum()
    exact_val = min_scale_for_D(ab_W, D) / 4.0
    print(f"CUTTING-PLANE 12-BASIS SDP (n={n}, m={m}, K={K}): Tr(D)/4 = {exact_val:.7f} (active basis={[(i, round(float(c[i]/c.sum()),3)) for i in range(R) if c[i] > 1e-5]})", flush=True)


if __name__ == "__main__":
    print("=== 1. EXACT THEORETICAL FLAT-TOEPLITZ FLOOR F(n) (NO TV, NO exp(+k^2/2m)) ===", flush=True)
    for n, K in [(10000, 200), (7000, 180), (5000, 160), (4000, 140), (3000, 120), (2000, 100), (1500, 90), (1000, 80)]:
        flat_toeplitz_floor(n, K)
    print("\n=== 2. CUTTING-PLANE OPTIMAL DIAGONAL SDP ===", flush=True)
    test_cutting_plane_diag(10000, 5000, 90)
    test_cutting_plane_diag(5000, 2500, 90)
    test_cutting_plane_diag(5000, 2570, 90)
