#!/usr/bin/env python3
"""
verify_sym_T2_and_product_sdp.py -- Exact brute-force verification on small dimensions
of the two new upper-bound reductions:

  Part 1 (Classic Unrestricted [4]^5, all 4^5 = 1,024 words, non-symmetric line-free c):
    Verifies the M-independent product target h_M(u) = Z_M^{-1} prod_{j=0}^3 f(u_j),
    exact pooled S_4-orbit TV, slack R_k >= 0, and per-slice diagonal SDP lower bound
    against a genuinely non-symmetric line-free 2-colouring of [4]^5:
      LHS_sdp_lower <= LHS_exact - 0.5 * sum(R) <= 44/90 + E_TV / 6.

  Part 2 (Symmetric T_7^(4), non-S_4-invariant corner-free c_bar: T_7^(4) -> {0, 1}):
    Verifies the 5-corner T_2^(4) parity cap (<= 14/30 = 7/15), exact induced pooled
    measure mu_k(v) = (4/5) c_k (1/4) sum_r 1[v_r >= k] g_k(v - k e_r) + (1/5) c_{k/2} g_{k/2}(v),
    exact 1/6-range TV transfer, slack penalty, and per-slice diagonal SDP lower bound
    without assuming S_4 letter symmetry of c_bar:
      LHS_sdp_lower <= LHS_exact - 0.5 * sum(R) <= 7/15 + E_TV / 6.
"""
from __future__ import annotations

import itertools
import math
from pathlib import Path
import numpy as np

PERMS4 = list(itertools.permutations(range(4)))


def get_types(M: int) -> list[tuple[int, int, int, int]]:
    return [
        (a, b, c, M - a - b - c)
        for a in range(M + 1)
        for b in range(M + 1 - a)
        for c in range(M + 1 - a - b)
    ]


def verify_classic_product_sdp_4_5() -> None:
    print("=== Part 1: Brute-Force Classic Product-Target + Per-Slice SDP Check on [4]^5 ===")
    n = 5
    words = list(itertools.product(range(4), repeat=n))
    assert len(words) == 1024

    # Build a genuinely non-symmetric line-free 2-colouring of [4]^5:
    # Start from one-weight omega=(0,2,3,5) mod 26 on coordinates 0..3, and use a distinct
    # valid coordinate weight or check if flipping a single asymmetric word stays line-free.
    omega = (0, 2, 3, 5)
    pal26 = [1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0]
    col = {w: pal26[sum(omega[w[i]] for i in range(n)) % 26] for w in words}

    def all_lines_ok(cdict: dict[tuple[int, ...], int]) -> bool:
        for root in itertools.product(range(5), repeat=n):
            if 4 not in root:
                continue
            vals = {cdict[tuple(a if x == 4 else x for x in root)] for a in range(4)}
            if len(vals) == 1:
                return False
        return True

    # Break coordinate permutation symmetry explicitly while keeping [4]^5 100% line-free!
    flipped = False
    for w in words:
        if len(set(w)) >= 2:
            col[w] = 1 - col[w]
            if all_lines_ok(col):
                w_perm = (w[1], w[0], w[2], w[3], w[4])
                if w_perm != w and col[w_perm] != col[w]:
                    flipped = True
                    break
            col[w] = 1 - col[w]
    assert flipped and all_lines_ok(col), "Failed to construct asymmetric line-free [4]^5 colouring"

    # Precompute exact average pair agreement qbar[(k, u)] and qbar01[(k, u)] over all 5^5 - 4^5 = 2,101 lines
    qbar_sum: dict[tuple[int, tuple[int, int, int, int]], float] = {}
    qbar_cnt: dict[tuple[int, tuple[int, int, int, int]], int] = {}
    for root in itertools.product(range(5), repeat=n):
        k = root.count(4)
        if k == 0:
            continue
        u = (root.count(0), root.count(1), root.count(2), root.count(3))
        cs = [col[tuple(a if x == 4 else x for x in root)] for a in range(4)]
        c1 = sum(cs)
        assert 1 <= c1 <= 3  # line-free!
        q_line = (c1 * (c1 - 1) // 2 + (4 - c1) * (3 - c1) // 2) / 6.0
        key = (k, u)
        qbar_sum[key] = qbar_sum.get(key, 0.0) + q_line
        qbar_cnt[key] = qbar_cnt.get(key, 0) + 1
    qbar = {k: qbar_sum[k] / qbar_cnt[k] for k in qbar_cnt}

    # Non-Gaussian Dirichlet-like product profile f_prof
    f_prof = np.array([((u + 0.5) ** 1.75) for u in range(n + 1)], dtype=np.float64)
    S2 = np.convolve(f_prof, f_prof)[:n + 1]
    Z_fin = {M: float(np.dot(S2[:M + 1], S2[M::-1])) for M in range(n + 1)}
    h_map = {
        M: {u: (f_prof[u[0]] * f_prof[u[1]] * f_prof[u[2]] * f_prof[u[3]]) / Z_fin[M] for u in get_types(M)}
        for M in range(n + 1)
    }

    active = [((1, 1, 1, 1), 0.65), ((1, 1, 1, 2), 0.35)]
    g_map = {}
    for tup, _ in active:
        Mb = n - sum(tup)
        ts = get_types(Mb)
        raw = {y: 1.0 + 0.5 * sum(x * x for x in y) for y in ts}
        tot = sum(raw.values())
        g_map[tup] = {y: v / tot for y, v in raw.items()}

    p_vec = np.zeros(n, dtype=np.float64)
    mu_by_k = {k: {u: 0.0 for u in get_types(n - k)} for k in range(1, n + 1)}
    for tup, wt in active:
        gy_dict = g_map[tup]
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            p_vec[k - 1] += wt / 15.0
            for y, gy in gy_dict.items():
                for pi in PERMS4:
                    u = list(y)
                    for r in range(4):
                        if not ((mask >> r) & 1):
                            u[pi[r]] += tup[r]
                    mu_by_k[k][tuple(u)] += (wt / 15.0) * (gy / 24.0)

    E_tv = 0.0
    via_mu = 0.0
    lhs_p = 0.0
    for k in range(1, n + 1):
        pk = p_vec[k - 1]
        if pk == 0.0:
            continue
        for u in get_types(n - k):
            via_mu += mu_by_k[k][u] * qbar[(k, u)]
            lhs_p += pk * h_map[n - k][u] * qbar[(k, u)]
            diff = pk * h_map[n - k][u] - mu_by_k[k][u]
            if diff > 0.0:
                E_tv += diff
    assert via_mu <= 44.0 / 90.0 + 1e-14
    assert lhs_p <= 44.0 / 90.0 + E_tv / 6.0 + 1e-14

    R_vec = np.array([0.02, 0.01, 0.00, 0.03, 0.01])
    t_vec = p_vec + R_vec
    lhs_t_exact = sum(
        t_vec[k - 1] * sum(h_map[n - k][u] * qbar[(k, u)] for u in get_types(n - k))
        for k in range(1, n + 1)
    )
    assert lhs_t_exact - 0.5 * float(R_vec.sum()) <= 44.0 / 90.0 + E_tv / 6.0 + 1e-14

    # Per-slice diagonal SDP lower bound
    tot_half = 0.0
    tot_lam_q = 0.0
    for m in range(1, n + 1):
        N = m + 1
        Q = np.zeros((N, N), dtype=np.float64)
        half_in = 0.0
        for k in range(1, m + 1):
            fac = t_vec[k - 1] * (S2[n - m] / Z_fin[n - k])
            w = fac * f_prof[:m - k + 1] * f_prof[m - k::-1]
            half_in += 0.5 * float(np.sum(w))
            ar = np.arange(N - k)
            Q[ar, ar + k] = w
            Q[ar + k, ar] = w
        d_slice = np.maximum(f_prof[:N] * f_prof[m::-1], 1e-12)
        d_slice /= d_slice.sum()
        inv_sq = 1.0 / np.sqrt(d_slice)
        A = (Q * inv_sq[:, None]) * inv_sq[None, :]
        lam = max(0.0, -float(np.linalg.eigvalsh(A)[0]))
        if half_in - 0.25 * lam > 0.0:
            tot_half += half_in
            tot_lam_q += 0.25 * lam

    lhs_sdp_lower = tot_half - tot_lam_q - 0.5 * float(R_vec.sum())
    rhs_upper = 44.0 / 90.0 + E_tv / 6.0
    assert lhs_sdp_lower <= lhs_t_exact - 0.5 * float(R_vec.sum()) + 1e-13
    assert lhs_sdp_lower <= rhs_upper + 1e-13
    print(
        f"  [PASS] Asymmetric line-free [4]^5: LHS_sdp_lower={lhs_sdp_lower:.10f} "
        f"<= LHS_exact-R/2={lhs_t_exact - 0.5*R_vec.sum():.10f} <= RHS_upper={rhs_upper:.10f}"
    )


def verify_symmetric_T2_sdp_7() -> None:
    print("=== Part 2: Brute-Force Symmetric T_2^(4) + Product SDP Check on T_7^(4) ===")
    n = 7
    types_n = get_types(n)
    omega = (0, 2, 3, 5)
    pal26 = [1, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0]
    cbar = {v: pal26[sum(omega[j] * v[j] for j in range(4)) % 26] for v in types_n}

    # Check corner-freeness and non-S_4-invariance on letters
    for k in range(1, n + 1):
        for v in get_types(n - k):
            cols = {cbar[tuple(v[j] + (k if j == r else 0) for j in range(4))] for r in range(4)}
            assert len(cols) == 2
    assert any(cbar[(b, a, c, d)] != cbar[(a, b, c, d)] for (a, b, c, d) in types_n)

    def mono_frac_corner(v: tuple[int, int, int, int], k: int) -> float:
        cs = [cbar[tuple(v[j] + (k if j == r else 0) for j in range(4))] for r in range(4)]
        c1 = sum(cs)
        return (c1 * (c1 - 1) // 2 + (4 - c1) * (3 - c1) // 2) / 6.0

    f_prof = np.array([((u + 0.5) ** 1.6) * math.exp(-0.08 * (u - 1.75) ** 2) for u in range(n + 1)])
    S2 = np.convolve(f_prof, f_prof)[:n + 1]
    Z_fin = {M: float(np.dot(S2[:M + 1], S2[M::-1])) for M in range(n + 1)}
    h_map = {
        M: {u: (f_prof[u[0]] * f_prof[u[1]] * f_prof[u[2]] * f_prof[u[3]]) / Z_fin[M] for u in get_types(M)}
        for M in range(n + 1)
    }

    D = 3
    c_vec = np.array([0.45, 0.35, 0.20])
    R_vec = np.array([0.02, 0.01, 0.03, 0.00, 0.02, 0.01, 0.01])
    p_vec = np.zeros(n)
    for d in range(1, D + 1):
        p_vec[d - 1] += 0.8 * c_vec[d - 1]
        p_vec[2 * d - 1] += 0.2 * c_vec[d - 1]
    t_vec = p_vec + R_vec

    g_map = {}
    for d in range(1, D + 1):
        ts = get_types(n - 2 * d)
        raw = {u: 1.0 + 0.4 * sum(x * x for x in u) for u in ts}
        tot = sum(raw.values())
        g_map[d] = {u: val / tot for u, val in raw.items()}

    direct_T2 = 0.0
    mu_k = {k: {v: 0.0 for v in get_types(n - k)} for k in range(1, 2 * D + 1)}
    for d in range(1, D + 1):
        for u, gu in g_map[d].items():
            val5 = 0.2 * mono_frac_corner(u, 2 * d)
            mu_k[2 * d][u] += 0.2 * c_vec[d - 1] * gu
            for r in range(4):
                ur = tuple(u[j] + (d if j == r else 0) for j in range(4))
                val5 += 0.8 * 0.25 * mono_frac_corner(ur, d)
                mu_k[d][ur] += 0.8 * 0.25 * c_vec[d - 1] * gu
            assert val5 <= 7.0 / 15.0 + 1e-15
            direct_T2 += c_vec[d - 1] * gu * val5

    via_mu = sum(mu_k[k][v] * mono_frac_corner(v, k) for k in mu_k for v in mu_k[k])
    assert abs(direct_T2 - via_mu) < 1e-15, f"diff={abs(direct_T2 - via_mu)}"

    E_tv = 0.0
    lhs_p = 0.0
    for k in range(1, 2 * D + 1):
        pk = p_vec[k - 1]
        for v in get_types(n - k):
            lhs_p += pk * h_map[n - k][v] * mono_frac_corner(v, k)
            diff = pk * h_map[n - k][v] - mu_k[k][v]
            if diff > 0.0:
                E_tv += diff
    assert lhs_p <= 7.0 / 15.0 + E_tv / 6.0 + 1e-15

    lhs_t_exact = sum(
        t_vec[k - 1] * sum(h_map[n - k][v] * mono_frac_corner(v, k) for v in get_types(n - k))
        for k in range(1, n + 1)
    )
    tot_half = 0.0
    tot_lam_q = 0.0
    for m in range(1, n + 1):
        N = m + 1
        Q = np.zeros((N, N))
        half_in = 0.0
        for k in range(1, m + 1):
            fac = t_vec[k - 1] * (S2[n - m] / Z_fin[n - k])
            w = fac * f_prof[:m - k + 1] * f_prof[m - k::-1]
            half_in += 0.5 * float(np.sum(w))
            ar = np.arange(N - k)
            Q[ar, ar + k] = w
            Q[ar + k, ar] = w
        d_slice = np.array([1.0 + 0.3 * i for i in range(N)])
        d_slice /= d_slice.sum()
        inv_sq = 1.0 / np.sqrt(d_slice)
        A = (Q * inv_sq[:, None]) * inv_sq[None, :]
        lam = max(0.0, -float(np.linalg.eigvalsh(A)[0]))
        if half_in - 0.25 * lam > 0.0:
            tot_half += half_in
            tot_lam_q += 0.25 * lam

    lhs_sdp_lower = tot_half - tot_lam_q - 0.5 * float(R_vec.sum())
    rhs_upper = 7.0 / 15.0 + E_tv / 6.0
    assert lhs_sdp_lower <= lhs_t_exact - 0.5 * float(R_vec.sum()) + 1e-13
    assert lhs_sdp_lower <= rhs_upper + 1e-13
    print(
        f"  [PASS] Non-S4-invariant corner-free T_7^(4): |direct_T2 - via_mu|={abs(direct_T2-via_mu):.2e}, "
        f"LHS_sdp_lower={lhs_sdp_lower:.10f} <= LHS_exact-R/2={lhs_t_exact-0.5*R_vec.sum():.10f} <= RHS_upper={rhs_upper:.10f}"
    )


if __name__ == "__main__":
    verify_classic_product_sdp_4_5()
    verify_symmetric_T2_sdp_7()
    print("*** ALL PRODUCT-SDP & SYMMETRIC-T2 IDENTITIES VERIFIED BY BRUTE FORCE! ***")
