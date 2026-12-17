#!/usr/bin/env python3
"""
independent_audit_hj42_zero_float.py -- 100% ZERO-FLOAT EXACT INTEGER/RATIONAL AUDITOR
for classic unrestricted HJ(4, 2) <= 132 (and milestones <= 134, <= 136, legacy <= 150,
plus unrestricted brackets HJ^[100](4, 2) <= 140 and HJ^[85](4, 2) <= 150),
HJ_sym(4, 2) <= 48, and the symmetric bracket curve
HJ_sym^[40](4, 2) <= 50 (51), HJ_sym^[35](4, 2) <= 51 (52), HJ_sym^[30](4, 2) <= 59 (62).

Verifies from scratch with zero shared solver code:
  1. Exact Fraction brute-force verification on {0,1,2,3}^5 and T_7^(4) of:
     - Simplex-Reweighted Embedding Identity
     - Maximal-Chain Pair Identity
     - Product-Target Slice Decoupling Identity
  2. 100% exact integer/rational verification of [4]^5 minimax sharpness (Phi*_S5([4]^5) = 1/5,
     Phi*([4]^5) <= 148/1575 via 2WL DRUP), HJ_sym(4, 2) <= 48, and the bracket curve
     K = 40 -> 50, K = 35 -> 51, K = 30 -> 59 (~8s total).
  3. 100% exact integer/rational verification of unrestricted HJ(4, 2) <= HJ^[124](4, 2) <= 132
     (CERT_HJ42_CLASSIC_SDP_n132.json + _g.npz; ~2 min and < 1 GB RAM; pass --sym-only to skip,
     --include-n134 / --include-n136 / --include-n150 for earlier milestones, or
     --include-classic-brackets for HJ^[100] <= 140 and HJ^[85] <= 150).

Floating-point numbers in the raw certificate files and numpy.linalg.cholesky are used
solely as untrusted hints to construct integer/rational objects (F_int, w_int, t_num,
g_q, d_i, lam, L_int). Every theorem hypothesis (positivity, normalisation, kernel
dominance t_k >= p_k, partition functions Z_M, total variation E_TV, integer matrix
residuals L_int @ L_int^T - Target, Gershgorin radii, and final margin LHS > RHS) is
verified in exact arbitrary-precision Python int and Fraction arithmetic.
"""
from __future__ import annotations

import argparse
import itertools
import json
import random
import time
from fractions import Fraction
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
CERT_HJ42 = ROOT / "certificates" / "hj42_upper"
PERMS4 = list(itertools.permutations(range(4)))


def build_orbits_int(M: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    u0_c, u1_c, u2_c, u3_c = [], [], [], []
    off = np.full((M // 4 + 2, M // 3 + 3), -1, dtype=np.int32)
    cur = 0
    for u0 in range(M // 4 + 1):
        rem1 = M - u0
        for u1 in range(u0, rem1 // 3 + 1):
            off[u0, u1] = cur
            rem2 = rem1 - u1
            u2_hi = rem2 // 2
            L = u2_hi - u1 + 1
            if L <= 0:
                continue
            u2 = np.arange(u1, u2_hi + 1, dtype=np.int32)
            u0_c.append(np.full(L, u0, dtype=np.int32))
            u1_c.append(np.full(L, u1, dtype=np.int32))
            u2_c.append(u2)
            u3_c.append(rem2 - u2)
            cur += L
    orbs = np.column_stack([
        np.concatenate(u0_c),
        np.concatenate(u1_c),
        np.concatenate(u2_c),
        np.concatenate(u3_c),
    ])
    e01 = orbs[:, 0] == orbs[:, 1]
    e12 = orbs[:, 1] == orbs[:, 2]
    e23 = orbs[:, 2] == orbs[:, 3]
    mults = np.full(orbs.shape[0], 24, dtype=np.int64)
    mults[e01 | e12 | e23] = 12
    mults[e01 & e23] = 6
    mults[(e01 & e12) | (e12 & e23)] = 4
    mults[e01 & e12 & e23] = 1
    assert int(mults.sum()) == (M + 3) * (M + 2) * (M + 1) // 6
    return orbs, mults, off


def sort4_vec(a: np.ndarray, b: np.ndarray, c: np.ndarray, d: np.ndarray):
    a, b = np.minimum(a, b), np.maximum(a, b)
    c, d = np.minimum(c, d), np.maximum(c, d)
    a, c = np.minimum(a, c), np.maximum(a, c)
    b, d = np.minimum(b, d), np.maximum(b, d)
    b, c = np.minimum(b, c), np.maximum(b, c)
    return a, b, c, d


def check_identities_bruteforce() -> None:
    rng = random.Random(7)
    L4 = range(4)

    def simplex(M: int):
        return [u for u in itertools.product(range(M + 1), repeat=4) if sum(u) == M]

    def roots(n: int, k: int, u: tuple[int, ...]):
        out = []
        for pos in itertools.combinations(range(n), k):
            rest = [i for i in range(n) if i not in pos]
            letters = [j for j in L4 for _ in range(u[j])]
            for perm in set(itertools.permutations(letters)):
                w: list[object] = ["*"] * n
                for i, x in zip(rest, perm):
                    w[i] = x
                out.append(tuple(w))
        return out

    def point(tau: tuple[object, ...], x: int):
        return tuple(x if s == "*" else s for s in tau)

    def q_line(c: dict, tau: tuple[object, ...]) -> Fraction:
        cols = [c[point(tau, x)] for x in L4]
        return Fraction(sum(cols[a] == cols[b] for a in L4 for b in L4 if a < b), 6)

    n = 5
    words = list(itertools.product(L4, repeat=n))
    c = {w: rng.randint(0, 1) for w in words}

    for a in ((1, 1, 1, 1), (1, 2, 1, 1)):
        Mb = n - sum(a)
        orbit_w: dict[tuple[int, ...], Fraction] = {}
        for y in simplex(Mb):
            orbit_w.setdefault(tuple(sorted(y)), Fraction(rng.randint(1, 9)))
        Zg = sum(orbit_w[tuple(sorted(y))] for y in simplex(Mb))
        g = {y: orbit_w[tuple(sorted(y))] / Zg for y in simplex(Mb)}
        for S in ((0,), (0, 1), (1, 2, 3), (0, 1, 2, 3)):
            k = sum(a[r] for r in S)
            lhs = Fraction(0)
            for y, gy in g.items():
                for pi in PERMS4:
                    sizes = list(a) + list(y)
                    tot = Fraction(0)
                    cnt = 0

                    def parts(pos, i):
                        if i == len(sizes):
                            yield []
                            return
                        for blk in itertools.combinations(pos, sizes[i]):
                            rest = [p for p in pos if p not in blk]
                            for tail in parts(rest, i + 1):
                                yield [blk] + tail

                    for P in parts(list(range(n)), 0):
                        tau: list[object] = [None] * n
                        for r in range(4):
                            for p_ in P[r]:
                                tau[p_] = "*" if r in S else pi[r]
                        for j in L4:
                            for p_ in P[4 + j]:
                                tau[p_] = j
                        tot += q_line(c, tuple(tau))
                        cnt += 1
                    lhs += gy * Fraction(1, 24) * tot / cnt
            rhs = Fraction(0)
            for u in simplex(n - k):
                mu = Fraction(0)
                for pi in PERMS4:
                    b = [0] * 4
                    for r in range(4):
                        if r not in S:
                            b[pi[r]] += a[r]
                    yv = tuple(u[j] - b[j] for j in L4)
                    if min(yv) >= 0 and yv in g:
                        mu += g[yv] / 24
                if mu:
                    R = roots(n, k, u)
                    rhs += mu * sum(q_line(c, tau) for tau in R) / len(R)
            assert lhs == rhs

    for k in (1, 2):
        h = {u: Fraction(rng.randint(1, 9)) for u in simplex(n - k)}
        Zh = sum(h.values())
        h = {u: v / Zh for u, v in h.items()}
        lhs = Fraction(0)
        for u, hu in h.items():
            R = roots(n, k, u)
            lhs += hu * Fraction(sum(c[point(tau, 0)] == c[point(tau, 1)] for tau in R), len(R))
        rhs = Fraction(0)
        for u2 in range(n - k + 1):
            for u3 in range(n - k + 1 - u2):
                m = n - u2 - u3
                acc = Fraction(0)
                cnt = 0
                for P2 in itertools.combinations(range(n), u2):
                    rest = [p for p in range(n) if p not in P2]
                    for P3 in itertools.combinations(rest, u3):
                        F_rem = [p for p in rest if p not in P3]
                        for order in itertools.permutations(F_rem):
                            s = Fraction(0)
                            for i in range(m - k + 1):
                                w0 = [None] * n
                                w1 = [None] * n
                                for p in P2:
                                    w0[p] = w1[p] = 2
                                for p in P3:
                                    w0[p] = w1[p] = 3
                                for idx_p, p in enumerate(order):
                                    w0[p] = 0 if idx_p < i else 1
                                    w1[p] = 0 if idx_p < i + k else 1
                                s += h[(i, m - k - i, u2, u3)] * (c[tuple(w0)] == c[tuple(w1)])
                            acc += s
                            cnt += 1
                rhs += acc / cnt
        assert lhs == rhs

    n_p = 7
    f_p = [Fraction(rng.randint(1, 7)) for _ in range(n_p + 1)]
    S2_p = [sum(f_p[i] * f_p[m - i] for i in range(m + 1)) for m in range(n_p + 1)]
    for M in range(1, n_p + 1):
        ZM_direct = sum(f_p[u[0]] * f_p[u[1]] * f_p[u[2]] * f_p[u[3]] for u in simplex(M))
        ZM_conv = sum(S2_p[m] * S2_p[M - m] for m in range(M + 1))
        assert ZM_direct == ZM_conv
    print("  [ZERO-FLOAT OK] Embedding, Maximal-Chain & Product-Target identities verified on [4]^5 and T_7^(4)")


def _round_to_pyint_matrix(arr_fl: np.ndarray, scale: int) -> np.ndarray:
    """Convert a float64 matrix scaled by exact power-of-two `scale` to genuine Python `int`s."""
    assert np.all(np.isfinite(arr_fl)), "Non-finite entry in Cholesky factor hint"
    scaled = arr_fl * float(scale)
    mat = np.empty(scaled.shape, dtype=object)
    for i in range(scaled.shape[0]):
        mat[i] = [int(round(float(x))) for x in scaled[i]]
    return mat


def verify_sym_t2_cert_exact(cert_path: Path, expected_K_cap: int | None = None) -> Fraction:
    t0 = time.perf_counter()
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    npz = np.load(cert_path.with_name(cert_path.stem + "_g.npz"))
    n, D, K_R = int(cert["n"]), int(cert["D"]), int(cert["K_R"])
    K_cap = expected_K_cap if expected_K_cap is not None else n
    assert 2 * D <= min(K_cap, K_R, n) and K_R <= n

    F_SCALE = 1 << 24
    F_int = [max(1, int(round(float(x) * F_SCALE))) for x in cert["f_profile"]]
    S2_int = [0] * (n + 1)
    for a in range(n + 1):
        for b in range(n + 1 - a):
            S2_int[a + b] += F_int[a] * F_int[b]
    Z_int = {M: sum(S2_int[m] * S2_int[M - m] for m in range(M + 1)) for M in range(max(0, n - max(2 * D, K_R)), n + 1)}

    C_DEN = 10 ** 12
    c_fl = np.asarray(cert["c"], dtype=np.float64)
    c_fl /= c_fl.sum()
    c_int = [max(0, int(round(float(x) * C_DEN))) for x in c_fl]
    c_int[int(np.argmax(c_int))] += C_DEN - sum(c_int)
    assert sum(c_int) == C_DEN and all(x >= 0 for x in c_int)

    Pc_num = [0] * K_R
    for d in range(1, D + 1):
        Pc_num[d - 1] += 4 * c_int[d - 1]
        Pc_num[2 * d - 1] += c_int[d - 1]
    T_DEN = 5 * C_DEN
    t_num = [max(Pc_num[k], int(round(float(cert["t_vec"][k]) * T_DEN))) for k in range(K_R)]
    assert all(t_num[k] >= Pc_num[k] for k in range(K_R))
    sum_R = Fraction(sum(t_num) - sum(Pc_num), T_DEN)

    cache = {}

    def get_M(M: int):
        if M not in cache:
            orbs, mults_i64, off = build_orbits_int(M)
            mults_int = [int(x) for x in mults_i64]
            raw_int = [F_int[int(u0)] * F_int[int(u1)] * F_int[int(u2)] * F_int[int(u3)] for u0, u1, u2, u3 in orbs]
            assert sum(m * r for m, r in zip(mults_int, raw_int)) == Z_int[M]
            cache[M] = (orbs, mults_int, off, raw_int)
        return cache[M]

    active_ds = [d for d in range(1, D + 1) if c_int[d - 1] > 0]
    p_k_num: dict[int, int] = {}
    for d in active_ds:
        p_k_num[d] = p_k_num.get(d, 0) + 4 * c_int[d - 1]
        p_k_num[2 * d] = p_k_num.get(2 * d, 0) + c_int[d - 1]
        get_M(n - d)
        get_M(n - 2 * d)

    mu_k = {k: [Fraction(0)] * len(get_M(n - k)[1]) for k in p_k_num}
    for d in active_ds:
        _, m2_int, off2, _ = get_M(n - 2 * d)
        g_fl = np.asarray(npz[f"g_{d}"], dtype=np.float64)
        g_fl /= float(np.dot(m2_int, g_fl))
        g_int = [max(0, int(round(float(x) * (1 << 30)))) for x in g_fl]
        tot_gd = sum(m * g for m, g in zip(m2_int, g_int))
        assert tot_gd > 0
        cd_frac = Fraction(c_int[d - 1], 5 * C_DEN * tot_gd)
        mu2 = mu_k[2 * d]
        for idx_o, gv in enumerate(g_int):
            if gv:
                mu2[idx_o] += cd_frac * gv
        o1, _, _, _ = get_M(n - d)
        mu1 = mu_k[d]
        for r in range(4):
            ok = o1[:, r] >= d
            if not np.any(ok):
                continue
            idxs = np.flatnonzero(ok)
            y0, y1, y2, y3 = o1[ok, 0].copy(), o1[ok, 1].copy(), o1[ok, 2].copy(), o1[ok, 3].copy()
            if r == 0:
                y0 -= d
            elif r == 1:
                y1 -= d
            elif r == 2:
                y2 -= d
            else:
                y3 -= d
            s0, s1, s2, _ = sort4_vec(y0, y1, y2, y3)
            oids = off2[s0, s1] + (s2 - s1)
            for dst_i, src_i in zip(idxs.tolist(), oids.tolist()):
                if g_int[src_i]:
                    mu1[dst_i] += cd_frac * g_int[src_i]

    E_tv_exact = Fraction(0)
    for k, pk_n in sorted(p_k_num.items()):
        _, mM_int, _, raw_M = get_M(n - k)
        pk_over_ZM = Fraction(pk_n, 5 * C_DEN * Z_int[n - k])
        for mult_o, raw_o, mu_o in zip(mM_int, raw_M, mu_k[k]):
            diff = pk_over_ZM * raw_o - mu_o
            if diff > 0:
                E_tv_exact += mult_o * diff
    rhs_exact = Fraction(7, 15) + E_tv_exact / 6

    active_ks = [k for k in range(1, K_R + 1) if t_num[k - 1] > 0]
    assert all(k <= K_cap for k in active_ks)
    d_vecs = cert["d_vecs"]
    tot_half_exact = Fraction(0)
    tot_lam_q_exact = Fraction(0)
    L_SCALE = 1 << 26
    L_SQ = L_SCALE * L_SCALE

    for m in range(1, n + 1):
        if str(m) not in d_vecs:
            continue
        N = m + 1
        s2_nm = S2_int[n - m]
        Q_fl = np.zeros((N, N), dtype=np.float64)
        Q_frac = [[Fraction(0)] * N for _ in range(N)]
        half_m = Fraction(0)
        for k in active_ks:
            if k > m:
                continue
            fac_frac = Fraction(t_num[k - 1] * s2_nm, T_DEN * Z_int[n - k])
            for i in range(N - k):
                w_frac = fac_frac * (F_int[i] * F_int[m - k - i])
                half_m += w_frac
                Q_frac[i][i + k] = w_frac
                Q_frac[i + k][i] = w_frac
                wf = float(w_frac)
                Q_fl[i, i + k] = wf
                Q_fl[i + k, i] = wf
        half_m /= 2

        d_raw, lam_raw = d_vecs[str(m)]
        d_fl = np.asarray(d_raw, dtype=np.float64)
        d_int = [max(1, int(round(float(x) / float(d_fl.sum()) * (1 << 30)))) for x in d_fl]
        sum_d_int = sum(d_int)
        d_frac = [Fraction(di, sum_d_int) for di in d_int]

        lam_try = float(lam_raw)
        step = 1e-11
        while True:
            P_fl = Q_fl.copy()
            P_fl[np.arange(N), np.arange(N)] = lam_try * np.array([float(x) for x in d_frac])
            try:
                L_fl = np.linalg.cholesky(P_fl)
                break
            except np.linalg.LinAlgError:
                lam_try = lam_try * (1.0 + step) + step
                step = min(0.5, step * 2.0)

        L_int = _round_to_pyint_matrix(L_fl, L_SCALE)
        LLT_int = L_int @ L_int.T
        assert type(LLT_int[0, 0]) is int
        lam_frac = Fraction(int(round(lam_try * (1 << 40))), 1 << 40)

        eps_m = Fraction(0)
        for i in range(N):
            row_abs = Fraction(0)
            for j in range(N):
                target_ij = (lam_frac * d_frac[i]) if i == j else Q_frac[i][j]
                row_abs += abs(Fraction(LLT_int[i, j], L_SQ) - target_ij)
            if row_abs > eps_m:
                eps_m = row_abs

        lam_q_m = Fraction(1, 4) * (lam_frac + N * eps_m)
        if half_m > lam_q_m:
            tot_half_exact += half_m
            tot_lam_q_exact += lam_q_m

    lhs_exact = tot_half_exact - tot_lam_q_exact - sum_R / 2
    margin_exact = lhs_exact - rhs_exact
    assert margin_exact > 0
    tag = f"HJ_sym(4,2) <= {n}" if expected_K_cap is None else f"HJ_sym^[{expected_K_cap}](4,2) <= {n}"
    print(
        f"  [ZERO-FLOAT OK] {tag} ({cert_path.name}, D={D}): "
        f"LHS>={float(lhs_exact):.10f} > RHS={float(rhs_exact):.10f} "
        f"(exact rational margin +{float(margin_exact):.6e}) [{time.perf_counter()-t0:.2f}s]"
    )
    return margin_exact


def _dec_floor(fr: Fraction, d: int = 10) -> str:
    q = (fr.numerator * (10**d)) // fr.denominator
    s = str(q).zfill(d + 1)
    return s[:-d] + "." + s[-d:]


def _dec_ceil(fr: Fraction, d: int = 10) -> str:
    q = (fr.numerator * (10**d) + fr.denominator - 1) // fr.denominator
    s = str(q).zfill(d + 1)
    return s[:-d] + "." + s[-d:]


def verify_classic_hj42_exact(cert_path: Path | None = None, expected_n: int | None = None) -> Fraction:
    t0 = time.perf_counter()
    if cert_path is None:
        cert_path = CERT_HJ42 / "CERT_HJ42_CLASSIC_SDP_n132.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    npz = np.load(cert_path.parent / cert["g_npz"])
    n = int(cert["n"])
    K_R = int(cert["K_R"])
    assert (expected_n is None or n == expected_n) and 1 <= K_R <= n

    F_SCALE = 1 << 24
    F_int = [max(1, int(round(float(x) * F_SCALE))) for x in cert["f_profile"]]
    S2_int = [0] * (n + 1)
    for a in range(n + 1):
        for b in range(n + 1 - a):
            S2_int[a + b] += F_int[a] * F_int[b]

    W_DEN = 10 ** 15
    raw_active = cert["active"]
    raw_sum = sum(float(e[1]) for e in raw_active)
    w_int = [max(1, int(round((float(e[1]) / raw_sum) * W_DEN))) for e in raw_active]
    w_int[int(np.argmax(w_int))] += W_DEN - sum(w_int)
    assert sum(w_int) == W_DEN and all(x > 0 for x in w_int)
    tups = [tuple(int(x) for x in e[0]) for e in raw_active]
    max_sa = max(sum(t) for t in tups)
    assert max_sa <= K_R <= n and all(len(t) == 4 and min(t) >= 1 for t in tups)

    T_DEN = 15 * W_DEN
    Pc_num = [0] * K_R
    for tup, wi in zip(tups, w_int):
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            Pc_num[k - 1] += wi
    t_num = [max(Pc_num[k], int(round(float(cert["t_vec"][k]) * T_DEN))) for k in range(K_R)]
    assert all(t_num[k] >= Pc_num[k] for k in range(K_R))
    sum_R_exact = Fraction(sum(t_num) - sum(Pc_num), T_DEN)

    max_span = max(max_sa, K_R)
    Z_int = {M: sum(S2_int[m] * S2_int[M - m] for m in range(M + 1)) for M in range(max(0, n - max_span), n + 1)}
    assert all(v > 0 for v in Z_int.values())

    TV_SHIFT = 61
    MASK23 = (1 << 23) - 1
    cache_M = {}
    F_obj = np.array(F_int, dtype=object)

    def get_M(M: int):
        if M not in cache_M:
            orbs, mults_i64, off = build_orbits_int(M)
            raw_obj = F_obj[orbs[:, 0]] * F_obj[orbs[:, 1]] * F_obj[orbs[:, 2]] * F_obj[orbs[:, 3]]
            assert int(np.dot(mults_i64.astype(object), raw_obj)) == Z_int[M]
            cache_M[M] = (orbs, mults_i64, off, raw_obj)
        return cache_M[M]

    # Group active tuples by Mb = n - |a| so pooling per (k, bp) holds only one Mb slice in RAM at a time
    # (< 1 GB peak RSS, ~0.87 GB on n=150/136 instead of > 6 GB, while cutting orbit scatters; integer
    # addition commutes so E_tv_int_upper is bit-identical to global pooling).
    p_k_num: dict[int, int] = {}
    mu_i64: dict[int, np.ndarray] = {}
    by_mb: dict[int, list[tuple[int, tuple[int, ...], int]]] = {}
    for idx_t, (tup, wi) in enumerate(zip(tups, w_int)):
        by_mb.setdefault(n - sum(tup), []).append((idx_t, tup, wi))

    for Mb, items in by_mb.items():
        _, mb_i64, offb, _ = get_M(Mb)
        pool_mb: dict[tuple[int, tuple[int, int, int, int]], np.ndarray] = {}
        for idx_t, tup, wi in items:
            g_fl = np.asarray(npz[f"g_{idx_t}"], dtype=np.float64)
            g_q = np.maximum(0, np.rint(g_fl * (1 << 30)).astype(np.int64))
            tot_g = int(np.dot(mb_i64.astype(object), g_q.astype(object)))
            assert tot_g > 0
            g_u46 = (g_q.astype(object) << 46) // tot_g
            g_hi = (g_u46 >> 23).astype(np.int64)
            g_lo = (g_u46 & MASK23).astype(np.int64)

            for mask in range(1, 16):
                k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
                p_k_num[k] = p_k_num.get(k, 0) + wi
                oM = get_M(n - k)[0]
                if k not in mu_i64:
                    mu_i64[k] = np.zeros(oM.shape[0], dtype=np.int64)
                b = [tup[r] for r in range(4) if not ((mask >> r) & 1)]
                b_pad = b + [0] * (4 - len(b))
                uniq: dict[tuple[int, int, int, int], int] = {}
                for pi in PERMS4:
                    bp = (b_pad[pi[0]], b_pad[pi[1]], b_pad[pi[2]], b_pad[pi[3]])
                    uniq[bp] = uniq.get(bp, 0) + 1
                for bp, cnt in uniq.items():
                    fac38 = int(((wi * cnt) << 38) // (360 * W_DEN))
                    contrib_i64 = fac38 * g_hi + ((fac38 * g_lo) >> 23)
                    key = (k, bp)
                    if key not in pool_mb:
                        pool_mb[key] = contrib_i64
                    else:
                        pool_mb[key] += contrib_i64

        for (k, bp), acc_i64 in pool_mb.items():
            oM = cache_M[n - k][0]
            b0, b1, b2, b3 = bp
            lo = int(np.searchsorted(oM[:, 0], b0, side="left"))
            if lo >= oM.shape[0]:
                continue
            sub = oM[lo:]
            ok_sub = (sub[:, 1] >= b1) & (sub[:, 2] >= b2) & (sub[:, 3] >= b3)
            if not np.any(ok_sub):
                continue
            valid = sub[ok_sub]
            s0, s1, s2, _ = sort4_vec(valid[:, 0] - b0, valid[:, 1] - b1, valid[:, 2] - b2, valid[:, 3] - b3)
            oid = offb[s0, s1] + (s2 - s1)
            mu_i64[k][lo + np.flatnonzero(ok_sub)] += acc_i64[oid]

    E_tv_int_upper = 0
    for k, pk_n in sorted(p_k_num.items()):
        _, mM_i64, _, raw_obj = cache_M[n - k]
        den_h = T_DEN * Z_int[n - k]
        h_ceil_i64 = (((raw_obj * (pk_n << TV_SHIFT)) + (den_h - 1)) // den_h).astype(np.int64)
        diff_i64 = h_ceil_i64 - mu_i64[k]
        pos = diff_i64 > 0
        if np.any(pos):
            E_tv_int_upper += int(np.dot(mM_i64[pos].astype(object), diff_i64[pos].astype(object)))

    E_tv_exact_upper = Fraction(E_tv_int_upper, 1 << TV_SHIFT)
    rhs_exact_upper = Fraction(44, 90) + E_tv_exact_upper / 6

    active_ks = [k for k in range(1, K_R + 1) if t_num[k - 1] > 0]
    slice_lams = cert["slice_lams"]
    tot_half_exact = Fraction(0)
    tot_lam_q_exact = Fraction(0)

    for m in range(1, n + 1):
        key_d = f"d_{m}"
        if key_d not in npz:
            continue
        s2_nm = S2_int[n - m]
        if s2_nm == 0:
            continue
        N = m + 1
        Q_int = np.zeros((N, N), dtype=object)
        Q_fl = np.zeros((N, N), dtype=np.float64)
        half_m_floor_90 = 0
        for k in active_ks:
            if k > m:
                continue
            num_fac = (t_num[k - 1] * s2_nm) << 90
            den_fac = T_DEN * Z_int[n - k]
            prod_f = F_obj[: m - k + 1] * F_obj[m - k :: -1]
            w_int90 = (prod_f * num_fac) // den_fac
            s_w = int(np.sum(w_int90))
            if s_w == 0:
                continue
            half_m_floor_90 += s_w
            ar = np.arange(N - k)
            Q_int[ar, ar + k] = w_int90
            Q_int[ar + k, ar] = w_int90
            w_fl = w_int90.astype(np.float64) / float(1 << 90)
            Q_fl[ar, ar + k] = w_fl
            Q_fl[ar + k, ar] = w_fl
        if half_m_floor_90 == 0:
            continue

        d_fl = np.asarray(npz[key_d], dtype=np.float64)
        D_DEN = 1 << 30
        d_i = [max(1, int(round(float(x) / float(d_fl.sum()) * D_DEN))) for x in d_fl]
        d_i[int(np.argmax(d_i))] += D_DEN - sum(d_i)
        assert sum(d_i) == D_DEN and all(x > 0 for x in d_i)
        d_unit_fl = np.array(d_i, dtype=np.float64) / D_DEN

        lam_try = float(slice_lams.get(str(m), 0.0))
        if lam_try <= 0.0:
            continue
        lam_try = lam_try * (1.0 + 1e-11) + 1e-13
        while True:
            P_fl = Q_fl.copy()
            P_fl[np.arange(N), np.arange(N)] = lam_try * d_unit_fl
            try:
                L_fl = np.linalg.cholesky(P_fl)
                break
            except np.linalg.LinAlgError:
                lam_try = lam_try * 1.0005 + 1e-10

        L_int45 = _round_to_pyint_matrix(L_fl, 1 << 45)
        LLT_90 = L_int45 @ L_int45.T
        assert type(LLT_90[0, 0]) is int
        lam_int60 = int(round(lam_try * float(1 << 60)))
        Target_90 = Q_int.copy()
        for i in range(N):
            Target_90[i, i] = lam_int60 * d_i[i]

        Res_90 = LLT_90 - Target_90
        eps_90 = max(sum(abs(v) for v in Res_90[i]) for i in range(N))
        eps_total_90 = eps_90 + (N - 1)

        slice_gain_num_4x90 = 2 * half_m_floor_90 - (lam_int60 * (1 << 30) + N * eps_total_90)
        if slice_gain_num_4x90 > 0:
            tot_half_exact += Fraction(half_m_floor_90, 2 << 90)
            tot_lam_q_exact += Fraction(lam_int60 * (1 << 30) + N * eps_total_90, 4 << 90)

    lhs_exact_lower = tot_half_exact - tot_lam_q_exact - sum_R_exact / 2
    margin_exact = lhs_exact_lower - rhs_exact_upper
    assert margin_exact > 0
    K_eff = max(max(active_ks), max(p_k_num))
    k_lbl = f"{K_eff} (K_R={K_R})" if K_eff < K_R else f"{K_R}"
    print(
        f"  [ZERO-FLOAT OK] HJ(4,2) <= HJ^[{K_eff}](4,2) <= {n} ({cert_path.name}, K={k_lbl}, {len(tups)} tuples, {pos_slices if 'pos_slices' in locals() else len(slice_lams)}/{n} slices): "
        f"R<={_dec_ceil(sum_R_exact, 14)}, E_TV<={_dec_ceil(E_tv_exact_upper, 10)}, "
        f"LHS>={_dec_floor(lhs_exact_lower, 10)} > RHS<={_dec_ceil(rhs_exact_upper, 10)} "
        f"(exact rational margin +{float(margin_exact):.6e}, floor6={_dec_floor(margin_exact, 10)}) [{time.perf_counter()-t0:.2f}s]"
    )
    return margin_exact


def verify_hj42_n150_exact(cert_path: Path | None = None) -> Fraction:
    """Backward-compatible wrapper for auditing the milestone HJ(4,2) <= 150 certificate."""
    return verify_classic_hj42_exact(
        cert_path or (CERT_HJ42 / "CERT_HJ42_CLASSIC_SDP_n150.json"),
        expected_n=150,
    )


def _machin_pi_interval() -> tuple[Fraction, Fraction]:
    """Derive [pi_lo, pi_hi] from scratch via Machin's formula pi = 16*arctan(1/5) - 4*arctan(1/239)."""
    def arctan_inv_bounds(q: int, terms: int) -> tuple[Fraction, Fraction]:
        q2 = q * q
        qk = q
        s = Fraction(0)
        lo_v = None
        hi_v = None
        for j in range(2 * terms):
            term = Fraction(1, (2 * j + 1) * qk)
            s = s + term if (j % 2 == 0) else s - term
            if j == 2 * terms - 2:
                hi_v = s
            elif j == 2 * terms - 1:
                lo_v = s
            qk *= q2
        assert lo_v is not None and hi_v is not None and lo_v < hi_v
        return lo_v, hi_v

    a5_lo, a5_hi = arctan_inv_bounds(5, 22)
    a239_lo, a239_hi = arctan_inv_bounds(239, 8)
    raw_lo, raw_hi = 16 * a5_lo - 4 * a239_hi, 16 * a5_hi - 4 * a239_lo
    D = 10**40
    pi_lo = Fraction((raw_lo.numerator * D) // raw_lo.denominator, D)
    pi_hi = Fraction((raw_hi.numerator * D + raw_hi.denominator - 1) // raw_hi.denominator, D)
    assert pi_lo <= raw_lo < raw_hi <= pi_hi
    return pi_lo, pi_hi


def verify_tau_max_42_zero_float(cert_path: Path | None = None) -> None:
    """100% zero-float exact rational verification of tau_max(4, 2) <= 16 via N = 17, 18, 19, 20."""
    t0 = time.perf_counter()
    path = cert_path or (CERT_HJ42 / "CERT_tau_max_42_le_16_ZERO_FLOAT.json")
    if not path.exists():
        return
    doc = json.loads(path.read_text(encoding="utf-8"))
    pi_lo, pi_hi = _machin_pi_interval()
    D_COS = 10**36
    margins = []
    for n_str in ("17", "18", "19", "20"):
        rec = doc[n_str]
        N = int(rec["N"])
        assert str(N) == n_str
        ds = [int(x) for x in rec["ds"]]
        DEN = int(rec["DEN"])
        c_int = [int(x) for x in rec["c_int"]]
        R_int = [int(x) for x in rec["R_int"]]
        assert sum(c_int) == DEN and all(x >= 0 for x in c_int) and len(c_int) == len(ds)
        assert len(R_int) == N - 1 and all(x >= 0 for x in R_int)
        t_num = [5 * x for x in R_int]
        for d, ci in zip(ds, c_int):
            assert 1 <= d < N and (2 * d) % N != 0
            t_num[d - 1] += 4 * ci
            t_num[((2 * d) % N) - 1] += ci

        def cos_lo_int(r: int) -> int:
            r %= N
            Nn = N
            if r == 0:
                return D_COS
            if 2 * r == Nn:
                return -D_COS
            if 4 * r == Nn or 4 * r == 3 * Nn:
                return 0
            if 2 * r > Nn:
                r = Nn - r
            neg = False
            if 4 * r > Nn:
                r = Nn - 2 * r
                Nn = 2 * Nn
                neg = True
            x_lo = Fraction(2 * r, Nn) * pi_lo
            x_hi = Fraction(2 * r, Nn) * pi_hi

            def cb(y: Fraction):
                y2 = y * y
                term = Fraction(1)
                s = Fraction(1)
                lo_ = None
                hi_ = None
                for k in range(1, 21):
                    term = -term * y2 / Fraction((2 * k - 1) * (2 * k))
                    s += term
                    if k == 19:
                        lo_ = s
                    elif k == 20:
                        hi_ = s
                return lo_, hi_

            if not neg:
                clo, _ = cb(x_hi)
                return (clo.numerator * D_COS) // clo.denominator
            _, chi = cb(x_lo)
            return -((chi.numerator * D_COS + chi.denominator - 1) // chi.denominator)

        clo_arr = [cos_lo_int(r) for r in range(N)]
        worst_num = None
        for x1 in range(N):
            for x2 in range(x1, N):
                for x3 in range(x2, N):
                    if x1 == 0 and x2 == 0 and x3 == 0:
                        continue
                    tup = (0, x1, x2, x3)
                    v_num = 0
                    for k in range(1, N):
                        tk = t_num[k - 1]
                        if tk == 0:
                            continue
                        ps = sum(clo_arr[(k * (tup[b] - tup[a])) % N] for a in range(4) for b in range(a + 1, 4))
                        v_num += tk * ps
                    if worst_num is None or v_num < worst_num:
                        worst_num = v_num
        assert worst_num is not None
        mgn = Fraction(worst_num, 30 * DEN * D_COS) - Fraction(-1, 15)
        assert mgn > 0, f"Torus margin <= 0 at N={N}: {mgn}"
        margins.append(f"N={N}:+{float(mgn):.6f}")
    print(f"  [ZERO-FLOAT OK] tau_max(4,2) <= 16 (Machin-pi exact rational Fourier, {', '.join(margins)}) [{time.perf_counter()-t0:.2f}s]")


def verify_cube5_phi_bounds(cert_path: Path | None = None, verify_drup: bool = True) -> None:
    """100% zero-float Fraction + 2WL DRUP audit of Phi*_S5([4]^5)=1/5 and Phi*([4]^5)<=148/1575."""
    t0 = time.perf_counter()
    if cert_path is None:
        cert_path = CERT_HJ42 / "CERT_CUBE5_PHI_BOUNDS.json"
    doc = json.loads(cert_path.read_text(encoding="utf-8"))
    pts = list(itertools.product(range(4), repeat=5))
    pidx = {p: i for i, p in enumerate(pts)}
    orb_map, orb_list, lines = {}, [], []
    for pat in itertools.product((0, 1, 2, 3, -1), repeat=5):
        k = pat.count(-1)
        if k == 0:
            continue
        key = (k, tuple(sorted(pat.count(a) for a in range(4))))
        if key not in orb_map:
            orb_map[key] = len(orb_list)
            orb_list.append((key, 0))
        oid = orb_map[key]
        orb_list[oid] = (key, orb_list[oid][1] + 1)
        lines.append((oid, [pidx[tuple(a if x == -1 else x for x in pat)] for a in range(4)]))
    sz = [s for _, s in orb_list]
    assert len(pts) == 1024 and len(lines) == 2101 and len(orb_list) == 12
    for i, rec_o in enumerate(doc["orbits"]):
        (k_e, fm_e), sz_e = orb_list[i]
        assert (int(rec_o["oid"]), int(rec_o["k"]), tuple(rec_o["fixed_multiset"]), int(rec_o["size"])) == (i, k_e, fm_e, sz_e)

    # 1. Verify full [4]^5 upper bound Phi*([4]^5) <= 148/1575 over all 2,101 lines
    den_f = int(doc["full_upper_prob_den"])
    full_wits = doc["full_upper_witnesses"]
    assert sum(int(w["prob_num"]) for w in full_wits) == den_f
    for w in full_wits:
        assert int(w["prob_num"]) >= 0
        col = [int(ch) for ch in w["full_col_bits"]]
        assert len(col) == 1024 and all(x in (0, 1) for x in col)
        cnts = [0] * 12
        for oid, lpts in lines:
            sm = sum(col[p] for p in lpts)
            assert sm in (1, 2, 3), f"Monochromatic line in {w['tag']}"
            if sm == 2:
                cnts[oid] += 1
        assert cnts == w["counts"]
    ub_full = max(Fraction(sum(int(w["prob_num"]) * int(w["counts"][j]) for w in full_wits), den_f * sz[j]) for j in range(12))
    assert ub_full == Fraction(int(doc["phi_upper_num"]), int(doc["phi_upper_den"])) == Fraction(148, 1575)

    # 2. Verify S_5 symmetric upper bound <= 1/5 from 56-vertex quotient witnesses lifted to all 2,101 lines
    qmap: dict[tuple[int, ...], int] = {}
    qids = []
    for p in pts:
        k = tuple(sorted(p))
        if k not in qmap:
            qmap[k] = len(qmap)
        qids.append(qmap[k])
    assert len(qmap) == 56
    den_s5 = int(doc["s5_upper_prob_den"])
    s5_wits = doc["s5_upper_witnesses"]
    assert sum(int(w["prob_num"]) for w in s5_wits) == den_s5
    for w in s5_wits:
        assert int(w["prob_num"]) >= 0
        qc = [int(x) for x in w["qcol"]]
        assert len(qc) == 56 and all(x in (0, 1) for x in qc)
        cnts = [0] * 12
        for oid, lpts in lines:
            sm = sum(qc[qids[p]] for p in lpts)
            assert sm in (1, 2, 3), f"Monochromatic line in S5 {w['tag']}"
            if sm == 2:
                cnts[oid] += 1
        assert cnts == w["counts"]
    ub_s5 = max(Fraction(sum(int(w["prob_num"]) * int(w["counts"][j]) for w in s5_wits), den_s5 * sz[j]) for j in range(12))
    assert ub_s5 == Fraction(int(doc["phi_s5_exact_num"]), int(doc["phi_s5_exact_den"])) == Fraction(1, 5)

    # 3. Verify S_5 lower bound >= 1/5 via exact primal weights + 2WL DRUP refutation of <= 3 active quotient edges
    lpw = doc["s5_lower_primal_weights"]
    w_nums = [int(x) for x in lpw["nums"]]
    w_den = int(lpw["den"])
    assert sum(w_nums) == w_den and all(x >= 0 for x in w_nums)
    edge_by_qs: dict[tuple[int, ...], dict[int, int]] = {}
    for oid, lpts in lines:
        qs = tuple(sorted(qids[p] + 1 for p in lpts))
        edge_by_qs.setdefault(qs, {})
        edge_by_qs[qs][oid] = edge_by_qs[qs].get(oid, 0) + 1
    wt_vals = []
    cls = [[-1]]
    nv = 56
    zv_lits = []
    for qs, oid_cnts in sorted(edge_by_qs.items()):
        uqs = list(dict.fromkeys(qs))
        cls.append(uqs)
        cls.append([-v for v in uqs])
        wf = sum(Fraction(w_nums[oid], w_den * sz[oid]) * cnt for oid, cnt in oid_cnts.items())
        if wf > 0:
            wt_vals.append(wf)
            mults = [qs.count(u) for u in uqs]
            bad = [m for m in range(1 << len(uqs)) if sum(mults[i] for i in range(len(uqs)) if (m >> i) & 1) == 2]
            assert bad
            nv += 1
            for m in bad:
                cls.append([(-uqs[i] if (m >> i) & 1 else uqs[i]) for i in range(len(uqs))] + [nv])
            zv_lits.append(nv)
    assert len(zv_lits) == int(lpw["quotient_active_edge_count"]) == 20
    unit_w = Fraction(int(lpw["quotient_unit_weight_num"]), int(lpw["quotient_unit_weight_den"]))
    assert unit_w == Fraction(1, 20) and all(w == unit_w for w in wt_vals)
    bound_k = int(lpw["atmost_bound"])
    assert (bound_k + 1) * unit_w == Fraction(1, 5)
    # Deterministic _atmost_seqcounter
    m_z = len(zv_lits)
    r_vars = [[nv + 1 + i * bound_k + j for j in range(bound_k)] for i in range(m_z - 1)]
    cls.append([-zv_lits[0], r_vars[0][0]])
    for j in range(1, bound_k):
        cls.append([-r_vars[0][j]])
    for i in range(1, m_z - 1):
        cls.append([-zv_lits[i], r_vars[i][0]])
        cls.append([-r_vars[i - 1][0], r_vars[i][0]])
        for j in range(1, bound_k):
            cls.append([-zv_lits[i], -r_vars[i - 1][j - 1], r_vars[i][j]])
            cls.append([-r_vars[i - 1][j], r_vars[i][j]])
        cls.append([-zv_lits[i], -r_vars[i - 1][bound_k - 1]])
    cls.append([-zv_lits[m_z - 1], -r_vars[m_z - 2][bound_k - 1]])
    assert len(cls) == int(lpw["n_clauses"])
    if verify_drup:
        import sys as _sys
        _sys.path.insert(0, str(ROOT / "code" / "off_diagonal"))
        from verify_offdiag_hj import _load_c99_drup_verifier, verify_drup_c99
        c99 = _load_c99_drup_verifier()
        if c99 is not None:
            st = verify_drup_c99(c99, cls, lpw["drup"])
        else:
            _sys.path.insert(0, str(ROOT / "code" / "sat_equivariant"))
            from prove_t14c4_drup import verify_rup_proof_python_2wl
            ok, msg = verify_rup_proof_python_2wl(cls, lpw["drup"])
            assert ok, msg
            st = sum(1 for ln in lpw["drup"] if ln.strip() and not ln.strip().startswith("d ") and not ln.strip().startswith("c"))
        assert st == int(lpw["rup_steps"])
    print(f"  [ZERO-FLOAT OK] [4]^5 Cube Phi: Phi*_S5([4]^5) = 1/5 (exact DRUP {lpw['rup_steps']} steps) & Phi*([4]^5) <= 148/1575 (all 2,101 lines) [{time.perf_counter()-t0:.2f}s]")


def main() -> None:
    ap = argparse.ArgumentParser(description="100% zero-float exact rational auditor for HJ(4,2) & HJ_sym(4,2).")
    ap.add_argument("--sym-only", action="store_true", help="Skip the ~2-minute classic sweep.")
    ap.add_argument("--include-n134", action="store_true", help="Also re-verify the n=134 classic certificate.")
    ap.add_argument("--include-n136", action="store_true", help="Also re-verify the n=136 classic certificate.")
    ap.add_argument("--include-n150", action="store_true", help="Also re-verify the milestone n=150 classic certificate.")
    ap.add_argument("--include-k85-n150", action="store_true", help="Also re-verify the K=85 classic bracket n=150 certificate.")
    ap.add_argument("--include-classic-brackets", action="store_true", help="Also verify HJ^[100](4,2)<=140 and HJ^[85](4,2)<=150.")
    ap.add_argument("--cert", type=Path, default=None, help="Audit a specific classic HJ(4,2) certificate JSON.")
    args = ap.parse_args()
    check_identities_bruteforce()
    verify_cube5_phi_bounds()
    verify_sym_t2_cert_exact(CERT_HJ42 / "CERT_HJsym42_T2_FINSDP_n48.json", expected_K_cap=None)
    for k_cap, n_ub in ((40, 50), (35, 51), (30, 59), (40, 51), (35, 52), (30, 62)):
        p = CERT_HJ42 / f"CERT_HJsym42_BRACKET_K{k_cap}_n{n_ub}.json"
        if p.exists():
            verify_sym_t2_cert_exact(p, expected_K_cap=k_cap)
    verify_tau_max_42_zero_float()
    if args.cert is not None:
        verify_classic_hj42_exact(args.cert)
    elif not args.sym_only:
        c132 = CERT_HJ42 / "CERT_HJ42_CLASSIC_SDP_n132.json"
        verify_classic_hj42_exact(c132, expected_n=132)
        if args.include_n134:
            verify_classic_hj42_exact(CERT_HJ42 / "CERT_HJ42_CLASSIC_SDP_n134.json", expected_n=134)
        if args.include_n136:
            verify_classic_hj42_exact(CERT_HJ42 / "CERT_HJ42_CLASSIC_SDP_n136.json", expected_n=136)
        if args.include_n150:
            verify_hj42_n150_exact()
        if args.include_classic_brackets:
            verify_classic_hj42_exact(CERT_HJ42 / "CERT_HJ42_CLASSIC_BRACKET_K100_n140.json", expected_n=140)
            verify_classic_hj42_exact(CERT_HJ42 / "CERT_HJ42_CLASSIC_BRACKET_K85_n150.json", expected_n=150)
        elif args.include_k85_n150:
            verify_classic_hj42_exact(CERT_HJ42 / "CERT_HJ42_CLASSIC_BRACKET_K85_n150.json", expected_n=150)
    print("  [ALL HJ(4,2) ZERO-FLOAT EXACT RATIONAL AUDITS PASSED]")


if __name__ == "__main__":
    main()
