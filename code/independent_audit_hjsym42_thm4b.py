#!/usr/bin/env python3
"""
100% Zero-Float Pure-Integer / Pure-Rational Auditor for Theorems IV & IVb:
  - Theorem IV  (Infinite-Toeplitz Szego Fejer-Riesz SOS): HJ_sym^[20](4, 2) <= 483
  - Theorem IVb (Finite-m Exact Toeplitz 90-bit Cholesky):  HJ_sym^[20](4, 2) <= 448

Self-contained verification using only stdlib + numpy (with pure Python int64/object
and fractions.Fraction arithmetic for every audited inequality):
  1. Verifies exact rational dominance w_k >= w_k^min(n) (ZERO EXCESS).
  2. For Theorem IV: verifies the exact Parseval sum-of-squares identity with nonnegative
     2*delta_k*(1 + cos(k*theta)) = 4*delta_k*cos^2(k*theta/2) padding and tr(D) < 2/15.
  3. For Theorem IVb: reconstructs Q_m on every 1D slice m = 1..n in 90-bit exact
     floor/ceiling bounds, verifies integer 22+23-bit split LL^T without int64 overflow,
     applies exact integer Gershgorin row sums, and asserts 15 * TOT_TR_INT < 2 * 2^90.
  4. With --self-test: also exhaustively checks all 2^10 = 1024 colorings of T_2^(4) for
     the mod-4 parity cap E[q] <= 7/15 and checks the exact T_14^(4) 6-pair corner sum
     versus the (n-m+1)-weighted 1D Toeplitz quadratic form identity.
"""
from __future__ import annotations

import argparse
import itertools
import json
import random
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path

import numpy as np


REPO_ROOT = Path(__file__).resolve().parent.parent
Q_SHIFT = 90
L_SHIFT = 45
HALF_SH = 22
MASK_LO = (1 << HALF_SH) - 1


def Z_exact(m: int) -> int:
    """Cardinality |T_m^(4)| = C(m + 3, 3)."""
    return (m + 1) * (m + 2) * (m + 3) // 6


def compute_w_min_rat(n: int, c_int: list[int], C_DEN: int, K: int, D: int) -> list[Fraction]:
    """Exact rational lower bound w_k^min(n) = (1/5) c_{k/2}/Z(n-k) + (4/5) c_k/Z(n-2k)."""
    out: list[Fraction] = []
    for k in range(1, K + 1):
        val = Fraction(0)
        if k % 2 == 0 and (k // 2) <= D:
            val += Fraction(c_int[k // 2 - 1], 5 * C_DEN * Z_exact(n - k))
        if k <= D:
            val += Fraction(4 * c_int[k - 1], 5 * C_DEN * Z_exact(n - 2 * k))
        out.append(val)
    return out


def audit_thm4_szego(cert_path: Path) -> Fraction:
    """Zero-float pure-Fraction audit for Theorem IV (Szego Fejer-Riesz SOS)."""
    t0 = time.perf_counter()
    doc = json.loads(cert_path.read_text(encoding="utf-8"))
    n = int(doc["n"])
    K = int(doc["K"])
    D = int(doc["D"])
    C_DEN = int(doc["C_DEN"])
    A_DEN = int(doc["A_DEN"])
    c_int = [int(x) for x in doc["c_int"]]
    a_int = [int(x) for x in doc["a_int"]]

    assert K == 2 * D and D >= 1 and n >= 2 * D
    assert C_DEN > 0 and A_DEN > 0
    assert len(c_int) == D and sum(c_int) == C_DEN and all(x >= 0 for x in c_int)
    assert len(a_int) == K + 1

    Sn = Z_exact(n) - (n + 1)
    assert Sn == sum((m + 1) * (n - m + 1) for m in range(1, n + 1))

    w_min = compute_w_min_rat(n, c_int, C_DEN, K, D)
    extra_lam = Fraction(0)
    w_rat: list[tuple[Fraction, Fraction]] = []
    for k in range(1, K + 1):
        conv_k = Fraction(sum(a_int[j] * a_int[j + k] for j in range(K + 1 - k)), A_DEN * A_DEN)
        smin = Sn * w_min[k - 1]
        delta_k = max(Fraction(0), smin - conv_k)
        extra_lam += 2 * delta_k
        wk = (conv_k + delta_k) / Sn
        assert wk >= w_min[k - 1], f"Dominance failed at k={k}"
        w_rat.append((wk, Fraction(delta_k, Sn)))

    tr_D = Fraction(sum(x * x for x in a_int), A_DEN * A_DEN) + extra_lam
    if "exact_tr_D_num" in doc and "exact_tr_D_den" in doc:
        expected_tr = Fraction(int(doc["exact_tr_D_num"]), int(doc["exact_tr_D_den"]))
        assert tr_D == expected_tr, f"tr_D mismatch: {tr_D} != {expected_tr}"
    assert tr_D < Fraction(2, 15), f"tr_D={float(tr_D):.12f} >= 2/15"
    lhs = Fraction(1, 2) - Fraction(1, 4) * tr_D
    mgn = lhs - Fraction(7, 15)
    assert mgn > 0

    # Verify Parseval SOS identity on sample slice sizes m
    rng = random.Random(2026)
    for m in [1, 2, min(19, n), min(20, n), n]:
        x = [rng.randint(-3, 3) for _ in range(m + 1)]
        diag_term = tr_D * Fraction(n - m + 1, Sn) * sum(xi * xi for xi in x)
        off_term = Fraction(0)
        for k in range(1, min(K, m) + 1):
            off_term += (
                2
                * Fraction(n - m + 1)
                * w_rat[k - 1][0]
                * sum(x[j] * x[j + k] for j in range(m + 1 - k))
            )
        sos_a = 0
        for r in range(m + K + 1):
            s = 0
            for j in range(K + 1):
                i = r - j
                if 0 <= i <= m:
                    s += a_int[j] * x[i]
            sos_a += s * s
        sos_pad = Fraction(0)
        for k in range(1, K + 1):
            dk_sn = w_rat[k - 1][1]
            if dk_sn > 0:
                pair_sq = sum(
                    ((x[j] if 0 <= j <= m else 0) + (x[j + k] if 0 <= j + k <= m else 0)) ** 2
                    for j in range(-k, m + 1)
                )
                sos_pad += (n - m + 1) * dk_sn * pair_sq
        exact_sos = Fraction((n - m + 1) * sos_a, A_DEN * A_DEN * Sn) + sos_pad
        assert diag_term + off_term == exact_sos
        assert exact_sos >= 0

    print("=" * 84, flush=True)
    print(f"  [ZF PASS] Theorem IV Szego SOS: {cert_path.name} (K={K}, n={n})", flush=True)
    print(f"    Exact tr(D_cert) : {float(tr_D):.12f}  <  2/15 = {2/15:.12f}", flush=True)
    print(f"    Extra cos^2 pad  : +{float(extra_lam):.3e}", flush=True)
    print(f"    LHS_exact        : {float(lhs):.12f}  >  7/15 = {7/15:.12f}", flush=True)
    print(f"    EXACT Q MARGIN   : +{float(mgn):.12e}  [{time.perf_counter()-t0:.2f}s]", flush=True)
    print("=" * 84, flush=True)
    return mgn


def _audit_slice_batch(
    n: int, K: int, w_rat: list[Fraction], d_by_m: list[list[float]], m_list: np.ndarray
) -> tuple[int, int]:
    l_scale = float(1 << L_SHIFT)
    sub_tr = 0
    sub_err = 0
    for m in m_list:
        m = int(m)
        N = m + 1
        mult = n - m + 1
        Q_lo = np.zeros((N, N), dtype=object)
        Q_hi = np.zeros((N, N), dtype=object)
        Q_fl = np.zeros((N, N), dtype=np.float64)
        Ke = min(K, m)
        has_nz = False
        for k in range(1, Ke + 1):
            wr = w_rat[k - 1]
            if wr == 0:
                continue
            has_nz = True
            num_sh = wr.numerator << Q_SHIFT
            den = wr.denominator
            qlo = num_sh // den
            qhi = (num_sh + den - 1) // den
            qfl = float(wr)
            idx = np.arange(N - k)
            Q_lo[idx, idx + k] = qlo
            Q_lo[idx + k, idx] = qlo
            Q_hi[idx, idx + k] = qhi
            Q_hi[idx + k, idx] = qhi
            Q_fl[idx, idx + k] = qfl
            Q_fl[idx + k, idx] = qfl
        if not has_nz:
            continue

        d_raw = np.asarray(d_by_m[m - 1], dtype=np.float64)
        assert d_raw.shape == (N,) and bool(np.all(np.isfinite(d_raw)))
        ds_fl = np.maximum(0.0, d_raw / float(mult))
        pad = max(1e-18, float(np.max(Q_fl)) * 1e-10)
        ds_fl = ds_fl * (1.0 + 1e-9) + pad
        M_fl = Q_fl.copy()
        M_fl[np.arange(N), np.arange(N)] += ds_fl
        L_fl = None
        for _ in range(8):
            try:
                L_fl = np.linalg.cholesky(M_fl)
                break
            except np.linalg.LinAlgError:
                ds_fl = ds_fl * (1.0 + 1e-6) + max(1e-15, float(np.max(Q_fl)) * 1e-6)
                M_fl = Q_fl.copy()
                M_fl[np.arange(N), np.arange(N)] += ds_fl
        assert L_fl is not None, f"Cholesky failed at slice m={m}"

        L_i64 = np.rint(L_fl * l_scale).astype(np.int64)
        assert int(np.min(np.diag(L_i64))) > 0, f"Non-positive Cholesky diag at m={m}"
        L_lo = L_i64 & MASK_LO
        L_hi = L_i64 >> HALF_SH
        assert bool(np.all(((L_hi << HALF_SH) + L_lo) == L_i64))
        max_hi = int(np.max(np.abs(L_hi)))
        assert N * max_hi * max_hi < (1 << 62)
        assert N * max_hi * MASK_LO < (1 << 62)
        assert N * MASK_LO * MASK_LO < (1 << 62)

        G_hh = (L_hi @ L_hi.T).astype(object)
        G_hl = L_hi @ L_lo.T
        G_mid = (G_hl + G_hl.T).astype(object)
        G_ll = (L_lo @ L_lo.T).astype(object)
        LLT_90 = (G_hh << (2 * HALF_SH)) + (G_mid << HALF_SH) + G_ll

        D_int90 = [int(LLT_90[i, i]) for i in range(N)]
        T_lo = Q_lo.copy()
        T_hi = Q_hi.copy()
        for i in range(N):
            T_lo[i, i] = D_int90[i]
            T_hi[i, i] = D_int90[i]
        err_mat = np.maximum(np.abs(LLT_90 - T_lo), np.abs(LLT_90 - T_hi))
        s_err = sum(int(x) for x in np.sum(err_mat, axis=1))
        sub_tr += mult * (sum(D_int90) + s_err)
        sub_err += mult * s_err
    return sub_tr, sub_err


def audit_thm4b_finite_toeplitz(cert_path: Path, n_threads: int = 2) -> Fraction:
    """100% zero-float 90-bit Cholesky/Gershgorin audit for Theorem IVb."""
    t0 = time.perf_counter()
    doc = json.loads(cert_path.read_text(encoding="utf-8"))
    n = int(doc["n"])
    K = int(doc["K"])
    D = int(doc["D"])
    C_DEN = int(doc["C_DEN"])
    c_int = [int(x) for x in doc["c_int"]]
    R_DEN = int(doc["R_DEN"])
    r_int = [int(x) for x in doc["r_int"]]
    d_by_m = doc["d_by_m"]

    assert K == 2 * D and D >= 1 and n >= 2 * D
    assert C_DEN > 0 and R_DEN > 0
    assert len(c_int) == D and sum(c_int) == C_DEN and all(x >= 0 for x in c_int)
    assert len(r_int) == K and all(x >= 0 for x in r_int)
    assert len(d_by_m) == n and all(len(d_by_m[m - 1]) == m + 1 for m in range(1, n + 1))

    Sn = Z_exact(n) - (n + 1)
    assert Sn == sum((m + 1) * (n - m + 1) for m in range(1, n + 1))

    w_min = compute_w_min_rat(n, c_int, C_DEN, K, D)
    w_rat = [w_min[k - 1] + Fraction(r_int[k - 1], R_DEN * Sn) for k in range(1, K + 1)]
    assert all(w_rat[k] >= w_min[k] for k in range(K))

    chunks = np.array_split(np.arange(1, n + 1), max(1, n_threads))
    with ThreadPoolExecutor(max_workers=max(1, n_threads)) as ex:
        res = list(ex.map(lambda ch: _audit_slice_batch(n, K, w_rat, d_by_m, ch), chunks))

    tot_tr_int = sum(x[0] for x in res)
    tot_err_int = sum(x[1] for x in res)
    tr_ex = Fraction(tot_tr_int, 1 << Q_SHIFT)
    err_ex = Fraction(tot_err_int, 1 << Q_SHIFT)
    lhs_ex = Fraction(1, 2) - Fraction(1, 4) * tr_ex
    mgn_ex = lhs_ex - Fraction(7, 15)

    assert 15 * tot_tr_int < (2 << Q_SHIFT), f"Exact int bound failed: 15*tr >= 2*2^90"
    assert mgn_ex > 0

    print("=" * 84, flush=True)
    print(f"  [ZF PASS] Theorem IVb Finite-m Toeplitz: {cert_path.name} (K={K}, n={n})", flush=True)
    print(f"    Exact int check  : 15 * TOT_TR_INT < 2 * 2^90 -> {15 * tot_tr_int < (2 << Q_SHIFT)}", flush=True)
    print(f"    Exact tr(D_cert) : {float(tr_ex):.12f}  <  2/15 = {2/15:.12f}", flush=True)
    print(f"    90-bit Gersh pad : +{float(err_ex):.3e}", flush=True)
    print(f"    LHS_exact        : {float(lhs_ex):.12f}  >  7/15 = {7/15:.12f}", flush=True)
    print(f"    EXACT Q MARGIN   : +{float(mgn_ex):.12e}  [{time.perf_counter()-t0:.2f}s]", flush=True)
    print("=" * 84, flush=True)
    return mgn_ex


def run_self_tests() -> None:
    """First-principles verification of T_2^(4) mod-4 parity and T_14^(4) Toeplitz pushforward."""
    t0 = time.perf_counter()
    # 1. Exhaustive T_2^(4) (10 compositions, 5 corners) mod-4 parity cap: E[q(C)] <= 7/15
    orb2 = [(a, b, c, 2 - a - b - c) for a in range(3) for b in range(3 - a) for c in range(3 - a - b)]
    t2_idx = {o: i for i, o in enumerate(orb2)}
    assert len(t2_idx) == 10
    corners2 = []
    # Scale s=2 corner (u=(0,0,0,0)) + 4 scale s=1 corners (u in {e_1..e_4})
    c2_s2 = tuple(t2_idx[tuple(2 if j == i else 0 for j in range(4))] for i in range(4))
    corners2.append(c2_s2)
    for r in range(4):
        u = [1 if j == r else 0 for j in range(4)]
        corners2.append(tuple(t2_idx[tuple(u[j] + (1 if j == i else 0) for j in range(4))] for i in range(4)))
    assert len(corners2) == 5

    max_avg_q = Fraction(0)
    n_cf = 0
    for bits in range(1 << 10):
        col = [1 if (bits >> i) & 1 else -1 for i in range(10)]
        mono = False
        q_sum = Fraction(0)
        for corn in corners2:
            vals = [col[p] for p in corn]
            s_v = sum(vals)
            if abs(s_v) == 4:
                mono = True
                break
            rho = Fraction(sum(vals[a] * vals[b] for a in range(4) for b in range(a + 1, 4)), 6)
            q_sum += Fraction(1, 2) + Fraction(1, 2) * rho
        if not mono:
            n_cf += 1
            avg_q = q_sum / 5
            if avg_q > max_avg_q:
                max_avg_q = avg_q
    assert max_avg_q == Fraction(7, 15), f"Unexpected max_avg_q={max_avg_q}"

    # 2. Exact T_14^(4) 6-pair corner sum == (1/6) * sum_{(i<j)} sum_{m=1}^{14} sum_{a+b=14-m} (1/2) vec^T Q_m vec
    # on a GENERAL (non-S_4-invariant!) 2-coloring of all 680 compositions of T_14^(4).
    n_t = 14
    K_t = 6
    w_t = [Fraction(k, 17) for k in range(1, K_t + 1)]
    rng = random.Random(13)
    pts_14 = [(a, b, c, n_t - a - b - c) for a in range(n_t + 1) for b in range(n_t + 1 - a) for c in range(n_t + 1 - a - b)]
    spin = {o: rng.choice([-1, 1]) for o in pts_14}

    lhs_6pair = Fraction(0)
    for k in range(1, K_t + 1):
        rem = n_t - k
        wk = w_t[k - 1]
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                for c in range(rem + 1 - a - b):
                    u = (a, b, c, rem - a - b - c)
                    cols_u = [spin[tuple(u[j] + (k if j == r else 0) for j in range(4))] for r in range(4)]
                    rho_u = Fraction(sum(cols_u[i] * cols_u[j] for i in range(4) for j in range(i + 1, 4)), 6)
                    lhs_6pair += wk * rho_u

    rhs_slices = Fraction(0)
    for i, j in itertools.combinations(range(4), 2):
        r, s = [x for x in range(4) if x not in (i, j)]
        for m in range(1, n_t + 1):
            rem_ab = n_t - m
            for a in range(rem_ab + 1):
                b = rem_ab - a
                vec = []
                for p in range(m + 1):
                    pt = [0, 0, 0, 0]
                    pt[r], pt[s], pt[i], pt[j] = a, b, p, m - p
                    vec.append(spin[tuple(pt)])
                quad = Fraction(0)
                for k in range(1, min(K_t, m) + 1):
                    wk = w_t[k - 1]
                    for p in range(m + 1 - k):
                        quad += wk * vec[p] * vec[p + k]
                rhs_slices += Fraction(1, 6) * quad

    assert lhs_6pair == rhs_slices, f"Toeplitz slice identity mismatch: {lhs_6pair} != {rhs_slices}"
    print(
        f"  [SELF-TEST PASS] T_2^(4) exhaustive parity cap (n_cf={n_cf}/1024, max E[q]=7/15) & "
        f"T_{n_t}^(4) general 6-pair Toeplitz slice identity exact ({float(lhs_6pair):.6f}) [{time.perf_counter()-t0:.2f}s]",
        flush=True,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Zero-float pure-integer/rational auditor for Theorems IV & IVb")
    parser.add_argument("certs", nargs="*", help="Certificate JSON paths to audit")
    parser.add_argument("--self-test", action="store_true", help="Run exhaustive T_2^(4) & T_14^(4) algebraic self-tests")
    parser.add_argument("--threads", type=int, default=2, help="Threads for 90-bit slice auditing")
    args = parser.parse_args()

    if args.self_test:
        run_self_tests()

    targets = [Path(p) for p in args.certs]
    if not targets:
        up42 = REPO_ROOT / "certificates" / "hj42_upper"
        for fn in ("CERT_HJsym42_SZEGO_SOS_K20_n483.json", "CERT_HJsym42_THM4B_FINITE_TOEP_K20_n448.json"):
            cand = up42 / fn
            if cand.exists():
                targets.append(cand)
    assert targets, "No certificate files specified or found in certificates/hj42_upper/"

    for cp in targets:
        doc = json.loads(cp.read_text(encoding="utf-8"))
        if "a_int" in doc:
            audit_thm4_szego(cp)
        elif "d_by_m" in doc:
            audit_thm4b_finite_toeplitz(cp, n_threads=args.threads)
        else:
            raise ValueError(f"Unrecognized Theorem IV/IVb schema in {cp}")


if __name__ == "__main__":
    main()
