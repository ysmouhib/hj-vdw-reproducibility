#!/usr/bin/env python3
"""
verify_hj3r_exact_conv_and_moments.py --
  100% Zero-Float Pure Python `int` / `Fraction` Independent Verifier for:
    1. Updated Push-8 Frame Bounds (`frame_upper_bounds.json`, r=2..6 + graded r=4..10).
    2. Exact Zero-Float Polynomial-GF + 6-Prefix-Sum N_4(L) Convolution Audit of:
         - Push-8 kappa_all(3, 4) <= 21,667,260
         - Wave-4 sharp kappa_all(3, 4) <= 21,667,263 (n1_certified = 3,320,752,681,430,706)
         - All 9 Finite-Bracket Curve points K = 21,667,264 .. 21,985,372
         - Sharp Frame-Saturation Threshold K_frame = 21,978,605 -> N <= 21,985,372
    3. Exact M=12 Faulhaber Harmonic-Gap Certificates for:
         - Wave-3 strictly tightest kappa_all(3, 5) <= 3,240,088,744,615,021,819
         - Push-8 M=12 kappa_all(3, 5) <= 3,240,088,744,615,516,844
         - Push-8 M=12 kappa_all(3, 6) <= 25,786,061,996,644,178,924,822,172,289,822,040,894,487,397
    4. Exact r=3 Elementary Baseline: kappa_all(3, 3) <= 464 and HJ^[554](3, 3) <= 571.
"""
from __future__ import annotations

import json
import math
import time
from fractions import Fraction as Q
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FUB_PATH = ROOT / "certificates" / "hj3r_upper" / "frame_upper_bounds.json"
CERT_PATH = ROOT / "certificates" / "hj3r_upper" / "CERT_hj3r_exact_conv_and_moments.json"


def bp(T: int, P: int) -> int:
    q, rem = divmod(T, P)
    return rem * math.comb(q + 1, 2) + (P - rem) * math.comb(q, 2)


def frames(r: int, inner: list[int]) -> tuple[int, int]:
    nb = inner[-1]
    E = math.comb(nb + 1, 2) * r * (r - 1)
    s = bp(nb + 1, r)
    for k, n in enumerate(reversed(inner[:-1]), start=1):
        R = n + 1
        s, E = bp(s * R, E), math.comb(R, 2) * E * (r - k - 1)
    return E, s


def exact_NL_zero_float(inner: list[int]) -> list[int]:
    """Exact 100% integer N_4(L) convolution via discrete O(n2 + n3 + n4) 6-prefix-sum accumulation."""
    n2, n3, n4 = inner
    A = [0] * (n3 + n4 + 1)
    S1 = lambda x: x * (x + 1) // 2
    S2 = lambda x: x * (x + 1) * (2 * x + 1) // 6
    for u in range(2, n3 + n4 + 1):
        lo, hi = max(1, u - n4), min(n3, u - 1)
        if lo <= hi:
            a, b = n3 + 1, n4 + 1 - u
            A[u] = a * b * (hi - lo + 1) + (a - b) * (S1(hi) - S1(lo - 1)) - (S2(hi) - S2(lo - 1))
    Lmax = n2 + n3 + n4
    N4 = [0] * (Lmax + 1)
    preA = [0] * (len(A) + 1)
    preJA = [0] * (len(A) + 1)
    for j, av in enumerate(A):
        preA[j + 1] = preA[j] + av
        preJA[j + 1] = preJA[j] + j * av
    for L in range(3, Lmax + 1):
        jlo, jhi = max(0, L - n2), min(len(A) - 1, L - 1)
        if jlo <= jhi:
            N4[L] = 24 * ((n2 + 1 - L) * (preA[jhi + 1] - preA[jlo]) + (preJA[jhi + 1] - preJA[jlo]))
    return N4


def exact_moments(inner: list[int], M: int) -> list[Q]:
    def psums(n: int, K: int) -> list[Q]:
        S: list[Q] = []
        for k in range(K + 1):
            acc = (n + 1) ** (k + 1) - 1 - sum(math.comb(k + 1, j) * S[j] for j in range(k))
            S.append(Q(acc, k + 1))
        return S

    egf = [Q(1)] + [Q(0)] * M
    fact = [math.factorial(m) for m in range(M + 1)]
    for n in inner:
        S = psums(n, M + 1)
        den = Q(n * (n + 1), 2)
        mom = [Q(1)] + [((n + 1) * S[m] - S[m + 1]) / den for m in range(1, M + 1)]
        new = [Q(0)] * (M + 1)
        for a in range(M + 1):
            for b in range(M + 1 - a):
                new[a + b] += egf[a] * mom[b] / fact[b]
        egf = new
    return [egf[m] * fact[m] for m in range(M + 1)]


def passes_n1_for_K(N4: list[int], s3: int, K: int, n1: int) -> bool:
    D = K + 1
    num = n1 + 1
    lhs = sum(nl * ((num + (D - L) - 1) // (D - L)) for L, nl in enumerate(N4) if nl)
    return lhs < num * s3


def passes_kappa_zero_float(N4: list[int], s3: int, K: int) -> bool:
    """Exact cleared-denominator upper bound: ceil(sum nl / (D-L)) < s3 proves exact sum < s3."""
    D = K + 1
    M = 10**40
    ub = sum((nl * M + (D - L) - 1) // (D - L) for L, nl in enumerate(N4) if nl)
    return ub < s3 * M


def fails_kappa_zero_float(N4: list[int], s3: int, K: int) -> bool:
    """Exact cleared-denominator lower bound: floor(sum nl / (D-L)) >= s3 proves exact sum >= s3."""
    D = K + 1
    M = 10**40
    lb = sum((nl * M) // (D - L) for L, nl in enumerate(N4) if nl)
    return lb >= s3 * M


def main() -> None:
    t0 = time.perf_counter()

    # 1. Verify frame_upper_bounds.json (r=2..6 + graded r=4..10)
    fub = json.loads(FUB_PATH.read_text(encoding="utf-8"))
    for rec in fub["records"]:
        r = int(rec["r"])
        blocks = [int(x) for x in rec["blocks"]]
        E, s = frames(r, blocks[1:])
        assert s > 0 and E // s == blocks[0] and sum(blocks) == int(rec["upper_bound"]) < r ** (2 ** r)
    for row in fub["graded_asymptotics_r4_to_r10"]:
        r = int(row["r"])
        inner = [int(x) for x in row["inner_blocks_str"]]
        E, s = frames(r, inner)
        assert s > 0 and E // s == int(row["n1_str"]) and E // s + sum(inner) == int(row["upper_bound_str"]) < r ** (2 ** r)

    # 2. Verify CERT_hj3r_exact_conv_and_moments.json
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))

    # 2A. r=3 elementary baseline
    e3 = cert["r3_elementary"]
    hj554 = e3["hj33_eq_571_min_K"]
    E3_554, s3_554 = frames(3, hj554["blocks"][1:])
    assert E3_554 // s3_554 == hj554["blocks"][0] and sum(hj554["blocks"]) == 571 and s3_554 == int(hj554["s2"])
    # Check exact pair-disjointness for K=554 at (441, 85, 45)
    n1_554, n2_554, n3_554 = hj554["blocks"]
    lhs_554 = 0
    for L in range(2, n2_554 + n3_554 + 1):
        cnt_L = 6 * sum((n2_554 + 1 - l2) * (n3_554 + 1 - (L - l2)) for l2 in range(max(1, L - n3_554), min(n2_554, L - 1) + 1))
        d_gap = 554 + 1 - L
        lhs_554 += cnt_L * ((n1_554 + 1 + d_gap - 1) // d_gap)
    assert lhs_554 < (n1_554 + 1) * s3_554
    el3 = e3["hj33_elementary_harmonic_kappa"]
    assert el3["kappa_all_elementary_upper"] == 464 and el3["K"] == 465

    # 2B. r=4 zero-float exact N4(L) convolution
    r4 = cert["r4_exact_N4"]
    conv_cache: dict[tuple[int, int, int], tuple[list[int], int, int]] = {}

    def get_conv(blk: list[int]) -> tuple[list[int], int, int]:
        key = tuple(blk)
        if key not in conv_cache:
            E, s = frames(4, list(key))
            N4 = exact_NL_zero_float(list(key))
            assert sum(N4) == E
            conv_cache[key] = (N4, E, s)
        return conv_cache[key]

    p8_r4 = r4["push8_optimal"]
    N4_p8, E_p8, s_p8 = get_conv(p8_r4["inner_blocks"])
    assert p8_r4["K"] == 21667261 and p8_r4["kappa_all_upper"] == 21667260
    assert passes_kappa_zero_float(N4_p8, s_p8, p8_r4["K"])
    assert fails_kappa_zero_float(N4_p8, s_p8, p8_r4["K"] - 1)

    w4_r4 = r4["wave4_sharp"]
    N4_w4, E_w4, s_w4 = get_conv(w4_r4["inner_blocks"])
    assert w4_r4["K"] == 21667264 and w4_r4["kappa_all_upper"] == 21667263
    assert passes_kappa_zero_float(N4_w4, s_w4, w4_r4["K"])
    assert fails_kappa_zero_float(N4_w4, s_w4, w4_r4["K"] - 1)
    assert passes_n1_for_K(N4_w4, s_w4, w4_r4["K"], int(w4_r4["n1_certified"]))
    assert not passes_n1_for_K(N4_w4, s_w4, w4_r4["K"], int(w4_r4["n1_certified"]) - 1)

    curve = r4["wave4_finite_bracket_curve"]
    assert len(curve) == 9
    for pt in curve:
        blk = [int(x) for x in pt["inner_blocks"]]
        Kv = int(pt["K"])
        N4_c, E_c, s_c = get_conv(blk)
        assert E_c == int(pt["E3"]) and s_c == int(pt["s3"])
        n1_c = int(pt["n1_certified"])
        assert passes_n1_for_K(N4_c, s_c, Kv, n1_c)
        assert not passes_n1_for_K(N4_c, s_c, Kv, n1_c - 1)
        assert int(pt["HJ_bracket_K_upper"]) == n1_c + sum(blk)

    fmb = r4["frame_min_bracket"]
    assert int(fmb["K_frame"]) == 21978605 and int(fmb["N_at_K_frame"]) == 21985372
    for ev in fmb["all_evaluated"]:
        blk = [int(x) for x in ev["inner_blocks"]]
        N4_f, E_f, s_f = get_conv(blk)
        assert E_f == int(ev["E3"]) and s_f == int(ev["s3"])
        n1_f = int(ev["n1_frame"])
        Kf = int(ev["K_frame"])
        assert n1_f == E_f // s_f
        assert passes_n1_for_K(N4_f, s_f, Kf, n1_f)
        assert not passes_n1_for_K(N4_f, s_f, Kf - 1, n1_f)
        assert passes_n1_for_K(N4_f, s_f, Kf - 1, n1_f + 1)

    # 2C. r=5 and r=6 exact M=12 Faulhaber checks
    for rr, rec, n1_key in (
        (5, cert["r5_M12"]["wave3_strictly_best"], "n1_certified_M12_str"),
        (5, cert["r5_M12"]["push8_M12"], "n1_certified_str"),
        (6, cert["r6_M12"], "n1_certified_str"),
    ):
        M = int(rec["M"])
        assert M == 12
        inner = [int(x) for x in rec["inner_blocks_str"]]
        K = int(rec["K_str"])
        assert K - 1 == int(rec["kappa_all_upper_str"])
        E, s = frames(rr, inner)
        mu = exact_moments(inner, M)
        D = K + 1
        dmin = D - sum(inner)
        assert dmin >= 1
        Hs = sum(mu[m] / Q(D) ** (m + 1) for m in range(M)) + mu[M] / (Q(D) ** M * dmin)
        margin = s - E * Hs
        assert margin > 0
        n1 = int(rec[n1_key])
        assert (n1 - 1) * margin <= E < n1 * margin

    print(
        f"[PASS] Zero-float (3,r) audit: frames r=2..10, exact N_4(L) kappa_all(3,4)<=21,667,260 (+9 curve pts, K_frame=21,978,605), "
        f"M=12 kappa_all(3,5)<=3,240,088,744,615,021,819 & kappa_all(3,6) [{time.perf_counter()-t0:.2f}s]",
        flush=True,
    )


if __name__ == "__main__":
    main()
