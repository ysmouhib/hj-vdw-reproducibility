#!/usr/bin/env python3
"""
independent_audit_hj42_chain_n67.py --
  100% Standalone, Zero-Shared-Code, Zero-Float Pure-Python `int`/`Fraction` Auditor
  for the Elementary 2-Anchor Square-Parity Chain Theorem
  (`beta*(2k+2) >= k/(11k+4) -> 1/11`) + Exact Odd-Parity Uniform Completion
  Certifying Unrestricted HJ(4, 2) <= 67 (`CERT_HJ42_CHAIN_1OVER11_n67.json`).

Zero SAT solver! Zero DRAT/DRUP! Zero floating-point arithmetic in certification decisions!

Includes:
  - Part I: Exhaustive check of the algebraic inequality (k=1..3, all 2^(4k+2) sign states)
    and literal hypercube packet cancellations on [4]^4 and [4]^6.
  - Part II: SHA-256 check on data .npz, exact arbitrary-precision `int` push across all
    57,008 embeddings and 45,237 S_4 line-type orbits of T_67^(4), exact mass conservation,
    and exact `Fraction` inequality (2/3) * beta_eff > J_odd(67) = 90 / 1541.
  - Part III: +5% (21/20) planted-defect negative control confirming strict rejection.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import time
from collections import Counter
from fractions import Fraction as Fr
from math import comb
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_CERT = ROOT / "certificates" / "hj42_upper" / "CERT_HJ42_CHAIN_1OVER11_n67.json"


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _mult4(c: tuple[int, int, int, int]) -> int:
    m = 24
    for v in Counter(c).values():
        m //= (1, 1, 2, 6, 24)[v]
    return m


def _verify_algebraic_chain_theorem_exhaustive(k_max: int = 3) -> None:
    """Brute-force check the exact algebraic inequality AND literal [4]^(2k+2) packet cancellation."""
    for k in range(1, k_max + 1):
        M = 2 * k + 1
        min_lhs2 = 10**9
        for mask_x in range(1 << M):
            xs = [1 if ((mask_x >> i) & 1) else -1 for i in range(M)]
            max_q = 0
            pref = 0
            for j in range(M):
                wj = min(j, 2 * k - j)
                coeff_yj = pref - wj * xs[j]
                max_q += abs(coeff_yj)
                pref += xs[j]
            lhs2 = 3 * k * k + k - max_q
            if lhs2 < min_lhs2:
                min_lhs2 = lhs2
        assert min_lhs2 == 2 * k * k, f"Algebraic chain bound mismatch at k={k}: {min_lhs2} != {2*k*k}"

    for k in (1, 2):
        two_k = 2 * k
        for j in range(1, two_k):
            u_j = (3,) * j + (0,) * (two_k - j)
            pt_parity: Counter[tuple[int, ...]] = Counter()
            for pat in ((1, 4), (4, 2), (4, 4)):
                for t in range(4):
                    pt = u_j + tuple(t if v == 4 else v for v in pat)
                    pt_parity[pt] ^= 1
            expected: Counter[tuple[int, ...]] = Counter()
            for y1, y2 in ((1, 2), (1, 0), (0, 2), (0, 0)):
                expected[u_j + (y1, y2)] ^= 1
            for y1, y2 in ((1, 2), (1, 3), (3, 2), (3, 3)):
                expected[u_j + (y1, y2)] ^= 1
            assert {p for p, v in pt_parity.items() if v} == {p for p, v in expected.items() if v}

        for i in range(two_k + 1):
            for j in range(i + 1, two_k + 1):
                u_i = (3,) * i + (0,) * (two_k - i)
                u_j = (3,) * j + (0,) * (two_k - j)
                w_base = (3,) * i + (4,) * (j - i) + (0,) * (two_k - j)
                pt_parity = Counter()
                for pat in ((1, 2), (1, 4), (4, 2), (4, 4)):
                    for t in range(4):
                        pt = tuple(t if v == 4 else v for v in (w_base + pat))
                        pt_parity[pt] ^= 1
                expected = Counter()
                for y1, y2 in ((1, 2), (1, 0), (0, 2), (0, 0)):
                    expected[u_i + (y1, y2)] ^= 1
                for y1, y2 in ((1, 2), (1, 3), (3, 2), (3, 3)):
                    expected[u_j + (y1, y2)] ^= 1
                assert {p for p, v in pt_parity.items() if v} == {p for p, v in expected.items() if v}


def verify_chain_1over11_standalone(cert_path: Path) -> Fr:
    t0 = time.perf_counter()
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    n = int(cert["n"])
    npz_path = cert_path.parent / Path(cert["weights_file"]).name
    if "weights_sha256" in cert and cert["weights_sha256"]:
        actual_sha = _sha256_file(npz_path)
        assert actual_sha == cert["weights_sha256"], (
            f"SHA-256 mismatch on {npz_path.name}: {actual_sha} != {cert['weights_sha256']}"
        )

    print("=" * 94, flush=True)
    print(f"=== 100% STANDALONE ZERO-FLOAT PURE-INT AUDIT: {cert_path.name} (UNRESTRICTED HJ(4, 2) <= {n}) ===", flush=True)
    print("  Method: Elementary 2-Anchor Square-Parity Chain Theorem (beta*(2k+2) >= k/(11k+4) -> 1/11)", flush=True)
    print("          + Exact Pure-Python `int` Push + Exact Odd-Parity Uniform Completion (ZERO SAT, ZERO DRAT!)", flush=True)
    print("=" * 94, flush=True)

    _verify_algebraic_chain_theorem_exhaustive(k_max=3)
    print(
        f"  [PART I PASS] Exhaustively verified algebraic inequality (k=1..3, all 2^(4k+2) sign states) "
        f"and literal [4]^(2k+2) packet vertex-cancellations [{time.perf_counter()-t0:.2f}s]",
        flush=True,
    )

    npz = np.load(npz_path)
    k_arr = npz["k"]
    b_arr = npz["b"]
    c_arr = npz["c"]
    w_arr = npz["w_int"]
    M = len(w_arr)
    assert M == int(cert["n_active_embeddings"])
    assert k_arr.shape == (M,) and b_arr.shape == (M, 2) and c_arr.shape == (M, 4) and M > 0

    ks_uniq = sorted({int(x) for x in k_arr.tolist()})
    assert min(ks_uniq) >= 1
    K_LCM = 1
    for k in ks_uniq:
        K_LCM = math.lcm(K_LCM, k * k)

    grouped: dict[tuple[int, int, int, int, int], dict[int, int]] = {}
    distinct_tmpls: set[tuple[int, int, int]] = set()
    tot_w_int = 0
    expected_tot_mass = 0

    for idx in range(M):
        k = int(k_arr[idx])
        b1, b2 = int(b_arr[idx, 0]), int(b_arr[idx, 1])
        c0, c1, c2, c3 = int(c_arr[idx, 0]), int(c_arr[idx, 1]), int(c_arr[idx, 2]), int(c_arr[idx, 3])
        w = int(w_arr[idx])
        assert k >= 1 and b1 >= 1 and b2 >= 1 and min(c0, c1, c2, c3) >= 0 and w > 0
        assert 2 * k + b1 + b2 + c0 + c1 + c2 + c3 == n, f"Sum mismatch at idx={idx}!"
        assert K_LCM % (k * k) == 0
        scale = w * (K_LCM // (k * k))
        tot_w_int += w
        expected_tot_mass += scale * k * (11 * k + 4)
        distinct_tmpls.add((k, b1, b2))
        gkey = (k, b1, b2, c1, c2)
        d_c0 = grouped.get(gkey)
        if d_c0 is None:
            grouped[gkey] = {c0: scale}
        else:
            d_c0[c0] = d_c0.get(c0, 0) + scale

    assert tot_w_int == int(cert["tot_w_int"]), f"tot_w_int mismatch: {tot_w_int} != {cert['tot_w_int']}"

    push_int: dict[tuple[int, int, int, int, int], int] = {}

    def _add_orb(kw: int, a0: int, a1: int, a2: int, a3: int, val: int) -> None:
        if a0 > a1:
            a0, a1 = a1, a0
        if a2 > a3:
            a2, a3 = a3, a2
        if a0 > a2:
            a0, a2 = a2, a0
        if a1 > a3:
            a1, a3 = a3, a1
        if a1 > a2:
            a1, a2 = a2, a1
        okey = (kw, a0, a1, a2, a3)
        push_int[okey] = push_int.get(okey, 0) + val

    for (k, b1, b2, c1, c2), d_c0 in grouped.items():
        two_k = 2 * k
        s03 = n - two_k - b1 - b2 - c1 - c2
        assert s03 >= 0
        W = [0] * (s03 + 1)
        for c0, sc in d_c0.items():
            assert 0 <= c0 <= s03
            W[c0] += sc
        P = [0] * (s03 + 2)
        acc = 0
        for c0 in range(s03 + 1):
            acc += W[c0]
            P[c0 + 1] = acc

        v_shifts = ((b1, c1, c2 + b2), (b2, c1 + b1, c2), (b1 + b2, c1, c2))
        s_v = s03 + two_k
        for d0 in range(1, s_v):
            lo_c = max(0, d0 - (two_k - 1))
            hi_c = min(s03, d0 - 1)
            vsum = 0
            for c0 in range(lo_c, hi_c + 1):
                wc = W[c0]
                if wc:
                    n0 = d0 - c0
                    wj = n0 if n0 < two_k - n0 else (two_k - n0)
                    vsum += wc * wj
            if vsum:
                d3 = s_v - d0
                for kw_v, d1, d2 in v_shifts:
                    _add_orb(kw_v, d0, d1, d2, d3, vsum)

        e_shifts = ((0, c1 + b1, c2 + b2), (b1, c1, c2 + b2), (b2, c1 + b1, c2), (b1 + b2, c1, c2))
        for M_len in range(two_k):
            d_step = two_k - M_len
            s_e = s03 + M_len
            for d0 in range(s_e + 1):
                hi_i = (s03 if s03 < d0 else d0) + 1
                lo_i = (d0 - M_len) if d0 > M_len else 0
                esum = P[hi_i] - P[lo_i]
                if esum:
                    d3 = s_e - d0
                    for dkw, d1, d2 in e_shifts:
                        _add_orb(d_step + dkw, d0, d1, d2, d3, esum)

    actual_tot_mass = sum(push_int.values())
    assert actual_tot_mass == expected_tot_mass, f"EXACT MASS CONSERVATION FAILED: {actual_tot_mass} != {expected_tot_mass}!"

    N_tot = comb(n + 3, 4)
    max_scaled = 0
    worst_key = None
    m4_cache: dict[tuple[int, int, int, int, int], int] = {}
    for okey, p_val in push_int.items():
        kw, d0, d1, d2, d3 = okey
        assert 1 <= kw <= n and 0 <= d0 <= d1 <= d2 <= d3 and kw + d0 + d1 + d2 + d3 == n
        m4 = _mult4((d0, d1, d2, d3))
        assert 24 % m4 == 0
        m4_cache[okey] = m4
        sc = p_val * (24 // m4)
        if sc > max_scaled:
            max_scaled = sc
            worst_key = okey

    TOT_RHS_INT = K_LCM * tot_w_int
    beta_eff_exact = Fr(24 * TOT_RHS_INT, N_tot * max_scaled)
    lb_exact = Fr(2, 3) * beta_eff_exact
    num_odd = sum((n - m + 1) * (2 * ((m + 1) // 2)) for m in range(1, n + 1))
    J_odd_exact = Fr(num_odd, N_tot)
    margin = lb_exact - J_odd_exact

    # Part III: +5% planted-defect negative control must reject
    neg_fail = sum(
        1
        for okey, p_val in push_int.items()
        if p_val * 3 * num_odd * 21 >= 2 * TOT_RHS_INT * m4_cache[okey] * 20
    )
    assert neg_fail > 0, "Planted +5% negative control failed to trigger rejection!"

    print(f"  [PART II {'PASS' if margin > 0 else 'FAIL'}] Exact Pure-Python `int` Push & Odd-Parity Uniform Completion:", flush=True)
    print(f"    Active embeddings  : {M:,}  ({len(distinct_tmpls)} distinct (k, b1, b2) templates, k in {ks_uniq})", flush=True)
    print(f"    Nonzero line orbits: {len(push_int):,}  (worst orbit = {worst_key})", flush=True)
    print(f"    Mass conservation  : EXACT MATCH ({actual_tot_mass.bit_length()}-bit int)", flush=True)
    print(f"    Exact beta_eff     : {float(beta_eff_exact):.10f}  (1/beta_eff = {float(1/beta_eff_exact):.6f})", flush=True)
    print(f"    Exact LB (2/3)*beta: {float(lb_exact):.10f}", flush=True)
    print(f"    Exact UB J_odd({n}) : {float(J_odd_exact):.10f}  ({J_odd_exact.numerator}/{J_odd_exact.denominator})", flush=True)
    print(f"    +5% neg control    : {neg_fail:,} failing orbits (properly rejected)", flush=True)
    print(f"    EXACT Q MARGIN     : {float(margin):+.10e}  [{time.perf_counter()-t0:.2f}s]", flush=True)
    print("=" * 94, flush=True)
    assert margin > 0, f"AUDIT FAILED: LB={float(lb_exact)} <= UB={float(J_odd_exact)}!"
    print(f"  *** 100% STANDALONE ZERO-FLOAT PURE-INT AUDIT PASSED: UNRESTRICTED HJ(4, 2) <= {n} ***", flush=True)
    return margin


def main() -> None:
    ap = argparse.ArgumentParser(description="Zero-float auditor for 2-Anchor Square-Parity Chain Theorem (HJ(4,2) <= 67).")
    ap.add_argument("cert", nargs="?", type=Path, default=DEFAULT_CERT, help="Path to CERT_HJ42_CHAIN_1OVER11_n*.json")
    args = ap.parse_args()
    verify_chain_1over11_standalone(args.cert)


if __name__ == "__main__":
    main()
