#!/usr/bin/env python3
"""
verify_f2_parity_barrier_4d_standalone.py
=========================================
100% STANDALONE ZERO-FLOAT PURE-PYTHON (`int` / `Fraction` ONLY — ZERO `numpy`, ZERO `scipy`,
ZERO `float`) AUDITOR FOR `CERT_F2_PARITY_BARRIER_4D_EXACT.json`

Independently verifies from scratch:
  1. `[4]^2`, `[4]^3`, `[4]^4` combinatorial line hypergraphs (`9`, `61`, `369` lines) & exact `GF(2)`
     incidence ranks (`rank_F2 = 8, 45, 214` vs `(2^d - 1)^2 = 9, 49, 225`).
  2. Explicit 64-bit `(3, 1)`-skewed coloring of `[4]^3` (`0` monochromatic lines, `0` balanced lines
     across all `61` lines), proving `Phi*([4]^3) == Phi*_F2([4]^3) == min b_bar([4]^3) == 0`.
  3. Explicit 15-line odd `GF(2)`-nullspace cycle on `[4]^4`, proving `Phi*_F2([4]^4) >= 1 / 15`
     and `min b_bar([4]^4) >= 1 / 369`.
  4. Exact rational verification of `CERT_CUBE4_PHI_EXACT_1_15.json` across all `369` lines and all `7`
     `S_4 x S_4` orbits, proving `Phi*([4]^4) == Phi*_F2([4]^4) == 1/15` (zero non-parity gap on `[4]^4`)
     and `min b_bar([4]^4) == 1/369` via Witness 4 (`c4_oid6_only`), plus consistency check of the
     `7`-codeword `F_2` mixture (`3045/44822 >= 1/15`) in `CERT_F2_PARITY_BARRIER_4D_EXACT.json`.
  5. Exact `Fraction` audit of every `[CONDITIONAL / HYPOTHETICAL ON UNPROVED ASSUMPTION]` threshold `n`
     against `H_odd(n) / C(n + 3, 4)` (`< beta` at `n` and `>= beta` at `n - 1`).
"""

from fractions import Fraction
import itertools
import json
from math import comb
from pathlib import Path
import sys


def build_cube_pure_int(d: int):
    V = 4 ** d
    strides = [4 ** (d - 1 - r) for r in range(d)]
    lines = []
    lorb = []
    orb_map = {}
    osz = []
    for w in itertools.product((0, 1, 2, 3, 4), repeat=d):
        kw = w.count(4)
        if kw == 0:
            continue
        cnts = [0, 0, 0, 0]
        base = 0
        ws = 0
        for r, c in enumerate(w):
            if c == 4:
                ws += strides[r]
            else:
                cnts[c] += 1
                base += c * strides[r]
        okey = (kw,) + tuple(sorted(cnts))
        oid = orb_map.get(okey)
        if oid is None:
            oid = len(osz)
            orb_map[okey] = oid
            osz.append(0)
        osz[oid] += 1
        lorb.append(oid)
        lines.append((base, base + ws, base + 2 * ws, base + 3 * ws))
    okeys = [None] * len(osz)
    for k, v in orb_map.items():
        okeys[v] = list(k)
    return V, lines, lorb, okeys, osz


def gf2_rank_pure_int(lines: list[tuple[int, int, int, int]]) -> int:
    basis = {}
    for a, b, c, d in lines:
        vec = (1 << a) ^ (1 << b) ^ (1 << c) ^ (1 << d)
        while vec:
            piv = vec.bit_length() - 1
            bp = basis.get(piv)
            if bp is None:
                basis[piv] = vec
                break
            vec ^= bp
    return len(basis)


def uniform_1d_ub_exact(n: int) -> Fraction:
    h_odd = 3 * sum((n - m + 1) * ((m + 1) // 2) for m in range(1, n + 1))
    return Fraction(h_odd, comb(n + 3, 4))


def main():
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else (Path(__file__).resolve().parent.parent / "certificates" / "hj42_upper" / "CERT_F2_PARITY_BARRIER_4D_EXACT.json")
    cert = json.loads(cert_path.read_text(encoding="utf-8"))

    print("========================================================================================")
    print(f"=== 100% ZERO-FLOAT PURE-INT/FRACTION AUDIT: {cert_path.name} ===")
    print("========================================================================================")

    # 1. GF(2) ranks on d = 2, 3, 4
    _, lines2, _, _, _ = build_cube_pure_int(2)
    V3, lines3, _, _, _ = build_cube_pure_int(3)
    V4, lines4, lorb4, okeys4, osz4 = build_cube_pure_int(4)
    assert len(lines2) == 9 and len(lines3) == 61 and len(lines4) == 369
    rk2 = gf2_rank_pure_int(lines2)
    rk3 = gf2_rank_pure_int(lines3)
    rk4 = gf2_rank_pure_int(lines4)
    assert rk2 == 8 and rk3 == 45 and rk4 == 214, f"Rank mismatch: {(rk2, rk3, rk4)}"
    assert cert["rank_F2"] == {"d2": 8, "d3": 45, "d4": 214}
    print(f"  [PASS 1] Exact GF(2) incidence ranks verified: d=2 -> {rk2}/9 (1 even 8-cycle), d=3 -> {rk3}/61, d=4 -> {rk4}/369 (< 225)")

    # 2. [4]^3 64-bit witness
    b3 = cert["d3_skewed_linefree_witness_64bit"]
    assert len(b3) == V3 and all(x in (0, 1) for x in b3)
    for a, b, c, d in lines3:
        s = b3[a] + b3[b] + b3[c] + b3[d]
        assert s in (1, 3), f"Invalid line sum {s} on [4]^3"
    print("  [PASS 2] Explicit 64-bit [4]^3 witness verified: 0/61 monochromatic, 0/61 balanced => Phi*([4]^3) = Phi*_F2([4]^3) = min b_bar([4]^3) = 0")

    # 3. [4]^4 15-line odd GF(2) cycle => Phi*_F2([4]^4) >= 1/15 and min b_bar([4]^4) >= 1/369
    cyc15 = cert["d4_odd_f2_cycle_15_line_indices"]
    assert len(cyc15) == 15 and len(set(cyc15)) == 15 and (len(cyc15) % 2 == 1)
    xor_acc = 0
    for li in cyc15:
        assert 0 <= li < len(lines4)
        a, b, c, d = lines4[li]
        xor_acc ^= (1 << a) ^ (1 << b) ^ (1 << c) ^ (1 << d)
    assert xor_acc == 0, "15-line cycle XOR != 0"
    lb_f2_d4 = Fraction(1, 15)
    print("  [PASS 3] Explicit 15-line odd GF(2)-cycle on [4]^4 verified: XOR == 0 => Phi*_F2([4]^4) >= 1/15, min b_bar([4]^4) >= 1/369")

    # 4. Exact [4]^4 S_4 x S_4 minimax collapse Phi*([4]^4) = Phi*_F2([4]^4) = 1/15 & min b_bar = 1/369
    cube4_path = cert_path.parent / "CERT_CUBE4_PHI_EXACT_1_15.json"
    cube4 = json.loads(cube4_path.read_text(encoding="utf-8"))
    duals4 = [Fraction(x) for x in cube4["dual_multipliers"]]
    assert sum(duals4) == Fraction(1, 1) and len(duals4) == 4
    c4_orb_totals = [Fraction(0, 1) for _ in range(len(osz4))]
    min_uniform_bal = len(lines4)
    for pr, wit in zip(duals4, cube4["witnesses"]):
        bits = [int(ch) for ch in wit["coloring_bits"]]
        assert len(bits) == V4
        cnts = [0] * len(osz4)
        for li, (a, b, c, d) in enumerate(lines4):
            s = bits[a] + bits[b] + bits[c] + bits[d]
            assert s in (1, 2, 3), f"Monochromatic line in {wit['name']}"
            if s == 2:
                cnts[lorb4[li]] += 1
        min_uniform_bal = min(min_uniform_bal, sum(cnts))
        for o in range(len(osz4)):
            c4_orb_totals[o] += pr * Fraction(cnts[o], osz4[o])
    assert max(c4_orb_totals) == Fraction(1, 15) and min_uniform_bal == 1
    assert cert["d4_exact_s4xs4_minimax_phi"] == "1/15"
    assert cert["d4_exact_min_uniform_balanced_fraction"] == "1/369"

    # Also verify consistency of the 7-codeword F_2 mixture in CERT_F2_PARITY_BARRIER_4D_EXACT.json
    assert okeys4 == cert["d4_orbit_keys"] and osz4 == cert["d4_orbit_sizes"]
    wits4 = cert["d4_active_f2_witnesses_256bit"]
    nums = [int(x) for x in cert["d4_mixture_weights_num"]]
    dens = [int(x) for x in cert["d4_mixture_weights_den"]]
    assert len(wits4) == len(nums) == len(dens) and len(wits4) > 0
    p_rats = [Fraction(n_i, d_i) for n_i, d_i in zip(nums, dens)]
    assert all(p > 0 for p in p_rats) and sum(p_rats) == Fraction(1, 1)

    orb_totals = [Fraction(0, 1) for _ in range(len(osz4))]
    for pr, bv in zip(p_rats, wits4):
        assert len(bv) == V4 and all(x in (0, 1) for x in bv)
        cnts = [0] * len(osz4)
        for li, (a, b, c, d) in enumerate(lines4):
            if ((bv[a] ^ bv[b] ^ bv[c] ^ bv[d]) & 1) == 0:
                cnts[lorb4[li]] += 1
        for o in range(len(osz4)):
            orb_totals[o] += pr * Fraction(cnts[o], osz4[o])

    ub_f2_d4 = max(orb_totals)
    cert_ub = Fraction(int(cert["d4_exact_f2_upper_bound_num"]), int(cert["d4_exact_f2_upper_bound_den"]))
    assert ub_f2_d4 == cert_ub and lb_f2_d4 <= ub_f2_d4
    print(f"  [PASS 4] Exact S_4 x S_4 minimax collapse verified: Phi*([4]^4) = Phi*_F2([4]^4) = 1/15, min b_bar([4]^4) = 1/369")
    print(f"           (auxiliary {len(wits4)}-codeword F_2 mixture upper bound = {ub_f2_d4} >= 1/15 consistent)")

    # 5. Conditional / hypothetical ledger exactness audit
    for item in cert["conditional_hypothetical_upper_bounds_ledger"]:
        num_s, den_s = item["assumed_uniform_line_density_on_4_to_n"].split("/")
        beta_q = Fraction(int(num_s), int(den_s))
        n_imp = int(item["implied_HJ42_upper_bound"])
        ub_n = uniform_1d_ub_exact(n_imp)
        ub_prev = uniform_1d_ub_exact(n_imp - 1)
        assert ub_n < beta_q <= ub_prev, f"Threshold n={n_imp} mismatch for beta={beta_q}"
        u_num, u_den = item["exact_1d_completion_ub_at_n"].split("/")
        assert ub_n == Fraction(int(u_num), int(u_den))
    print(f"  [PASS 5] All {len(cert['conditional_hypothetical_upper_bounds_ledger'])} conditional/hypothetical rational thresholds verified exact")
    print("========================================================================================")
    print("ALL ZERO-FLOAT PURE-INT/FRACTION CHECKS PASSED (EXIT 0)")


if __name__ == "__main__":
    main()
