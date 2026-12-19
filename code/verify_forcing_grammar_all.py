#!/usr/bin/env python3
"""Master pure-stdlib zero-float verification suite for Forcing Grammar & F_2 Cohomology."""
from __future__ import annotations

from fractions import Fraction
import itertools
import json
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
FG_CERTS = ROOT / "certificates" / "forcing_grammar"
HJ42_CERTS = ROOT / "certificates" / "hj42_upper"


def check_gf2_rank_formula() -> None:
    for d in range(1, 6):
        strides = [4 ** (d - 1 - r) for r in range(d)]
        basis: dict[int, int] = {}
        n_lines = 0
        for w in itertools.product((0, 1, 2, 3, 4), repeat=d):
            if 4 not in w:
                continue
            n_lines += 1
            base = 0
            ws = 0
            for r, c in enumerate(w):
                if c == 4:
                    ws += strides[r]
                else:
                    base += c * strides[r]
            vec = (1 << base) ^ (1 << (base + ws)) ^ (1 << (base + 2 * ws)) ^ (1 << (base + 3 * ws))
            while vec:
                piv = vec.bit_length() - 1
                bp = basis.get(piv)
                if bp is None:
                    basis[piv] = vec
                    break
                vec ^= bp
        expected = (4 ** d) - 3 * (2 ** d) + d + 2
        assert n_lines == (5 ** d - 4 ** d) and len(basis) == expected
    print("  [PASS 1/6] Exact GF(2) rank law rank_F2([4]^d) = 4^d - 3*2^d + d + 2 verified for d = 1..5")


def check_cube4_exact_1_over_15() -> None:
    cert = json.loads((HJ42_CERTS / "CERT_CUBE4_PHI_EXACT_1_15.json").read_text(encoding="utf-8"))
    strides = [64, 16, 4, 1]
    lines, oid7, map7, sz7 = [], [], {}, []
    for w in itertools.product((0, 1, 2, 3, 4), repeat=4):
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
        k7 = (kw,) + tuple(sorted(cnts))
        if k7 not in map7:
            map7[k7] = len(sz7)
            sz7.append(0)
        sz7[map7[k7]] += 1
        oid7.append(map7[k7])
        lines.append((base, base + ws, base + 2 * ws, base + 3 * ws))
    mults = [Fraction(s) for s in cert["dual_multipliers"]]
    assert sum(mults) == 1
    orb_exp = [Fraction(0)] * 7
    for pr, wit in zip(mults, cert["witnesses"]):
        bits = [int(ch) for ch in wit["coloring_bits"]]
        c7 = [0] * 7
        for li, (a, b, c, d) in enumerate(lines):
            s = bits[a] + bits[b] + bits[c] + bits[d]
            assert s in (1, 2, 3)
            if s == 2:
                c7[oid7[li]] += 1
        for o in range(7):
            orb_exp[o] += pr * Fraction(c7[o], sz7[o])
    assert max(orb_exp) == Fraction(1, 15)
    print("  [PASS 2/6] Exact [4]^4 rational minimax Phi*([4]^4) == Phi*_F2([4]^4) == 1/15 verified across all 369 lines")


def check_layer3_t10_witness() -> None:
    doc = json.loads((FG_CERTS / "CERT_THREE_LAYER_FORCING_TAXONOMY.json").read_text(encoding="utf-8"))[
        "layer_3_nonparity_monochromatic_trap"
    ]
    z = [int(ch) for ch in doc["f2_witness_286bit"]]
    assert len(z) == 286
    pts = [(a, b, c, 10 - a - b - c) for a in range(11) for b in range(11 - a) for c in range(11 - a - b)]
    lut = {p: i for i, p in enumerate(pts)}
    c_map = {}
    e_f2 = []
    mono = 0
    bal = 0
    for k in range(1, 11):
        rem = 10 - k
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                for c in range(rem + 1 - a - b):
                    d = rem - a - b - c
                    idx = len(e_f2)
                    c_map[(k, a, b, c, d)] = idx
                    sm = (
                        z[lut[(a + k, b, c, d)]]
                        + z[lut[(a, b + k, c, d)]]
                        + z[lut[(a, b, c + k, d)]]
                        + z[lut[(a, b, c, d + k)]]
                    )
                    e_f2.append(1 if (sm % 2 == 0) else 0)
                    if sm in (0, 4):
                        mono += 1
                    elif sm == 2:
                        bal += 1
    stars_checked = 0
    for ds in range(1, 6):
        rem = 10 - 2 * ds
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                for c in range(rem + 1 - a - b):
                    d = rem - a - b - c
                    lids = [
                        c_map[(2 * ds, a, b, c, d)],
                        c_map[(ds, a + ds, b, c, d)],
                        c_map[(ds, a, b + ds, c, d)],
                        c_map[(ds, a, b, c + ds, d)],
                        c_map[(ds, a, b, c, d + ds)],
                    ]
                    assert sum(e_f2[li] for li in lids) == 1
                    stars_checked += 1
    assert stars_checked == 295 and mono == 43 and bal == 126
    print("  [PASS 3/6] Constructive 286-bit Layer-3 F_2 witness on T_10^(4) verified (295/295 stars AMO, 43 mono catalysts)")


def main() -> None:
    t0 = time.perf_counter()
    check_gf2_rank_formula()
    check_cube4_exact_1_over_15()
    check_layer3_t10_witness()
    scripts = [
        ("4/6a", "verify_zero_sat_f2_cohomology_kappa_sym_17_standalone.py"),
        ("4/6b", "verify_hybrid_layer2_layer3_standalone.py"),
        ("5/6", "verify_general_forcing_and_analogues.py"),
        ("6/6", "verify_deep_forcing_fronts.py"),
    ]
    for tag, script in scripts:
        ts = time.perf_counter()
        res = subprocess.run([sys.executable, "-B", str(HERE / script)], cwd=str(HERE), capture_output=True, text=True)
        if res.returncode != 0:
            print(res.stdout[-3000:], res.stderr[-3000:])
            sys.exit(res.returncode)
        print(f"  [PASS {tag}] {script} [{time.perf_counter() - ts:.2f}s]")
    print(f"ALL ZERO-FLOAT PURE-STDLIB FORCING-GRAMMAR AUDITS PASSED (EXIT 0) IN {time.perf_counter() - t0:.2f}s")


if __name__ == "__main__":
    main()
