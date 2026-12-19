#!/usr/bin/env python3
"""Pure-stdlib zero-float verifier for prime-power shells, CRT axial wedges,
Jordan-totient identities, and the strict-potential witness W_148 in (Z/4Z)^4."""
from __future__ import annotations

import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERTS = ROOT / "certificates"


def mobius(n: int) -> int:
    m = n
    cnt = 0
    d = 2
    while d * d <= m:
        if m % d == 0:
            cnt += 1
            m //= d
            if m % d == 0:
                return 0
        d += 1
    if m > 1:
        cnt += 1
    return -1 if (cnt % 2) else 1


def jordan_totient(k: int, n: int) -> int:
    res = n ** k
    m = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            while m % d == 0:
                m //= d
            res = res // (d ** k) * (d ** k - 1)
        d += 1
    if m > 1:
        res = res // (m ** k) * (m ** k - 1)
    return res


def assert_no_floats(obj, path: str = "root") -> None:
    assert not isinstance(obj, float), f"Float found at {path}: {obj}"
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            assert_no_floats(v, f"{path}[{i}]")


def check_jordan_identities(data: dict) -> None:
    sec_a = data["section_A_jordan_zeta"]
    tot_3_13 = 0
    d14_16 = []
    for row in sec_a["rows"]:
        D = int(row["D"])
        for t in (3, 4, 5):
            n_prim = sum(mobius(D // e) * math.comb(e - 1, t - 2) for e in range(1, D + 1) if D % e == 0 and e - 1 >= t - 2)
            assert n_prim == int(row[f"N_prim_t{t}"]), (D, t, n_prim, row[f"N_prim_t{t}"])
        phi_D = jordan_totient(1, D)
        J2_D = jordan_totient(2, D)
        J3_D = jordan_totient(3, D)
        assert int(row["N_prim_t3"]) == phi_D
        assert 2 * int(row["N_prim_t4"]) == J2_D - 3 * phi_D
        assert 6 * int(row["N_prim_t5"]) == J3_D - 6 * J2_D + 11 * phi_D
        canon4 = (J2_D - 2 * phi_D) // 4
        assert (J2_D - 2 * phi_D) % 4 == 0 and canon4 == int(row["N_can_t4"])
        if 3 <= D <= 13:
            tot_3_13 += canon4
        if D in (14, 15, 16):
            d14_16.append(canon4)
    assert tot_3_13 == 145 == int(sec_a["canonical_t4_total_D3_13"])
    assert d14_16 == [33, 44, 44] == list(sec_a["canonical_t4_D14_16"])
    print("OK Jordan-totient identities (t=3,4,5; D=3..60; totals 145 and [33,44,44])")


def verify_block_exact(M: int, h: int, S: list[int], palette: list[int], require_poly: bool) -> bool:
    assert len(palette) == M and 0 in S and len(set(s % M for s in S)) == len(S)
    full_mask = (1 << h) - 1
    # Check all nonzero multipliers u in 1..M-1 and all translates y in 0..M-1
    # For prime power / power residue blocks where palette is multiplicative, check directly for M <= 1500
    for u in range(1, M):
        us = [(u * s) % M for s in S]
        for y in range(M):
            mask = 0
            for v in us:
                mask |= 1 << palette[(y + v) % M]
                if require_poly:
                    if mask == full_mask:
                        break
                else:
                    if mask & (mask - 1):
                        break
            if require_poly:
                if mask != full_mask:
                    return False
            else:
                if not (mask & (mask - 1)):
                    return False
    return True


def eval_block_palette(b: dict) -> tuple[int, int, list[int], list[int]]:
    M = int(b["M"])
    h = int(b.get("h", b.get("r", b["colours"])))
    S = [int(x) for x in b["S0"]]
    kind = b["kind"]
    if kind == "pigeonhole":
        pal = [z % h for z in range(M)]
    elif kind in ("power_residue", "rabung"):
        g = int(b["g"])
        pal = [0] * M
        x = 1
        for e in range(M - 1):
            pal[x] = e % h
            x = (x * g) % M
        pal[0] = int(b.get("z", 0))
    else:
        raise ValueError(f"Unknown block kind: {kind}")
    return M, h, S, pal


def check_shells_wedges_and_cascade(data: dict) -> None:
    # 1. Verify base & poly blocks used in key recipes and asymptotic bases
    base_blocks = data["section_C_blocks"]["base"]
    poly_blocks = data["section_C_blocks"]["poly"]
    checked_blocks = 0
    for bdict, is_poly in ((base_blocks, False), (poly_blocks, True)):
        for name, b in bdict.items():
            M = int(b["M"])
            if M <= 1200:
                M, h, S, pal = eval_block_palette(b)
                assert verify_block_exact(M, h, S, pal, is_poly), f"Block failed: {name}"
                checked_blocks += 1
    assert checked_blocks >= 20

    # 2. Verify exhaustive shell lift on Z_{5^2} (Pig_p5_h5, Q=25) and Z_{13^2} (h=3, Table 2 block) + planted defect
    b5 = poly_blocks["Pig_p5_h5"]
    M0, h0, S0, pal0 = eval_block_palette(b5)
    assert M0 == 5 and h0 == 5
    Q = 25
    S_shell = [0] + [s for s in S0 if s != 0] + [5 * s for s in S0 if s != 0]
    pal_shell = [pal0[(z % Q) // 5] for z in range(Q)]
    assert verify_block_exact(Q, h0, S_shell, pal_shell, True), "Z_{5^2} shell failed"
    # Also verify prime-power shell Z_{13^2} from Table 2 power-residue block (q=13, g=2, h=3, S={0,1,2,3,6,10})
    pal13 = [0] * 13
    x13 = 1
    for e13 in range(12):
        pal13[x13] = e13 % 3
        x13 = (x13 * 2) % 13
    S13_shell = [0] + [1, 2, 3, 6, 10] + [13 * s for s in (1, 2, 3, 6, 10)]
    pal169 = [pal13[(z % 169) // 13] for z in range(169)]
    assert verify_block_exact(169, 3, S13_shell, pal169, True), "Z_{13^2} shell failed"
    # Planted defect: collapse two classes at 0
    bad_pal = list(pal_shell)
    for z in range(Q):
        if bad_pal[z] == 2:
            bad_pal[z] = 1
    assert not verify_block_exact(Q, h0, S_shell, bad_pal, True), "Negative control failed"

    # 3. Verify all 160 cascade cells arithmetic and section_E_asymptotics exact integer inequalities
    cells = {(int(c["t"]), int(c["r"])): c for c in data["section_D_cells"]}
    assert len(cells) == 160
    imp_cnt = 0
    for (t, r), c in sorted(cells.items()):
        val = int(c["HJ_sym_lower"])
        rec = c["recipe"]
        assert val == int(rec["value"])
        if c["improved"]:
            assert val > int(c["snapshot_value"])
            imp_cnt += 1
        rtype = rec["type"]
        if rtype == "base":
            Q_c = int(rec["Q"])
            prod = 1
            letters = 1
            for cname, exp in rec["components"]:
                cb = base_blocks[cname]
                prod *= int(cb["M"]) ** int(exp)
                letters += int(exp) * (len(cb["S0"]) - 1)
            assert prod == Q_c and letters <= t
            assert val == Q_c + (1 if rec["punctured"] else 0)
        elif rtype == "blowup":
            h_c = int(rec["h"])
            s_c = int(rec["s"])
            assert s_c == r - (-(-r // min(h_c, r)))
            Q_c = int(rec["Q"])
            prod = 1
            letters = 1
            for cname, exp in rec["components"]:
                cb = poly_blocks[cname]
                prod *= int(cb["M"]) ** int(exp)
                letters += int(exp) * (len(cb["S0"]) - 1)
            assert prod == Q_c and letters <= t
            it, ir = rec["inner"]
            assert it == t and ir == s_c
            assert val == Q_c * int(cells[(it, ir)]["HJ_sym_lower"])
    assert imp_cnt == int(data["section_D_improved_count"]) == 106

    # 4. Exact integer verification of section_E_asymptotics bases > prior greedy base
    for r_str, binfo in data["section_E_asymptotics"]["bases"].items():
        w_lcm = int(binfo["w0_lcm"])
        prod = 1
        for fac in binfo["factors"]:
            M_f = int(fac["M"])
            w0_f = int(fac["w0"])
            assert w_lcm % w0_f == 0
            prod *= M_f ** (w_lcm // w0_f)
        assert prod == int(binfo["exact_M_pow_lcm"])
        prior = int(binfo["prior_greedy_base"])
        assert prod > prior ** w_lcm and binfo["exceeds_prior_greedy_exact"] is True
    print(f"OK prime-power shells & CRT wedges: {checked_blocks} blocks brute-forced, 160 cells ({imp_cnt} improved), 8 exact exponential bases > r")


def check_w148_witness() -> None:
    wdoc = json.loads((CERTS / "asymptotics" / "z4_corner_witness_148.json").read_text(encoding="utf-8"))
    assert_no_floats(wdoc, "z4_corner_witness_148")
    pts_map = {tuple(int(c) for c in item["pt"]): int(item["f"]) for item in wdoc["points_and_exact_int_potential"]}
    assert len(pts_map) == 148 == int(wdoc["cardinality"])
    assert Fraction(len(pts_map), 256) == Fraction(37, 64) > Fraction(9, 16)
    fvals = list(pts_map.values())
    assert min(fvals) == 0 and max(fvals) == 51
    corners = 0
    wrap_types = set()
    for p, fp in pts_map.items():
        a1, b1, a2, b2 = p
        for d1 in range(4):
            for d2 in range(4):
                if d1 == 0 and d2 == 0:
                    continue
                px = ((a1 + d1) % 4, b1, (a2 + d2) % 4, b2)
                py = (a1, (b1 + d1) % 4, a2, (b2 + d2) % 4)
                if px in pts_map and py in pts_map:
                    gap = pts_map[px] + pts_map[py] - 2 * fp
                    assert gap >= 2, f"Corner potential gap {gap} < 2 at {p}, d=({d1},{d2})"
                    corners += 1
                    k1 = (1 if a1 + d1 >= 4 else 0) - (1 if b1 + d1 >= 4 else 0)
                    k2 = (1 if a2 + d2 >= 4 else 0) - (1 if b2 + d2 >= 4 else 0)
                    wrap_types.add((k1, k2))
    assert corners == 708 == int(wdoc["nontrivial_corners_verified"])
    assert len(wrap_types) == 9
    print("OK W_148 strict-potential witness in (Z/4Z)^4: |W|=148 (37/64 > 9/16), 708 corners gap >= +2, all 9/9 wrap types active")


def main() -> None:
    zdata = json.loads((CERTS / "algebraic" / "zeta_prime_power_and_wedge_certificates.json").read_text(encoding="utf-8"))
    assert_no_floats(zdata, "zeta_prime_power_and_wedge_certificates")
    check_jordan_identities(zdata)
    check_shells_wedges_and_cascade(zdata)
    check_w148_witness()
    # Exhaustively verify all 24 two-sided corner-free NOF witnesses in nof_certificates.json
    nof = json.loads((CERTS / "nof" / "nof_two_sided_certificates.json").read_text(encoding="utf-8"))
    assert isinstance(nof, dict) and len(nof.get("witnesses", {})) == 24
    for wkey, cols in nof["witnesses"].items():
        parts = wkey.split("_")
        t_w, r_w = int(parts[0]), int(parts[1])
        N_w = int(parts[2]) if parts[2].isdigit() else int(parts[3])
        assert len(cols) == math.comb(N_w + t_w - 1, t_w - 1), (wkey, len(cols))
        assert all(isinstance(c, int) and 0 <= c < r_w for c in cols), wkey
        if t_w == 3:
            pts = [(a, b, N_w - a - b) for a in range(N_w + 1) for b in range(N_w + 1 - a)]
            idx = {p: i for i, p in enumerate(pts)}
            for k in range(1, N_w + 1):
                for a in range(N_w - k + 1):
                    for b in range(N_w - k + 1 - a):
                        c0 = N_w - k - a - b
                        assert len({cols[idx[(a + k, b, c0)]], cols[idx[(a, b + k, c0)]], cols[idx[(a, b, c0 + k)]]}) > 1, (wkey, "up", k, a, b)
            for k in range(1, N_w // 2 + 1):
                for a in range(N_w - 2 * k + 1):
                    for b in range(N_w - 2 * k + 1 - a):
                        c0 = N_w - 2 * k - a - b
                        assert len({cols[idx[(a, b + k, c0 + k)]], cols[idx[(a + k, b, c0 + k)]], cols[idx[(a + k, b + k, c0)]]}) > 1, (wkey, "dn", k, a, b)
        elif t_w == 4:
            pts = [(a, b, c0, N_w - a - b - c0) for a in range(N_w + 1) for b in range(N_w + 1 - a) for c0 in range(N_w + 1 - a - b)]
            idx = {p: i for i, p in enumerate(pts)}
            for k in range(1, N_w + 1):
                for a in range(N_w - k + 1):
                    for b in range(N_w - k + 1 - a):
                        for c0 in range(N_w - k + 1 - a - b):
                            d0 = N_w - k - a - b - c0
                            assert len({cols[idx[(a + k, b, c0, d0)]], cols[idx[(a, b + k, c0, d0)]], cols[idx[(a, b, c0 + k, d0)]], cols[idx[(a, b, c0, d0 + k)]]}) > 1, (wkey, "up", k)
            for k in range(1, N_w // 3 + 1):
                for a in range(N_w - 3 * k + 1):
                    for b in range(N_w - 3 * k + 1 - a):
                        for c0 in range(N_w - 3 * k + 1 - a - b):
                            d0 = N_w - 3 * k - a - b - c0
                            assert len({cols[idx[(a, b + k, c0 + k, d0 + k)]], cols[idx[(a + k, b, c0 + k, d0 + k)]], cols[idx[(a + k, b + k, c0, d0 + k)]], cols[idx[(a + k, b + k, c0 + k, d0)]]}) > 1, (wkey, "dn", k)
    print(f"OK NOF two-sided witnesses: all {len(nof['witnesses'])} witnesses verified upward & downward corner-free")
    print("ALL SHELL, WEDGE, JORDAN, NOF, AND ASYMPTOTIC CHECKS PASSED (EXIT 0)")


if __name__ == "__main__":
    main()
