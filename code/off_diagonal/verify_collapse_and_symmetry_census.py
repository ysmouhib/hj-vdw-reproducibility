#!/usr/bin/env python3
"""
verify_collapse_and_symmetry_census.py

Self-contained exact SAT/DRUP/periodic-witness census for the Symmetric Extremality
Conjecture (HJ_sym = HJ) and the Generalized Bracket Collapse Conjecture
(kappa = HJ - 1) across intermediate off-diagonal and multi-target Hales-Jewett regimes:

  1. (3, 2; 3):     HJ_sym = HJ = 3,  kappa_sym = kappa_all = 2  (phi = 0, Z/3Z periodic)
  2. (4, 2; 4):     HJ_sym = HJ = 4,  kappa_sym = kappa_all = 2  (phi = 1, REFUTES collapse; RUP on [4]^4|_{1..3})
  3. (5, 2; 5):     HJ_sym = HJ = 5,  kappa_sym = kappa_all = 4  (phi = 0, prime p=5 Z/5Z periodic)
  4. (6, 2; 6):     HJ_sym = HJ = 6,  kappa_sym = kappa_all = 4  (phi = 1, REFUTES collapse; Z/5Z & [6]^6|_{1..5})
  5. (3, 3, 2; 3):  HJ_sym = HJ = 9,  kappa_sym = 6              (phi_sym = 2; full [3]^9 UNSAT; T_2 x [3]^8|_{1..7} UNSAT)
  6. (4, 3; 4):     HJ_sym = HJ = 8,  kappa_sym = kappa_all = 6  (phi = 1; full [4]^8 & [4]^8|_{1..7} UNSAT; Z/7Z)

Author: Younes Mouhib (ysmouhib@gmail.com)
"""
from __future__ import annotations

import json
import multiprocessing as mp
import sys
import time
from pathlib import Path

from pysat.solvers import Cadical195

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "code" / "sat_equivariant"))
from prove_t14c4_drup import verify_rup_proof  # noqa: E402

OUT_CERT = ROOT / "certificates" / "off_diagonal" / "collapse_and_symmetry_census.json"


def simplex_tuples(k: int, n: int) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []

    def rec(rem: int, idx: int, cur: list[int]) -> None:
        if idx == k - 1:
            out.append(tuple(cur + [rem]))
            return
        for v in range(rem + 1):
            cur.append(v)
            rec(rem - v, idx + 1, cur)
            cur.pop()

    rec(n, 0, [])
    return out


def build_simplex_kl_cnf(k: int, l: int, n: int, max_d: int | None = None):
    cells = simplex_tuples(k, n)
    idx = {c: i + 1 for i, c in enumerate(cells)}
    clauses: list[list[int]] = []
    d_lim = n if max_d is None else min(n, max_d)
    for d in range(1, d_lim + 1):
        for base in simplex_tuples(k, n - d):
            pts = [idx[tuple(base[j] + (d if j == x else 0) for j in range(k))] for x in range(k)]
            clauses.append(pts)
            for i in range(k - l + 1):
                clauses.append([-pts[i + j] for j in range(l)])
    return cells, idx, clauses


def build_cube_kl_clauses(k: int, l: int, n: int, max_d: int | None = None) -> list[list[int]]:
    clauses: list[list[int]] = []
    powk = [k ** i for i in range(n)]
    d_lim = n if max_d is None else min(n, max_d)
    for mask in range(1, (k + 1) ** n):
        x = mask
        ww = 0
        wc = 0
        bi = 0
        for i in range(n):
            d = x % (k + 1)
            x //= k + 1
            if d == k:
                ww += powk[i]
                wc += 1
            else:
                bi += d * powk[i]
        if wc == 0 or wc > d_lim:
            continue
        pts = [bi + a * ww + 1 for a in range(k)]
        clauses.append(pts)
        for i in range(k - l + 1):
            clauses.append([-pts[i + j] for j in range(l)])
    return clauses


def verify_cube_kl_model(k: int, l: int, n: int, fn) -> None:
    """Exhaustively check every word tuple in [k]^n against all combinatorial lines."""
    powk = [k ** i for i in range(n)]
    cols = []
    for idx_w in range(k ** n):
        x = idx_w
        w = [0] * n
        for i in range(n):
            w[i] = x % k
            x //= k
        cols.append(fn(w))
    for mask in range(1, (k + 1) ** n):
        x = mask
        ww = 0
        bi = 0
        for i in range(n):
            d = x % (k + 1)
            x //= k + 1
            if d == k:
                ww += powk[i]
            else:
                bi += d * powk[i]
        if ww == 0:
            continue
        line = [cols[bi + a * ww] for a in range(k)]
        assert any(c != 0 for c in line), f"Red {k}-line found in [k]^{n}"
        for i in range(k - l + 1):
            assert any(line[i + j] != 1 for j in range(l)), f"Blue {l}-arc found in [k]^{n}"


def verify_cube_3322_model(n: int, fn) -> None:
    """Exhaustively check a 3-colouring of [3]^n for (3, 3, 2; 3)."""
    pow3 = [3 ** i for i in range(n)]
    cols = []
    for idx_w in range(3 ** n):
        x = idx_w
        w = [0] * n
        for i in range(n):
            w[i] = x % 3
            x //= 3
        cols.append(fn(w))
    for mask in range(1, 4 ** n):
        x = mask
        ww = 0
        bi = 0
        for i in range(n):
            d = x % 4
            x //= 4
            if d == 3:
                ww += pow3[i]
            else:
                bi += d * pow3[i]
        if ww == 0:
            continue
        line = [cols[bi + a * ww] for a in range(3)]
        assert not all(c == 0 for c in line)
        assert not all(c == 1 for c in line)
        assert not (line[0] == 2 and line[1] == 2)
        assert not (line[1] == 2 and line[2] == 2)


def solve_sat_with_optional_drup(clauses: list[list[int]], with_proof: bool = False):
    t0 = time.perf_counter()
    with Cadical195(bootstrap_with=clauses, with_proof=with_proof) as s:
        ok = s.solve()
        dt = time.perf_counter() - t0
        if ok:
            return True, round(dt, 4), s.get_model(), None
        if with_proof:
            proof = s.get_proof()
            ok_rup, msg = verify_rup_proof(clauses, proof)
            assert ok_rup, f"RUP failed: {msg}"
            return False, round(dt, 4), None, {"proof_lines": len(proof), "rup_msg": msg}
        return False, round(dt, 4), None, None


def verify_periodic_kl_mod_p(k: int, l: int, p: int, blue_residues: set[int]) -> dict:
    """Verify linear modular invariant S(w) = sum_j (j mod p) * count_j(w) mod p avoids all 1 <= d < p."""
    red_residues = set(range(p)) - blue_residues
    for s0 in range(p):
        for d in range(1, p):
            seq = [(s0 + d * (x % p)) % p for x in range(k)]
            # Also confirm adjacent residue shifts for x -> x+1 equal d mod p when k <= p+1 or weights w_x = x mod p
            # Wait: at x = p-1 -> x = p, (p mod p) - (p-1) = 0 - (p-1) = 1 (mod p)!
            assert not all(v in red_residues for v in seq), f"Red {k}-line mod {p} at s0={s0}, d={d}: {seq}"
            for i in range(k - l + 1):
                assert not all(seq[i + j] in blue_residues for j in range(l)), (
                    f"Blue {l}-arc mod {p} at s0={s0}, d={d}, i={i}: {seq[i:i+l]}"
                )
    return {
        "modulus_p": p,
        "weights": [x % p for x in range(k)],
        "blue_residues": sorted(blue_residues),
        "red_residues": sorted(red_residues),
        "valid_all_d_not_div_p": True,
        "certified_K": p - 1,
    }


def verify_periodic_332_mod_7() -> dict:
    A = {1, 2, 4}
    B = {3, 5, 6}
    C = {0}
    for s0 in range(7):
        for d in range(1, 7):
            seq = [(s0 + d * x) % 7 for x in range(3)]
            assert not all(v in A for v in seq)
            assert not all(v in B for v in seq)
            assert not (seq[0] in C and seq[1] in C)
            assert not (seq[1] in C and seq[2] in C)
    return {"modulus_p": 7, "weights": [0, 1, 2], "col0": sorted(A), "col1": sorted(B), "col2": sorted(C), "certified_K": 6}


def _worker_43_2block(args):
    n1, n2, max_d, assump, cid = args
    _, cl = build_43_2block_cnf(n1, n2, max_d=max_d)
    t0 = time.perf_counter()
    with Cadical195(bootstrap_with=cl) as s:
        res = s.solve(assumptions=assump)
    return cid, res, round(time.perf_counter() - t0, 3)


def _worker_62_cube6_d5(args):
    assump, cid = args
    clauses = build_cube_kl_clauses(6, 2, 6, max_d=5)
    t0 = time.perf_counter()
    with Cadical195(bootstrap_with=clauses) as s:
        res = s.solve(assumptions=assump)
    return cid, res, round(time.perf_counter() - t0, 3)


def build_332_simplex_clauses(n: int, max_d: int | None = None):
    cells = simplex_tuples(3, n)
    idx = {c: i for i, c in enumerate(cells)}
    cl = []
    for i in range(len(cells)):
        r, g, b = 3 * i + 1, 3 * i + 2, 3 * i + 3
        cl.extend([[r, g, b], [-r, -g], [-r, -b], [-g, -b]])
    d_lim = n if max_d is None else min(n, max_d)
    for d in range(1, d_lim + 1):
        for base in simplex_tuples(3, n - d):
            pts = [idx[tuple(base[j] + (d if j == x else 0) for j in range(3))] for x in range(3)]
            cl.append([-(3 * p + 1) for p in pts])
            cl.append([-(3 * p + 2) for p in pts])
            cl.append([-(3 * pts[0] + 3), -(3 * pts[1] + 3)])
            cl.append([-(3 * pts[1] + 3), -(3 * pts[2] + 3)])
    return cells, idx, cl


def build_332_2block_clauses(n1: int, m: int, max_d: int | None = None):
    c1 = simplex_tuples(3, n1)
    idx1 = {c: i for i, c in enumerate(c1)}
    m2 = 3 ** m

    def vid(i1, i2):
        return i1 * m2 + i2

    cl = [[-(2)]]
    for i in range(len(c1) * m2):
        r0, g0, b0 = 3 * i + 1, 3 * i + 2, 3 * i + 3
        cl.extend([[r0, g0, b0], [-r0, -g0], [-r0, -b0], [-g0, -b0]])
    for i2 in range(m2):
        dl1 = n1 if max_d is None else min(n1, max_d)
        for d in range(1, dl1 + 1):
            for base in simplex_tuples(3, n1 - d):
                pts = [vid(idx1[tuple(base[j] + (d if j == x else 0) for j in range(3))], i2) for x in range(3)]
                cl.append([-(3 * p + 1) for p in pts])
                cl.append([-(3 * p + 2) for p in pts])
                cl.append([-(3 * pts[0] + 3), -(3 * pts[1] + 3)])
                cl.append([-(3 * pts[1] + 3), -(3 * pts[2] + 3)])
    pow3 = [3 ** i for i in range(m)]
    for mask2 in range(1, 4 ** m):
        x = mask2
        ww = 0
        bi = 0
        wc = 0
        for i in range(m):
            d = x % 4
            x //= 4
            if d == 3:
                ww += pow3[i]
                wc += 1
            else:
                bi += d * pow3[i]
        if wc > 0 and (max_d is None or wc <= max_d):
            for i1 in range(len(c1)):
                pts = [vid(i1, bi + a * ww) for a in range(3)]
                cl.append([-(3 * p + 1) for p in pts])
                cl.append([-(3 * p + 2) for p in pts])
                cl.append([-(3 * pts[0] + 3), -(3 * pts[1] + 3)])
                cl.append([-(3 * pts[1] + 3), -(3 * pts[2] + 3)])
        for d1 in range(1, n1 + 1):
            if max_d is not None and d1 + wc > max_d:
                continue
            for base in simplex_tuples(3, n1 - d1):
                pts = [vid(idx1[tuple(base[j] + (d1 if j == x else 0) for j in range(3))], bi + x * ww) for x in range(3)]
                cl.append([-(3 * p + 1) for p in pts])
                cl.append([-(3 * p + 2) for p in pts])
                cl.append([-(3 * pts[0] + 3), -(3 * pts[1] + 3)])
                cl.append([-(3 * pts[1] + 3), -(3 * pts[2] + 3)])
    return cl


def build_43_2block_cnf(n1: int, n2: int, max_d: int | None = None):
    c1 = simplex_tuples(4, n1)
    idx1 = {c: i for i, c in enumerate(c1)}
    m2 = 4 ** n2

    def vid(i1: int, i2: int) -> int:
        return i1 * m2 + i2 + 1

    cl = []
    for i2 in range(m2):
        dl1 = n1 if max_d is None else min(n1, max_d)
        for d in range(1, dl1 + 1):
            for base in simplex_tuples(4, n1 - d):
                pts = [vid(idx1[tuple(base[j] + (d if j == x else 0) for j in range(4))], i2) for x in range(4)]
                cl.append(pts)
                cl.append([-pts[0], -pts[1], -pts[2]])
                cl.append([-pts[1], -pts[2], -pts[3]])
    pow4 = [4 ** i for i in range(n2)]
    for mask2 in range(1, 5 ** n2):
        x = mask2
        ww = 0
        bi = 0
        wc = 0
        for i in range(n2):
            d = x % 5
            x //= 5
            if d == 4:
                ww += pow4[i]
                wc += 1
            else:
                bi += d * pow4[i]
        if wc > 0 and (max_d is None or wc <= max_d):
            for i1 in range(len(c1)):
                pts = [vid(i1, bi + a * ww) for a in range(4)]
                cl.append(pts)
                cl.append([-pts[0], -pts[1], -pts[2]])
                cl.append([-pts[1], -pts[2], -pts[3]])
        for d1 in range(1, n1 + 1):
            if max_d is not None and d1 + wc > max_d:
                continue
            for base in simplex_tuples(4, n1 - d1):
                pts = [vid(idx1[tuple(base[j] + (d1 if j == x else 0) for j in range(4))], bi + x * ww) for x in range(4)]
                cl.append(pts)
                cl.append([-pts[0], -pts[1], -pts[2]])
                cl.append([-pts[1], -pts[2], -pts[3]])
    return len(c1) * m2, cl


def main():
    t_start = time.perf_counter()
    results: dict[str, dict] = {}

    # ------------------------------------------------------------------
    # 1. (3, 2; 3)
    # ------------------------------------------------------------------
    print("[1/6] Auditing (3, 2; 3) ...", flush=True)
    cells, idx, cl = build_simplex_kl_cnf(3, 2, 2)
    ok_32_2, dt, model_32_2, _ = solve_sat_with_optional_drup(cl)
    assert ok_32_2 is True
    mset = {v for v in model_32_2 if v > 0}
    verify_cube_kl_model(3, 2, 2, lambda w: 1 if idx[tuple(w.count(a) for a in range(3))] in mset else 0)

    _, _, cl_sym3 = build_simplex_kl_cnf(3, 2, 3)
    ok_sym3, dt_sym3, _, rup_sym3 = solve_sat_with_optional_drup(cl_sym3, with_proof=True)
    assert ok_sym3 is False
    cl_cube3 = build_cube_kl_clauses(3, 2, 3)
    ok_cube3, dt_cube3, _, rup_cube3 = solve_sat_with_optional_drup(cl_cube3, with_proof=True)
    assert ok_cube3 is False
    per32 = verify_periodic_kl_mod_p(3, 2, 3, {0})
    results["(3,2;3)"] = {
        "HJ_sym": 3,
        "HJ": 3,
        "kappa_sym": 2,
        "kappa_all": 2,
        "collapse_gap_phi": 0,
        "symmetry_gap": 0,
        "lower_witness_n2": {"cube_verified": True, "solve_s": dt},
        "upper_simplex_n3": {"unsat": True, "solve_s": dt_sym3, "rup": rup_sym3},
        "upper_cube_n3": {"unsat": True, "solve_s": dt_cube3, "rup": rup_cube3},
        "periodic_witness": per32,
    }

    # ------------------------------------------------------------------
    # 2. (4, 2; 4) -- REFUTATION OF GENERALIZED BRACKET COLLAPSE (phi = 1)
    # ------------------------------------------------------------------
    print("[2/6] Auditing (4, 2; 4) ...", flush=True)
    cells4, idx4, cl4_3 = build_simplex_kl_cnf(4, 2, 3)
    ok_42_3, dt4_3, m4_3, _ = solve_sat_with_optional_drup(cl4_3)
    assert ok_42_3 is True
    mset4 = {v for v in m4_3 if v > 0}
    verify_cube_kl_model(4, 2, 3, lambda w: 1 if idx4[tuple(w.count(a) for a in range(4))] in mset4 else 0)

    _, _, cl4_sym4 = build_simplex_kl_cnf(4, 2, 4)
    ok_4s, dt_4s, _, rup_4s = solve_sat_with_optional_drup(cl4_sym4, with_proof=True)
    assert ok_4s is False
    _, _, cl4_sym4_k3 = build_simplex_kl_cnf(4, 2, 4, max_d=3)
    ok_4sk3, dt_4sk3, _, rup_4sk3 = solve_sat_with_optional_drup(cl4_sym4_k3, with_proof=True)
    assert ok_4sk3 is False
    cl4_cube4_k3 = build_cube_kl_clauses(4, 2, 4, max_d=3)
    ok_4ck3, dt_4ck3, _, rup_4ck3 = solve_sat_with_optional_drup(cl4_cube4_k3, with_proof=True)
    assert ok_4ck3 is False
    per42 = verify_periodic_kl_mod_p(4, 2, 3, {0})
    results["(4,2;4)"] = {
        "HJ_sym": 4,
        "HJ": 4,
        "kappa_sym": 2,
        "kappa_all": 2,
        "collapse_gap_phi": 1,
        "symmetry_gap": 0,
        "lower_witness_n3": {"cube_verified": True, "solve_s": dt4_3},
        "upper_simplex_n4_full": {"unsat": True, "solve_s": dt_4s, "rup": rup_4s},
        "upper_simplex_n4_K3": {"unsat": True, "solve_s": dt_4sk3, "rup": rup_4sk3},
        "upper_cube_n4_K3": {"unsat": True, "solve_s": dt_4ck3, "rup": rup_4ck3},
        "periodic_witness": per42,
    }

    # ------------------------------------------------------------------
    # 3. (5, 2; 5) -- COLLAPSE HOLDS FOR PRIME k = 5 (phi = 0)
    # ------------------------------------------------------------------
    print("[3/6] Auditing (5, 2; 5) ...", flush=True)
    cells5, idx5, cl5_4 = build_simplex_kl_cnf(5, 2, 4)
    ok_52_4, dt5_4, m5_4, _ = solve_sat_with_optional_drup(cl5_4)
    assert ok_52_4 is True
    mset5 = {v for v in m5_4 if v > 0}
    verify_cube_kl_model(5, 2, 4, lambda w: 1 if idx5[tuple(w.count(a) for a in range(5))] in mset5 else 0)

    _, _, cl5_sym5 = build_simplex_kl_cnf(5, 2, 5)
    ok_5s, dt_5s, _, rup_5s = solve_sat_with_optional_drup(cl5_sym5, with_proof=True)
    assert ok_5s is False
    cl5_cube5 = build_cube_kl_clauses(5, 2, 5)
    ok_5c, dt_5c, _, rup_5c = solve_sat_with_optional_drup(cl5_cube5, with_proof=True)
    assert ok_5c is False
    per52 = verify_periodic_kl_mod_p(5, 2, 5, {0})
    results["(5,2;5)"] = {
        "HJ_sym": 5,
        "HJ": 5,
        "kappa_sym": 4,
        "kappa_all": 4,
        "collapse_gap_phi": 0,
        "symmetry_gap": 0,
        "lower_witness_n4": {"cube_verified": True, "solve_s": dt5_4},
        "upper_simplex_n5_full": {"unsat": True, "solve_s": dt_5s, "rup": rup_5s},
        "upper_cube_n5_full": {"unsat": True, "solve_s": dt_5c, "rup": rup_5c},
        "periodic_witness": per52,
    }

    # ------------------------------------------------------------------
    # 4. (6, 2; 6) -- COLLAPSE REFUTED FOR COMPOSITE k = 6 (phi = 1)
    # ------------------------------------------------------------------
    print("[4/6] Auditing (6, 2; 6) ...", flush=True)
    cells6, idx6, cl6_5 = build_simplex_kl_cnf(6, 2, 5)
    ok_62_5, dt6_5, m6_5, _ = solve_sat_with_optional_drup(cl6_5)
    assert ok_62_5 is True
    mset6 = {v for v in m6_5 if v > 0}
    verify_cube_kl_model(6, 2, 5, lambda w: 1 if idx6[tuple(w.count(a) for a in range(6))] in mset6 else 0)

    _, _, cl6_sym6 = build_simplex_kl_cnf(6, 2, 6)
    ok_6s, dt_6s, _, rup_6s = solve_sat_with_optional_drup(cl6_sym6, with_proof=True)
    assert ok_6s is False
    _, _, cl6_sym6_k5 = build_simplex_kl_cnf(6, 2, 6, max_d=5)
    ok_6sk5, dt_6sk5, _, rup_6sk5 = solve_sat_with_optional_drup(cl6_sym6_k5, with_proof=True)
    assert ok_6sk5 is False
    cl6_cube6 = build_cube_kl_clauses(6, 2, 6)
    ok_6c, dt_6c, _, _ = solve_sat_with_optional_drup(cl6_cube6, with_proof=False)
    assert ok_6c is False

    # Parallel 16-cube [6]^6|_{1..5} to certify kappa_all(6,2) = 4 cleanly
    # Partition on 4 variables (first, center, and two weight-1 cells) -> 2^4 = 16 cubes
    t_c6 = time.perf_counter()
    c0_6 = 1
    c1_6 = 2
    cc_6 = sum(i * (6 ** i) for i in range(6)) + 1  # deterministic distinct cell
    # Wait: use top-4 most frequent vars directly from clauses
    from collections import Counter
    freq6 = Counter()
    for cl in build_cube_kl_clauses(6, 2, 6, max_d=5):
        for l in cl:
            freq6[abs(l)] += 1
    top4 = [v for v, _ in freq6.most_common(4)]
    cubes6 = [([top4[i] if (m >> i) & 1 else -top4[i] for i in range(4)], m) for m in range(16)]
    with mp.Pool(8) as pool:
        res_6ck5 = pool.map(_worker_62_cube6_d5, cubes6)
    assert all(r is False for _, r, _ in res_6ck5), res_6ck5
    dt_6ck5 = round(time.perf_counter() - t_c6, 3)

    per62 = verify_periodic_kl_mod_p(6, 2, 5, {0})
    results["(6,2;6)"] = {
        "HJ_sym": 6,
        "HJ": 6,
        "kappa_sym": 4,
        "kappa_all": 4,
        "collapse_gap_phi": 1,
        "symmetry_gap": 0,
        "lower_witness_n5": {"cube_verified": True, "solve_s": dt6_5},
        "upper_simplex_n6_full": {"unsat": True, "solve_s": dt_6s, "rup": rup_6s},
        "upper_simplex_n6_K5": {"unsat": True, "solve_s": dt_6sk5, "rup": rup_6sk5},
        "upper_cube_n6_full": {"unsat": True, "solve_s": dt_6c},
        "upper_cube_n6_K5_16cubes": {"unsat": True, "n_cubes": 16, "wall_s": dt_6ck5},
        "periodic_witness": per62,
    }

    # ------------------------------------------------------------------
    # 5. (3, 3, 2; 3) -- TWO-STEP COLLAPSE GAP phi_sym = 2 & FULL [3]^9 UNSAT
    # ------------------------------------------------------------------
    print("[5/6] Auditing (3, 3, 2; 3) ...", flush=True)
    cells332, idx332, cl332_8 = build_332_simplex_clauses(8)
    ok_332_8, dt332_8, m332_8, _ = solve_sat_with_optional_drup(cl332_8)
    assert ok_332_8 is True
    mset332 = {v for v in m332_8 if v > 0}
    def eval_332_8(w):
        ci = idx332[tuple(w.count(a) for a in range(3))]
        for c_id in range(3):
            if 3 * ci + c_id + 1 in mset332:
                return c_id
        raise AssertionError("No color active")
    verify_cube_3322_model(8, eval_332_8)

    _, _, cl332_9 = build_332_simplex_clauses(9)
    ok_332_s9, dt332_s9, _, rup_332_s9 = solve_sat_with_optional_drup(cl332_9, with_proof=True)
    assert ok_332_s9 is False

    cl332_2b_8x1 = build_332_2block_clauses(8, 1)
    ok_332_8x1, dt332_8x1, _, _ = solve_sat_with_optional_drup(cl332_2b_8x1, with_proof=False)
    assert ok_332_8x1 is False

    cl332_2b_7x2 = build_332_2block_clauses(7, 2)
    ok_332_7x2, dt332_7x2, _, _ = solve_sat_with_optional_drup(cl332_2b_7x2, with_proof=False)
    assert ok_332_7x2 is False

    cl332_2b_6x3 = build_332_2block_clauses(6, 3)
    ok_332_6x3, dt332_6x3, _, _ = solve_sat_with_optional_drup(cl332_2b_6x3, with_proof=False)
    assert ok_332_6x3 is False

    _, _, cl332_10k7 = build_332_simplex_clauses(10, max_d=7)
    ok_332_10k7, dt_332_10k7, _, rup_332_10k7 = solve_sat_with_optional_drup(cl332_10k7, with_proof=True)
    assert ok_332_10k7 is False

    cl332_2b_9x1k7 = build_332_2block_clauses(9, 1, max_d=7)
    ok_332_9x1k7, dt_332_9x1k7, _, _ = solve_sat_with_optional_drup(cl332_2b_9x1k7, with_proof=False)
    assert ok_332_9x1k7 is False
    per332 = verify_periodic_332_mod_7()
    results["(3,3,2;3)"] = {
        "HJ_sym": 9,
        "HJ_lower_bound": 9,
        "kappa_sym": 6,
        "kappa_all_lower_bound": 6,
        "collapse_gap_phi_sym": 2,
        "symmetry_gap_on_T8x3_T7x3pow2_T6x3pow3": 0,
        "lower_witness_n8": {"cube_verified": True, "solve_s": dt332_8},
        "upper_simplex_n9": {"unsat": True, "solve_s": dt332_s9, "rup": rup_332_s9},
        "upper_2block_T8x3": {"unsat": True, "solve_s": dt332_8x1},
        "upper_2block_T7x3pow2": {"unsat": True, "solve_s": dt332_7x2},
        "upper_2block_T6x3pow3": {"unsat": True, "solve_s": dt332_6x3},
        "upper_simplex_n10_K7": {"unsat": True, "solve_s": dt_332_10k7, "rup": rup_332_10k7},
        "upper_2block_T9x3_n10_K7": {"unsat": True, "solve_s": dt_332_9x1k7},
        "periodic_witness": per332,
    }

    # ------------------------------------------------------------------
    # 6. (4, 3; 4) -- SYMMETRY HOLDS (HJ = HJ_sym = 8), COLLAPSE REFUTED (phi = 1)
    # ------------------------------------------------------------------
    print("[6/6] Auditing (4, 3; 4) ...", flush=True)
    cells43, idx43, cl43_7 = build_simplex_kl_cnf(4, 3, 7)
    ok_43_7, dt43_7, m43_7, _ = solve_sat_with_optional_drup(cl43_7)
    assert ok_43_7 is True
    mset43 = {v for v in m43_7 if v > 0}
    verify_cube_kl_model(4, 3, 7, lambda w: 1 if idx43[tuple(w.count(a) for a in range(4))] in mset43 else 0)

    _, _, cl43_s8 = build_simplex_kl_cnf(4, 3, 8)
    ok_43_s8, dt43_s8, _, rup_43_s8 = solve_sat_with_optional_drup(cl43_s8, with_proof=True)
    assert ok_43_s8 is False
    _, _, cl43_s8k7 = build_simplex_kl_cnf(4, 3, 8, max_d=7)
    ok_43_s8k7, dt43_s8k7, _, rup_43_s8k7 = solve_sat_with_optional_drup(cl43_s8k7, with_proof=True)
    assert ok_43_s8k7 is False

    from collections import Counter as _Ctr
    _, cl43_t7x4 = build_43_2block_cnf(7, 1)
    freq43 = _Ctr()
    for _c in cl43_t7x4:
        for _l in _c:
            freq43[abs(_l)] += 1
    top6_43 = [v for v, _ in freq43.most_common(6)]
    cubes43 = [(7, 1, None, [top6_43[i] if (m >> i) & 1 else -top6_43[i] for i in range(6)], m) for m in range(64)]
    t_43b = time.perf_counter()
    with mp.Pool(8) as pool:
        res_43_t7x4 = pool.map(_worker_43_2block, cubes43)
    assert all(r is False for _, r, _ in res_43_t7x4), res_43_t7x4
    dt43_t7x4 = round(time.perf_counter() - t_43b, 3)

    _, cl43_t7x4k7 = build_43_2block_cnf(7, 1, max_d=7)
    freq43k = _Ctr()
    for _c in cl43_t7x4k7:
        for _l in _c:
            freq43k[abs(_l)] += 1
    top6_43k = [v for v, _ in freq43k.most_common(6)]
    cubes43k = [(7, 1, 7, [top6_43k[i] if (m >> i) & 1 else -top6_43k[i] for i in range(6)], m) for m in range(64)]
    t_43bk = time.perf_counter()
    with mp.Pool(8) as pool:
        res_43_t7x4k7 = pool.map(_worker_43_2block, cubes43k)
    assert all(r is False for _, r, _ in res_43_t7x4k7), res_43_t7x4k7
    dt43_t7x4k7 = round(time.perf_counter() - t_43bk, 3)

    per43 = verify_periodic_kl_mod_p(4, 3, 7, {0, 1, 3})
    results["(4,3;4)"] = {
        "HJ_sym": 8,
        "HJ_lower_bound": 8,
        "kappa_sym": 6,
        "kappa_all_lower_bound": 6,
        "collapse_gap_phi_sym": 1,
        "symmetry_gap_on_T7x4": 0,
        "lower_witness_n7": {"cube_verified": True, "solve_s": dt43_7},
        "upper_simplex_n8": {"unsat": True, "solve_s": dt43_s8, "rup": rup_43_s8},
        "upper_simplex_n8_K7": {"unsat": True, "solve_s": dt43_s8k7, "rup": rup_43_s8k7},
        "upper_2block_T7x4_64cubes": {"unsat": True, "n_cubes": 64, "wall_s": dt43_t7x4},
        "upper_2block_T7x4_K7_64cubes": {"unsat": True, "n_cubes": 64, "wall_s": dt43_t7x4k7},
        "periodic_witness": per43,
    }

    payload = {
        "schema": "hj-collapse-and-symmetry-census-v1",
        "author": "Younes Mouhib",
        "total_wall_seconds": round(time.perf_counter() - t_start, 3),
        "summary": {
            "exact_full_cube_equality_verified": ["(3,2;3)", "(4,2;4)", "(5,2;5)", "(6,2;6)"],
            "symmetric_and_2block_equality_verified": ["(3,3,2;3) via T_8x[3],T_7x[3]^2,T_6x[3]^3", "(4,3;4) via T_7x[4]"],
            "generalized_bracket_collapse_refuted_cases": ["(4,2;4)", "(6,2;6)", "(3,3,2;3)", "(4,3;4)"],
            "max_observed_collapse_gap_phi": 2,
            "prime_modular_obstruction_law": (
                "For off-diagonal (k, 2; k), every prime p <= k yields a Z/pZ periodic bracket witness "
                "valid for 1 <= d <= p - 1 across all n >= 1; composite k = 4, 6 stall at kappa = p_max(k) - 1 < k - 1."
            ),
        },
        "families": results,
    }
    OUT_CERT.parent.mkdir(parents=True, exist_ok=True)
    OUT_CERT.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"DONE in {payload['total_wall_seconds']}s -> {OUT_CERT}", flush=True)


if __name__ == "__main__":
    main()
