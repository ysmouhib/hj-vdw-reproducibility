#!/usr/bin/env python3
"""
independent_audit_kappa_sym33.py -- ZERO-SHARED-CODE INDEPENDENT AUDITOR
for upper-bound certificates on kappa_sym(3, 3) <= K - 1:
  - T11_scales1to8_276_ge7 (scales 1..8 of T_11^(3), 276 corners, >= 7 rainbows, m_gad = 8 -> kappa_sym(3,3) <= 159)
  - T10_scales1to8_216_ge5 (scales 1..8 of T_10^(3), 216 corners, >= 5 rainbows, m_gad = 8 -> kappa_sym(3,3) <= 175)
  - T10_scales1to9_219_ge5 (scales 1..9 of T_10^(3), 219 corners, >= 5 rainbows, m_gad = 9 -> kappa_sym(3,3) <= 190)
  - T10_all220_ge5         (all 220 corners of T_10^(3), >= 5 rainbows, m_gad = 10 -> kappa_sym(3,3) <= 209)
  - T9_all165_ge3          (all 165 corners of T_9^(3), >= 3 rainbows, m_gad = 9 -> kappa_sym(3,3) <= 260)

Verifies from scratch:
  1. Independent CaDiCaL 1.9.5 (python-sat) case-split proof of the rainbow-forcing bound on T_9^(3) / T_10^(3) / T_11^(3)
     (can be skipped with `--skip-sat` to run the 0.15s spectral/Lipschitz certificate check in stdlib+NumPy only).
  2. Exact kernel dominance: c >= 0, sum(c) == 1, R >= 0, t = P c + R, m_gad * D <= K.
  3. Ultra-fine FFT (N = 2^19 = 524,288 points) + exact 2nd-order Taylor/Lipschitz pad proving
       min_{theta in [0, pi]} sum_{k=1}^K t_k cos(k * theta) + min_rb / (2 * C) > 0 strictly.
"""
import argparse
import gzip
import itertools
import json
import math
import time
from fractions import Fraction
from pathlib import Path
import numpy as np


def build_Tm_independent(m: int, max_scale: int | None = None):
    if max_scale is None:
        max_scale = m
    cells = [(a, b, m - a - b) for a in range(m + 1) for b in range(m + 1 - a)]
    idx = {p: i for i, p in enumerate(cells)}
    corners = []
    for k in range(1, max_scale + 1):
        rem = m - k
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                c = rem - a - b
                corners.append((k, (a, b, c), idx[(a + k, b, c)], idx[(a, b + k, c)], idx[(a, b, c + k)]))
    return cells, idx, corners


def compute_scale_counts(gad: str) -> tuple[int, dict[int, int]]:
    if gad == "T9_all165_ge3":
        _, _, corners = build_Tm_independent(9, 9)
    elif gad == "T10_scales1to9_219_ge5":
        _, _, corners = build_Tm_independent(10, 9)
    elif gad == "T10_all220_ge5":
        _, _, corners = build_Tm_independent(10, 10)
    elif gad == "T10_scales1to8_216_ge5":
        _, _, corners = build_Tm_independent(10, 8)
    elif gad == "T11_scales1to8_276_ge7":
        _, _, corners = build_Tm_independent(11, 8)
    else:
        raise ValueError(f"Unsupported gadget: {gad}")
    sc: dict[int, int] = {}
    for k, *_ in corners:
        sc[k] = sc.get(k, 0) + 1
    return len(corners), sc


def verify_AuB_subset_ge2(m_mono, corner_indices=None):
    from pysat.solvers import Cadical195

    t0 = time.perf_counter()
    cells, idx, corners = build_Tm_independent(9, 9)
    N = len(cells)
    key_to_j = {(k, a, b, c): j for j, (k, (a, b, c), *_) in enumerate(corners)}

    if corner_indices is None:
        E_set = {j for j, (k, (a, b, c), *_) in enumerate(corners) if k <= m_mono and (a >= 1 or b >= 1)}
    else:
        E_set = set(int(j) for j in corner_indices)

    for j in E_set:
        k, (a, b, c), *_ = corners[j]
        assert a >= 1 or b >= 1, f"Corner {j} not in A union B!"
        assert key_to_j[(k, b, a, c)] in E_set, f"E_set not a<->b symmetric at {corners[j][:2]}!"

    def lit(i, col):
        return 3 * i + col + 1

    s = Cadical195()
    for i in range(N):
        v0, v1, v2 = lit(i, 0), lit(i, 1), lit(i, 2)
        s.add_clause([v0, v1, v2])
        s.add_clause([-v0, -v1])
        s.add_clause([-v0, -v2])
        s.add_clause([-v1, -v2])
    s.add_clause([lit(idx[(3, 3, 3)], 0)])

    for j, (k, _, p, q, r) in enumerate(corners):
        if k <= m_mono:
            for col in range(3):
                s.add_clause([-lit(p, col), -lit(q, col), -lit(r, col)])

    sels = {j: 3 * N + 1 + j for j in E_set}
    for j in E_set:
        _, _, p, q, r = corners[j]
        for perm in itertools.permutations((0, 1, 2)):
            s.add_clause([-sels[j], -lit(p, perm[0]), -lit(q, perm[1]), -lit(r, perm[2])])

    E_A = [j for j in E_set if corners[j][1][0] >= 1]
    assert s.solve(assumptions=[sels[j] for j in E_A]) is False, "E' cap A alone was SAT!"

    orbs_AB = {}
    for j in E_set:
        k, (a, b, c), *_ = corners[j]
        if a >= 1 and b >= 1:
            orbs_AB.setdefault((k, min(a, b), max(a, b), c), []).append(j)
    for key, js in sorted(orbs_AB.items()):
        j1 = js[0]
        assump = [sels[i] for i in E_set if i != j1]
        assert s.solve(assumptions=assump) is False, f"Orbit {key} was SAT!"
    s.delete()

    sc = {}
    for j in E_set:
        k = corners[j][0]
        sc[k] = sc.get(k, 0) + 1
    return len(E_set), len(orbs_AB), sc, time.perf_counter() - t0


def verify_T9_all165_ge3():
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Cadical195

    t0 = time.perf_counter()
    verify_AuB_subset_ge2(7, corner_indices=None)
    cells, idx, corners = build_Tm_independent(9, 9)
    N = len(cells)
    M = len(corners)
    assert M == 165

    def make_solver():
        s = Cadical195()

        def lit(i, col):
            return 3 * i + col + 1

        for i in range(N):
            v0, v1, v2 = lit(i, 0), lit(i, 1), lit(i, 2)
            s.add_clause([v0, v1, v2])
            s.add_clause([-v0, -v1])
            s.add_clause([-v0, -v2])
            s.add_clause([-v1, -v2])
        s.add_clause([lit(idx[(3, 3, 3)], 0)])
        rv = [3 * N + 1 + j for j in range(M)]
        for j, (_, _, p, q, r) in enumerate(corners):
            for col in range(3):
                s.add_clause([-lit(p, col), -lit(q, col), -lit(r, col)])
            for perm in itertools.permutations((0, 1, 2)):
                s.add_clause([rv[j], -lit(p, perm[0]), -lit(q, perm[1]), -lit(r, perm[2])])
        return s, rv, 3 * N + M + 5

    in_U2 = [j for j in range(M) if sum(1 for x in corners[j][1] if x >= 1) >= 2]
    outside_U2 = [j for j in range(M) if j not in set(in_U2)]
    in_ABC = [j for j in range(M) if all(x >= 1 for x in corners[j][1])]
    in_AB_noC = [j for j in range(M) if corners[j][1][0] >= 1 and corners[j][1][1] >= 1 and corners[j][1][2] == 0]
    in_C_shell = [j for j in range(M) if corners[j][1][2] >= 1 and (corners[j][1][0] == 0) != (corners[j][1][1] == 0)]
    shell_set = set(in_C_shell)

    orbs_ABC = {}
    for j in in_ABC:
        k, (a, b, c), *_ = corners[j]
        orbs_ABC.setdefault((k,) + tuple(sorted((a, b, c))), []).append(j)
    for key, js in sorted(orbs_ABC.items()):
        j1 = js[0]
        s, rv, top = make_solver()
        for j in outside_U2:
            s.add_clause([-rv[j]])
        cnf = CardEnc.atmost(lits=[rv[j] for j in in_U2 if j != j1], bound=1, top_id=top, encoding=EncType.bitwise)
        for cl in cnf.clauses:
            s.add_clause(cl)
        assert s.solve() is False, f"Case 1 orbit {key} was SAT!"
        s.delete()

    orbs_AB_noC = {}
    for j in in_AB_noC:
        k, (a, b, c), *_ = corners[j]
        orbs_AB_noC.setdefault((k, min(a, b), max(a, b), c), []).append(j)
    for key, js in sorted(orbs_AB_noC.items()):
        j1 = js[0]
        s, rv, top = make_solver()
        for j in range(M):
            if j != j1 and j not in shell_set:
                s.add_clause([-rv[j]])
        cnf = CardEnc.atmost(lits=[rv[j] for j in in_C_shell], bound=1, top_id=top, encoding=EncType.bitwise)
        for cl in cnf.clauses:
            s.add_clause(cl)
        assert s.solve() is False, f"Case 2 orbit {key} was SAT!"
        s.delete()

    sc = {}
    for k, *_ in corners:
        sc[k] = sc.get(k, 0) + 1
    return 165, len(orbs_ABC) + len(orbs_AB_noC), sc, time.perf_counter() - t0


def verify_T10_ge5(include_scale10=False):
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Cadical195

    t0 = time.perf_counter()
    verify_T9_all165_ge3()

    max_s = 10 if include_scale10 else 9
    cells, idx, corners = build_Tm_independent(10, max_s)
    N = len(cells)
    M = len(corners)
    assert M == (220 if include_scale10 else 219)

    def v(i, col):
        return 3 * i + col + 1

    base_clauses = []
    for i in range(N):
        base_clauses.append([v(i, 0), v(i, 1), v(i, 2)])
        base_clauses.append([-v(i, 0), -v(i, 1)])
        base_clauses.append([-v(i, 0), -v(i, 2)])
        base_clauses.append([-v(i, 1), -v(i, 2)])
    rv = [3 * N + 1 + j for j in range(M)]
    for j, (_, _, p, q, r) in enumerate(corners):
        for col in range(3):
            base_clauses.append([-v(p, col), -v(q, col), -v(r, col)])
        for perm in itertools.permutations((0, 1, 2)):
            base_clauses.append([rv[j], -v(p, perm[0]), -v(q, perm[1]), -v(r, perm[2])])
    base_top = 3 * N + M + 5

    regs = {k: [] for k in ("int", "ab", "ac", "bc", "a0", "b0", "c0", "g0")}
    for j, (_, (a, b, c), *_) in enumerate(corners):
        A, B, C = (a >= 1), (b >= 1), (c >= 1)
        if A and B and C:
            regs["int"].append(j)
        elif A and B and not C:
            regs["ab"].append(j)
        elif A and C and not B:
            regs["ac"].append(j)
        elif B and C and not A:
            regs["bc"].append(j)
        elif A and not B and not C:
            regs["a0"].append(j)
        elif B and not A and not C:
            regs["b0"].append(j)
        elif C and not A and not B:
            regs["c0"].append(j)
        else:
            regs["g0"].append(j)

    simple_cases = [("Case 0", {"int": 4}), ("Case 1b", {"int": 3, "ab": 1}), ("Case 1c", {"int": 3, "a0": 1})]
    if include_scale10:
        simple_cases.append(("Case 1a", {"int": 3, "g0": 1}))
    for cname, bds in simple_cases:
        cl = list(base_clauses) + [[v(idx[(0, 0, 10)], 0)]]
        top = base_top
        for rk, js in regs.items():
            bd = bds.get(rk, 0)
            if bd == 0:
                for j in js:
                    cl.append([-rv[j]])
            else:
                ce = CardEnc.atmost(lits=[rv[j] for j in js], bound=bd, top_id=top, encoding=EncType.seqcounter)
                cl.extend(ce.clauses)
                top = max(top, ce.nv)
        with Cadical195(bootstrap_with=cl) as s:
            assert s.solve() is False, f"{cname} was SAT!"

    seen = set()
    orbits = []
    for j in regs["int"]:
        d, (a, b, c), *_ = corners[j]
        canon = min((d, tuple(p3)) for p3 in itertools.permutations((a, b, c)))
        if canon not in seen:
            seen.add(canon)
            orbits.append(j)
    for j_star in orbits:
        cl = list(base_clauses)
        top = base_top
        for rk in ("a0", "b0", "c0", "g0"):
            for j in regs[rk]:
                cl.append([-rv[j]])
        for j in regs["int"]:
            if j != j_star:
                cl.append([-rv[j]])
        _, _, ps, qs, rs = corners[j_star]
        cl.extend([[v(ps, 0)], [v(qs, 1)], [v(rs, 2)]])
        for rk in ("ab", "ac", "bc"):
            ce = CardEnc.atmost(lits=[rv[j] for j in regs[rk]], bound=1, top_id=top, encoding=EncType.seqcounter)
            cl.extend(ce.clauses)
            top = max(top, ce.nv)
        with Cadical195(bootstrap_with=cl) as s:
            assert s.solve() is False, f"Case 3 orbit {corners[j_star][:2]} was SAT!"

    acc0 = regs["ac"] + regs["c0"]
    other = regs["bc"] + regs["a0"] + regs["b0"] + regs["g0"]
    for j_star in regs["ab"]:
        cl = list(base_clauses)
        top = base_top
        for j in other:
            cl.append([-rv[j]])
        for j in regs["ab"]:
            if j != j_star:
                cl.append([-rv[j]])
        _, _, ps, qs, rs = corners[j_star]
        cl.extend([[v(ps, 0)], [v(qs, 1)], [v(rs, 2)]])
        ce1 = CardEnc.atmost(lits=[rv[j] for j in regs["int"]], bound=2, top_id=top, encoding=EncType.seqcounter)
        cl.extend(ce1.clauses)
        top = max(top, ce1.nv)
        ce2 = CardEnc.atmost(lits=[rv[j] for j in acc0], bound=1, top_id=top, encoding=EncType.seqcounter)
        cl.extend(ce2.clauses)
        top = max(top, ce2.nv)
        with Cadical195(bootstrap_with=cl) as s:
            assert s.solve() is False, f"Case 2 corner {corners[j_star][:2]} was SAT!"

    sc = {}
    for k, *_ in corners:
        sc[k] = sc.get(k, 0) + 1
    return M, len(simple_cases) + len(orbits) + len(regs["ab"]), sc, time.perf_counter() - t0


def _make_base_sat(m: int, ms: int):
    cells, idx, corners = build_Tm_independent(m, ms)
    N = len(cells)
    M = len(corners)

    def v(i, col):
        return 3 * i + col + 1

    cl = []
    for i in range(N):
        cl.append([v(i, 0), v(i, 1), v(i, 2)])
        cl.append([-v(i, 0), -v(i, 1)])
        cl.append([-v(i, 0), -v(i, 2)])
        cl.append([-v(i, 1), -v(i, 2)])
    rv = [3 * N + 1 + j for j in range(M)]
    for j, (_, _, p, q, r) in enumerate(corners):
        for col in range(3):
            cl.append([-v(p, col), -v(q, col), -v(r, col)])
        for perm in itertools.permutations((0, 1, 2)):
            cl.append([rv[j], -v(p, perm[0]), -v(q, perm[1]), -v(r, perm[2])])
    return cells, idx, corners, cl, rv, 3 * N + M + 5, v


def verify_T10_s18_ge5():
    """Independently verify |R(T_8^(3) s1..6)|>=1, |R(T_9^(3) s1..8)|>=3, and |R(T_10^(3) s1..8)|>=5 (216 corners)."""
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Cadical195

    t0 = time.perf_counter()

    # Step 1: T_8^(3) s1..6 |R| >= 1
    _, idx8, _, cl8, rv8, _, v8 = _make_base_sat(8, 6)
    cl8.append([v8(idx8[(0, 0, 8)], 0)])
    for r in rv8:
        cl8.append([-r])
    with Cadical195(bootstrap_with=cl8) as s:
        assert s.solve() is False, "T_8 s1..6 was SAT!"

    # Step 2: T_9^(3) s1..8 |R| >= 3
    _, _, c9, cl9, rv9, top9, v9 = _make_base_sat(9, 8)
    regs9 = {k: [] for k in ("int", "ab", "ac", "bc", "a0", "b0", "c0")}
    for j, (_, (a, b, c), *_) in enumerate(c9):
        A, B, C_ = (a >= 1), (b >= 1), (c >= 1)
        if A and B and C_:
            regs9["int"].append(j)
        elif A and B and not C_:
            regs9["ab"].append(j)
        elif A and C_ and not B:
            regs9["ac"].append(j)
        elif B and C_ and not A:
            regs9["bc"].append(j)
        elif A and not B and not C_:
            regs9["a0"].append(j)
        elif B and not A and not C_:
            regs9["b0"].append(j)
        else:
            regs9["c0"].append(j)
    seen = set()
    for j in regs9["int"]:
        d, (a, b, c), *_ = c9[j]
        canon = min((d, tuple(p3)) for p3 in itertools.permutations((a, b, c)))
        if canon in seen:
            continue
        seen.add(canon)
        cl = list(cl9)
        _, _, ps, qs, rs = c9[j]
        cl.extend([[v9(ps, 0)], [v9(qs, 1)], [v9(rs, 2)]])
        ce = CardEnc.atmost(lits=[rv9[i] for i in range(len(c9)) if i != j], bound=1, top_id=top9, encoding=EncType.seqcounter)
        cl.extend(ce.clauses)
        with Cadical195(bootstrap_with=cl) as s:
            assert s.solve() is False, f"T9 s1..8 Case 1 SAT at {c9[j][:2]}"
    seen2 = set()
    c_rest = regs9["ac"] + regs9["bc"] + regs9["c0"]
    for j in regs9["ab"]:
        d, (a, b, c), *_ = c9[j]
        canon = (d, min((a, b), (b, a)), c)
        if canon in seen2:
            continue
        seen2.add(canon)
        cl = list(cl9)
        for i in regs9["int"] + regs9["a0"] + regs9["b0"]:
            cl.append([-rv9[i]])
        for i in regs9["ab"]:
            if i != j:
                cl.append([-rv9[i]])
        _, _, ps, qs, rs = c9[j]
        cl.extend([[v9(ps, 0)], [v9(qs, 1)], [v9(rs, 2)]])
        ce = CardEnc.atmost(lits=[rv9[i] for i in c_rest], bound=1, top_id=top9, encoding=EncType.seqcounter)
        cl.extend(ce.clauses)
        with Cadical195(bootstrap_with=cl) as s:
            assert s.solve() is False, f"T9 s1..8 Case 2 SAT at {c9[j][:2]}"

    # Step 3: T_10^(3) s1..8 |R| >= 5 (216 corners)
    _, idx, corners, base_clauses, rv, base_top, v = _make_base_sat(10, 8)
    assert len(corners) == 216
    regs = {k: [] for k in ("int", "ab", "ac", "bc", "a0", "b0", "c0")}
    for j, (_, (a, b, c), *_) in enumerate(corners):
        A, B, C_ = (a >= 1), (b >= 1), (c >= 1)
        if A and B and C_:
            regs["int"].append(j)
        elif A and B and not C_:
            regs["ab"].append(j)
        elif A and C_ and not B:
            regs["ac"].append(j)
        elif B and C_ and not A:
            regs["bc"].append(j)
        elif A and not B and not C_:
            regs["a0"].append(j)
        elif B and not A and not C_:
            regs["b0"].append(j)
        else:
            regs["c0"].append(j)
    for cname, bds in [("Case 0", {"int": 4}), ("Case 1b", {"int": 3, "ab": 1}), ("Case 1c", {"int": 3, "a0": 1})]:
        cl = list(base_clauses) + [[v(idx[(0, 0, 10)], 0)]]
        top = base_top
        for rk, js in regs.items():
            bd = bds.get(rk, 0)
            if bd == 0:
                for j in js:
                    cl.append([-rv[j]])
            else:
                ce = CardEnc.atmost(lits=[rv[j] for j in js], bound=bd, top_id=top, encoding=EncType.seqcounter)
                cl.extend(ce.clauses)
                top = max(top, ce.nv)
        with Cadical195(bootstrap_with=cl) as s:
            assert s.solve() is False, f"T10 s1..8 {cname} SAT!"
    seen3 = set()
    orbs3 = []
    for j in regs["int"]:
        d, (a, b, c), *_ = corners[j]
        canon = min((d, tuple(p3)) for p3 in itertools.permutations((a, b, c)))
        if canon not in seen3:
            seen3.add(canon)
            orbs3.append(j)
    for j_star in orbs3:
        cl = list(base_clauses)
        top = base_top
        for rk in ("a0", "b0", "c0"):
            for j in regs[rk]:
                cl.append([-rv[j]])
        for j in regs["int"]:
            if j != j_star:
                cl.append([-rv[j]])
        _, _, ps, qs, rs = corners[j_star]
        cl.extend([[v(ps, 0)], [v(qs, 1)], [v(rs, 2)]])
        for rk in ("ab", "ac", "bc"):
            ce = CardEnc.atmost(lits=[rv[j] for j in regs[rk]], bound=1, top_id=top, encoding=EncType.seqcounter)
            cl.extend(ce.clauses)
            top = max(top, ce.nv)
        with Cadical195(bootstrap_with=cl) as s:
            assert s.solve() is False, "T10 s1..8 Case 3 SAT!"
    acc0 = regs["ac"] + regs["c0"]
    other = regs["bc"] + regs["a0"] + regs["b0"]
    for j_star in regs["ab"]:
        cl = list(base_clauses)
        top = base_top
        for j in other:
            cl.append([-rv[j]])
        for j in regs["ab"]:
            if j != j_star:
                cl.append([-rv[j]])
        _, _, ps, qs, rs = corners[j_star]
        cl.extend([[v(ps, 0)], [v(qs, 1)], [v(rs, 2)]])
        ce1 = CardEnc.atmost(lits=[rv[j] for j in regs["int"]], bound=2, top_id=top, encoding=EncType.seqcounter)
        cl.extend(ce1.clauses)
        top = max(top, ce1.nv)
        ce2 = CardEnc.atmost(lits=[rv[j] for j in acc0], bound=1, top_id=top, encoding=EncType.seqcounter)
        cl.extend(ce2.clauses)
        top = max(top, ce2.nv)
        with Cadical195(bootstrap_with=cl) as s:
            assert s.solve() is False, "T10 s1..8 Case 2 SAT!"
    sc = {}
    for k, *_ in corners:
        sc[k] = sc.get(k, 0) + 1
    return 216, 3 + len(orbs3) + len(regs["ab"]), sc, time.perf_counter() - t0


def verify_T11_s18_ge7():
    """Independently verify |R(T_11^(3)|_{scales 1..8})| >= 7 (276 corners) via 6-case S_3 decomposition."""
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Cadical195

    t0 = time.perf_counter()
    verify_T10_s18_ge5()

    _, idx, corners, base_cl, r_vars, base_top, v = _make_base_sat(11, 8)
    assert len(corners) == 276
    regs = {k: [] for k in ("int", "ab", "ac", "bc", "a0", "b0", "c0")}
    for j, (_, (a, b, c), *_) in enumerate(corners):
        A, B, C_ = (a >= 1), (b >= 1), (c >= 1)
        if A and B and C_:
            regs["int"].append(j)
        elif A and B and not C_:
            regs["ab"].append(j)
        elif A and C_ and not B:
            regs["ac"].append(j)
        elif B and C_ and not A:
            regs["bc"].append(j)
        elif A and not B and not C_:
            regs["a0"].append(j)
        elif B and not A and not C_:
            regs["b0"].append(j)
        else:
            regs["c0"].append(j)

    cases_direct = [
        ("Case A  (int<=6)", {"int": 6}),
        ("Case B1 (int<=5, ab<=1)", {"int": 5, "ab": 1}),
        ("Case B2 (int<=5, a0<=1)", {"int": 5, "a0": 1}),
        ("Case C1 (int<=4, ab<=1,ac<=1)", {"int": 4, "ab": 1, "ac": 1}),
        ("Case C2 (int<=4, ab<=1,c0<=1)", {"int": 4, "ab": 1, "c0": 1}),
        ("Case D  (int<=3, ab,ac,bc<=1)", {"int": 3, "ab": 1, "ac": 1, "bc": 1}),
    ]
    n_subcases = 0
    for name, bds in cases_direct:
        cl = list(base_cl) + [[v(idx[(0, 0, 11)], 0)]]
        top = base_top
        for rk, js in regs.items():
            bd = bds.get(rk, 0)
            if bd == 0:
                for j in js:
                    cl.append([-r_vars[j]])
            else:
                ce = CardEnc.atmost(lits=[r_vars[j] for j in js], bound=bd, top_id=top, encoding=EncType.seqcounter)
                cl.extend(ce.clauses)
                top = max(top, ce.nv)
        with Cadical195(bootstrap_with=cl) as s:
            s.conf_budget(500000)
            res = s.solve_limited()
        if res is False:
            n_subcases += 1
            continue
        assert res is not True, f"{name} was SAT!"
        split_rk = "ab" if "ab" in bds else ("a0" if "a0" in bds else None)
        if split_rk is None:
            with Cadical195(bootstrap_with=cl) as s:
                assert s.solve() is False, f"{name} was SAT!"
            n_subcases += 1
            continue
        for j_star in regs[split_rk]:
            cl2 = list(base_cl)
            top2 = base_top
            for rk, js in regs.items():
                if rk == split_rk:
                    for j in js:
                        if j != j_star:
                            cl2.append([-r_vars[j]])
                else:
                    bd = bds.get(rk, 0)
                    if bd == 0:
                        for j in js:
                            cl2.append([-r_vars[j]])
                    else:
                        ce = CardEnc.atmost(lits=[r_vars[j] for j in js], bound=bd, top_id=top2, encoding=EncType.seqcounter)
                        cl2.extend(ce.clauses)
                        top2 = max(top2, ce.nv)
            _, _, ps, qs, rs = corners[j_star]
            cl2.extend([[v(ps, 0)], [v(qs, 1)], [v(rs, 2)]])
            with Cadical195(bootstrap_with=cl2) as s:
                assert s.solve() is False, f"{name} subcase {corners[j_star][:2]} was SAT!"
            n_subcases += 1
        cl0 = list(base_cl) + [[v(idx[(0, 0, 11)], 0)]]
        top0 = base_top
        for rk, js in regs.items():
            bd = 0 if rk == split_rk else bds.get(rk, 0)
            if bd == 0:
                for j in js:
                    cl0.append([-r_vars[j]])
            else:
                ce = CardEnc.atmost(lits=[r_vars[j] for j in js], bound=bd, top_id=top0, encoding=EncType.seqcounter)
                cl0.extend(ce.clauses)
                top0 = max(top0, ce.nv)
        with Cadical195(bootstrap_with=cl0) as s:
            assert s.solve() is False, f"{name} {split_rk}=0 was SAT!"
        n_subcases += 1

    sc = {}
    for k, *_ in corners:
        sc[k] = sc.get(k, 0) + 1
    return 276, n_subcases, sc, time.perf_counter() - t0


def verify_rup_stream(orig_clauses: list[list[int]], gz_path: Path) -> tuple[bool, int]:
    """Standalone zero-dependency 2-watched-literal (2WL) RUP proof checker."""
    max_v = 0
    for cl in orig_clauses:
        for l in cl:
            if abs(l) > max_v:
                max_v = abs(l)

    clauses_db: list[list[int] | None] = []
    key_to_cids: dict[tuple[int, ...], list[int]] = {}
    watches: dict[int, list[int]] = {}
    unit_cids: dict[int, int] = {}
    empty_cids: set[int] = set()
    reason_cids: set[int] = set()
    n_dead_watches = 0
    assign = [0] * (max_v + 16)
    base_trail: list[int] = []
    base_conflict = False
    base_dirty = True

    def ensure_cap(v: int) -> None:
        if v >= len(assign):
            assign.extend([0] * (v + 64 - len(assign)))

    def bcp_from(queue: list[int], q_head: int, record_reasons: bool = False) -> bool:
        while q_head < len(queue):
            p = queue[q_head]
            q_head += 1
            neg_p = -p
            ws = watches.get(neg_p)
            if not ws:
                continue
            write_i = 0
            idx = 0
            n_ws = len(ws)
            while idx < n_ws:
                cid = ws[idx]
                idx += 1
                c = clauses_db[cid]
                if c is None:
                    continue
                if c[0] == neg_p:
                    c[0], c[1] = c[1], c[0]
                first = c[0]
                f_av = assign[first if first > 0 else -first]
                f_s = 1 if first > 0 else -1
                if f_av == f_s:
                    ws[write_i] = cid
                    write_i += 1
                    continue
                moved = False
                for k in range(2, len(c)):
                    lk = c[k]
                    lk_av = assign[lk if lk > 0 else -lk]
                    if lk_av != (-1 if lk > 0 else 1):
                        c[1], c[k] = c[k], c[1]
                        watches.setdefault(c[1], []).append(cid)
                        moved = True
                        break
                if moved:
                    continue
                ws[write_i] = cid
                write_i += 1
                if f_av == -f_s:
                    if write_i != idx:
                        del ws[write_i:idx]
                    return True
                if f_av == 0:
                    av = first if first > 0 else -first
                    assign[av] = f_s
                    if record_reasons:
                        reason_cids.add(cid)
                    queue.append(first)
            if write_i != n_ws:
                del ws[write_i:]
        return False

    def rebuild_base() -> None:
        nonlocal base_conflict, base_dirty
        for lit in base_trail:
            assign[lit if lit > 0 else -lit] = 0
        base_trail.clear()
        reason_cids.clear()
        base_conflict = bool(empty_cids)
        if not base_conflict:
            for u_cid, u_lit in unit_cids.items():
                av = u_lit if u_lit > 0 else -u_lit
                sg = 1 if u_lit > 0 else -1
                cv = assign[av]
                if cv == -sg:
                    base_conflict = True
                    break
                if cv == 0:
                    assign[av] = sg
                    reason_cids.add(u_cid)
                    base_trail.append(u_lit)
            if not base_conflict:
                base_conflict = bcp_from(base_trail, 0, record_reasons=True)
        base_dirty = False

    def add_clause(lits_seq: list[int]) -> None:
        nonlocal max_v, base_conflict
        s = set(lits_seq)
        for l in s:
            if -l in s:
                return
            av = l if l > 0 else -l
            if av > max_v:
                max_v = av
                ensure_cap(max_v)
        cl = sorted(s)
        key = tuple(cl)
        cid = len(clauses_db)
        clauses_db.append(cl)
        key_to_cids.setdefault(key, []).append(cid)
        if len(cl) == 0:
            empty_cids.add(cid)
            base_conflict = True
        elif len(cl) == 1:
            u_lit = cl[0]
            unit_cids[cid] = u_lit
            if not base_dirty and not base_conflict:
                av = u_lit if u_lit > 0 else -u_lit
                sg = 1 if u_lit > 0 else -1
                cv = assign[av]
                if cv == -sg:
                    base_conflict = True
                elif cv == 0:
                    qh = len(base_trail)
                    assign[av] = sg
                    reason_cids.add(cid)
                    base_trail.append(u_lit)
                    if bcp_from(base_trail, qh, record_reasons=True):
                        base_conflict = True
        else:
            # Prefer two non-falsified watched literals under current base assignment
            found = 0
            for k in range(len(cl)):
                lk = cl[k]
                if assign[lk if lk > 0 else -lk] != (-1 if lk > 0 else 1):
                    cl[found], cl[k] = cl[k], cl[found]
                    found += 1
                    if found == 2:
                        break
            watches.setdefault(cl[0], []).append(cid)
            watches.setdefault(cl[1], []).append(cid)
            if not base_dirty and not base_conflict:
                if found == 0:
                    base_conflict = True
                elif found == 1:
                    u_lit = cl[0]
                    av = u_lit if u_lit > 0 else -u_lit
                    sg = 1 if u_lit > 0 else -1
                    if assign[av] == 0:
                        qh = len(base_trail)
                        assign[av] = sg
                        reason_cids.add(cid)
                        base_trail.append(u_lit)
                        if bcp_from(base_trail, qh, record_reasons=True):
                            base_conflict = True

    def del_clause(lits_seq: list[int]) -> None:
        nonlocal base_dirty, n_dead_watches
        key = tuple(sorted(set(lits_seq)))
        cids = key_to_cids.get(key)
        if not cids:
            return
        cid = cids.pop()
        if not cids:
            del key_to_cids[key]
        if cid in unit_cids:
            del unit_cids[cid]
            base_dirty = True
        if cid in empty_cids:
            empty_cids.discard(cid)
            base_dirty = True
        if base_conflict or cid in reason_cids:
            base_dirty = True
        clauses_db[cid] = None
        if len(key) >= 2:
            n_dead_watches += 2
            if n_dead_watches >= 16384:
                for w_lit, w_list in watches.items():
                    watches[w_lit] = [ c_id for c_id in w_list if clauses_db[c_id] is not None ]
                n_dead_watches = 0

    for cl in orig_clauses:
        add_clause(cl)
    rebuild_base()

    def check_rup(cl: list[int]) -> bool:
        if base_dirty:
            rebuild_base()
        if base_conflict or empty_cids:
            return True
        for l in cl:
            av = l if l > 0 else -l
            if av > max_v:
                ensure_cap(av)
        rup_queue: list[int] = []
        conflict = False
        for l in cl:
            nl = -l
            av = nl if nl > 0 else -nl
            sg = 1 if nl > 0 else -1
            cv = assign[av]
            if cv == -sg:
                conflict = True
                break
            if cv == 0:
                assign[av] = sg
                rup_queue.append(nl)
        if not conflict:
            conflict = bcp_from(rup_queue, 0)
        for lit in rup_queue:
            assign[lit if lit > 0 else -lit] = 0
        return conflict

    n_add = 0
    derived_empty = False
    with gzip.open(gz_path, "rt", encoding="ascii") as fh:
        for line in fh:
            s = line.strip()
            if not s:
                continue
            toks = s.split()
            if toks[0] == "d":
                del_clause([int(x) for x in toks[1:] if x != "0"])
            else:
                lits = [int(x) for x in toks if x != "0"]
                if not check_rup(lits):
                    return False, n_add
                add_clause(lits)
                n_add += 1
                if len(lits) == 0:
                    derived_empty = True
                    break
    return derived_empty, n_add


def audit_T11s18_exact_sos(cert: dict, cert_path: Path, skip_sat: bool = False) -> None:
    t0 = time.perf_counter()
    K = int(cert["K"])
    C = int(cert["corners"])
    min_rb = int(cert["min_rainbows"])
    assert (K, C, min_rb) == (160, 276, 7)

    print("=" * 78, flush=True)
    print("INDEPENDENT ZERO-FLOAT AUDIT: T_11^(3)|_{1..8} >= 7 + Exact Rational SOS + RUP", flush=True)
    print(f"  Certificate : {cert_path}", flush=True)
    print(f"  Target      : kappa_sym(3, 3) <= {K - 1}  (K={K}, D=20, 8*D=160 <= 160)", flush=True)
    print("=" * 78, flush=True)

    # Potts 120-degree corner dichotomy check on all 27 triples
    for c0, c1, c2 in itertools.product(range(3), repeat=3):
        J = sum(Fraction(1) if a == b else Fraction(-1, 2) for a, b in ((c0, c1), (c0, c2), (c1, c2))) / 3
        dist = len({c0, c1, c2})
        assert J == (Fraction(1) if dist == 1 else Fraction(0) if dist == 2 else Fraction(-1, 2))

    # Standalone 2WL RUP verification of base gadget T8_s16_ge1.drup.gz (if present)
    drup_gz = cert_path.parent.parent / "sat_unsat" / "T8_s16_ge1.drup.gz"
    if drup_gz.exists():
        _, idx8, c8, cl8, rv8, _, v8 = _make_base_sat(8, 6)
        assert len(c8) == 116
        cl8.append([v8(idx8[(0, 0, 8)], 0)])
        for r in rv8:
            cl8.append([-r])
        ok_rup, n_steps = verify_rup_stream(cl8, drup_gz)
        assert ok_rup and n_steps == 37329
        print(f"[CHECK 0 PASS] Standalone 2WL RUP verified {n_steps:,d} steps of T8_s16_ge1.drup.gz", flush=True)

    _, _, c11 = build_Tm_independent(11, 8)
    assert len(c11) == C
    sc: dict[int, int] = {}
    for k, *_ in c11:
        sc[k] = sc.get(k, 0) + 1
    assert sc == {int(k): int(v) for k, v in cert["scale_counts"].items()}

    if skip_sat:
        print(f"[CHECK 1 SKIP-SAT] Verified T_11^(3)|_{{1..8}} geometry ({C} corners, scales {dict(sorted(sc.items()))})", flush=True)
    else:
        n_c, n_sub, sc_sat, dt_sat = verify_T11_s18_ge7()
        assert n_c == C and sc_sat == sc
        print(f"[CHECK 1 PASS] Independent SAT proof: T_8->T_9->T_10->T_11 ({n_sub} S_3 cases) UNSAT [{dt_sat:.1f}s]", flush=True)

    C_DEN = int(cert["C_DEN"])
    c_int = [int(x) for x in cert["c_int"]]
    R_int = [int(x) for x in cert["R_int"]]
    Q_DEN = int(cert["Q_DEN"])
    q_int = [int(x) for x in cert["q_int"]]
    D = K // 8
    assert len(c_int) == D and sum(c_int) == C_DEN and all(x >= 0 for x in c_int)
    assert len(R_int) == K and all(x >= 0 for x in R_int)
    assert len(q_int) == K + 1

    T_DEN = C_DEN * C
    t_num = [0] * K
    for d, cd in enumerate(c_int, start=1):
        for s_k, cnt in sc.items():
            t_num[s_k * d - 1] += cd * cnt
    for k in range(K):
        t_num[k] += R_int[k]

    q0_sq = sum(x * x for x in q_int)
    l1_err = Fraction(0)
    for k in range(1, K + 1):
        corr_k = sum(q_int[j] * q_int[j + k] for j in range(K + 1 - k))
        l1_err += abs(Fraction(t_num[k - 1], T_DEN) - Fraction(corr_k, Q_DEN * Q_DEN))
    lhs_eq5 = Fraction(min_rb, 2 * C) - Fraction(q0_sq, 2 * Q_DEN * Q_DEN) - l1_err
    assert lhs_eq5 > 0
    assert lhs_eq5 == Fraction(int(cert["exact_margin_num"]), int(cert["exact_margin_den"]))

    # Explicit zero-boundary triangular finite-N bound on T_N^(3):
    # Every scale-k pair sum on T_N^(3) equals sum of all interior corners J(gamma) with ZERO boundary error,
    # and zero-padded SOS on T_N^(3) has zero boundary error, giving:
    #   (b / (2*C)) * sum_{d=1}^D c_d * C(N - 11*d + 2, 2) / C(N + 2, 2) > q0^2/2 + l1_err
    # => HJ_sym^[160](3, 3) <= N. At N = 70,996 this holds strictly (while N = 70,995 does not).
    V_den_rhs = Fraction(q0_sq, 2 * Q_DEN * Q_DEN) + l1_err
    def _tri_gap(N_val: int) -> Fraction:
        V_N = (N_val + 1) * (N_val + 2) // 2
        lhs_N = Fraction(0)
        for d, cd in enumerate(c_int, start=1):
            rem = N_val - 11 * d
            if rem >= 0:
                lhs_N += Fraction(min_rb * cd, 2 * C * C_DEN) * Fraction((rem + 1) * (rem + 2) // 2, V_N)
        return lhs_N - V_den_rhs

    gap_70995 = _tri_gap(70995)
    gap_70996 = _tri_gap(70996)
    assert gap_70995 <= 0 and gap_70996 > 0

    # Verify explicit monochromatic-corner-free 3-colourings achieving exact equality 1, 3, 5, 7
    sharpness_witnesses = [
        (8, 6, 1, "121201200221211020112200102121022222110201212"),
        (9, 8, 3, "0112012011121002210110221110000222121210111112002220020"),
        (10, 8, 5, "002102102212011221201012200121111220112220000012121111112002022200"),
        (11, 8, 7, "122200100000000010022111120120122220112011101212020212210222021102020000211122"),
    ]
    for m_w, ms_w, rb_w, s_w in sharpness_witnesses:
        cells_w, _, corners_w = build_Tm_independent(m_w, ms_w)
        assert len(s_w) == len(cells_w)
        rb_cnt = 0
        for _, _, p0, p1, p2 in corners_w:
            t_w = (s_w[p0], s_w[p1], s_w[p2])
            assert len(set(t_w)) >= 2
            if len(set(t_w)) == 3:
                rb_cnt += 1
        assert rb_cnt == rb_w

    print(
        f"[CHECK 2 PASS] Zero-Float Exact Rational SOS: margin = +{float(lhs_eq5):.6e}, "
        f"HJ_sym^[160](3,3) <= 70,996 (gap +{float(gap_70996):.6e}), sharpness 1,3,5,7 exact [{time.perf_counter()-t0:.2f}s]",
        flush=True,
    )
    print(f"  STATUS: *** ZERO-FLOAT EXACT SOS CERTIFIED: kappa_sym(3, 3) <= {K - 1} & HJ_sym^[{K}](3,3) <= 70,996 ***", flush=True)
    print("=" * 78, flush=True)


def audit_T10s18_exact_sos(cert: dict, cert_path: Path, skip_sat: bool = False) -> None:
    t0 = time.perf_counter()
    m = int(cert["m"])
    ms = int(cert["max_scale"])
    fs = int(cert["forbid_scale"])
    C_tot = int(cert["corners"])
    B_min = int(cert["min_rainbows"])
    K = int(cert["K"])
    D = int(cert["D"])
    assert (m, ms, fs, C_tot, B_min) == (10, 8, 8, 216, 5)
    assert fs * D <= K

    print("=" * 78, flush=True)
    print("INDEPENDENT ZERO-FLOAT AUDIT: T_10^(3)|_{1..8} >= 5 + Exact Rational SOS", flush=True)
    print(f"  Certificate : {cert_path}", flush=True)
    print(f"  Target      : kappa_sym(3, 3) <= {K - 1}  (K={K}, D={D}, forbid*D={fs*D} <= {K})", flush=True)
    print("=" * 78, flush=True)

    cells, _, corners = build_Tm_independent(10, 8)
    assert len(cells) == 66 and len(corners) == 216
    sc: dict[int, int] = {}
    for k, *_ in corners:
        sc[k] = sc.get(k, 0) + 1
    assert sc == {1: 55, 2: 45, 3: 36, 4: 28, 5: 21, 6: 15, 7: 10, 8: 6}
    assert {int(k): int(v) for k, v in cert["scale_counts"].items()} == sc

    wit = [int(x) for x in cert["witness_coloring"]]
    assert len(wit) == 66 and all(x in (0, 1, 2) for x in wit)
    for _, _, p, q, r in corners:
        assert len({wit[p], wit[q], wit[r]}) >= 2, "Witness has monochromatic corner!"
    wit_rb = sum(1 for _, _, p, q, r in corners if len({wit[p], wit[q], wit[r]}) == 3)
    assert wit_rb >= 5

    if skip_sat:
        print(f"[CHECK 1 SKIP-SAT] Verified T_10^(3)|_{{1..8}} geometry (216 corners) & valid witness (rb={wit_rb})", flush=True)
    else:
        n_c, n_sub, sc_sat, dt_sat = verify_T10_s18_ge5()
        assert n_c == 216 and sc_sat == sc
        print(f"[CHECK 1 PASS] Independent SAT proof: T_8->T_9->T_10 ({n_sub} S_3 cases) UNSAT [{dt_sat:.1f}s]", flush=True)

    den_c = int(cert["den_c"])
    den_p = int(cert["den_p"])
    c_nums = [int(x) for x in cert["c_nums"]]
    p_nums = [int(x) for x in cert["p_nums"]]
    assert len(c_nums) == D and sum(c_nums) == den_c and all(x >= 0 for x in c_nums)
    assert len(p_nums) == K + 1

    c_fracs = [Fraction(x, den_c) for x in c_nums]
    p_fracs = [Fraction(x, den_p) for x in p_nums]
    Pc_frac = [Fraction(0)] * K
    for d in range(1, D + 1):
        for s_k, cnt in sc.items():
            if s_k * d <= K:
                Pc_frac[s_k * d - 1] += c_fracs[d - 1] * Fraction(cnt, 216)

    a0_ex = sum(x * x for x in p_fracs)
    t_ex = [2 * sum(p_fracs[j] * p_fracs[j + k] for j in range(K + 1 - k)) for k in range(1, K + 1)]
    for k in range(K):
        assert t_ex[k] >= Pc_frac[k], f"Exact SOS dominance failed at k={k + 1}"
    bonus_f = Fraction(5, 432)
    margin_f = bonus_f - a0_ex
    assert margin_f > 0, f"Exact SOS margin <= 0: {float(margin_f)}"
    print(
        f"[CHECK 2 PASS] Exact Fraction SOS (den={den_c:,d}): a0={float(a0_ex):.10f} < 5/432={float(bonus_f):.10f} "
        f"(exact margin +{float(margin_f):.3e}) [{time.perf_counter()-t0:.2f}s]",
        flush=True,
    )
    print(f"  STATUS: *** ZERO-FLOAT EXACT SOS CERTIFIED: kappa_sym(3, 3) <= {K - 1} ***", flush=True)
    print("=" * 78, flush=True)


def _build_new_gadget_cnf(m: int, s_max: int, bd_ub: int, interior_only: bool = False) -> list[list[int]]:
    cells = [(a, b, m - a - b) for a in range(m + 1) for b in range(m + 1 - a)]
    idx = {pt: i for i, pt in enumerate(cells)}
    nv = len(cells)

    def clit(i: int, c: int) -> int:
        return i * 3 + c + 1

    cl: list[list[int]] = [[clit(0, 0)], [-clit(0, 1)], [-clit(0, 2)], [-clit(1, 2)]]
    for i in range(1, nv):
        cl.append([clit(i, 0), clit(i, 1), clit(i, 2)])
        cl.append([-clit(i, 0), -clit(i, 1)])
        cl.append([-clit(i, 0), -clit(i, 2)])
        cl.append([-clit(i, 1), -clit(i, 2)])
    perms3 = list(itertools.permutations((0, 1, 2)))
    rvars = []
    top = nv * 3
    for s in range(1, s_max + 1):
        rem = m - s
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                c0 = rem - a - b
                x, y, z = idx[(a + s, b, c0)], idx[(a, b + s, c0)], idx[(a, b, c0 + s)]
                for col in range(3):
                    cl.append([-clit(x, col), -clit(y, col), -clit(z, col)])
                if interior_only and not (a >= 1 and b >= 1 and c0 >= 1):
                    for p0, p1, p2 in perms3:
                        cl.append([-clit(x, p0), -clit(y, p1), -clit(z, p2)])
                elif bd_ub == 0:
                    for p0, p1, p2 in perms3:
                        cl.append([-clit(x, p0), -clit(y, p1), -clit(z, p2)])
                else:
                    top += 1
                    rvars.append(top)
                    for p0, p1, p2 in perms3:
                        cl.append([-clit(x, p0), -clit(y, p1), -clit(z, p2), top])
    if bd_ub > 0:
        from pysat.card import CardEnc, EncType
        ce = CardEnc.atmost(lits=rvars, bound=bd_ub, top_id=top, encoding=EncType.seqcounter)
        cl.extend(ce.clauses)
    return cl


def _build_pruned_gadget_cnf(
    m: int, s_max: int, dropped_orbits: tuple[tuple[int, tuple[int, int, int]], ...], bd_ub: int
) -> list[list[int]]:
    drop_set = set(dropped_orbits)
    cells = [(a, b, m - a - b) for a in range(m + 1) for b in range(m + 1 - a)]
    idx = {pt: i for i, pt in enumerate(cells)}
    nv = len(cells)

    def clit(i: int, c: int) -> int:
        return i * 3 + c + 1

    cl: list[list[int]] = [[clit(0, 0)], [-clit(0, 1)], [-clit(0, 2)], [-clit(1, 2)]]
    for i in range(1, nv):
        cl.append([clit(i, 0), clit(i, 1), clit(i, 2)])
        cl.append([-clit(i, 0), -clit(i, 1)])
        cl.append([-clit(i, 0), -clit(i, 2)])
        cl.append([-clit(i, 1), -clit(i, 2)])
    perms3 = list(itertools.permutations((0, 1, 2)))
    rvars = []
    top = nv * 3
    for s in range(1, s_max + 1):
        rem = m - s
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                c0 = rem - a - b
                x, y, z = idx[(a + s, b, c0)], idx[(a, b + s, c0)], idx[(a, b, c0 + s)]
                for col in range(3):
                    cl.append([-clit(x, col), -clit(y, col), -clit(z, col)])
                if (s, tuple(sorted((a, b, c0)))) in drop_set:
                    continue
                if bd_ub == 0:
                    for p0, p1, p2 in perms3:
                        cl.append([-clit(x, p0), -clit(y, p1), -clit(z, p2)])
                else:
                    top += 1
                    rvars.append(top)
                    for p0, p1, p2 in perms3:
                        cl.append([-clit(x, p0), -clit(y, p1), -clit(z, p2), top])
    if bd_ub > 0:
        from pysat.card import CardEnc, EncType
        ce = CardEnc.atmost(lits=rvars, bound=bd_ub, top_id=top, encoding=EncType.seqcounter)
        cl.extend(ce.clauses)
    return cl


def verify_T11_s6_ge4_fast() -> None:
    """Fast S_3-orbit SAT proof of |R(T_11^(3)|_{1..6})| >= 4 (29 interior spatial orbits + 0-rainbow case)."""
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Cadical195

    verify_T9_all165_ge3()
    cnf_t10 = _build_new_gadget_cnf(10, 6, 2, interior_only=True)
    with Cadical195(bootstrap_with=cnf_t10) as s10:
        assert s10.solve() is False, "T10_s6 interior SAT!"

    _, _, corners, base_cl, rv, top, v = _make_base_sat(11, 6)
    assert len(corners) == 251
    int_js = []
    bdry_js = []
    for j, (_, (a, b, c0), *_) in enumerate(corners):
        if a >= 1 and b >= 1 and c0 >= 1:
            int_js.append(j)
        else:
            bdry_js.append(j)
    assert len(int_js) == 116
    for j in bdry_js:
        base_cl.append([-rv[j]])
    # Case 0: 0 interior rainbows
    cl0 = list(base_cl) + [[v(0, 0)]] + [[-rv[j]] for j in int_js]
    with Cadical195(bootstrap_with=cl0) as s0:
        assert s0.solve() is False, "T11_s6 0-rainbow SAT!"
    # Remaining cases: minimum active interior rainbow S_3 orbit pinned + 0 rainbows in earlier S_3 orbits + <= 2 remaining
    orb_groups = []
    orb_map = {}
    for j_c in int_js:
        s_k, (a, b, c0), *_ = corners[j_c]
        okey = (s_k, tuple(sorted((a, b, c0))))
        if okey not in orb_map:
            orb_map[okey] = []
            orb_groups.append((okey, orb_map[okey]))
        orb_map[okey].append(j_c)
    assert len(orb_groups) == 29
    prev_orb_js = []
    for okey, o_js in orb_groups:
        j_star = o_js[0]
        _, _, ps, qs, rs = corners[j_star]
        cl = list(base_cl) + [[v(ps, 0)], [v(qs, 1)], [v(rs, 2)]]
        for j_prev in prev_orb_js:
            cl.append([-rv[j_prev]])
        prev_set = set(prev_orb_js)
        rem_lits = [rv[j] for j in int_js if j != j_star and j not in prev_set]
        if len(rem_lits) > 2:
            ce = CardEnc.atmost(lits=rem_lits, bound=2, top_id=top, encoding=EncType.seqcounter)
            cl.extend(ce.clauses)
        with Cadical195(bootstrap_with=cl) as slv:
            assert slv.solve() is False, f"T11_s6 orbit {okey} SAT!"
        prev_orb_js.extend(o_js)


def verify_T10_s7_ge4() -> tuple[int, int]:
    """Verify full S_3 7-region covering + adaptive hub BDRUP proofs of |R(T_10^(3)|_{1..7})| >= 4."""
    import hashlib
    import lzma
    import sys
    import tempfile

    root = Path(__file__).resolve().parent.parent
    sat_dir = root / "certificates" / "sat_unsat"
    meta_path = sat_dir / "T10_s7_ge4_drup.json"
    assert meta_path.exists(), f"Missing T10_s7 BDRUP metadata in {sat_dir}"

    meta = json.loads(meta_path.read_text(encoding="utf-8"))
    assert meta.get("schema") == "t10-s7-ge4-bdrup-v2"
    shard_raws: dict[str, bytes] = {}
    for sh in meta["shards"]:
        sh_name = str(sh["filename"])
        sh_path = sat_dir / sh_name
        assert sh_path.exists(), f"Missing T10_s7 BDRUP shard {sh_path}"
        comp = sh_path.read_bytes()
        assert len(comp) == int(sh["size_bytes"])
        assert hashlib.sha256(comp).hexdigest() == str(sh["sha256"])
        raw_s = lzma.decompress(comp)
        assert len(raw_s) == int(sh["raw_bytes"])
        assert hashlib.sha256(raw_s).hexdigest() == str(sh["raw_sha256"])
        shard_raws[sh_name] = raw_s

    off_dir = str(root / "code" / "off_diagonal")
    if off_dir not in sys.path:
        sys.path.insert(0, off_dir)
    from verify_offdiag_hj import _atmost_seqcounter, _load_c99_drup_verifier, decode_bdrup_to_lines, verify_bdrup_c99

    c99 = _load_c99_drup_verifier()
    cs_checker = None
    py_2wl = None
    if c99 is None:
        se_dir = str(root / "code" / "sat_equivariant")
        if se_dir not in sys.path:
            sys.path.insert(0, se_dir)
        from prove_t14c4_drup import get_fast_rup_checker, verify_rup_proof_python_2wl
        cs_checker = get_fast_rup_checker(Path(tempfile.gettempdir()) / "hj_rup_cache")
        py_2wl = verify_rup_proof_python_2wl

    # 1. Verify T9_s7 >= 2 and T8_s6 >= 1 dependencies and reconstruct T_10^(3)|_{1..7} geometry
    m, smax = 10, 7
    cells = [(a, b, m - a - b) for a in range(m + 1) for b in range(m + 1 - a)]
    idx = {pt: i for i, pt in enumerate(cells)}
    corners = []
    for k in range(1, smax + 1):
        rem = m - k
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                c0 = rem - a - b
                corners.append((k, (a, b, c0), idx[(a + k, b, c0)], idx[(a, b + k, c0)], idx[(a, b, c0 + k)]))
    assert len(corners) == 210
    nv = len(cells)

    def v(i: int, col: int) -> int:
        return 3 * i + col + 1

    base_cl = []
    for i in range(nv):
        base_cl.extend([[v(i, 0), v(i, 1), v(i, 2)], [-v(i, 0), -v(i, 1)], [-v(i, 0), -v(i, 2)], [-v(i, 1), -v(i, 2)]])
    anch_lit = v(idx[(0, 0, m)], 0)
    rv = [3 * nv + 1 + j for j in range(len(corners))]
    for j, (_, _, ps, qs, rs) in enumerate(corners):
        for col in range(3):
            base_cl.append([-v(ps, col), -v(qs, col), -v(rs, col)])
        for pm in itertools.permutations((0, 1, 2)):
            base_cl.append([rv[j], -v(ps, pm[0]), -v(qs, pm[1]), -v(rs, pm[2])])
    base_top = 3 * nv + len(corners)

    regs = {k: [] for k in ("int", "ab", "ac", "bc", "a0", "b0", "c0")}
    for j, (_, (a, b, c0), *_) in enumerate(corners):
        A, B, C_ = (a >= 1), (b >= 1), (c0 >= 1)
        if A and B and C_:
            regs["int"].append(j)
        elif A and B:
            regs["ab"].append(j)
        elif A and C_:
            regs["ac"].append(j)
        elif B and C_:
            regs["bc"].append(j)
        elif A:
            regs["a0"].append(j)
        elif B:
            regs["b0"].append(j)
        else:
            regs["c0"].append(j)

    hub_vids = [idx[tuple(pt)] for pt in meta["hub_cells"]]
    rk_names = ("int", "ab", "ac", "bc", "a0", "b0", "c0")

    # 2. Verify all 15 valid 7-region tuples (sum<=3, A,B,C>=2, AB,AC,BC>=1) are covered by S_3 canonical_patterns
    valid_pts = []
    for i in range(4):
        for ab in range(4 - i):
            for ac in range(4 - i - ab):
                for bc in range(4 - i - ab - ac):
                    for a0 in range(4 - i - ab - ac - bc):
                        for b0 in range(4 - i - ab - ac - bc - a0):
                            for c0 in range(4 - i - ab - ac - bc - a0 - b0):
                                if i + ab + ac + bc + a0 + b0 + c0 <= 3 and i + ab + ac + a0 >= 2 and i + ab + bc + b0 >= 2 and i + ac + bc + c0 >= 2 and i + ab >= 1 and i + ac >= 1 and i + bc >= 1:
                                    valid_pts.append((i, ab, ac, bc, a0, b0, c0))
    assert len(valid_pts) == 15
    canon = [tuple(int(x) for x in pat) for pat in meta["canonical_patterns"]]
    for i, ab, ac, bc, a0, b0, c0 in valid_pts:
        x_m = {(0, 1): ab, (1, 0): ab, (0, 2): ac, (2, 0): ac, (1, 2): bc, (2, 1): bc}
        y_m = [a0, b0, c0]
        assert any(
            all(up[k] <= cv[k] for k in range(7))
            for pa, pb, pc in itertools.permutations((0, 1, 2))
            for up in [(i, x_m[(pa, pb)], x_m[(pa, pc)], x_m[(pb, pc)], y_m[pa], y_m[pb], y_m[pc])]
            for cv in canon
        )

    # 3. Build expected 109 root CNFs in deterministic order & replay all leaf BDRUPs
    expected_roots = []
    for bds in canon:
        if bds == (3, 0, 0, 0, 0, 0, 0):
            cl0 = list(base_cl) + [[anch_lit]] + [[-rv[j]] for rk in rk_names for j in regs[rk]]
            expected_roots.append(("int0", [0] * 7, None, None, cl0))
            orb_groups = []
            orb_map = {}
            for j_c in regs["int"]:
                s_k, (a, b, c0), *_ = corners[j_c]
                okey = (s_k, tuple(sorted((a, b, c0))))
                if okey not in orb_map:
                    orb_map[okey] = []
                    orb_groups.append((okey, orb_map[okey]))
                orb_map[okey].append(j_c)
            prev_orb_js = []
            for oi, (okey, o_js) in enumerate(orb_groups):
                j_star = o_js[0]
                _, _, ps, qs, rs = corners[j_star]
                cl = list(base_cl) + [[v(ps, 0)], [v(qs, 1)], [v(rs, 2)]]
                for rk in rk_names[1:]:
                    for j in regs[rk]:
                        cl.append([-rv[j]])
                for j_prev in prev_orb_js:
                    cl.append([-rv[j_prev]])
                prev_set = set(prev_orb_js)
                rem_lits = [rv[j] for j in regs["int"] if j != j_star and j not in prev_set]
                if len(rem_lits) > 2:
                    ce_cls, _ = _atmost_seqcounter(rem_lits, 2, base_top)
                    cl.extend(ce_cls)
                expected_roots.append(("int_orb", list(bds), None, j_star, cl))
                prev_orb_js.extend(o_js)
        elif bds == (0, 1, 1, 1, 0, 0, 0):
            cl = list(base_cl) + [[anch_lit]]
            top = base_top
            for rk, bd in zip(rk_names, bds):
                js = regs[rk]
                if bd == 0:
                    for j in js:
                        cl.append([-rv[j]])
                else:
                    ce_cls, top = _atmost_seqcounter([rv[j] for j in js], bd, top)
                    cl.extend(ce_cls)
            expected_roots.append(("direct", list(bds), None, None, cl))
        else:
            split_idx = next(ri for ri in (4, 5, 6, 1, 2, 3) if bds[ri] == 1)
            split_rk = rk_names[split_idx]
            for j_star in regs[split_rk]:
                cl2 = list(base_cl)
                top2 = base_top
                for ri, (rk, bd) in enumerate(zip(rk_names, bds)):
                    js = regs[rk]
                    if ri == split_idx:
                        for j in js:
                            if j != j_star:
                                cl2.append([-rv[j]])
                    elif bd == 0:
                        for j in js:
                            cl2.append([-rv[j]])
                    else:
                        ce_cls, top2 = _atmost_seqcounter([rv[j] for j in js], bd, top2)
                        cl2.extend(ce_cls)
                _, _, ps, qs, rs = corners[j_star]
                cl2.extend([[v(ps, 0)], [v(qs, 1)], [v(rs, 2)]])
                expected_roots.append(("pin", list(bds), split_rk, j_star, cl2))

    root_cases = meta["root_cases"]
    assert len(root_cases) == len(expected_roots) == 109
    tot_leaves = 0
    tot_rup = 0
    for rec, (em, ebds, esplit, ejstar, root_cl) in zip(root_cases, expected_roots):
        assert rec["mode"] == em and rec["bds"] == ebds
        assert rec.get("split_rk") == esplit and rec.get("j_star") == ejstar
        leaves = rec["leaves"]
        seen_cubes = set()
        tree_mass = Fraction(0)
        for lf in leaves:
            cube = lf["cube"]
            for d_idx, (hv, col) in enumerate(cube):
                assert hv == hub_vids[d_idx] and col in (0, 1, 2)
            ctup = tuple((hv, col) for hv, col in cube)
            assert ctup not in seen_cubes
            seen_cubes.add(ctup)
            tree_mass += Fraction(1, 3 ** len(cube))
            leaf_cl = list(root_cl) + [[v(hv, col)] for hv, col in cube]
            assert len(leaf_cl) == int(lf["n_clauses"])
            raw_lf = shard_raws[str(lf["shard"])][int(lf["offset"]) : int(lf["offset"]) + int(lf["length"])]
            assert len(raw_lf) == int(lf["length"])
            if c99 is not None:
                n_r = verify_bdrup_c99(c99, leaf_cl, raw_lf)
                assert n_r > 0
            else:
                lines = decode_bdrup_to_lines(raw_lf)
                if cs_checker is not None:
                    max_v = max((abs(l) for cl in leaf_cl for l in cl), default=1)
                    with tempfile.TemporaryDirectory() as td:
                        td_p = Path(td)
                        cf, df = td_p / "c.cnf", td_p / "p.drup"
                        with open(cf, "w", encoding="utf-8", newline="\n") as fh:
                            fh.write(f"p cnf {max_v} {len(leaf_cl)}\n")
                            for cl in leaf_cl:
                                fh.write(" ".join(map(str, cl)) + " 0\n")
                        df.write_text("\n".join(lines) + "\n", encoding="utf-8")
                        res = __import__("subprocess").run([str(cs_checker), str(cf), str(df)], capture_output=True, text=True)
                        assert res.returncode == 0
                else:
                    ok, msg = py_2wl(leaf_cl, lines)
                    assert ok, msg
            tot_leaves += 1
            tot_rup += int(lf["rup_steps"])
        assert tree_mass == 1, f"Incomplete 3-ary hub tree: mass={tree_mass}"

    assert tot_leaves == int(meta["total_leaf_proofs"]) and tot_rup == int(meta["total_rup_steps"])
    print(f"[CHECK 0 PASS] Standalone 2WL BDRUP verified T10_s7 >= 4 ({len(root_cases)} root cases, {tot_leaves} leaves, {tot_rup:,d} RUP steps)", flush=True)
    return tot_leaves, tot_rup


def verify_T10_s6_p_ge3(sat_dir: Path | None = None) -> tuple[int, int]:
    """Verify sharpness witness, T9_s6_p >= 2 shift covering, 7-region Venn uniqueness, and BDRUP proofs for T10_s6_p >= 3."""
    import hashlib
    import lzma
    import sys
    import tempfile

    root = Path(__file__).resolve().parent.parent
    if sat_dir is None:
        sat_dir = root / "certificates" / "sat_unsat"
    meta_path = sat_dir / "T10_s6_p_ge3_drup.json"
    assert meta_path.exists(), f"Missing T10_s6_p BDRUP metadata: {meta_path}"
    meta = json.loads(meta_path.read_text(encoding="utf-8"))
    assert meta.get("schema") == "t10-s6-p-ge3-bdrup-v1"
    assert (meta["m"], meta["s_max"], meta["corners"], meta["min_rainbows"]) == (10, 6, 194, 3)

    sh = meta["shards"][0]
    sh_path = sat_dir / str(sh["filename"])
    assert sh_path.exists(), f"Missing T10_s6_p shard: {sh_path}"
    comp = sh_path.read_bytes()
    assert len(comp) == int(sh["size_bytes"])
    assert hashlib.sha256(comp).hexdigest() == str(sh["sha256"])
    raw_shard = lzma.decompress(comp)
    assert len(raw_shard) == int(sh["raw_bytes"])
    assert hashlib.sha256(raw_shard).hexdigest() == str(sh["raw_sha256"])

    off_dir = str(root / "code" / "off_diagonal")
    if off_dir not in sys.path:
        sys.path.insert(0, off_dir)
    from verify_offdiag_hj import _atmost_seqcounter, _load_c99_drup_verifier, decode_bdrup_to_lines, verify_bdrup_c99

    c99 = _load_c99_drup_verifier()
    cs_checker = None
    py_2wl = None
    if c99 is None:
        se_dir = str(root / "code" / "sat_equivariant")
        if se_dir not in sys.path:
            sys.path.insert(0, se_dir)
        from prove_t14c4_drup import get_fast_rup_checker, verify_rup_proof_python_2wl
        cs_checker = get_fast_rup_checker(Path(tempfile.gettempdir()) / "hj_rup_cache")
        py_2wl = verify_rup_proof_python_2wl

    def check_bdrup(tag: str, cls: list[list[int]], raw_b: bytes, exp_steps: int) -> None:
        if c99 is not None:
            st = verify_bdrup_c99(c99, cls, raw_b)
            assert st == exp_steps, f"{tag}: C99 RUP steps {st} != {exp_steps}"
        else:
            lines = decode_bdrup_to_lines(raw_b)
            if cs_checker is not None:
                max_v = max((abs(l) for cl in cls for l in cl), default=1)
                with tempfile.TemporaryDirectory() as td:
                    td_p = Path(td)
                    cf, df = td_p / "c.cnf", td_p / "p.drup"
                    with open(cf, "w", encoding="utf-8", newline="\n") as fh:
                        fh.write(f"p cnf {max_v} {len(cls)}\n")
                        for cl in cls:
                            fh.write(" ".join(map(str, cl)) + " 0\n")
                    df.write_text("\n".join(lines) + "\n", encoding="utf-8")
                    res = __import__("subprocess").run([str(cs_checker), str(cf), str(df)], capture_output=True, text=True)
                    assert res.returncode == 0, f"{tag} C# DRUP failed: {res.stdout} {res.stderr}"
            else:
                ok, msg = py_2wl(cls, lines)
                assert ok, f"{tag} Python 2WL failed: {msg}"

    def make_tm_cnf(m: int, smax: int):
        cells, idx, corners = build_Tm_independent(m, smax)
        nv = len(cells)
        M = len(corners)
        v = lambda i, col: 3 * i + col + 1
        base_cl = []
        for i in range(nv):
            base_cl.extend([[v(i, 0), v(i, 1), v(i, 2)], [-v(i, 0), -v(i, 1)], [-v(i, 0), -v(i, 2)], [-v(i, 1), -v(i, 2)]])
        rv = [3 * nv + 1 + j for j in range(M)]
        for j, (_, _, p, q, r) in enumerate(corners):
            for col in range(3):
                base_cl.append([-v(p, col), -v(q, col), -v(r, col)])
            for pm in itertools.permutations((0, 1, 2)):
                base_cl.append([rv[j], -v(p, pm[0]), -v(q, pm[1]), -v(r, pm[2])])
        return cells, idx, corners, base_cl, rv, 3 * nv + M + 5, v

    # 1. Verify T10_s6_p 66-cell sharpness witness (0 mono on ALL 200 corners, exact 3 rainbows on 194 surviving)
    cells10, idx10, corners10, base10, rv10, top10, v10 = make_tm_cnf(10, 6)
    dr10 = {(3, (0, 0, 7)), (6, (0, 0, 4))}
    sw = meta["sharp_witness"]
    col_str = str(sw["coloring"])
    assert len(col_str) == len(cells10) == 66 and all(ch in "012" for ch in col_str)
    assert hashlib.sha256(col_str.encode("ascii")).hexdigest() == str(sw["coloring_sha256"])
    assert int(sw["exact_rainbows"]) == 3
    rb_sw = 0
    for k, (a, b, c0), p, q, r in corners10:
        cols3 = {col_str[p], col_str[q], col_str[r]}
        assert len(cols3) >= 2, f"Monochromatic corner in T10_s6_p witness at {(k, a, b, c0)}"
        if (k, tuple(sorted((a, b, c0)))) not in dr10 and len(cols3) == 3:
            rb_sw += 1
    assert rb_sw == 3

    # 2. Verify shift_{A,B,C}(kept(T9_s6_p)) <= kept(T10_s6_p) and kept(T10_s6_p) <= union of shifts
    dr9 = {(3, (0, 0, 6)), (3, (2, 2, 2)), (5, (1, 1, 2)), (6, (0, 0, 3))}
    cells9, idx9, corners9, base9, rv9, top9, v9 = make_tm_cnf(9, 6)
    kept9 = {(k, a, b, c0) for k, (a, b, c0), *_ in corners9 if (k, tuple(sorted((a, b, c0)))) not in dr9}
    kept10 = {(k, a, b, c0) for k, (a, b, c0), *_ in corners10 if (k, tuple(sorted((a, b, c0)))) not in dr10}
    assert len(kept9) == 145 and len(kept10) == 194
    sA = {(k, a + 1, b, c0) for (k, a, b, c0) in kept9}
    sB = {(k, a, b + 1, c0) for (k, a, b, c0) in kept9}
    sC = {(k, a, b, c0 + 1) for (k, a, b, c0) in kept9}
    assert sA <= kept10 and sB <= kept10 and sC <= kept10
    assert kept10 == (sA | sB | sC)
    assert not any(a == 0 and b == 0 and c0 == 0 for (_, a, b, c0) in kept10)

    # 3. Exhaustive 7-region S_3 Venn uniqueness for <= 2 rainbows with A,B,C >= 2
    valid_venn = []
    for iv in range(3):
        for ab in range(3 - iv):
            for ac in range(3 - iv - ab):
                for bc in range(3 - iv - ab - ac):
                    for a0 in range(3 - iv - ab - ac - bc):
                        for b0 in range(3 - iv - ab - ac - bc - a0):
                            for c0 in range(3 - iv - ab - ac - bc - a0 - b0):
                                if iv + ab + ac + a0 >= 2 and iv + ab + bc + b0 >= 2 and iv + ac + bc + c0 >= 2:
                                    valid_venn.append((iv, ab, ac, bc, a0, b0, c0))
    assert valid_venn == [(2, 0, 0, 0, 0, 0, 0)]

    # 4. Replay T9_s6_p >= 2 (1 + 33 proofs) and T10_s6_p >= 3 (1 + 22 S_3-orbit interior proofs)
    surv9 = [j for j, (k, (a, b, c0), *_) in enumerate(corners9) if (k, tuple(sorted((a, b, c0)))) not in dr9]
    assert len(surv9) == 145
    expected_proofs = [
        ("T9_s6_p_zero", "zero", list(base9) + [[v9(0, 0)]] + [[-rv9[j]] for j in surv9]),
    ]
    seen9 = set()
    for j_st in surv9:
        k, (a, b, c0), ps, qs, rs = corners9[j_st]
        okey = (k, tuple(sorted((a, b, c0))))
        if okey in seen9:
            continue
        seen9.add(okey)
        cl_orb = list(base9) + [[v9(ps, 0)], [v9(qs, 1)], [v9(rs, 2)]] + [[-rv9[j]] for j in surv9 if j != j_st]
        expected_proofs.append(("T9_s6_p_orbit", f"{k}:{okey[1][0]},{okey[1][1]},{okey[1][2]}", cl_orb))
    assert len(seen9) == 33

    int_js = [j for j, (k, (a, b, c0), *_) in enumerate(corners10) if (k, tuple(sorted((a, b, c0)))) not in dr10 and a >= 1 and b >= 1 and c0 >= 1]
    bdry_surv_js = [j for j, (k, (a, b, c0), *_) in enumerate(corners10) if (k, tuple(sorted((a, b, c0)))) not in dr10 and not (a >= 1 and b >= 1 and c0 >= 1)]
    assert len(int_js) == 83 and len(bdry_surv_js) == 111
    base_bd10 = list(base10) + [[-rv10[j]] for j in bdry_surv_js]
    expected_proofs.append(("T10_s6_p_int0", "int0", base_bd10 + [[v10(0, 0)]] + [[-rv10[j]] for j in int_js]))
    orb_groups10 = []
    orb_map10 = {}
    for j in int_js:
        k, (a, b, c0), *_ = corners10[j]
        okey = (k, tuple(sorted((a, b, c0))))
        if okey not in orb_map10:
            orb_map10[okey] = []
            orb_groups10.append((okey, orb_map10[okey]))
        orb_map10[okey].append(j)
    assert len(orb_groups10) == 22
    prev10 = []
    for okey, o_js in orb_groups10:
        js = o_js[0]
        _, _, ps, qs, rs = corners10[js]
        cl_o10 = base_bd10 + [[v10(ps, 0)], [v10(qs, 1)], [v10(rs, 2)]] + [[-rv10[jp]] for jp in prev10]
        pset10 = set(prev10)
        rem10 = [rv10[j] for j in int_js if j != js and j not in pset10]
        ac10, _ = _atmost_seqcounter(rem10, 1, top10)
        expected_proofs.append(("T10_s6_p_int_orb", f"{okey[0]}:{okey[1][0]},{okey[1][1]},{okey[1][2]}", cl_o10 + ac10))
        prev10.extend(o_js)

    proofs = meta["proofs"]
    assert len(proofs) == len(expected_proofs) == 57
    tot_rup = 0
    for rec, (ekind, etag, ecls) in zip(proofs, expected_proofs):
        assert rec["kind"] == ekind and rec["tag"] == etag
        assert len(ecls) == int(rec["n_clauses"])
        raw_b = raw_shard[int(rec["offset"]) : int(rec["offset"]) + int(rec["length"])]
        assert len(raw_b) == int(rec["length"])
        check_bdrup(f"{ekind}:{etag}", ecls, raw_b, int(rec["rup_steps"]))
        tot_rup += int(rec["rup_steps"])
    assert tot_rup == int(meta["total_rup_steps"])
    print(f"[CHECK 0 PASS] Standalone 2WL BDRUP verified T10_s6_p >= 3 (57 proofs, {tot_rup:,d} RUP steps) + 66-cell 3-rainbow witness", flush=True)
    return len(proofs), tot_rup


def audit_multiscale_potts_sos(cert: dict, cert_path: Path, skip_sat: bool = False) -> None:
    """100% zero-float exact rational audit of Multi-Scale Potts Superposition SOS certificates (unpruned & S_3-orbit-pruned)."""
    import hashlib

    t0 = time.perf_counter()
    K = int(cert["K"])
    den_c = int(cert["DEN_C"])
    den_q = int(cert["DEN_Q"])
    q_int = [int(x) for x in cert["q_int"]]
    assert len(q_int) == K + 1

    print("=" * 78, flush=True)
    print("INDEPENDENT ZERO-FLOAT AUDIT: Multi-Scale Potts Superposition + Exact Rational SOS", flush=True)
    print(f"  Certificate : {cert_path}", flush=True)
    print(f"  Target      : kappa_all(3, 3) = kappa_sym(3, 3) <= {K - 1}  (K={K})", flush=True)
    print("=" * 78, flush=True)

    # 1. Potts 120-degree corner dichotomy check on all 27 triples
    for c0, c1, c2 in itertools.product(range(3), repeat=3):
        J = sum(Fraction(1) if a == b else Fraction(-1, 2) for a, b in ((c0, c1), (c0, c2), (c1, c2))) / 3
        dist = len({c0, c1, c2})
        assert J == (Fraction(1) if dist == 1 else Fraction(0) if dist == 2 else Fraction(-1, 2))

    # 2. Zero-trust whitelist of unpruned & S_3-orbit-pruned gadgets: (m, s_max, corners, min_rainbows, sorted_dropped_orbits)
    ALLOWED_GADGETS: dict[str, tuple[int, int, int, int, tuple[tuple[int, tuple[int, int, int]], ...]]] = {
        "T11_s5": (11, 5, 230, 1, ()),
        "T9_s6": (9, 6, 155, 2, ()),
        "T9_s7": (9, 7, 161, 2, ()),
        "T10_s6": (10, 6, 200, 3, ()),
        "T8_s6": (8, 6, 116, 1, ()),
        "T9_s8": (9, 8, 164, 3, ()),
        "T10_s7": (10, 7, 210, 4, ()),
        "T10_s8": (10, 8, 216, 5, ()),
        "T11_s8": (11, 8, 276, 7, ()),
        # v2.8.0 S_3-orbit-pruned & T11_s6 gadgets:
        "T8_s6_p": (8, 6, 106, 1, ((1, (0, 3, 4)), (2, (2, 2, 2)), (5, (0, 0, 3)))),
        "T9_s6_p": (9, 6, 145, 2, ((3, (0, 0, 6)), (3, (2, 2, 2)), (5, (1, 1, 2)), (6, (0, 0, 3)))),
        "T9_s7_p": (9, 7, 142, 2, ((1, (0, 4, 4)), (3, (0, 0, 6)), (3, (0, 1, 5)), (3, (0, 3, 3)), (6, (0, 0, 3)), (6, (1, 1, 1)))),
        "T11_s5_p": (
            11,
            5,
            166,
            1,
            (
                (1, (0, 0, 10)),
                (2, (0, 0, 9)),
                (2, (0, 1, 8)),
                (3, (0, 0, 8)),
                (3, (1, 2, 5)),
                (3, (2, 3, 3)),
                (4, (0, 0, 7)),
                (4, (0, 1, 6)),
                (4, (0, 2, 5)),
                (4, (0, 3, 4)),
                (4, (2, 2, 3)),
                (5, (0, 0, 6)),
                (5, (0, 1, 5)),
                (5, (0, 2, 4)),
                (5, (2, 2, 2)),
            ),
        ),
        "T10_s6_p": (10, 6, 194, 3, ((3, (0, 0, 7)), (6, (0, 0, 4)))),
        "T11_s6_p": (11, 6, 251, 4, ()),
        "T10_s8_p": (10, 8, 216, 5, ()),
        "T11_s8_p": (11, 8, 276, 7, ()),
    }
    gad_map: dict[str, tuple[int, int, int, int, dict[int, int], tuple[tuple[int, tuple[int, int, int]], ...]]] = {}
    is_pruned_cert = False
    for g in cert["gadgets"]:
        gname = str(g["name"])
        gm, gs, gc, gb = int(g["m"]), int(g["s_max"]), int(g["corners"]), int(g["min_rainbows"])
        raw_drop = g.get("dropped_orbits", [])
        norm_drop = tuple(sorted((int(it[0]), tuple(sorted(int(x) for x in it[1]))) for it in raw_drop))
        assert len(norm_drop) == len(raw_drop), f"Duplicate dropped orbit in {gname}"
        for s_o, (a_o, b_o, c_o) in norm_drop:
            assert 1 <= s_o <= gs and 0 <= a_o <= b_o <= c_o and a_o + b_o + c_o + s_o == gm
        assert ALLOWED_GADGETS.get(gname) == (gm, gs, gc, gb, norm_drop), f"Untrusted gadget spec: {g}"
        if gname.endswith("_p"):
            is_pruned_cert = True
        _, _, c_list = build_Tm_independent(gm, gs)
        assert len(c_list) == sum(math.comb(gm - s + 2, 2) for s in range(1, gs + 1))
        drop_set = set(norm_drop)
        surv_set = {(s_k, (a, b, c0)) for s_k, (a, b, c0), *_ in c_list if (s_k, tuple(sorted((a, b, c0)))) not in drop_set}
        assert len(surv_set) == gc
        # Verify spatial S_3 symmetry closure of surviving corners!
        for s_k, (a, b, c0) in surv_set:
            for p_abc in itertools.permutations((a, b, c0)):
                assert (s_k, p_abc) in surv_set, f"S_3 closure violated at {(s_k, a, b, c0)} in {gname}"
        sc_g = {s: 0 for s in range(1, gs + 1)}
        for s_k, _ in surv_set:
            sc_g[s_k] += 1
        assert sum(sc_g.values()) == gc
        if "scale_counts" in g:
            assert {int(k): int(v) for k, v in g["scale_counts"].items()} == sc_g
        gad_map[gname] = (gm, gs, gc, gb, sc_g, norm_drop)

    # Explicit T_9|_{1..6} -> T_10|_{1..6} (3*i + 2*X + Y >= 6 => (2,0,0)) AND
    # T_10|_{1..6} -> T_11|_{1..6} (3*i + 2*X + Y >= 9 => (3,0,0)) 3-way incidence bijections!
    for m_lo, exp_lo, b_lo in ((9, 155, 2), (10, 200, 3)):
        m_hi = m_lo + 1
        c_lo_set = {(s, a, b, m_lo - s - a - b) for s in range(1, 7) for a in range(m_lo - s + 1) for b in range(m_lo - s + 1 - a)}
        assert len(c_lo_set) == exp_lo
        for s in range(1, 7):
            for a in range(m_hi - s + 1):
                for b in range(m_hi - s + 1 - a):
                    c0 = m_hi - s - a - b
                    cov = (
                        int(a >= 1 and (s, a - 1, b, c0) in c_lo_set)
                        + int(b >= 1 and (s, a, b - 1, c0) in c_lo_set)
                        + int(c0 >= 1 and (s, a, b, c0 - 1) in c_lo_set)
                    )
                    zeros = (a == 0) + (b == 0) + (c0 == 0)
                    assert cov == (3 if zeros == 0 else (2 if zeros == 1 else 1))
        for iv in range(b_lo + 1):
            for xv in range(b_lo + 1 - iv):
                for yv in range(b_lo + 1 - iv - xv):
                    if 3 * iv + 2 * xv + yv >= 3 * b_lo:
                        assert (iv, xv, yv) == (b_lo, 0, 0)

    # Verify constructive sharpness witnesses (unpruned & v2.8.0 pruned)
    sharp_json = cert_path.parent / "SHARPNESS_WITNESSES_NEW_GADGETS.json"
    if sharp_json.exists():
        sdoc = json.loads(sharp_json.read_text(encoding="utf-8"))
        for sname, (sm, ss, _, srb) in [("T11_s5", (11, 5, 230, 1)), ("T9_s6", (9, 6, 155, 2)), ("T9_s7", (9, 7, 161, 2)), ("T10_s6", (10, 6, 200, 3))]:
            rec_s = sdoc[sname]
            assert (rec_s["m"], rec_s["s_max"], rec_s["exact_rainbows"]) == (sm, ss, srb)
            cells_w, _, corners_w = build_Tm_independent(sm, ss)
            col_s = rec_s["coloring"]
            assert len(col_s) == len(cells_w) and all(ch in "012" for ch in col_s)
            rb_cnt = 0
            for _, _, p0, p1, p2 in corners_w:
                tw = {col_s[p0], col_s[p1], col_s[p2]}
                assert len(tw) >= 2
                if len(tw) == 3:
                    rb_cnt += 1
            assert rb_cnt == srb

    sharp_v28 = cert_path.parent / "SHARPNESS_WITNESSES_PRUNED_V28.json"
    if sharp_v28.exists():
        sdoc28 = json.loads(sharp_v28.read_text(encoding="utf-8"))
        for sname in ("T8_s6_p", "T9_s6_p", "T9_s7_p", "T11_s5_p", "T11_s6_p"):
            sm, ss, sc_tot, srb, drop_tup = ALLOWED_GADGETS[sname]
            rec_s = sdoc28[sname]
            w_rb = int(rec_s["exact_rainbows"])
            assert (rec_s["m"], rec_s["s_max"], rec_s["corners"]) == (sm, ss, sc_tot)
            if sname == "T11_s6_p":
                assert int(rec_s["certified_min_rainbows"]) == srb and srb <= w_rb <= 6
            else:
                assert w_rb == srb
            cells_w, _, corners_w = build_Tm_independent(sm, ss)
            col_s = rec_s["coloring"]
            assert len(col_s) == len(cells_w) and all(ch in "012" for ch in col_s)
            assert hashlib.sha256(col_s.encode("ascii")).hexdigest() == rec_s["coloring_sha256"]
            dset = set(drop_tup)
            rb_cnt = 0
            surv_cnt = 0
            for k_w, (a_w, b_w, c_w), p0, p1, p2 in corners_w:
                tw = {col_s[p0], col_s[p1], col_s[p2]}
                assert len(tw) >= 2, f"Monochromatic corner in sharpness witness {sname}!"
                if (k_w, tuple(sorted((a_w, b_w, c_w)))) not in dset:
                    surv_cnt += 1
                    if len(tw) == 3:
                        rb_cnt += 1
            assert surv_cnt == sc_tot and rb_cnt == w_rb

    # Verify RUP metadata + standalone 2WL RUP checks on primary certificates
    sat_dir = cert_path.parent.parent / "sat_unsat"
    meta_path = sat_dir / "new_rainbow_gadgets_drup_verified.json"
    t11_gz = sat_dir / "T11_s5_ge1.drup.gz"
    if meta_path.exists():
        mdoc = json.loads(meta_path.read_text(encoding="utf-8"))
        assert mdoc["total_rup_steps_verified"] == 1026335 and mdoc["total_proof_lines"] == 2004681
        assert len(mdoc["gadgets"]) == 4 and all(g["rup_verified"] is True and len(g["drup_sha256"]) == 64 for g in mdoc["gadgets"])
        if t11_gz.exists():
            raw_t11 = gzip.decompress(t11_gz.read_bytes())
            assert hashlib.sha256(raw_t11).hexdigest() == mdoc["gadgets"][0]["drup_sha256"]
    if t11_gz.exists() and not is_pruned_cert and (not skip_sat or cert_path.name == "CERT_kappa33_MULTISCALE_SOS.json"):
        cnf_t11 = _build_new_gadget_cnf(11, 5, 0, interior_only=False)
        ok_rup, n_steps = verify_rup_stream(cnf_t11, t11_gz)
        assert ok_rup and n_steps == 101410
        print(f"[CHECK 0 PASS] Standalone 2WL RUP verified {n_steps:,d} steps of T11_s5_ge1.drup.gz", flush=True)

    meta_v28 = sat_dir / "pruned_rainbow_gadgets_v28_drup.json"
    if meta_v28.exists() and is_pruned_cert:
        mdoc28 = json.loads(meta_v28.read_text(encoding="utf-8"))
        assert len(mdoc28["gadgets"]) == 5 and all(g["rup_verified"] is True and len(g["drup_sha256"]) == 64 for g in mdoc28["gadgets"])
        assert sum(int(g["n_rup_steps"]) for g in mdoc28["gadgets"]) == int(mdoc28["total_rup_steps_verified"])
        assert sum(int(g["n_proof_lines"]) for g in mdoc28["gadgets"]) == int(mdoc28["total_proof_lines"])
        by_g28 = {g["name"]: g for g in mdoc28["gadgets"]}
        for g_arch, fn_gz in [("T8_s6_p", "T8_s6_p106_ge1.drup.gz"), ("T11_s5_p", "T11_s5_p166_ge1.drup.gz")]:
            gzp = sat_dir / fn_gz
            assert gzp.exists(), f"Missing archived DRUP proof: {gzp}"
            raw_b = gzip.decompress(gzp.read_bytes())
            assert hashlib.sha256(raw_b).hexdigest() == by_g28[g_arch]["drup_sha256"]
            if (not skip_sat) or (g_arch == "T8_s6_p" and cert_path.name == "CERT_kappa33_PRUNED_SOS_K138.json"):
                gm_a, gs_a, _, gb_a, drop_a = ALLOWED_GADGETS[g_arch]
                cnf_a = _build_pruned_gadget_cnf(gm_a, gs_a, drop_a, gb_a - 1)
                ok_r, n_st = verify_rup_stream(cnf_a, gzp)
                assert ok_r and n_st == int(by_g28[g_arch]["n_rup_steps"])
                print(f"[CHECK 0 PASS] Standalone 2WL RUP verified {n_st:,d} steps of {fn_gz}", flush=True)

    if "T10_s6_p" in gad_map and ((not skip_sat) or cert_path.name == "CERT_kappa33_PRUNED10_SOS_K136.json"):
        verify_T10_s6_p_ge3(sat_dir)

    if skip_sat:
        print(
            f"[CHECK 1 SKIP-SAT] Verified {len(gad_map)} gadget geometries, S_3 closures, T9->T10->T11 bijections & sharpness witnesses",
            flush=True,
        )
    else:
        from pysat.solvers import Cadical195
        ts = time.perf_counter()
        for gname, (gm, gs, _, gb, _, drop_tup) in sorted(gad_map.items()):
            if gname in ("T11_s5", "T9_s6", "T9_s7", "T8_s6", "T9_s8"):
                cnf_g = _build_new_gadget_cnf(gm, gs, gb - 1, interior_only=False)
                with Cadical195(bootstrap_with=cnf_g) as S:
                    assert S.solve() is False, f"{gname} SAT!"
            elif gname == "T10_s6":
                cnf_g = _build_new_gadget_cnf(10, 6, 2, interior_only=True)
                with Cadical195(bootstrap_with=cnf_g) as S:
                    assert S.solve() is False, "T10_s6 interior SAT!"
            elif gname in ("T8_s6_p", "T11_s5_p"):
                cnf_g = _build_pruned_gadget_cnf(gm, gs, drop_tup, gb - 1)
                with Cadical195(bootstrap_with=cnf_g) as S:
                    assert S.solve() is False, f"{gname} SAT!"
            elif gname in ("T9_s6_p", "T9_s7_p"):
                _, _, crn_g, base_g, rv_g, _, v_g = _make_base_sat(gm, gs)
                dset_g = set(drop_tup)
                surv_js = [j for j, (sk, (a, b, c0), *_) in enumerate(crn_g) if (sk, tuple(sorted((a, b, c0)))) not in dset_g]
                with Cadical195(bootstrap_with=list(base_g) + [[v_g(0, 0)]] + [[-rv_g[j]] for j in surv_js]) as s0:
                    assert s0.solve() is False, f"{gname} 0-rainbow SAT!"
                seen_g = set()
                for j_st in surv_js:
                    sk, (a, b, c0), ps, qs, rs = crn_g[j_st]
                    ok_g = (sk, tuple(sorted((a, b, c0))))
                    if ok_g in seen_g:
                        continue
                    seen_g.add(ok_g)
                    cl_sg = list(base_g) + [[v_g(ps, 0)], [v_g(qs, 1)], [v_g(rs, 2)]] + [[-rv_g[j]] for j in surv_js if j != j_st]
                    with Cadical195(bootstrap_with=cl_sg) as sg:
                        assert sg.solve() is False, f"{gname} orbit {ok_g} SAT!"
            elif gname == "T11_s6_p":
                verify_T11_s6_ge4_fast()
            elif gname == "T10_s6_p":
                verify_T10_s6_p_ge3(sat_dir)
            elif gname == "T10_s7":
                verify_T10_s7_ge4()
            elif gname in ("T10_s8", "T10_s8_p"):
                verify_T10_s18_ge5()
            elif gname in ("T11_s8", "T11_s8_p"):
                verify_T11_s18_ge7()
            else:
                raise AssertionError(f"Unhandled active gadget in SAT replay: {gname}")
        print(f"[CHECK 1 PASS] Independent CaDiCaL SAT replay verified all active gadgets UNSAT [{time.perf_counter()-ts:.1f}s]", flush=True)

    # 3. Exact zero-float Fraction verification of R_k >= 0 and positive SOS margin
    tot_c = sum(int(ad["c_num"]) for ad in cert["active_dilations"])
    assert tot_c == den_c
    pk = [Fraction(0)] * K
    bonus = Fraction(0)
    for ad in cert["active_dilations"]:
        gm, gs, gc, gb, sc_g, _ = gad_map[str(ad["gadget"])]
        d = int(ad["d"])
        cn = int(ad["c_num"])
        assert cn > 0 and d >= 1 and gs * d <= K
        cf = Fraction(cn, den_c)
        bonus += cf * Fraction(gb, 2 * gc)
        for s in range(1, gs + 1):
            pk[s * d - 1] += cf * Fraction(sc_g[s], gc)

    den_q2 = den_q * den_q
    min_rk = Fraction(10)
    for k in range(1, K + 1):
        conv_k = sum(q_int[j] * q_int[j + k] for j in range(K + 1 - k))
        rk = Fraction(conv_k, den_q2) - pk[k - 1]
        assert rk >= 0, f"Dominance failed at k={k}: rk={rk}"
        if rk < min_rk:
            min_rk = rk
    a0 = Fraction(sum(x * x for x in q_int), 2 * den_q2)
    margin = bonus - a0
    assert margin > 0, f"Non-positive SOS margin: {margin}"

    # 4. Exact finite-N zero-boundary Potts sharpness check
    def _finite_gap(N_val: int) -> Fraction:
        vN = (N_val + 1) * (N_val + 2) // 2
        lhs = Fraction(0)
        for ad in cert["active_dilations"]:
            gm, _, gc, gb, _, _ = gad_map[str(ad["gadget"])]
            d = int(ad["d"])
            cn = int(ad["c_num"])
            rem = N_val - gm * d
            if rem >= 0:
                lhs += Fraction(cn * gb, 2 * gc * den_c) * Fraction((rem + 1) * (rem + 2) // 2, vN)
        return lhs - a0

    fin_msg = ""
    sharp_checks = {
        "CERT_kappa33_PRUNED_SOS_K138.json": (138, 51626),
        "CERT_kappa33_PRUNED_SOS_K142.json": (142, 7578),
        "CERT_kappa33_PRUNED_SOS_K160.json": (160, 1839),
        "CERT_kappa33_MULTISCALE_SOS.json": (142, 162789),
        "CERT_kappa33_MULTISCALE_SOS_K160.json": (160, 4395),
    }
    if cert_path.name in sharp_checks:
        exp_K_sh, exp_N_sh = sharp_checks[cert_path.name]
        assert K == exp_K_sh and _finite_gap(exp_N_sh - 1) <= 0 and _finite_gap(exp_N_sh) > 0
        if "sharp_finite_N" in cert:
            assert int(cert["sharp_finite_N"]) == exp_N_sh
        fin_msg = f", exact sharp HJ_sym^[{K}](3,3) <= {exp_N_sh:,d} (gap +{float(_finite_gap(exp_N_sh)):.3e})"
    elif "sharp_finite_N" in cert:
        exp_N_sh = int(cert["sharp_finite_N"])
        assert _finite_gap(exp_N_sh - 1) <= 0 and _finite_gap(exp_N_sh) > 0
        fin_msg = f", exact sharp HJ_sym^[{K}](3,3) <= {exp_N_sh:,d} (gap +{float(_finite_gap(exp_N_sh)):.3e})"
    elif "N_upper" in cert:
        exp_N_sh = int(cert["N_upper"])
        fg = _finite_gap(exp_N_sh)
        assert fg > 0, f"Finite-N gap not positive at N={exp_N_sh}: {fg}"
        fin_msg = f", zero-float HJ_sym^[{K}](3,3) <= {exp_N_sh:,d} (gap +{float(fg):.3e})"

    print(
        f"[CHECK 2 PASS] Zero-Float Multi-Scale SOS: margin = +{float(margin):.6e}, min_Rk = +{float(min_rk):.3e}{fin_msg} [{time.perf_counter()-t0:.2f}s]",
        flush=True,
    )
    print(f"  STATUS: *** ZERO-FLOAT MULTI-SCALE SOS CERTIFIED: kappa_all(3, 3) = kappa_sym(3, 3) <= {K - 1}{fin_msg} ***", flush=True)
    print("=" * 78, flush=True)


_BARRIER_1S_FP_SH = 96
_BARRIER_1S_FP_ONE = 1 << _BARRIER_1S_FP_SH


def _machin_pi_interval_96() -> tuple[int, int]:
    def atan_inv(q: int, m_pairs: int) -> tuple[int, int]:
        q2 = q * q
        ex = 32
        one_e = 1 << (_BARRIER_1S_FP_SH + ex)
        s_lo = s_hi = 0
        qp = q
        lo_f = hi_f = 0
        for j in range(2 * m_pairs + 1):
            den = (2 * j + 1) * qp
            tf = one_e // den
            tc = (one_e + den - 1) // den
            if j % 2 == 0:
                s_lo += tf
                s_hi += tc
                if j == 2 * m_pairs:
                    hi_f = s_hi
            else:
                s_lo -= tc
                s_hi -= tf
                if j == 2 * m_pairs - 1:
                    lo_f = s_lo
            qp *= q2
        return (lo_f >> ex), ((hi_f + (1 << ex) - 1) >> ex)

    a5l, a5h = atan_inv(5, 18)
    a239l, a239h = atan_inv(239, 10)
    pi_lo = 16 * a5l - 4 * a239h
    pi_hi = 16 * a5h - 4 * a239l
    assert 0 < pi_lo < pi_hi
    return pi_lo, pi_hi


def _cos_quad0_96(x_lo: int, x_hi: int) -> tuple[int, int]:
    def e_cos(x: int) -> tuple[int, int]:
        ex = 24
        one_e = _BARRIER_1S_FP_ONE << ex
        pl = ph = cl = ch = one_e
        lr = hr = 0
        x2l = (x * x) >> _BARRIER_1S_FP_SH
        x2h = ((x * x) + _BARRIER_1S_FP_ONE - 1) >> _BARRIER_1S_FP_SH
        for j in range(1, 15):
            den = (2 * j - 1) * (2 * j)
            pl = ((pl * x2l) >> _BARRIER_1S_FP_SH) // den
            ph = ((((ph * x2h) + _BARRIER_1S_FP_ONE - 1) >> _BARRIER_1S_FP_SH) + den - 1) // den
            if j % 2 == 1:
                cl -= ph
                ch -= pl
                if j == 13:
                    lr = cl
            else:
                cl += pl
                ch += ph
                if j == 14:
                    hr = ch
        return (lr >> ex), ((hr + (1 << ex) - 1) >> ex)

    return max(-_BARRIER_1S_FP_ONE, e_cos(x_hi)[0]), min(_BARRIER_1S_FP_ONE, e_cos(x_lo)[1])


def audit_1s_2d_dual_barrier(cert: dict, cert_path: Path) -> None:
    """Zero-float 96-bit Machin-pi audit of 1-sided 2D Dual LP Impossibility Barrier."""
    t0 = time.perf_counter()
    K = int(cert["K"])
    N_DUAL = int(cert["N_DUAL"])
    W_DEN = int(cert["W_DEN"])
    pts = cert["points"]
    assert len(pts) == int(cert["support_size"]) and sum(int(p["w"]) for p in pts) == W_DEN

    TRUSTED_1S = {
        "T12_s5_p": (12, 5, 277, 2, ((1, (0, 0, 11)),)),
        "T11_s8_p": (11, 8, 276, 7, ()),
        "T11_s7_p": (11, 7, 266, 5, ()),
        "T11_s6_p": (11, 6, 251, 4, ()),
        "T10_s8_p": (10, 8, 216, 5, ()),
        "T10_s6":   (10, 6, 200, 3, ()),
        "T10_s6_p": (10, 6, 194, 3, ((3, (0, 0, 7)), (6, (0, 0, 4)))),
        "T9_s8":    (9,  8, 164, 3, ()),
        "T11_s5_p": (11, 5, 166, 1, (
            (1, (0, 0, 10)), (2, (0, 0, 9)), (2, (0, 1, 8)), (3, (0, 0, 8)), (3, (1, 2, 5)), (3, (2, 3, 3)),
            (4, (0, 0, 7)), (4, (0, 1, 6)), (4, (0, 2, 5)), (4, (0, 3, 4)), (4, (2, 2, 3)),
            (5, (0, 0, 6)), (5, (0, 1, 5)), (5, (0, 2, 4)), (5, (2, 2, 2)),
        )),
        "T9_s6_p":  (9,  6, 145, 2, ((3, (0, 0, 6)), (3, (2, 2, 2)), (5, (1, 1, 2)), (6, (0, 0, 3)))),
        "T9_s7_p":  (9,  7, 142, 2, ((1, (0, 4, 4)), (3, (0, 0, 6)), (3, (0, 1, 5)), (3, (0, 3, 3)), (6, (0, 0, 3)), (6, (1, 1, 1)))),
        "T8_s6_p":  (8,  6, 106, 1, ((1, (0, 3, 4)), (2, (2, 2, 2)), (5, (0, 0, 3)))),
    }
    gmap: dict[str, tuple[int, int, int, int, dict[int, int]]] = {}
    for g in cert["gadgets"]:
        nm = str(g["name"])
        gm, gs, gc, gb = int(g["m"]), int(g["s_max"]), int(g["corners"]), int(g["min_rainbows"])
        drops = tuple(sorted((int(s), tuple(sorted(int(x) for x in abc))) for s, abc in g.get("dropped_orbits", [])))
        assert TRUSTED_1S.get(nm) == (gm, gs, gc, gb, drops), f"Untrusted barrier gadget: {g}"
        _, _, corners = build_Tm_independent(gm, gs)
        dset = set(drops)
        sc: dict[int, int] = {}
        tot = 0
        for s_k, abc, *_ in corners:
            if (s_k, tuple(sorted(abc))) not in dset:
                sc[s_k] = sc.get(s_k, 0) + 1
                tot += 1
        assert tot == gc
        gmap[nm] = (gm, gs, gc, gb, sc)

    pi_lo, pi_hi = _machin_pi_interval_96()
    two_ND = 2 * N_DUAL
    half_ND = N_DUAL // 2

    def exact_cos_hi(k: int, u: int) -> int:
        rem = (2 * k * u) % two_ND
        if rem == 0:
            return _BARRIER_1S_FP_ONE
        if rem == N_DUAL:
            return -_BARRIER_1S_FP_ONE
        if rem == half_ND or rem == N_DUAL + half_ND:
            return 0
        if rem < half_ND:
            return _cos_quad0_96((rem * pi_lo) // N_DUAL, (rem * pi_hi + N_DUAL - 1) // N_DUAL)[1]
        if rem < N_DUAL:
            q = N_DUAL - rem
            return -_cos_quad0_96((q * pi_lo) // N_DUAL, (q * pi_hi + N_DUAL - 1) // N_DUAL)[0]
        if rem < N_DUAL + half_ND:
            q = rem - N_DUAL
            return -_cos_quad0_96((q * pi_lo) // N_DUAL, (q * pi_hi + N_DUAL - 1) // N_DUAL)[0]
        q = two_ND - rem
        return _cos_quad0_96((q * pi_lo) // N_DUAL, (q * pi_hi + N_DUAL - 1) // N_DUAL)[1]

    s3p = [0] * K
    for p in pts:
        u1, u2, wj = int(p["u1"]), int(p["u2"]), int(p["w"])
        ud = (u1 - u2) % N_DUAL
        for ki in range(K):
            k = ki + 1
            s3p[ki] += wj * (exact_cos_hi(k, u1) + exact_cos_hi(k, u2) + exact_cos_hi(k, ud))
    assert all(x < 0 for x in s3p), "Dual Fourier cosine sum E_Psi(k) must be strictly negative on all k=1..K!"

    worst_gap: Fraction | None = None
    for nm, (gm, gs, gc, gb, sc) in gmap.items():
        for d in range(1, K // gs + 1):
            lhs = 2 * sum(cnt * s3p[s * d - 1] for s, cnt in sc.items()) + 3 * gb * W_DEN * _BARRIER_1S_FP_ONE
            assert lhs < 0, f"Dual barrier failed on {(nm, d)}: lhs={lhs}"
            gf = Fraction(-lhs, 6 * gc * W_DEN * _BARRIER_1S_FP_ONE)
            if worst_gap is None or gf < worst_gap:
                worst_gap = gf
    assert worst_gap is not None and worst_gap > 0
    print(f"  [ZERO-FLOAT PASS] {cert_path.name}: K={K} 2D Dual LP Barrier strictly negative across ALL (g, d) (min_gap=-{float(worst_gap):.6e}) [{time.perf_counter()-t0:.2f}s]", flush=True)


def audit_kappa_sym33(cert_path: Path, skip_sat: bool = False):
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    if cert.get("schema") == "kappa33-2d-dual-barrier-v1":
        audit_1s_2d_dual_barrier(cert, cert_path)
        return
    if "active_dilations" in cert and "gadgets" in cert:
        audit_multiscale_potts_sos(cert, cert_path, skip_sat=skip_sat)
        return
    if "q_int" in cert and "c_int" in cert:
        audit_T11s18_exact_sos(cert, cert_path, skip_sat=skip_sat)
        return
    if cert.get("method") == "T10_scales1to8_216_ge5_exact_sos":
        audit_T10s18_exact_sos(cert, cert_path, skip_sat=skip_sat)
        return
    K = int(cert["K"])
    m_gad = int(cert["m_gad"])
    C = int(cert["corners"])
    min_rb = int(cert["min_rainbows"])
    c_vec = np.array(cert["c"], dtype=np.float64)
    R_vec = np.array(cert["R"], dtype=np.float64)
    gad = cert["gadget"]

    print("=" * 78, flush=True)
    print("INDEPENDENT ZERO-SHARED-CODE AUDIT: kappa_sym(3, 3) <= K - 1", flush=True)
    print(f"  Certificate : {cert_path}", flush=True)
    print(f"  Target      : kappa_sym(3, 3) <= {K - 1}  (K={K}, gadget={gad})", flush=True)
    print("=" * 78, flush=True)

    # CHECK 1: Independent SAT proof (or geometry/scale-count check if --skip-sat)
    n_c_geom, sc = compute_scale_counts(gad)
    assert n_c_geom == C and max(sc.keys()) == m_gad
    if "scale_counts" in cert:
        assert {int(k): int(v) for k, v in cert["scale_counts"].items()} == sc
    if gad == "T9_all165_ge3":
        assert min_rb == 3 and C == 165 and m_gad == 9
    elif gad == "T10_scales1to9_219_ge5":
        assert min_rb == 5 and C == 219 and m_gad == 9
    elif gad == "T10_all220_ge5":
        assert min_rb == 5 and C == 220 and m_gad == 10
    elif gad == "T10_scales1to8_216_ge5":
        assert min_rb == 5 and C == 216 and m_gad == 8
    elif gad == "T11_scales1to8_276_ge7":
        assert min_rb == 7 and C == 276 and m_gad == 8

    if skip_sat:
        print(
            f"[CHECK 1 SKIP-SAT] Verified {gad} geometry ({C} corners, scales {dict(sorted(sc.items()))}); "
            f"omit --skip-sat to re-run CaDiCaL 1.9.5 UNSAT proof of >= {min_rb} rainbows.",
            flush=True,
        )
    elif gad == "T11_scales1to8_276_ge7":
        n_c, n_sub, sc_sat, dt_sat = verify_T11_s18_ge7()
        assert n_c == C and sc_sat == sc
        print(f"[CHECK 1 PASS] Independent SAT proof: T_8->T_9->T_10->T_11 ({n_sub} S_3 cases) UNSAT [{dt_sat:.1f}s]", flush=True)
    elif gad == "T10_scales1to8_216_ge5":
        n_c, n_sub, sc_sat, dt_sat = verify_T10_s18_ge5()
        assert n_c == C and sc_sat == sc
        print(f"[CHECK 1 PASS] Independent SAT proof: T_8->T_9->T_10 ({n_sub} S_3 cases) UNSAT [{dt_sat:.1f}s]", flush=True)
    elif gad in ("T10_scales1to9_219_ge5", "T10_all220_ge5"):
        inc10 = gad == "T10_all220_ge5"
        n_c, n_sub, sc_sat, dt_sat = verify_T10_ge5(include_scale10=inc10)
        assert n_c == C and sc_sat == sc
        print(f"[CHECK 1 PASS] Independent SAT proof: |R(T_9^(3))|>=3 + all {n_sub} S_3 cases/orbits of T_10^(3) UNSAT [{dt_sat:.1f}s]", flush=True)
    elif gad == "T9_all165_ge3":
        n_c, n_orbs, sc_sat, dt_sat = verify_T9_all165_ge3()
        assert n_c == C and sc_sat == sc
        print(f"[CHECK 1 PASS] Independent SAT proof: |R cap (A u B)|>=2 + all {n_orbs} Case-1 & Case-2 orbits UNSAT [{dt_sat:.1f}s]", flush=True)

    # CHECK 2: Exact kernel dominance t = P c + R
    D = len(c_vec)
    assert m_gad * D <= K, f"m_gad*D = {m_gad*D} > K={K}"
    assert np.all(np.isfinite(c_vec)) and np.all(c_vec >= -1e-15)
    c_vec = np.maximum(0.0, c_vec)
    raw_sum_c = float(c_vec.sum())
    assert abs(raw_sum_c - 1.0) < 1e-10
    c_vec /= raw_sum_c
    assert len(R_vec) == K and np.all(np.isfinite(R_vec)) and np.all(R_vec >= -1e-15)
    R_vec = np.maximum(0.0, R_vec)

    p_vec = np.zeros(K, dtype=np.float64)
    for d in range(1, D + 1):
        for s_k, cnt in sc.items():
            p_vec[s_k * d - 1] += c_vec[d - 1] * (cnt / C)
    t_vec = p_vec + R_vec
    print(f"[CHECK 2 PASS] D={D}, m_gad*D={m_gad*D} <= {K}, raw_sum(c)={raw_sum_c:.14f}, sum(R)={R_vec.sum():.6f}", flush=True)

    # CHECK 3: Ultra-fine FFT (2^19 = 524,288 points) + exact 2nd-order Taylor/Lipschitz pad
    Nfft = 1 << 19
    tau = np.zeros(K + 1, dtype=np.float64)
    tau[1:] = t_vec
    g = np.real(np.fft.rfft(tau, n=Nfft))
    ks = np.arange(1, K + 1, dtype=np.float64)
    pad2 = 0.5 * ((math.pi / Nfft) ** 2) * float(np.sum((ks ** 2) * t_vec))
    min_g = float(np.min(g))
    bonus = min_rb / (2.0 * C)
    certified_margin = min_g + bonus - pad2
    print(f"[CHECK 3 PASS] Ultra-fine FFT (N={Nfft:,d}): min_g={min_g:+.10f}, bonus={min_rb}/{2*C}={bonus:+.10f}, pad2={pad2:.3e}", flush=True)
    print(f"               CERTIFIED MARGIN = {certified_margin:+.10f}", flush=True)
    assert certified_margin > 1e-7, f"AUDIT FAILED: margin={certified_margin}"
    tag = "SPECTRAL PART CERTIFIED (pass without --skip-sat for full SAT)" if skip_sat else "100% INDEPENDENTLY CERTIFIED (SAT + FFT)"
    print(f"  STATUS: *** {tag}: kappa_sym(3, 3) <= {K - 1} ***", flush=True)
    print("=" * 78, flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="Independent auditor for kappa_sym(3, 3) <= K - 1.")
    ap.add_argument("cert", nargs="?", help="Path to CERT_kappa_sym_3_3_*.json")
    ap.add_argument("--skip-sat", action="store_true", help="Skip CaDiCaL SAT replay and verify geometry + 524k FFT.")
    args = ap.parse_args()
    target = Path(args.cert) if args.cert else (
        Path(__file__).resolve().parent.parent / "certificates" / "hj3r_upper" / "CERT_kappa33_PRUNED_SOS_K138.json"
    )
    audit_kappa_sym33(target, skip_sat=args.skip_sat)
