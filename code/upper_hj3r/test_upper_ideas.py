#!/usr/bin/env python3
"""
test_upper_ideas.py -- Fast exact SAT tests for upper-bound improvements on HJ(3,3) <= 571.
1. Can all 6 valid types (c, c') coexist at a fixed (pi_2, pi_3) across 6 top rows in W_1(5) x [3]^2?
   (Checking ALL 6! = 720 orderings or existential assignment!)
2. Zero-T1 vs Zero-Valid thresholds for r=3 at n3=4, 5.
3. Also test whether 4-block / Lavrov [4]^5 has any room.
"""
import itertools
import time
from pysat.solvers import Solver


def test_six_types_coexist():
    print("=== TEST 1: Can all 6 valid types (c,c') coexist in 6 top rows of W1(5) x [3]^2? ===", flush=True)
    # Block 1 has n1=5 -> split words s_0..s_5 (6 rows) and middle words t_{p,q} (15 words) = 21 words.
    # Block 2x3 restricted to a fixed frame (pi_2, pi_3) is literally [3]^2 (9 words)!
    # Active lines:
    # - Block 1 fixed at any u in W1, any line of [3]^2 (13 lines of [3]^2? Wait: 3^2=9 words,
    #   combinatorial lines of [3]^2: (1*,2*,3*, *1,*2,*3, **) = 7 lines!).
    # - Block 1 active (p<q), Block 2x3 fixed at any w in [3]^2.
    # - Block 1 active (p<q) AND Block 2x3 active on any of the 7 combinatorial lines of [3]^2!
    n1 = 5
    W1 = [("s", p) for p in range(n1 + 1)] + [("t", p, q) for p in range(n1 + 1) for q in range(p + 1, n1 + 1)]
    W23 = list(itertools.product((1, 2, 3), repeat=2))
    # All 7 combinatorial lines of [3]^2:
    lines23 = []
    for mask in (1, 2, 3):  # bit 0 = coord 0 active, bit 1 = coord 1 active
        fixed_coords = [i for i in range(2) if not (mask >> i & 1)]
        for vals in itertools.product((1, 2, 3), repeat=len(fixed_coords)):
            pts = []
            for a in (1, 2, 3):
                w = [0, 0]
                it = iter(vals)
                for i in range(2):
                    w[i] = a if (mask >> i & 1) else next(it)
                pts.append(tuple(w))
            lines23.append(pts)
    assert len(lines23) == 7

    vid = {(u, w): idx for idx, (u, w) in enumerate(itertools.product(W1, W23))}
    V = len(vid)
    X = lambda i, c: i * 3 + c + 1
    base_cls = []
    for i in range(V):
        base_cls.append([X(i, 0), X(i, 1), X(i, 2)])
        base_cls.append([-X(i, 0), -X(i, 1)])
        base_cls.append([-X(i, 0), -X(i, 2)])
        base_cls.append([-X(i, 1), -X(i, 2)])

    def forbid_line(pts):
        ids = [vid[p] for p in pts]
        for c in range(3):
            base_cls.append([-X(i, c) for i in ids])

    # 1) Block 1 fixed, [3]^2 line active
    for u in W1:
        for L in lines23:
            forbid_line([(u, w) for w in L])
    # 2) Block 1 active (p<q), [3]^2 fixed
    for p in range(n1 + 1):
        for q in range(p + 1, n1 + 1):
            for w in W23:
                forbid_line([(("s", q), w), (("s", p), w), (("t", p, q), w)])
    # 3) Both Block 1 active (p<q) AND [3]^2 line active (note a=1 -> s_q, a=2 -> s_p, a=3 -> t_{p,q})
    for p in range(n1 + 1):
        for q in range(p + 1, n1 + 1):
            for L in lines23:
                forbid_line([(("s", q), L[0]), (("s", p), L[1]), (("t", p, q), L[2])])

    # Now test if ANY permutation of the 6 types (c, c') on rows s_0..s_5 is SAT!
    # Wait: even better, check with existential assignment variables or test a canonical subset.
    # Actually 6! / 6 = 120 up to colour permutation (fix row 0 = (0,1)).
    types = [(c, c2) for c in range(3) for c2 in range(3) if c != c2]
    sat_cnt = 0
    unsat_cnt = 0
    t0 = time.perf_counter()
    for rest in itertools.permutations([t for t in types if t != (0, 1)]):
        order = [(0, 1)] + list(rest)
        assump = []
        for row, (c, c2) in enumerate(order):
            u = ("s", row)
            for w in ((1, 1), (1, 2), (2, 1), (2, 2)):
                assump.append(X(vid[(u, w)], c))
            for w in ((1, 3), (2, 3)):
                assump.append(X(vid[(u, w)], c2))
        with Solver(name="cadical195", bootstrap_with=base_cls) as S:
            if S.solve(assumptions=assump):
                sat_cnt += 1
            else:
                unsat_cnt += 1
    print(f"All 120 colour-canonical orderings of 6 valid types: SAT={sat_cnt}, UNSAT={unsat_cnt} ({time.perf_counter()-t0:.2f}s)", flush=True)


def test_zero_T1(n2, n3, require_valid_only=False, budget=300000):
    R2, R3 = n2 + 1, n3 + 1
    F3 = [(p, q) for p in range(R3) for q in range(p + 1, R3)]
    nv = 0
    S = {}
    for y in range(R2):
        for z in range(R3):
            S[(y, z)] = [nv + 1, nv + 2, nv + 3]
            nv += 3
    T = {}
    for y in range(R2):
        for fi in range(len(F3)):
            T[(y, fi)] = [nv + 1, nv + 2, nv + 3]
            nv += 3
    cls = []
    for d in (S, T):
        for vs in d.values():
            cls.append(vs[:])
            cls.append([-vs[0], -vs[1]])
            cls.append([-vs[0], -vs[2]])
            cls.append([-vs[1], -vs[2]])
    for y in range(R2):
        for fi, (p, q) in enumerate(F3):
            for c in range(3):
                cls.append([-S[(y, p)][c], -S[(y, q)][c], -T[(y, fi)][c]])
    for fi, (p, q) in enumerate(F3):
        for y1 in range(R2):
            for y2 in range(y1 + 1, R2):
                for c in range(3):
                    for c2 in range(3):
                        if c == c2:
                            continue
                        if require_valid_only:
                            cls.append([-S[(y1, p)][c], -S[(y1, q)][c],
                                        -S[(y2, p)][c], -S[(y2, q)][c],
                                        -T[(y1, fi)][c2], -T[(y2, fi)][c2]])
                        else:
                            cls.append([-S[(y1, p)][c], -S[(y2, q)][c],
                                        -T[(y1, fi)][c2], -T[(y2, fi)][c2]])
    t0 = time.perf_counter()
    with Solver(name="cadical195", bootstrap_with=cls) as sol:
        sol.conf_budget(budget)
        res = sol.solve_limited()
    st = "SAT" if res is True else ("UNSAT" if res is False else "UNKNOWN")
    mode = "VALID" if require_valid_only else "T1   "
    print(f"n2={n2:2d} n3={n3} (R2={R2:2d},R3={R3}) mode={mode} -> {st:7s} ({time.perf_counter()-t0:.2f}s)", flush=True)


def main():
    test_six_types_coexist()
    print("\n=== TEST 2: Zero-VALID vs Zero-T1 thresholds for n3=4, 5 ===", flush=True)
    for n3, n2_list in [(4, [29, 28, 25, 20]), (5, [29, 25])]:
        test_zero_T1(n2_list[0], n3, True)
        for n2 in n2_list:
            test_zero_T1(n2, n3, False)


if __name__ == "__main__":
    main()
