#!/usr/bin/env python3
"""
Exact analysis and optimization of upper bounds for HJ(3,3) and HJ(4,2),
following Mouhib's HJ3r_upper_note.pdf (23 Nov 2026) and Lavrov (2016).
"""
import itertools
from math import comb, log10
from pysat.solvers import Solver
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2


def bp(total: int, parts: int) -> int:
    """Minimum of sum_{i=1}^{parts} C(a_i, 2) subject to sum a_i = total."""
    q, rem = divmod(total, parts)
    return rem * comb(q + 1, 2) + (parts - rem) * comb(q, 2)


def hj33_bound_for(n2: int, n3: int):
    R3 = n3 + 1
    E1 = 6 * comb(R3, 2)
    s1 = bp(R3, 3)
    if s1 == 0:
        return None
    R2 = n2 + 1
    s2 = bp(R2 * s1, E1)
    if s2 == 0:
        return None
    E2 = comb(R2, 2) * E1
    n1 = E2 // s2
    return n1 + n2 + n3, (n1, n2, n3, E1, s1, E2, s2)


def optimize_hj33():
    best_N = 10**18
    best_info = None
    top_candidates = []
    for n3 in range(4, 150):
        for n2 in range(4, 300):
            res = hj33_bound_for(n2, n3)
            if res is None:
                continue
            N, info = res
            if N <= 585:
                top_candidates.append((N, info))
            if N < best_N:
                best_N = N
                best_info = info
    top_candidates.sort(key=lambda x: x[0])
    return best_N, best_info, top_candidates[:10]


def verify_family_sat_hj32():
    """Verify the two-block family thresholds for r=2 from Remark 1 of HJ3r_upper_note.pdf."""
    results = []
    for sizes in [(5, 2), (6, 2), (4, 3)]:
        r = 2
        Ws = [
            [('s', p) for p in range(n + 1)]
            + [('t', p, q) for p in range(n + 1) for q in range(p + 1, n + 1)]
            for n in sizes
        ]
        idx = [{w: i for i, w in enumerate(W)} for W in Ws]
        frames = [[(p, q) for p in range(n + 1) for q in range(p + 1, n + 1)] for n in sizes]

        def mid(k, fr, c):
            p, q = fr
            return idx[k][('s', q)] if c == 1 else idx[k][('s', p)] if c == 2 else idx[k][('t', p, q)]

        dims = [len(W) for W in Ws]
        strides = []
        s = 1
        for d in reversed(dims):
            strides.append(s)
            s *= d
        strides = strides[::-1]
        V = s
        var = lambda w, c: w * r + c + 1
        cls = [[var(w, c) for c in range(r)] for w in range(V)]
        nlines = 0
        m = len(sizes)
        for A in range(1, 1 << m):
            act = [k for k in range(m) if A >> k & 1]
            ina = [k for k in range(m) if not A >> k & 1]
            for frs in itertools.product(*[frames[k] for k in act]):
                for fix in itertools.product(*[range(dims[k]) for k in ina]):
                    base = sum(strides[k] * fix[i] for i, k in enumerate(ina))
                    pts = [base + sum(strides[k] * mid(k, frs[i], c) for i, k in enumerate(act)) for c in (1, 2, 3)]
                    nlines += 1
                    for col in range(r):
                        cls.append([-var(w, col) for w in pts])
        cls.append([var(0, 0)])
        with Solver(name="cadical195", bootstrap_with=cls) as S:
            res = S.solve()
        results.append((sizes, sum(sizes), V, nlines, "SAT (colourable)" if res else "UNSAT (line forced)"))
    return results


if __name__ == "__main__":
    print("=== GLOBAL OPTIMIZATION OF 3-BLOCK FRAME-COUNTING UPPER BOUND FOR HJ(3,3) ===")
    best_N, best_info, top10 = optimize_hj33()
    n1, n2, n3, E1, s1, E2, s2 = best_info
    print(f"  Global minimum: HJ(3,3) <= {best_N} at (n1, n2, n3) = ({n1}, {n2}, {n3})")
    print(f"    Block 3 (n3={n3}, R3={n3+1}): E1 = {E1}, s1 = {s1} monochromatic pairs per row")
    print(f"    Block 2 (n2={n2}, R2={n2+1}): E2 = {E2}, s2 = {s2} valid frame pairs per top row")
    print(f"    Block 1 (n1={n1}, R1={n1+1}): (n1+1)*s2 = {(n1+1)*s2} > E2 = {E2} (excess = {(n1+1)*s2 - E2})")
    print("  Top 10 block decompositions (N, (n1, n2, n3)):")
    for N, inf in top10:
        print(f"    N = {N}: (n1, n2, n3) = ({inf[0]}, {inf[1]}, {inf[2]}), s1={inf[4]}, s2={inf[6]}, E2={inf[5]}")

    print("\n=== VERIFYING 2-BLOCK PRODUCT FAMILY THRESHOLDS FOR HJ(3,2) ===")
    for sizes, N, V, nlines, status in verify_family_sat_hj32():
        print(f"  sizes={sizes} (N={N}): {V} words, {nlines} lines -> {status}")
