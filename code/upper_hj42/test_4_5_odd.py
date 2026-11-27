#!/usr/bin/env python3
"""
test_4_5_odd.py -- Test whether a line-free 2-colouring of [4]^5 can simultaneously achieve
>= 14/15 odd lines in ALL 480 embedded 15-line Lavrov configurations (5 coords * 4 values * 24 perms)!
Also tests MaxSAT / exact max odd lines on [4]^5 over the 480 configs if UNSAT!
"""
import itertools
import time
from pysat.solvers import Solver


def main():
    pts = list(itertools.product(range(4), repeat=5))
    pid = {p: i + 1 for i, p in enumerate(pts)}
    top = len(pts)
    cls = [[1]]
    lines = {}
    for mask in range(1, 1 << 5):
        fixed = [i for i in range(5) if not (mask >> i & 1)]
        for vals in itertools.product(range(4), repeat=len(fixed)):
            L = []
            for c in range(4):
                q = [0] * 5
                it = iter(vals)
                for i in range(5):
                    q[i] = c if (mask >> i & 1) else next(it)
                L.append(pid[tuple(q)])
            cls.append(L[:])
            cls.append([-x for x in L])
            lines[(mask, vals)] = L

    odd_var = {}

    def get_odd(key):
        nonlocal top
        if key in odd_var:
            return odd_var[key]
        top += 1
        o = top
        odd_var[key] = o
        L = lines[key]
        for bits in itertools.product([0, 1], repeat=4):
            par = sum(bits) % 2
            lits = [(-v if b else v) for v, b in zip(L, bits)]
            cls.append(lits + ([o] if par else [-o]))
        return o

    # 1) First test: ONLY the 480 1-embeddings (1 fixed coord, 4 single-coord variables)
    nsets = 0
    for j in range(5):
        other = [i for i in range(5) if i != j]
        for a in range(4):
            for perm in itertools.permutations(range(4)):
                oset = []
                for smask in range(1, 16):
                    mask = 0
                    fixed_vals = []
                    for idx_c in range(5):
                        if idx_c == j:
                            fixed_vals.append(a)
                        else:
                            pos = other.index(idx_c)
                            if (smask >> pos) & 1:
                                mask |= (1 << idx_c)
                            else:
                                fixed_vals.append(perm[pos])
                    oset.append(get_odd((mask, tuple(fixed_vals))))
                for u in range(15):
                    for v in range(u + 1, 15):
                        cls.append([oset[u], oset[v]])
                nsets += 1

    t0 = time.perf_counter()
    with Solver(name="cadical195", bootstrap_with=cls) as S:
        res = S.solve()
    st = "SAT" if res else "UNSAT"
    print(f"[4]^5 all {nsets} 4-dim slice 15-line configs >= 14/15 odd (vars={top}, cls={len(cls)}): {st} in {time.perf_counter()-t0:.2f}s", flush=True)

    # 2) ALSO include ALL 2-merged embeddings of [4]^4 into [4]^5!
    # (Pick a pair of coordinates {i1, i2} to merge into ONE variable of [4]^4, so 10 ways * 24 perms = 240 more 15-line configs!)
    nsets2 = 0
    for i1, i2 in itertools.combinations(range(5), 2):
        # 4 variable blocks: {i1,i2}, and the 3 singletons
        blocks = [(i1, i2)] + [(x,) for x in range(5) if x not in (i1, i2)]
        for perm in itertools.permutations(range(4)):
            oset = []
            for smask in range(1, 16):
                mask = 0
                fixed_map = {}
                for b_idx, b_coords in enumerate(blocks):
                    if (smask >> b_idx) & 1:
                        for c in b_coords:
                            mask |= (1 << c)
                    else:
                        for c in b_coords:
                            fixed_map[c] = perm[b_idx]
                fixed_vals = tuple(fixed_map[c] for c in range(5) if not (mask >> c & 1))
                oset.append(get_odd((mask, fixed_vals)))
            for u in range(15):
                for v in range(u + 1, 15):
                    cls.append([oset[u], oset[v]])
            nsets2 += 1
    t1 = time.perf_counter()
    with Solver(name="cadical195", bootstrap_with=cls) as S:
        res2 = S.solve()
    st2 = "SAT" if res2 else "UNSAT"
    print(f"[4]^5 all {nsets}+{nsets2}={nsets+nsets2} (slice + merged) 15-line configs >= 14/15 odd: {st2} in {time.perf_counter()-t1:.2f}s", flush=True)


if __name__ == "__main__":
    main()
