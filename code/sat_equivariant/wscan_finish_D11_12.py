#!/usr/bin/env python3
"""
wscan_finish_D11_12.py -- Resolve all remaining UNKNOWN weights for HJ(4,2) at n=14
for diameters D=11, D=12 (and attempt D=13) with higher conflict budgets.
"""
import itertools
import json
import math
import sys
import time
from pathlib import Path

from pysat.solvers import Solver

sys.path.insert(0, str(Path(__file__).resolve().parent))
from wscan import level_instance  # noqa: E402
from push_lb import block_instance  # noqa: E402

OUT = Path(__file__).resolve().parent / "out"


def solve_weight(w, n, r, budget, solver_name="cadical195"):
    levels, lid, homs = level_instance(w, n)
    if any(len(h) == 1 for h in homs):
        return "UNSAT_TRIVIAL", None, len(levels), len(homs), 0.0
    cls = []
    for h in homs:
        cls.append([i + 1 for i in h])
        cls.append([-(i + 1) for i in h])
    cls.append([-(lid[0] + 1)])
    t0 = time.perf_counter()
    with Solver(name=solver_name, bootstrap_with=cls) as S:
        if budget is not None:
            S.conf_budget(budget)
            res = S.solve_limited()
        else:
            res = S.solve()
        if res is True:
            m = set(l for l in S.get_model() if l > 0)
            pal = {levels[i]: int((i + 1) in m) for i in range(len(levels))}
            return "SAT", pal, len(levels), len(homs), time.perf_counter() - t0
    return ("UNSAT" if res is False else "UNKNOWN"), None, len(levels), len(homs), time.perf_counter() - t0


def main():
    cells, idx, corners = block_instance(4, [14])
    # First: list ALL normalized weights for D=11 and D=12, check with 200k first to find exact unknowns,
    # then hit unknowns with 10M conflicts!
    for D in (11, 12, 13):
        weights = []
        for mid in itertools.combinations(range(1, D), 2):
            w = (0,) + mid + (D,)
            if math.gcd(*w) != 1:
                continue
            rev = tuple(sorted(D - x for x in w))
            if rev < w:
                continue
            weights.append(w)
        print(f"=== D={D} (total {len(weights)} normalized weights) ===", flush=True)
        n_unsat = 0
        n_sat = 0
        unknowns = []
        for w in weights:
            st, pal, nl, nh, dt = solve_weight(w, 14, 2, 200_000, "cadical195")
            if st == "UNKNOWN":
                print(f"  [retry 5M] w={w} levels={nl} homs={nh}...", flush=True)
                st, pal, nl, nh, dt = solve_weight(w, 14, 2, 5_000_000, "cadical195")
                print(f"    -> {st} in {dt:.2f}s", flush=True)
            if st == "SAT":
                n_sat += 1
                col = [pal[sum(a * b for a, b in zip(w, c[0]))] for c in cells]
                bad = sum(len({col[i] for i in cor}) == 1 for cor in corners)
                print(f"  *** SAT *** w={w} bad={bad}", flush=True)
                if bad == 0:
                    (OUT / f"WCERT_t4r2n14_{'-'.join(map(str, w))}.json").write_text(
                        json.dumps(dict(t=4, r=2, n=14, omega=w, palette={str(k): v for k, v in pal.items()})))
            elif st in ("UNSAT", "UNSAT_TRIVIAL"):
                n_unsat += 1
            else:
                unknowns.append(w)
        print(f"D={D} SUMMARY: SAT={n_sat} UNSAT={n_unsat} UNKNOWN={len(unknowns)} unknowns={unknowns}", flush=True)


if __name__ == "__main__":
    main()
