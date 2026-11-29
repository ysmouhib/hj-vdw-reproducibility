#!/usr/bin/env python3
"""
wscan_finish_D11_12.py -- Self-contained exhaustive one-weight scan on T_14^(4)
for diameters D = 11, 12 (unconditional budget=None UNSAT proof) and D = 13
(parallel 8-worker scan with conf_budget=5,000,000 per normalized weight).
(D = 3..12 complete 109-vector unconditional census is archived in
certificates/sat_unsat/T14_oneweight_D3_to_12_unsat.json.)
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import multiprocessing as mp
import time
from pathlib import Path
from pysat.solvers import Solver

OUT = Path(__file__).resolve().parent / "out"
OUT.mkdir(parents=True, exist_ok=True)


def simplex_cells(n: int) -> list[tuple[int, int, int, int]]:
    return [
        (a, b, c, n - a - b - c)
        for a in range(n + 1)
        for b in range(n + 1 - a)
        for c in range(n + 1 - a - b)
    ]


def level_instance(w: tuple[int, int, int, int], n: int):
    """Build exact distinct weight-levels and deduplicated quotient homothets for palette omega=w on T_n^(4)."""
    cells = simplex_cells(n)
    levels = sorted({a * w[0] + b * w[1] + c * w[2] + d * w[3] for (a, b, c, d) in cells})
    lid = {lv: i for i, lv in enumerate(levels)}
    homs_set = set()
    for k in range(1, n + 1):
        rem = n - k
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                for c in range(rem + 1 - a - b):
                    d = rem - a - b - c
                    base_w = a * w[0] + b * w[1] + c * w[2] + d * w[3]
                    homs_set.add(tuple(sorted({lid[base_w + k * wi] for wi in w})))
    return levels, lid, sorted(homs_set)


def verify_oneweight_coloring(w: tuple[int, int, int, int], n: int, pal: dict[int, int]) -> int:
    """Independently check every corner of T_n^(4) under 2-coloring x -> pal[w . x]. Returns #monochromatic corners."""
    bad = 0
    for k in range(1, n + 1):
        rem = n - k
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                for c in range(rem + 1 - a - b):
                    d = rem - a - b - c
                    base_w = a * w[0] + b * w[1] + c * w[2] + d * w[3]
                    if len({pal[base_w + k * wi] for wi in w}) == 1:
                        bad += 1
    return bad


def solve_weight(w: tuple[int, int, int, int], n: int, budget: int | None, solver_name: str = "cadical195"):
    levels, lid, homs = level_instance(w, n)
    if any(len(h) == 1 for h in homs):
        return "UNSAT_TRIVIAL", None, len(levels), len(homs), 0.0
    cls = []
    for h in homs:
        cls.append([i + 1 for i in h])
        cls.append([-(i + 1) for i in h])
    cls.append([-(lid[0] + 1)])  # valid colour-flip symmetry break
    t0 = time.perf_counter()
    with Solver(name=solver_name, bootstrap_with=cls) as S:
        if budget is not None:
            S.conf_budget(budget)
            res = S.solve_limited()
        else:
            res = S.solve()
        if res is True:
            m = {l for l in S.get_model() if l > 0}
            pal = {levels[i]: int((i + 1) in m) for i in range(len(levels))}
            return "SAT", pal, len(levels), len(homs), time.perf_counter() - t0
    return ("UNSAT" if res is False else "UNKNOWN"), None, len(levels), len(homs), time.perf_counter() - t0


def _worker_solve(args):
    D, w, n, budget = args
    st, pal, nl, nh, dt = solve_weight(w, n, budget=budget, solver_name="cadical195")
    return D, w, st, pal, nl, nh, dt


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--d13-budget", type=int, default=5_000_000)
    ap.add_argument("--skip-d13", action="store_true")
    args = ap.parse_args()

    n = 14
    summary = []
    d_list = (11, 12) if args.skip_d13 else (11, 12, 13)
    for D in d_list:
        weights = []
        for mid in itertools.combinations(range(1, D), 2):
            w = (0,) + mid + (D,)
            if math.gcd(*w) != 1:
                continue
            rev = tuple(sorted(D - x for x in w))
            if rev < w:
                continue
            weights.append(w)
        print(f"=== D={D} (total {len(weights)} normalized weights on T_{n}^(4), workers={args.workers}) ===", flush=True)
        budget = None if D <= 12 else args.d13_budget
        tasks = [(D, w, n, budget) for w in weights]
        n_unsat = n_sat = 0
        unknowns = []
        tD = time.perf_counter()
        with mp.Pool(min(args.workers, len(tasks))) as pool:
            for _, w, st, pal, nl, nh, dt in pool.imap_unordered(_worker_solve, tasks):
                summary.append(dict(w=list(w), D=D, status=st, n_levels=nl, n_homs=nh, budget=budget, time_s=round(dt, 4)))
                if st == "SAT":
                    n_sat += 1
                    bad = verify_oneweight_coloring(w, n, pal)
                    print(f"  *** SAT *** w={w} bad={bad} in {dt:.2f}s", flush=True)
                    if bad == 0:
                        (OUT / f"WCERT_t4r2n{n}_{'-'.join(map(str, w))}.json").write_text(
                            json.dumps(dict(t=4, r=2, n=n, omega=list(w), palette={str(k): v for k, v in pal.items()})),
                            encoding="utf-8",
                        )
                elif st in ("UNSAT", "UNSAT_TRIVIAL"):
                    n_unsat += 1
                    if dt >= 2.0:
                        print(f"  [UNSAT] w={w} levels={nl} homs={nh} in {dt:.2f}s", flush=True)
                else:
                    unknowns.append(list(w))
                    print(f"  [UNKNOWN] w={w} levels={nl} homs={nh} in {dt:.2f}s", flush=True)
        print(
            f"D={D} SUMMARY [{time.perf_counter()-tD:.1f}s]: SAT={n_sat} UNSAT={n_unsat} UNKNOWN={len(unknowns)} unknowns={unknowns}",
            flush=True,
        )
    summary.sort(key=lambda r: (r["D"], r["w"]))
    (OUT / "wscan_D11_12_13_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
