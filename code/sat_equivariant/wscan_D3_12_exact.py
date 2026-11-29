#!/usr/bin/env python3
"""Exhaustive budget-free SAT scan of all 109 normalized coprime one-weight palettes
w = (0, w1, w2, D) for 3 <= D <= 12 on T_14^(4), reproducing certificates/sat_unsat/wscan_D3_12_n14_exact.json.
"""
from __future__ import annotations

import itertools
import json
import math
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def enumerate_canonical_weights(D_lo: int = 3, D_hi: int = 12) -> list[tuple[int, int, int, int]]:
    out = []
    for D in range(D_lo, D_hi + 1):
        for mid in itertools.combinations(range(1, D), 2):
            w = (0,) + mid + (D,)
            if math.gcd(*w) != 1:
                continue
            rev = tuple(sorted(D - x for x in w))
            if rev < w:
                continue
            out.append(w)
    return out


def level_instance(w: tuple[int, int, int, int], n: int):
    cells = [
        (a, b, c, n - a - b - c)
        for a in range(n + 1)
        for b in range(n + 1 - a)
        for c in range(n + 1 - a - b)
    ]
    levels = sorted({sum(a * b for a, b in zip(w, pt)) for pt in cells})
    lid = {lv: i for i, lv in enumerate(levels)}
    homs_set = set()
    for k in range(1, n + 1):
        rem = n - k
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                for c in range(rem + 1 - a - b):
                    d = rem - a - b - c
                    base_w = a * w[0] + b * w[1] + c * w[2] + d * w[3]
                    hs = tuple(sorted({lid[base_w + k * wi] for wi in w}))
                    homs_set.add(hs)
    return levels, lid, sorted(homs_set)


def main() -> None:
    from pysat.solvers import Solver

    t0 = time.perf_counter()
    n = 14
    summary = []
    for D in range(3, 13):
        weights = enumerate_canonical_weights(D, D)
        tD = time.perf_counter()
        max_dt = 0.0
        for w in weights:
            levels, lid, homs = level_instance(w, n)
            if any(len(h) == 1 for h in homs):
                summary.append(dict(w=list(w), D=D, status="UNSAT_TRIVIAL", n_levels=len(levels), n_homs=len(homs), time_s=0.0))
                continue
            cls = []
            for h in homs:
                cls.append([i + 1 for i in h])
                cls.append([-(i + 1) for i in h])
            cls.append([-(lid[0] + 1)])
            t1 = time.perf_counter()
            with Solver(name="cadical195", bootstrap_with=cls) as S:
                res = S.solve()
            dt = time.perf_counter() - t1
            max_dt = max(max_dt, dt)
            assert res is False, f"Unexpected SAT on {w}!"
            summary.append(dict(w=list(w), D=D, status="UNSAT", n_levels=len(levels), n_homs=len(homs), time_s=dt))
        print(f"D={D:2d}: {len(weights):3d}/109 UNSAT (max={max_dt:.2f}s, dt={time.perf_counter()-tD:.2f}s)", flush=True)

    out_p = ROOT / "certificates" / "sat_unsat" / "wscan_D3_12_n14_exact.json"
    with open(out_p, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(dict(n=n, D_range=[3, 12], total_cases=len(summary), all_unsat=True, records=summary), fh, indent=2)
        fh.write("\n")
    print(f"Verified all {len(summary)} canonical palettes in {time.perf_counter()-t0:.2f}s -> {out_p}", flush=True)


if __name__ == "__main__":
    main()
