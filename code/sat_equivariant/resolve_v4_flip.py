#!/usr/bin/env python3
"""
resolve_v4_flip.py -- Resolve the remaining open odd-n equivariant cases in the S4 Atlas:
  - t13_V4_flip (140 orbits)
  - t15_V4_flip (204 orbits)
  - t13_C2d_inv (280 orbits)
  - t13_C2d_flip (280 orbits)
using cadical195 (and cms for t13_V4_flip/t15_V4_flip) without low cutoffs.
"""
import json
import sys
import time
from pathlib import Path
from pysat.solvers import Solver

sys.path.insert(0, str(Path(__file__).resolve().parent))
from push_lb import block_instance, orbit_structure, generate_group, encode, decode  # noqa: E402

OUT = Path(__file__).resolve().parent / "out"


def run(label, n, gens, solver="cadical195", budget=15_000_000):
    cells, idx, corners = block_instance(4, [n])
    group = generate_group(gens, 2)
    rep_of, cmap_of, reps = orbit_structure(cells, idx, group, 4)
    inst = dict(t=4, r=2, cells=cells, idx=idx, corners=corners,
                rep_of=rep_of, cmap_of=cmap_of, reps=reps, extra=[], inconsistent=False)
    clauses = encode(inst, symmetry_break=True)
    t0 = time.perf_counter()
    with Solver(name=solver, bootstrap_with=clauses) as S:
        if budget is not None:
            S.conf_budget(budget)
            res = S.solve_limited()
        else:
            res = S.solve()
        model = S.get_model() if res is True else None
    dt = time.perf_counter() - t0
    st = "SAT" if res is True else ("UNSAT" if res is False else "UNKNOWN")
    msg = ""
    if res is True:
        col = decode(inst, model)
        bad = sum(len({col[i] for i in cor}) == 1 for cor in corners)
        msg = f" bad_corners={bad}"
        if bad == 0:
            (OUT / f"CERT_{label}_{solver}.json").write_text(json.dumps(dict(
                label=label, n=n, solver=solver, cells=[list(map(list, c)) for c in cells],
                colours=col, corners_checked=len(corners), monochromatic=0)))
    print(f"{label:16s} ({solver:10s}) orb={len(reps):3d} cl={len(clauses):5d} -> {st:7s} {dt:7.2f}s{msg}", flush=True)


def main():
    v4f = [((1, 0, 3, 2), (0, 1)), ((2, 3, 0, 1), (1, 0))]
    c2di = [((1, 0, 3, 2), (0, 1))]
    c2df = [((1, 0, 3, 2), (1, 0))]
    run("t13_V4_flip", 13, v4f, "cadical195", 20_000_000)
    run("t15_V4_flip", 15, v4f, "cadical195", 20_000_000)
    run("t13_C2d_inv", 13, c2di, "cadical195", 10_000_000)
    run("t13_C2d_flip", 13, c2df, "cadical195", 10_000_000)


if __name__ == "__main__":
    main()
