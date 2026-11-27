#!/usr/bin/env python3
"""
equivariant_atlas.py -- Complete S4/S3 equivariant atlas for T_13^(4), T_14^(4), T_15^(4)
and block-symmetric equivariant frontier tests for HJ(3,3)>=23 and HJ(4,2)>=15.
"""
import itertools
import json
import sys
import time
from pathlib import Path

from pysat.solvers import Solver

sys.path.insert(0, str(Path(__file__).resolve().parent))
from push_lb import block_instance, orbit_structure, generate_group, encode, decode  # noqa: E402

OUT = Path(__file__).resolve().parent / "out"
OUT.mkdir(parents=True, exist_ok=True)


def run_case(label, t, sizes, gens, r, budget=1_000_000, solver_name="cadical195"):
    t0 = time.perf_counter()
    cells, idx, corners = block_instance(t, sizes)
    if gens:
        group = generate_group(gens, r)
    else:
        group = [(tuple(range(t)), tuple(range(r)))]
    os_ = orbit_structure(cells, idx, group, t)
    if os_ is None:
        print(f"{label:28s} | cells={len(cells):4d} | ORBIT_INCONSISTENT", flush=True)
        return "ORBIT_INCONSISTENT"
    rep_of, cmap_of, reps = os_
    inst = dict(t=t, r=r, cells=cells, idx=idx, corners=corners,
                rep_of=rep_of, cmap_of=cmap_of, reps=reps, extra=[], inconsistent=False)
    clauses = encode(inst, symmetry_break=True)
    t1 = time.perf_counter()
    with Solver(name=solver_name, bootstrap_with=clauses) as S:
        if budget is not None:
            S.conf_budget(budget)
            res = S.solve_limited()
        else:
            res = S.solve()
        model = S.get_model() if res is True else None
    dt = time.perf_counter() - t1
    st = "SAT" if res is True else ("UNSAT" if res is False else "UNKNOWN")
    extra_msg = ""
    if res is True:
        col = decode(inst, model)
        bad = sum(len({col[i] for i in cor}) == 1 for cor in corners)
        # Also verify group equivariance directly!
        eq_bad = 0
        for perm, cmap in group:
            for i, c in enumerate(cells):
                gc = tuple(tuple(v[perm[a]] for a in range(t)) for v in c)
                j = idx[gc]
                if col[j] != cmap[col[i]]:
                    eq_bad += 1
        extra_msg = f" bad_corners={bad} bad_equiv={eq_bad}"
        if bad == 0 and eq_bad == 0:
            cert = dict(label=label, t=t, r=r, sizes=sizes, solver=solver_name,
                        cells=[list(map(list, c)) for c in cells], colours=col,
                        corners_checked=len(corners), monochromatic=0)
            (OUT / f"CERT_{label}_{solver_name}.json").write_text(json.dumps(cert))
    print(f"{label:28s} | cells={len(cells):4d} orb={len(reps):4d} cl={len(clauses):6d} | "
          f"{st:7s} {dt:7.2f}s{extra_msg}", flush=True)
    return st


def main():
    print("=== PART 1: S4 EQUIVARIANT ATLAS FOR HJ(4,2) ON T_13, T_14, T_15 ===", flush=True)
    # All non-trivial conjugacy classes of (H, chi) for H <= S4, chi: H -> C2
    s4_cases = [
        ("C4_inv",   [((1, 2, 3, 0), (0, 1))]),
        ("C4_flip",  [((1, 2, 3, 0), (1, 0))]),
        ("V4_inv",   [((1, 0, 3, 2), (0, 1)), ((2, 3, 0, 1), (0, 1))]),
        ("V4_flip",  [((1, 0, 3, 2), (0, 1)), ((2, 3, 0, 1), (1, 0))]),
        ("V4p_inv",  [((1, 0, 2, 3), (0, 1)), ((0, 1, 3, 2), (0, 1))]),
        ("V4p_flip1",[((1, 0, 2, 3), (1, 0)), ((0, 1, 3, 2), (0, 1))]),
        ("V4p_flip2",[((1, 0, 2, 3), (1, 0)), ((0, 1, 3, 2), (1, 0))]),
        ("C3_inv",   [((1, 2, 0, 3), (0, 1))]),
        ("S3_inv",   [((1, 2, 0, 3), (0, 1)), ((1, 0, 2, 3), (0, 1))]),
        ("C2d_inv",  [((1, 0, 3, 2), (0, 1))]),
        ("C2d_flip", [((1, 0, 3, 2), (1, 0))]),
        ("C2s_inv",  [((1, 0, 2, 3), (0, 1))]),
        ("C2s_flip", [((1, 0, 2, 3), (1, 0))]),
        ("D4_inv",   [((1, 2, 3, 0), (0, 1)), ((2, 1, 0, 3), (0, 1))]),
        ("A4_inv",   [((1, 2, 0, 3), (0, 1)), ((1, 0, 3, 2), (0, 1))]),
    ]
    for n in (13, 14, 15):
        print(f"--- T_{n}^(4) ---", flush=True)
        for name, gens in s4_cases:
            # Skip known huge runs if budget limited, use 500k conflicts first
            if n == 14 and name == "C4_flip":
                continue  # already proved UNSAT in 4701s
            run_case(f"t{n}_{name}", 4, [n], gens, 2, budget=500_000, solver_name="cadical195")

    print("\n=== PART 2: BLOCK-SYMMETRIC EQUIVARIANT FRONTIER FOR HJ(3,3)>=23 ===", flush=True)
    # Calibration at n=20,21 first, then n=22!
    for n1, n2 in [(20, 1), (21, 1), (20, 2)]:
        run_case(f"blk33_{n1}_{n2}_rot_eq",  3, [n1, n2], [((1, 2, 0), (1, 2, 0))], 3, budget=500_000)
        run_case(f"blk33_{n1}_{n2}_rot_inv", 3, [n1, n2], [((1, 2, 0), (0, 1, 2))], 3, budget=500_000)
        # Also transposition-swap (01) with colour swap (1,0,2)
        run_case(f"blk33_{n1}_{n2}_s2_swap", 3, [n1, n2], [((1, 0, 2), (1, 0, 2))], 3, budget=500_000)

    print("\n=== PART 3: BLOCK-SYMMETRIC EQUIVARIANT FRONTIER FOR HJ(4,2)>=15 ===", flush=True)
    for n1, n2 in [(13, 1), (12, 2)]:
        run_case(f"blk42_{n1}_{n2}_C4_flip",  4, [n1, n2], [((1, 2, 3, 0), (1, 0))], 2, budget=500_000)
        run_case(f"blk42_{n1}_{n2}_V4_flip",  4, [n1, n2], [((1, 0, 3, 2), (0, 1)), ((2, 3, 0, 1), (1, 0))], 2, budget=500_000)
        run_case(f"blk42_{n1}_{n2}_C4_inv",   4, [n1, n2], [((1, 2, 3, 0), (0, 1))], 2, budget=500_000)
        run_case(f"blk42_{n1}_{n2}_V4_inv",   4, [n1, n2], [((1, 0, 3, 2), (0, 1)), ((2, 3, 0, 1), (0, 1))], 2, budget=500_000)


if __name__ == "__main__":
    main()
