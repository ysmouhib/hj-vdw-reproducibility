#!/usr/bin/env python3
"""
Deep Parallel Cube-and-Conquer SAT Campaign (8 CPU Workers, CaDiCaL 1.9.5).
Targets:
  [Stage 1] 100% exhaustive resolution of ALL 105 pairs on (Z/14Z)^2 at K = 13 for (4,2)
            via 64-cube exact decomposition on the 6 hard pairs (no conflict cap per cube!).
  [Stage 2] 128-cube C2d_inv search/refutation on T_14^(4)|_{1..13} (testing HJ_sym^[13](4,2) =? 14).
  [Stage 3] 162-cube exhaustive partition of Unrestricted Two-Sided T_18^(3)
            (if all 162 cubes UNSAT => HJ_sym^pm(3,3) = 18 < 22 => DISPROVES Collapse at (3,3)!
             if any cube SAT => HJ_sym^pm(3,3) >= 19!).
  [Stage 4] 192-cube B=5 boundary-shell search on T_22^(3) over all 8 affine-C_3 (Z/12Z)^2 seeds
            (hunting historic HJ(3,3) >= 23!).
"""
import itertools
import json
import os
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from pysat.solvers import Cadical195

SCRATCH = Path(__file__).resolve().parent
OUT_DIR = SCRATCH / "certs_collapse_torus"
OUT_DIR.mkdir(parents=True, exist_ok=True)
N_WORKERS = min(8, os.cpu_count() or 4)


# ---------------------------------------------------------------------------
# Worker functions (top-level for Windows multiprocessing spawn)
# ---------------------------------------------------------------------------

def solve_z14_cube(args):
    a, b, cube_idx, cube_assumps = args
    N, K = 14, 13
    def vid(x, y): return (x % N) * N + (y % N) + 1
    cl = [[-vid(0, 0)]] + [[lit] for lit in cube_assumps]
    for x in range(N):
        for y in range(N):
            for k in range(1, K + 1):
                pts = sorted({vid(x, y), vid(x + k, y), vid(x, y + k), vid(x + k * a, y + k * b)})
                cl.append(pts)
                cl.append([-v for v in pts])
    t0 = time.perf_counter()
    with Cadical195(bootstrap_with=cl) as S:
        res = S.solve()  # Exact unbounded solve on this cube!
        mod = set(S.get_model()) if res else None
    return (a, b, cube_idx, res, mod, time.perf_counter() - t0)


def solve_c2d_t14_cube(args):
    cube_idx, cube_assumps, budget = args
    N, K = 14, 13
    # Orbits under (a,b,c,d) <-> (b,a,d,c)
    orb_id = {}
    reps = []
    for a in range(N + 1):
        for b in range(N + 1 - a):
            for c in range(N + 1 - a - b):
                d = N - a - b - c
                pt = (a, b, c, d)
                sym = (b, a, d, c)
                canon = min(pt, sym)
                if canon not in orb_id:
                    orb_id[canon] = len(reps) + 1
                    reps.append(canon)
                orb_id[pt] = orb_id[canon]
    cl = [[-orb_id[(N, 0, 0, 0)]]] + [[lit] for lit in cube_assumps]
    seen = set()
    for k in range(1, K + 1):
        rem = N - k
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                for c in range(rem + 1 - a - b):
                    d = rem - a - b - c
                    pts = tuple(sorted({
                        orb_id[(a + k, b, c, d)],
                        orb_id[(a, b + k, c, d)],
                        orb_id[(a, b, c + k, d)],
                        orb_id[(a, b, c, d + k)],
                    }))
                    if pts not in seen:
                        seen.add(pts)
                        cl.append(list(pts))
                        cl.append([-v for v in pts])
    t0 = time.perf_counter()
    with Cadical195(bootstrap_with=cl) as S:
        if budget > 0:
            S.conf_budget(budget)
            res = S.solve_limited()
        else:
            res = S.solve()
        mod = set(S.get_model()) if res is True else None
    return (cube_idx, res, mod, time.perf_counter() - t0)


def solve_twosided_t18_cube(args):
    cube_idx, fixed_cells, budget = args
    N = 18
    cells = [(a, b, N - a - b) for a in range(N + 1) for b in range(N + 1 - a)]
    idx = {pt: i for i, pt in enumerate(cells)}
    nv = len(cells)
    def lit(i, c): return i * 3 + c + 1

    cl = []
    fixed_dict = dict(fixed_cells)
    for i in range(nv):
        if i in fixed_dict:
            c_fix = fixed_dict[i]
            cl.append([lit(i, c_fix)])
            for oc in range(3):
                if oc != c_fix:
                    cl.append([-lit(i, oc)])
        else:
            cl += [
                [lit(i, 0), lit(i, 1), lit(i, 2)],
                [-lit(i, 0), -lit(i, 1)],
                [-lit(i, 0), -lit(i, 2)],
                [-lit(i, 1), -lit(i, 2)],
            ]
    for k in range(1, N + 1):
        for a in range(N - k + 1):
            for b in range(N - k + 1 - a):
                c0 = N - k - a - b
                x, y, z = idx[(a + k, b, c0)], idx[(a, b + k, c0)], idx[(a, b, c0 + k)]
                for col in range(3):
                    cl.append([-lit(x, col), -lit(y, col), -lit(z, col)])
    for k in range(1, N // 2 + 1):
        rem = N - 2 * k
        for y0 in range(rem + 1):
            for y1 in range(rem + 1 - y0):
                y2 = rem - y0 - y1
                u0, u1, u2 = y0 + k, y1 + k, y2 + k
                x, y, z = idx[(u0 - k, u1, u2)], idx[(u0, u1 - k, u2)], idx[(u0, u1, u2 - k)]
                for col in range(3):
                    cl.append([-lit(x, col), -lit(y, col), -lit(z, col)])
    t0 = time.perf_counter()
    with Cadical195(bootstrap_with=cl) as S:
        if budget > 0:
            S.conf_budget(budget)
            res = S.solve_limited()
        else:
            res = S.solve()
        mod = set(S.get_model()) if res is True else None
    return (cube_idx, res, mod, time.perf_counter() - t0)


def solve_b5_t22_cube(args):
    r0, cube_idx, corner_cols, grid12, budget = args
    N, M, B_shell = 22, 12, 5
    cells = [(a, b, N - a - b) for a in range(N + 1) for b in range(N + 1 - a)]
    idx = {pt: i for i, pt in enumerate(cells)}
    def lit(i, c): return i * 3 + c + 1

    ext_pts = [idx[(N, 0, 0)], idx[(0, N, 0)], idx[(0, 0, N)]]
    ext_fix = dict(zip(ext_pts, corner_cols))
    cl = []
    for i, (a, b, c0) in enumerate(cells):
        if i in ext_fix:
            cs = ext_fix[i]
            cl.append([lit(i, cs)])
            for oc in range(3):
                if oc != cs:
                    cl.append([-lit(i, oc)])
        elif min(a, b, c0) >= B_shell:
            cs = grid12[(r0 * a) % M][(r0 * b) % M]
            cl.append([lit(i, cs)])
            for oc in range(3):
                if oc != cs:
                    cl.append([-lit(i, oc)])
        else:
            cl += [
                [lit(i, 0), lit(i, 1), lit(i, 2)],
                [-lit(i, 0), -lit(i, 1)],
                [-lit(i, 0), -lit(i, 2)],
                [-lit(i, 1), -lit(i, 2)],
            ]
    for k in range(1, N + 1):
        for a in range(N - k + 1):
            for b in range(N - k + 1 - a):
                c0 = N - k - a - b
                x, y, z = idx[(a + k, b, c0)], idx[(a, b + k, c0)], idx[(a, b, c0 + k)]
                for col in range(3):
                    cl.append([-lit(x, col), -lit(y, col), -lit(z, col)])
    t0 = time.perf_counter()
    with Cadical195(bootstrap_with=cl) as S:
        S.conf_budget(budget)
        res = S.solve_limited()
        mod = set(S.get_model()) if res is True else None
    return (r0, cube_idx, res, mod, time.perf_counter() - t0)


def main():
    t_start = time.perf_counter()
    print(f"=== LAUNCHING DEEP PARALLEL CUBE-AND-CONQUER ({N_WORKERS} CPU WORKERS) ===", flush=True)

    # -----------------------------------------------------------------------
    # STAGE 1: Exhaustive 105/105 resolution of (Z/14Z)^2 at K = 13 for (4,2)
    # -----------------------------------------------------------------------
    print("\n--- [STAGE 1] EXHAUSTIVE (Z/14Z)^2 AT K = 13 (ALL 105 PAIRS) ---", flush=True)
    t0 = time.perf_counter()
    N = 14; K = 13
    def vid14(x, y): return (x % N) * N + (y % N) + 1
    hard_pairs = []
    easy_unsat = 0
    found_z14_sat = False
    for a in range(N):
        for b in range(a, N):
            cl = [[-vid14(0, 0)]]
            for x in range(N):
                for y in range(N):
                    for k in range(1, K + 1):
                        pts = sorted({vid14(x, y), vid14(x + k, y), vid14(x, y + k), vid14(x + k * a, y + k * b)})
                        cl.append(pts); cl.append([-v for v in pts])
            with Cadical195(bootstrap_with=cl) as S:
                S.conf_budget(150_000)
                r = S.solve_limited()
                mod = set(S.get_model()) if r is True else None
            if r is False:
                easy_unsat += 1
            elif r is True:
                found_z14_sat = True
                grid = [[1 if vid14(x, y) in mod else 0 for y in range(N)] for x in range(N)]
                (OUT_DIR / f"SAT_42_Z14sq_a{a}_b{b}.json").write_text(json.dumps({"N": N, "K": K, "a": a, "b": b, "grid": grid}))
                print(f"  *** STAGE 1 SAT AT (a={a}, b={b})!! ***", flush=True)
                break
            else:
                hard_pairs.append((a, b))
        if found_z14_sat:
            break

    print(f"  Pre-screen: {easy_unsat}/105 UNSAT in {time.perf_counter()-t0:.2f}s; {len(hard_pairs)} hard pairs -> {hard_pairs}", flush=True)
    if not found_z14_sat and hard_pairs:
        # 64-cube exact partition per hard pair on 6 well-spaced torus points
        split_vars = [vid14(1, 0), vid14(0, 1), vid14(2, 0), vid14(0, 2), vid14(1, 1), vid14(3, 1)]
        for a, b in hard_pairs:
            tp = time.perf_counter()
            tasks = []
            for ci, signs in enumerate(itertools.product((-1, 1), repeat=6)):
                tasks.append((a, b, ci, [s * v for s, v in zip(signs, split_vars)]))
            pair_sat = False
            cube_times = []
            with ProcessPoolExecutor(max_workers=N_WORKERS) as ex:
                futs = [ex.submit(solve_z14_cube, t) for t in tasks]
                for fut in as_completed(futs):
                    _, _, ci, res, mod, dt_c = fut.result()
                    cube_times.append(dt_c)
                    if res is True:
                        pair_sat = True
                        grid = [[1 if vid14(x, y) in mod else 0 for y in range(N)] for x in range(N)]
                        for x in range(N):
                            for y in range(N):
                                for k in range(1, K + 1):
                                    assert len({grid[x][y], grid[(x+k)%N][y], grid[x][(y+k)%N], grid[(x+k*a)%N][(y+k*b)%N]}) == 2
                        fn = OUT_DIR / f"SAT_42_Z14sq_a{a}_b{b}.json"
                        fn.write_text(json.dumps({"N": N, "K": K, "a": a, "b": b, "grid": grid}), encoding="utf-8")
                        print(f"  *** HISTORIC SAT ON (Z/14Z)^2 AT (a={a}, b={b}) cube {ci}!! SAVED {fn.name} ***", flush=True)
                        for f2 in futs:
                            f2.cancel()
                        break
            if pair_sat:
                found_z14_sat = True
                break
            else:
                easy_unsat += 1
                print(f"  Hard pair (a={a:2d}, b={b:2d}): ALL 64/64 CUBES EXACT UNSAT! ({time.perf_counter()-tp:.2f}s wall, max cube {max(cube_times):.2f}s)", flush=True)

    if not found_z14_sat and easy_unsat == 105:
        cert_z14 = {
            "theorem": "Rank-2 Torus Exhaustive Impossibility on (Z/14Z)^2 for (4,2) at K=13",
            "N": 14,
            "K": 13,
            "total_pairs_tested": 105,
            "unsat_pairs": 105,
            "hard_pairs_64cube_verified": [list(p) for p in hard_pairs],
            "wall_seconds": round(time.perf_counter() - t0, 3),
        }
        (OUT_DIR / "CERT_UNSAT_42_Z14sq_ALL105.json").write_text(json.dumps(cert_z14, indent=2), encoding="utf-8")
        print(f"  ==> PROVED 100% EXHAUSTIVE UNSAT ACROSS ALL 105/105 PAIRS ON (Z/14Z)^2 AT K=13!!", flush=True)

    # -----------------------------------------------------------------------
    # STAGE 2: 128-Cube C2d_inv on T_14^(4)|_{1..13} (344 vars)
    # -----------------------------------------------------------------------
    print("\n--- [STAGE 2] 128-CUBE C2d_inv SEARCH/REFUTATION ON T_14^(4)|_{1..13} ---", flush=True)
    t2 = time.perf_counter()
    orb_id = {}
    reps = []
    for a in range(15):
        for b in range(15 - a):
            for c in range(15 - a - b):
                d = 14 - a - b - c
                canon = min((a, b, c, d), (b, a, d, c))
                if canon not in orb_id:
                    orb_id[canon] = len(reps) + 1
                    reps.append(canon)
                orb_id[(a, b, c, d)] = orb_id[canon]
    # Pick 7 central high-incidence orbits
    c2d_pivots = [
        orb_id[(4, 4, 3, 3)],
        orb_id[(4, 3, 4, 3)],
        orb_id[(4, 3, 3, 4)],
        orb_id[(5, 3, 3, 3)],
        orb_id[(3, 3, 4, 4)],
        orb_id[(5, 4, 3, 2)],
        orb_id[(4, 4, 4, 2)],
    ]
    assert len(set(c2d_pivots)) == 7
    tasks_c2d = [
        (ci, [s * v for s, v in zip(signs, c2d_pivots)], 1_200_000)
        for ci, signs in enumerate(itertools.product((-1, 1), repeat=7))
    ]
    c2d_unsat = 0; c2d_bud = 0; c2d_sat = 0
    with ProcessPoolExecutor(max_workers=N_WORKERS) as ex:
        futs = [ex.submit(solve_c2d_t14_cube, t) for t in tasks_c2d]
        for fut in as_completed(futs):
            ci, res, mod, dt_c = fut.result()
            if res is False:
                c2d_unsat += 1
            elif res is None:
                c2d_bud += 1
            else:
                c2d_sat += 1
                col_map = {
                    f"{a},{b},{c},{14-a-b-c}": (1 if orb_id[(a,b,c,14-a-b-c)] in mod else 0)
                    for a in range(15) for b in range(15 - a) for c in range(15 - a - b)
                }
                # Verify all [1..13]-corners!
                for k in range(1, 14):
                    rem = 14 - k
                    for a in range(rem + 1):
                        for b in range(rem + 1 - a):
                            for c in range(rem + 1 - a - b):
                                d = rem - a - b - c
                                vals = {
                                    col_map[f"{a+k},{b},{c},{d}"],
                                    col_map[f"{a},{b+k},{c},{d}"],
                                    col_map[f"{a},{b},{c+k},{d}"],
                                    col_map[f"{a},{b},{c},{d+k}"],
                                }
                                assert len(vals) == 2
                fn = OUT_DIR / "SAT_HJsym42_BRACKET13_T14_C2d.json"
                fn.write_text(json.dumps({"N": 14, "K": 13, "cells": col_map}, indent=2), encoding="utf-8")
                print(f"  *** HISTORIC BREAKTHROUGH: T_14^(4)|_{{1..13}} SAT (cube {ci}) => HJ_sym^[13](4,2) >= 15!! SAVED {fn.name} ***", flush=True)
                for f2 in futs:
                    f2.cancel()
                break
    print(f"  C2d_inv T_14^(4)|_{{1..13}} (128 cubes): UNSAT={c2d_unsat}, BUDGET={c2d_bud}, SAT={c2d_sat} ({time.perf_counter()-t2:.2f}s)", flush=True)

    # -----------------------------------------------------------------------
    # STAGE 3: 162-Cube Partition of Unrestricted Two-Sided T_18^(3)
    # -----------------------------------------------------------------------
    print("\n--- [STAGE 3] 162-CUBE PARTITION OF UNRESTRICTED TWO-SIDED T_18^(3) ---", flush=True)
    t3 = time.perf_counter()
    N18 = 18
    cells18 = [(a, b, N18 - a - b) for a in range(N18 + 1) for b in range(N18 + 1 - a)]
    idx18 = {pt: i for i, pt in enumerate(cells18)}
    c_center = idx18[(6, 6, 6)]
    c_adj = idx18[(7, 6, 5)]
    piv18 = [idx18[(6, 7, 5)], idx18[(5, 7, 6)], idx18[(7, 5, 6)], idx18[(6, 5, 7)]]
    # Note: (6,6,6)=0, (7,6,5) in {0,1} breaks S_3 color symmetry completely!
    # Also notice {(7,6,5), (6,7,5), (6,6,6)} is an upward corner from (6,6,5) of step 1!
    # Wait: when (6,6,6)=0 and (7,6,5)=0, (6,7,5) CANNOT be 0! That skips dead cubes automatically!
    tasks_t18 = []
    ci = 0
    for col_adj in (0, 1):
        for pcols in itertools.product((0, 1, 2), repeat=4):
            if col_adj == 0 and pcols[0] == 0:
                continue  # {(7,6,5), (6,7,5), (6,6,6)} would be all 0!
            fixed = [(c_center, 0), (c_adj, col_adj)] + list(zip(piv18, pcols))
            tasks_t18.append((ci, fixed, 1_500_000))
            ci += 1
    t18_unsat = 0; t18_bud = 0; t18_sat = 0
    with ProcessPoolExecutor(max_workers=N_WORKERS) as ex:
        futs = [ex.submit(solve_twosided_t18_cube, t) for t in tasks_t18]
        for fut in as_completed(futs):
            c_id, res, mod, dt_c = fut.result()
            if res is False:
                t18_unsat += 1
            elif res is None:
                t18_bud += 1
            else:
                t18_sat += 1
                def lit18(i, c): return i * 3 + c + 1
                col_map = {pt: next(c for c in range(3) if lit18(idx18[pt], c) in mod) for pt in cells18}
                for k in range(1, N18 + 1):
                    for a in range(N18 - k + 1):
                        for b in range(N18 - k + 1 - a):
                            c0 = N18 - k - a - b
                            assert len({col_map[(a+k,b,c0)], col_map[(a,b+k,c0)], col_map[(a,b,c0+k)]}) >= 2
                for k in range(1, N18 // 2 + 1):
                    rem = N18 - 2 * k
                    for y0 in range(rem + 1):
                        for y1 in range(rem + 1 - y0):
                            y2 = rem - y0 - y1
                            u0, u1, u2 = y0 + k, y1 + k, y2 + k
                            assert len({col_map[(u0-k,u1,u2)], col_map[(u0,u1-k,u2)], col_map[(u0,u1,u2-k)]}) >= 2
                rows = ["".join(str(col_map[(a, b, N18 - a - b)]) for b in range(N18 + 1 - a)) for a in range(N18 + 1)]
                fn = OUT_DIR / "SAT_UNRES_TWOSIDED_T18.json"
                fn.write_text(json.dumps({"N": N18, "rows": rows}, indent=2), encoding="utf-8")
                print(f"  *** HISTORIC BREAKTHROUGH: TWO-SIDED T_18^(3) SAT (cube {c_id}) => HJ_sym^pm(3,3) >= 19!! SAVED {fn.name} ***", flush=True)
                for f2 in futs:
                    f2.cancel()
                break
    print(f"  Two-Sided T_18^(3) ({len(tasks_t18)} non-trivial cubes): UNSAT={t18_unsat}, BUDGET={t18_bud}, SAT={t18_sat} ({time.perf_counter()-t3:.2f}s)", flush=True)
    if t18_sat == 0 and t18_bud == 0 and t18_unsat == len(tasks_t18):
        print("  *** HISTORIC DISPROOF OF COLLAPSE CONJECTURE AT (3,3): ALL CUBES OF TWO-SIDED T_18^(3) UNSAT => HJ_sym^pm(3,3) = 18 < 22!! ***", flush=True)
        (OUT_DIR / "CERT_UNSAT_TWOSIDED_T18_ALL_CUBES.json").write_text(
            json.dumps({"N": 18, "total_cubes": len(tasks_t18), "unsat_cubes": t18_unsat}, indent=2),
            encoding="utf-8",
        )

    # -----------------------------------------------------------------------
    # STAGE 4: 192-Cube B=5 Boundary-Shell Search on T_22^(3) (hunting HJ(3,3) >= 23!)
    # -----------------------------------------------------------------------
    print("\n--- [STAGE 4] 192-CUBE B=5 BOUNDARY-SHELL SEARCH ON T_22^(3) ---", flush=True)
    t4 = time.perf_counter()
    aff12_path = OUT_DIR / "SAT_33_AFFINE_C3_M12_K11.json"
    if aff12_path.exists():
        grid12 = json.loads(aff12_path.read_text(encoding="utf-8"))["grid"]
        tasks_b5 = []
        ci = 0
        for r0 in [1, 2, 4, 5, 7, 8, 10, 11]:
            for ccols in itertools.product((0, 1, 2), repeat=3):
                if len(set(ccols)) == 1:
                    continue  # Scale-22 extreme corner cannot be monochromatic!
                tasks_b5.append((r0, ci, ccols, grid12, 500_000))
                ci += 1
        b5_unsat = 0; b5_bud = 0; b5_sat = 0
        with ProcessPoolExecutor(max_workers=N_WORKERS) as ex:
            futs = [ex.submit(solve_b5_t22_cube, t) for t in tasks_b5]
            for fut in as_completed(futs):
                r0, c_id, res, mod, dt_c = fut.result()
                if res is False:
                    b5_unsat += 1
                elif res is None:
                    b5_bud += 1
                else:
                    b5_sat += 1
                    N22 = 22
                    cells22 = [(a, b, N22 - a - b) for a in range(N22 + 1) for b in range(N22 + 1 - a)]
                    idx22 = {pt: i for i, pt in enumerate(cells22)}
                    def lit22(i, c): return i * 3 + c + 1
                    col_map = {pt: next(c for c in range(3) if lit22(idx22[pt], c) in mod) for pt in cells22}
                    for k in range(1, N22 + 1):
                        for a in range(N22 - k + 1):
                            for b in range(N22 - k + 1 - a):
                                c0 = N22 - k - a - b
                                assert len({col_map[(a+k,b,c0)], col_map[(a,b+k,c0)], col_map[(a,b,c0+k)]}) >= 2
                    rows = ["".join(str(col_map[(a, b, N22 - a - b)]) for b in range(N22 + 1 - a)) for a in range(N22 + 1)]
                    fn = OUT_DIR / f"HISTORIC_SAT_T22_B5_r0_{r0}.json"
                    fn.write_text(json.dumps({"N": 22, "r0": r0, "B_shell": 5, "rows": rows}, indent=2), encoding="utf-8")
                    print(f"  *** WORLD-RECORD BREAKTHROUGH: T_22^(3) SAT => HJ(3,3) >= 23!! SAVED {fn.name} ***", flush=True)
                    for f2 in futs:
                        f2.cancel()
                    break
        print(f"  B=5 Shell T_22^(3) ({len(tasks_b5)} cubes): UNSAT={b5_unsat}, BUDGET={b5_bud}, SAT={b5_sat} ({time.perf_counter()-t4:.2f}s)", flush=True)

    print(f"\n=== DEEP CUBE-AND-CONQUER COMPLETE ({time.perf_counter()-t_start:.2f}s total) ===", flush=True)


if __name__ == "__main__":
    main()
