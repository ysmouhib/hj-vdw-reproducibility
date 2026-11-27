"""
Parallel 16-core Cube-and-Conquer SAT solver for T_{14}^{(4)} under pure C4-flip
symmetry: c(sigma(a)) = 1 - c(a) for the 4-cycle sigma = (1 2 3 4).
Resolves the open timeout at n = 14 reported in HJ3r_addendum/note.tex (line 95).
"""
import time
import multiprocessing as mp
from pysat.solvers import Cadical195


def generate_simplex_T4(n):
    pts = []
    for a1 in range(n + 1):
        for a2 in range(n + 1 - a1):
            for a3 in range(n + 1 - a1 - a2):
                a4 = n - a1 - a2 - a3
                pts.append((a1, a2, a3, a4))
    return pts


def sigma_c4(pt):
    # 4-cycle (1 2 3 4): shifts coordinates cyclically
    return (pt[1], pt[2], pt[3], pt[0])


def build_c4_flip_cnf(n):
    pts = generate_simplex_T4(n)
    pt_to_idx = {pt: i for i, pt in enumerate(pts)}

    # Build orbits under sigma_c4 with flip parity:
    # c(sigma^k(pt)) = c(pt) XOR (k % 2)
    orbit_var = {}  # pt -> (var_id, sign_flip) where sign_flip in {0, 1}
    next_var = 1
    period2_vars = []
    period4_vars = []

    for pt in pts:
        if pt in orbit_var:
            continue
        cur = pt
        orb = []
        for k in range(4):
            orb.append((cur, k % 2))
            cur = sigma_c4(cur)
        # Check consistency if orbit size < 4
        seen = {}
        for p_item, parity in orb:
            if p_item in seen:
                if seen[p_item] != parity:
                    raise ValueError(f"Fixed point parity contradiction at {p_item}")
            else:
                seen[p_item] = parity
        var_id = next_var
        next_var += 1
        if len(seen) == 2:
            period2_vars.append(var_id)
        else:
            period4_vars.append(var_id)
        for p_item, parity in seen.items():
            orbit_var[p_item] = (var_id, parity)

    def get_lit(pt, val):
        """Returns literal that is True iff c(pt) == val (val in {0, 1})."""
        var_id, flip = orbit_var[pt]
        # c(pt) = x_{var_id} XOR flip
        # We want x_{var_id} XOR flip == val  <=>  x_{var_id} == (val XOR flip)
        target_x = val ^ flip
        return var_id if target_x == 1 else -var_id

    # Generate all corners C_{k, v} for k >= 1, v in T_{n-k}^{(4)}
    clauses_set = set()
    tautologies = 0
    for k in range(1, n + 1):
        base_pts = generate_simplex_T4(n - k)
        for v in base_pts:
            c_pts = [
                (v[0] + k, v[1], v[2], v[3]),
                (v[0], v[1] + k, v[2], v[3]),
                (v[0], v[1], v[2] + k, v[3]),
                (v[0], v[1], v[2], v[3] + k),
            ]
            # Forbid all 0 (at least one is 1) and forbid all 1 (at least one is 0)
            for forbidden_val in (0, 1):
                lits = [get_lit(p_item, 1 - forbidden_val) for p_item in c_pts]
                # Check if tautological (both v and -v present)
                s_lits = set(lits)
                if any(-l in s_lits for l in s_lits):
                    tautologies += 1
                    continue
                clauses_set.add(tuple(sorted(s_lits)))

    clauses = [list(c) for c in sorted(clauses_set)]
    return next_var - 1, period2_vars, period4_vars, clauses, orbit_var, pts


def solve_cube(args):
    cube_id, assumptions, clauses = args
    t0 = time.time()
    with Cadical195(bootstrap_with=clauses) as solver:
        res = solver.solve(assumptions=assumptions)
        dt = time.time() - t0
        model = solver.get_model() if res else None
        return cube_id, assumptions, res, dt, model


def main():
    for n in (13, 14, 15):
        nvars, p2, p4, clauses, _, _ = build_c4_flip_cnf(n)
        print(f"T_{n}^(4) pure C4-flip: {nvars} orbit vars (period-2: {len(p2)}, period-4: {len(p4)}), {len(clauses)} unique clauses")

    # Now solve T_14^(4) via parallel Cube-and-Conquer across 16 cores!
    nvars, p2, p4, clauses, orbit_var, pts = build_c4_flip_cnf(14)
    # Pick the 4 period-2 variables + 2 highest-frequency period-4 variables = 6 vars (64 cubes)
    from collections import Counter
    freq = Counter()
    for c in clauses:
        for l in c:
            freq[abs(l)] += 1
    top_vars = [v for v, _ in freq.most_common(6)]
    print(f"\nCube-and-Conquer on T_14^(4) splitting on top 6 variables {top_vars} (64 cubes across 16 cores)...")

    tasks = []
    for mask in range(64):
        assump = [top_vars[i] if (mask >> i) & 1 else -top_vars[i] for i in range(6)]
        tasks.append((mask, assump, clauses))

    t_start = time.time()
    sat_found = None
    with mp.Pool(processes=16) as pool:
        for cube_id, assump, res, dt, model in pool.imap_unordered(solve_cube, tasks):
            status = "SAT" if res else "UNSAT"
            print(f"  Cube {cube_id:2d}/64: {status} in {dt:.2f}s (total elapsed {time.time()-t_start:.2f}s)", flush=True)
            if res:
                sat_found = (cube_id, model)
                pool.terminate()
                break

    if sat_found is not None:
        print(f"\n[BREAKTHROUGH] T_14^(4) pure C4-flip is SAT! Cube {sat_found[0]}")
    else:
        print(f"\n[EXACT THRESHOLD PROVED] All 64 cubes of T_14^(4) pure C4-flip are UNSAT in {time.time()-t_start:.2f}s wall time!")


if __name__ == "__main__":
    main()
