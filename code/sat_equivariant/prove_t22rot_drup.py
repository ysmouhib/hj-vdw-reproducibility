#!/usr/bin/env python3
"""
prove_t22rot_drup.py -- Independent from-scratch encoding & cadical300 DRUP proof
for t22rot UNSAT ((012)-rotation-equivariant 3-colouring of T_22^(3)).
"""
import sys
import time
from pathlib import Path

from pysat.solvers import Solver

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prove_t14c4_drup import verify_rup_proof  # noqa: E402

OUT = Path(__file__).resolve().parent / "out"
OUT.mkdir(parents=True, exist_ok=True)


def build_t22rot_independent():
    n = 22
    cells = []
    for a in range(n + 1):
        for b in range(n + 1 - a):
            c = n - a - b
            cells.append((a, b, c))
    assert len(cells) == 276

    def rho(v):
        return (v[1], v[2], v[0])

    # Every orbit has size 3 since 3 does not divide 22.
    # c(rho^s(rep)) = (c(rep) + s) mod 3
    rep_map = {}
    n_orbs = 0
    for v in cells:
        if v in rep_map:
            continue
        cur = v
        for s in range(3):
            assert cur not in rep_map
            rep_map[cur] = (n_orbs, s)
            cur = rho(cur)
        n_orbs += 1
    assert n_orbs == 92

    X = lambda orb, col: orb * 3 + col + 1  # 1..276

    def lit_is_color(v, col):
        orb, shift = rep_map[v]
        base_col = (col - shift) % 3
        return X(orb, base_col)

    clauses = []
    # Exactly one colour per orbit rep
    for orb in range(n_orbs):
        clauses.append([X(orb, 0), X(orb, 1), X(orb, 2)])
        clauses.append([-X(orb, 0), -X(orb, 1)])
        clauses.append([-X(orb, 0), -X(orb, 2)])
        clauses.append([-X(orb, 1), -X(orb, 2)])

    # All 2024 corners
    ncorners = 0
    for k in range(1, n + 1):
        rem = n - k
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                c = rem - a - b
                ncorners += 1
                pts = [(a + k, b, c), (a, b + k, c), (a, b, c + k)]
                for col in range(3):
                    cl = sorted({-lit_is_color(p, col) for p in pts})
                    clauses.append(cl)
    assert ncorners == 2024

    # Global cyclic colour shift symmetry breaking: c(0,0,22) = 0
    clauses.append([lit_is_color((0, 0, 22), 0)])
    return n_orbs * 3, clauses


def main():
    nvars, clauses = build_t22rot_independent()
    print(f"INDEPENDENT t22rot: vars={nvars} clauses={len(clauses)}", flush=True)
    cnf_path = OUT / "t22rot_independent.cnf"
    with cnf_path.open("w") as f:
        f.write(f"p cnf {nvars} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")

    solver_name = sys.argv[1] if len(sys.argv) > 1 else "cadical300"
    want_proof = "--proof" in sys.argv
    print(f"SOLVING t22rot with {solver_name} (with_proof={want_proof})...", flush=True)
    t0 = time.perf_counter()
    with Solver(name=solver_name, bootstrap_with=clauses, with_proof=want_proof) as S:
        res = S.solve()
        dt = time.perf_counter() - t0
        print(f"RESULT t22rot {solver_name} {'SAT' if res else 'UNSAT'} solve={dt:.2f}s", flush=True)
        if not res and want_proof:
            proof = S.get_proof()
            p_path = OUT / f"t22rot_{solver_name}.drup"
            p_path.write_text("\n".join(proof) + "\n")
            print(f"PROOF saved: {p_path} ({len(proof)} lines)", flush=True)
            t1 = time.perf_counter()
            ok, msg = verify_rup_proof(clauses, proof)
            print(f"PROOF CHECK: ok={ok} ({msg}) in {time.perf_counter()-t1:.2f}s", flush=True)


if __name__ == "__main__":
    main()
