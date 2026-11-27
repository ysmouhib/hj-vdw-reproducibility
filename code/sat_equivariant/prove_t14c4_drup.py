#!/usr/bin/env python3
"""
prove_t14c4_drup.py -- Independent from-scratch verification & DRUP proof for t14c4 UNSAT
(C4-flip equivariant 2-colouring of T_14^(4)), using cadical300 (independent of cadical195).
Also verifies the generated DRUP proof with an independent unit-propagation checker.
"""
import json
import sys
import time
from pathlib import Path

from pysat.solvers import Solver

OUT = Path(__file__).resolve().parent / "out"
OUT.mkdir(parents=True, exist_ok=True)


def build_t14c4_independent():
    """Completely independent construction of C4-flip on T_14^(4)."""
    n = 14
    cells = []
    for a in range(n + 1):
        for b in range(n + 1 - a):
            for c in range(n + 1 - a - b):
                d = n - a - b - c
                cells.append((a, b, c, d))
    assert len(cells) == 680

    # sigma(a,b,c,d) = (b,c,d,a), c(sigma(v)) = 1 - c(v)
    def sigma(v):
        return (v[1], v[2], v[3], v[0])

    rep_map = {}   # cell -> (var_id_1based, parity_flip 0 or 1)
    nvars = 0
    for v in cells:
        if v in rep_map:
            continue
        nvars += 1
        cur = v
        for step in range(4):
            flip = step & 1
            if cur in rep_map:
                assert rep_map[cur] == (nvars, flip), f"Inconsistent orbit at {cur}"
            else:
                rep_map[cur] = (nvars, flip)
            cur = sigma(cur)
    assert nvars == 172

    def lit_is_color(v, col):
        # literal that is TRUE iff color(v) == col
        vid, flip = rep_map[v]
        # color(v) = x_vid XOR flip, so color(v) == col <=> x_vid == (col ^ flip)
        return vid if (col ^ flip) == 1 else -vid

    # Generate all 2380 corners (v + k*e_i)_{i=0..3}
    clauses = []
    ncorners = 0
    for k in range(1, n + 1):
        rem = n - k
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                for c in range(rem + 1 - a - b):
                    d = rem - a - b - c
                    ncorners += 1
                    pts = [(a + k, b, c, d), (a, b + k, c, d), (a, b, c + k, d), (a, b, c, d + k)]
                    for col in (0, 1):
                        cl = set()
                        taut = False
                        for p in pts:
                            l = -lit_is_color(p, col)
                            if -l in cl:
                                taut = True
                                break
                            cl.add(l)
                        if not taut:
                            clauses.append(sorted(cl))
    assert ncorners == 2380
    # Global colour-flip symmetry breaking: c(0,0,0,14) = 0
    # Valid because replacing c with 1-c preserves both corner-freeness and C4-flip equivariance!
    clauses.append([lit_is_color((0, 0, 0, 14), 0)])
    return nvars, clauses


def verify_rup_proof(orig_clauses, proof_lines):
    """Independent RUP proof verifier (handles additions and 'd ' deletions)."""
    active = []
    # Deduplicate initial clauses into frozensets -> list of active clauses with counts
    # Keep as list + watch/scan; 4713 + proof clauses on 172 vars is tiny!
    clause_set = {}
    for cl in orig_clauses:
        key = tuple(sorted(set(cl)))
        clause_set[key] = clause_set.get(key, 0) + 1

    def check_rup(cl):
        # Negate every literal in cl and run unit propagation until conflict
        assign = {}
        queue = []
        for l in cl:
            if -l in assign:
                return True  # tautology
            if l not in assign:
                assign[-l] = True
                queue.append(-l)
        # Iterate fixpoint over active clauses
        changed = True
        while changed:
            changed = False
            for c in clause_set:
                sat = False
                unassigned = []
                for l in c:
                    if l in assign:
                        sat = True
                        break
                    if -l not in assign:
                        unassigned.append(l)
                        if len(unassigned) > 1:
                            break
                if sat:
                    continue
                if len(unassigned) == 0:
                    return True  # conflict derived!
                if len(unassigned) == 1:
                    u = unassigned[0]
                    if -u in assign:
                        return True
                    if u not in assign:
                        assign[u] = True
                        changed = True
        return False

    n_add = 0
    n_del = 0
    derived_empty = False
    for line in proof_lines:
        s = line.strip()
        if not s:
            continue
        toks = s.split()
        if toks[0] == "d":
            lits = [int(x) for x in toks[1:] if x != "0"]
            key = tuple(sorted(set(lits)))
            if key in clause_set:
                clause_set[key] -= 1
                if clause_set[key] <= 0:
                    del clause_set[key]
            n_del += 1
        else:
            lits = [int(x) for x in toks if x != "0"]
            if not check_rup(lits):
                return False, f"RUP check failed at added clause #{n_add}: {lits}"
            n_add += 1
            if len(lits) == 0:
                derived_empty = True
                break
            key = tuple(sorted(set(lits)))
            clause_set[key] = clause_set.get(key, 0) + 1
    return derived_empty, f"verified empty clause after {n_add} additions, {n_del} deletions"


def main():
    nvars, clauses = build_t14c4_independent()
    print(f"INDEPENDENT t14c4: vars={nvars} clauses={len(clauses)}", flush=True)
    # Write DIMACS CNF
    cnf_path = OUT / "t14c4_independent.cnf"
    with cnf_path.open("w") as f:
        f.write(f"p cnf {nvars} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")

    # Try cadical300 first (or cadical195 if cadical300 lacks proof support)
    solver_name = sys.argv[1] if len(sys.argv) > 1 else "cadical300"
    want_proof = "--proof" in sys.argv
    print(f"SOLVING t14c4 with {solver_name} (with_proof={want_proof})...", flush=True)
    t0 = time.perf_counter()
    with Solver(name=solver_name, bootstrap_with=clauses, with_proof=want_proof) as S:
        res = S.solve()
        dt = time.perf_counter() - t0
        print(f"RESULT t14c4 {solver_name} {'SAT' if res else 'UNSAT'} solve={dt:.2f}s", flush=True)
        if not res and want_proof:
            proof = S.get_proof()
            p_path = OUT / f"t14c4_{solver_name}.drup"
            p_path.write_text("\n".join(proof) + "\n")
            print(f"PROOF saved: {p_path} ({len(proof)} lines)", flush=True)
            t1 = time.perf_counter()
            ok, msg = verify_rup_proof(clauses, proof)
            print(f"PROOF CHECK: ok={ok} ({msg}) in {time.perf_counter()-t1:.2f}s", flush=True)


if __name__ == "__main__":
    main()
