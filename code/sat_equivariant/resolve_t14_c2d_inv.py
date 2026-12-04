#!/usr/bin/env python3
"""
resolve_t14_c2d_inv.py --
  Normalizer V_4 x C_2 Lex-Leader Symmetry Breaking & Equivariant Resolution for
  C_2^diag = <(12)(34)> (color-preserving and color-flip) on T_13^(4) and T_14^(4).

Author: Younes Mouhib (ysmouhib@gmail.com)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import multiprocessing as mp
import random
import sys
import time
from collections import Counter
from pathlib import Path

from pysat.solvers import Cadical195

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from prove_t14c4_drup import verify_rup_proof  # noqa: E402
from resolve_v4_flip import build_equivariant_cnf, generate_group, verify_equivariant_witness  # noqa: E402

ROOT = HERE.parents[1]
OUT_CERT = ROOT / "certificates" / "sat_unsat" / "c2d_equivariant_resolution.json"


def build_c2d_with_normalizer_sb(n: int, flip: bool, add_sb: bool = True, max_lex_vars: int = 24):
    gens = [((1, 0, 3, 2), (1, 0) if flip else (0, 1))]
    nvars, _, clauses, cells, rep_map, group = build_equivariant_cnf(n, gens, sym_break=False)
    if not add_sb:
        return nvars, clauses, cells, rep_map, group, nvars

    norm_gens = [
        ((1, 0, 2, 3), (0, 1)),
        ((2, 3, 0, 1), (0, 1)),
        ((0, 1, 2, 3), (1, 0)),
    ]
    norm_group = generate_group(norm_gens, r=2)

    freq = Counter(abs(l) for cl in clauses for l in cl)
    var_order = [v for v, _ in sorted(freq.items(), key=lambda kv: (-kv[1], kv[0]))]
    for v in range(1, nvars + 1):
        if v not in freq:
            var_order.append(v)

    orb_cells: dict[int, list[tuple[tuple[int, ...], int]]] = {}
    rep_cell: dict[int, tuple[int, ...]] = {}
    for pt, (vid, f_orb) in rep_map.items():
        orb_cells.setdefault(vid, []).append((pt, f_orb))
        if f_orb == 0 and vid not in rep_cell:
            rep_cell[vid] = pt

    seen_acts = set()
    sb_clauses: list[list[int]] = []
    next_aux = nvars + 1

    sb_clauses.append([-var_order[0]])

    for perm, cperm in norm_group:
        eps = cperm[0]
        img = {}
        for v in range(1, nvars + 1):
            pt = rep_cell[v]
            q = (pt[perm[0]], pt[perm[1]], pt[perm[2]], pt[perm[3]])
            vj, fj = rep_map[q]
            t_flip = fj ^ eps
            img[v] = (vj, t_flip)
            for pt2, f2 in orb_cells[v]:
                q2 = (pt2[perm[0]], pt2[perm[1]], pt2[perm[2]], pt2[perm[3]])
                vj2, fj2 = rep_map[q2]
                assert vj2 == vj and (fj2 ^ eps ^ f2) == t_flip
        act_key = tuple(img[v] for v in range(1, nvars + 1))
        if act_key in seen_acts:
            continue
        seen_acts.add(act_key)
        if all(img[v] == (v, 0) for v in range(1, nvars + 1)):
            continue

        eff_vars = [v for v in var_order if img[v] != (v, 0)][:max_lex_vars]
        if not eff_vars:
            continue
        v0 = eff_vars[0]
        j0, f0 = img[v0]
        if j0 == v0 and f0 == 1:
            sb_clauses.append([-v0])
            continue

        prev_same = None
        for idx_p, v in enumerate(eff_vars):
            vj, fj = img[v]
            lit_g = -vj if fj else vj
            if prev_same is None:
                sb_clauses.append([-v, lit_g])
            else:
                sb_clauses.append([-prev_same, -v, lit_g])
            if idx_p + 1 < len(eff_vars):
                if vj == v and fj == 1:
                    break
                next_same = next_aux
                next_aux += 1
                if prev_same is None:
                    sb_clauses.append([v, lit_g, next_same])
                    sb_clauses.append([-v, -lit_g, next_same])
                else:
                    sb_clauses.append([-prev_same, v, lit_g, next_same])
                    sb_clauses.append([-prev_same, -v, -lit_g, next_same])
                prev_same = next_same

    all_clauses = clauses + sb_clauses
    return nvars, all_clauses, cells, rep_map, group, next_aux - 1


def sanity_check_soundness():
    checks = []
    # Note: for even n, C_2^diag-flip has fixed cells (a, a, c, c) with 2a + 2c = n (Lean: no_double_transposition_flip_even),
    # so flip=True only exists on odd n (check n=5, 7, 9); flip=False exists for both parities (check n=6, 7, 8).
    cases = [(6, False), (7, False), (8, False), (5, True), (7, True), (9, True)]
    for n, flip in cases:
        _, cl0, _, _, _, _ = build_c2d_with_normalizer_sb(n, flip, add_sb=False)
        nv, cl1, cells1, rm1, grp1, totv = build_c2d_with_normalizer_sb(n, flip, add_sb=True)
        with Cadical195(bootstrap_with=cl0) as s0:
            r0 = s0.solve()
        with Cadical195(bootstrap_with=cl1) as s1:
            r1 = s1.solve()
            m1 = s1.get_model() if r1 else None
        assert r0 == r1, f"SB soundness mismatch at n={n}, flip={flip}: {r0} vs {r1}"
        if r1 is True:
            verify_equivariant_witness(cells1, rm1, grp1, n, m1[:nv])
        checks.append({"n": n, "flip": flip, "sat": r1, "nvars": nv, "tot_vars_with_sb": totv})
    return checks


def walksat_probe(clauses, nvars: int, restarts: int = 10, max_flips: int = 60_000, seed: int = 42):
    rng = random.Random(seed)
    best_unsat = len(clauses)
    t0 = time.perf_counter()
    pos_occ = [[] for _ in range(nvars + 1)]
    neg_occ = [[] for _ in range(nvars + 1)]
    for ci, cl in enumerate(clauses):
        for l in cl:
            if l > 0:
                pos_occ[l].append(ci)
            else:
                neg_occ[-l].append(ci)
    for _ in range(restarts):
        val = [False] + [rng.random() < 0.5 for _ in range(nvars)]
        sat_cnt = [0] * len(clauses)
        unsat = []
        pos_in_unsat = [-1] * len(clauses)
        for ci, cl in enumerate(clauses):
            sc = sum(1 for l in cl if (val[l] if l > 0 else not val[-l]))
            sat_cnt[ci] = sc
            if sc == 0:
                pos_in_unsat[ci] = len(unsat)
                unsat.append(ci)
        for _fl in range(max_flips):
            if not unsat:
                return True, 0, time.perf_counter() - t0, [int(b) for b in val[1:]]
            if len(unsat) < best_unsat:
                best_unsat = len(unsat)
            ci = unsat[rng.randrange(len(unsat))]
            cl = clauses[ci]
            if rng.random() < 0.35:
                v = abs(cl[rng.randrange(len(cl))])
            else:
                best_v = abs(cl[0])
                best_b = 10**9
                for l in cl:
                    cand = abs(l)
                    to_f = pos_occ[cand] if val[cand] else neg_occ[cand]
                    brk = sum(1 for c2 in to_f if sat_cnt[c2] == 1)
                    if brk < best_b:
                        best_b = brk
                        best_v = cand
                v = best_v
            old = val[v]
            val[v] = not old
            gain_list = neg_occ[v] if old else pos_occ[v]
            lose_list = pos_occ[v] if old else neg_occ[v]
            for c2 in gain_list:
                if sat_cnt[c2] == 0:
                    idx_u = pos_in_unsat[c2]
                    last_u = unsat.pop()
                    if idx_u < len(unsat):
                        unsat[idx_u] = last_u
                        pos_in_unsat[last_u] = idx_u
                    pos_in_unsat[c2] = -1
                sat_cnt[c2] += 1
            for c2 in lose_list:
                sat_cnt[c2] -= 1
                if sat_cnt[c2] == 0:
                    pos_in_unsat[c2] = len(unsat)
                    unsat.append(c2)
    return False, best_unsat, time.perf_counter() - t0, None


def _cube_worker(args):
    cid, n, flip, add_sb, assump, bud, need_proof = args
    nvars, clauses, cells, rep_map, group, _ = build_c2d_with_normalizer_sb(n, flip, add_sb=add_sb)
    c_clauses = clauses + [[x] for x in assump] if assump else clauses
    t0 = time.perf_counter()
    with Cadical195(bootstrap_with=c_clauses, with_proof=need_proof) as S:
        if bud is not None:
            S.conf_budget(bud)
            res = S.solve_limited()
        else:
            res = S.solve()
        sdt = time.perf_counter() - t0
        if res is True:
            m = S.get_model()
            verify_equivariant_witness(cells, rep_map, group, n, m[:nvars])
            return {
                "cube_id": cid,
                "assumptions": assump,
                "status": "SAT",
                "solve_seconds": round(sdt, 4),
                "model_orbit_bits": [int(v > 0) for v in m[:nvars]],
            }
        if res is False:
            rec = {"cube_id": cid, "assumptions": assump, "status": "UNSAT", "solve_seconds": round(sdt, 4)}
            if need_proof:
                proof = S.get_proof()
                t1 = time.perf_counter()
                ok_rup, msg = verify_rup_proof(c_clauses, proof)
                assert ok_rup, f"Cube {cid} RUP failed: {msg}"
                drup_sha = hashlib.sha256(("\n".join(proof) + "\n").encode("utf-8")).hexdigest()
                rec.update({
                    "rup_verified": True,
                    "rup_verify_seconds": round(time.perf_counter() - t1, 4),
                    "n_proof_lines": len(proof),
                    "proof_sha256": drup_sha,
                    "rup_msg": msg,
                })
            return rec
        return {"cube_id": cid, "assumptions": assump, "status": "UNKNOWN", "solve_seconds": round(sdt, 4)}


def run_parallel_cubes(label: str, n: int, flip: bool, cube_depth: int, budget: int | None, need_proof: bool, workers: int):
    nvars, clauses, _, _, _, totv = build_c2d_with_normalizer_sb(n, flip, add_sb=True)
    unit_vars = {abs(cl[0]) for cl in clauses if len(cl) == 1}
    freq = Counter(abs(l) for cl in clauses for l in cl if abs(l) <= nvars and abs(l) not in unit_vars)
    top_vars = [v for v, _ in freq.most_common(cube_depth)]
    cubes = [[top_vars[i] if (m >> i) & 1 else -top_vars[i] for i in range(cube_depth)] for m in range(1 << cube_depth)]
    print(
        f"[{label}] n={n} flip={flip} orb_vars={nvars} tot_vars={totv} clauses={len(clauses)} "
        f"cubes={len(cubes)} top_vars={top_vars} budget={budget}",
        flush=True,
    )
    t0 = time.perf_counter()
    tasks = [(cid, n, flip, True, cubes[cid], budget, need_proof) for cid in range(len(cubes))]
    with mp.Pool(workers) as pool:
        recs = pool.map(_cube_worker, tasks)
    wall = time.perf_counter() - t0
    counts = Counter(r["status"] for r in recs)
    print(f"  -> [{label}] wall={wall:.1f}s counts={dict(counts)}", flush=True)
    return {
        "label": label,
        "n": n,
        "flip": flip,
        "n_orbits": nvars,
        "n_vars_with_normalizer_sb": totv,
        "n_clauses": len(clauses),
        "branching_vars": top_vars,
        "n_cubes": len(cubes),
        "conf_budget_per_cube": budget,
        "wall_clock_seconds": round(wall, 2),
        "cube_counts": dict(counts),
        "all_unsat": counts.get("UNSAT", 0) == len(cubes),
        "sat_found": counts.get("SAT", 0) > 0,
        "all_cubes_rup_verified": need_proof and all(r.get("rup_verified") for r in recs),
        "total_proof_lines": sum(r.get("n_proof_lines", 0) for r in recs) if need_proof else 0,
        "cubes": recs,
    }


def main():
    ap = argparse.ArgumentParser(description="Resolve C2d equivariant subgroups on T_13 and T_14 with V4xC2 normalizer SB.")
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--t13-budget", type=int, default=1_000_000)
    ap.add_argument("--t14-budget", type=int, default=600_000)
    ap.add_argument("--t14-depth", type=int, default=6)
    args = ap.parse_args()

    print("[1/4] Checking V_4 x C_2 normalizer SB soundness on n = 6, 7, 8 ...", flush=True)
    sb_checks = sanity_check_soundness()
    print(f"  Soundness OK ({len(sb_checks)} cases): {sb_checks}", flush=True)

    print("[2/4] Resolving T_13^(4) C2d_inv & C2d_flip (16 cubes, with_proof=True) ...", flush=True)
    res_t13_inv = run_parallel_cubes("t13_C2d_inv", 13, flip=False, cube_depth=4, budget=args.t13_budget, need_proof=True, workers=args.workers)
    res_t13_flip = run_parallel_cubes("t13_C2d_flip", 13, flip=True, cube_depth=4, budget=args.t13_budget, need_proof=True, workers=args.workers)

    print("[3/4] WalkSAT/Tabu probe on T_14^(4) C2d_inv (normalizer SB) ...", flush=True)
    nv14, cl14, cells14, rm14, grp14, tot14 = build_c2d_with_normalizer_sb(14, flip=False, add_sb=True)
    ws_sat, ws_min_unsat, ws_dt, ws_bits = walksat_probe(cl14, tot14, restarts=10, max_flips=60_000)
    if ws_sat and ws_bits is not None:
        verify_equivariant_witness(cells14, rm14, grp14, 14, [i + 1 if b else -(i + 1) for i, b in enumerate(ws_bits[:nv14])])
    print(f"  WalkSAT T_14 C2d_inv: sat={ws_sat}, min_unsat_corners={ws_min_unsat} [{ws_dt:.1f}s]", flush=True)

    print("[4/4] 64-cube normalizer-broken CaDiCaL run on T_14^(4) C2d_inv ...", flush=True)
    res_t14_inv = run_parallel_cubes("T14_C2d_inv", 14, flip=False, cube_depth=args.t14_depth, budget=args.t14_budget, need_proof=False, workers=args.workers)

    payload = {
        "schema": "hj42-c2d-equivariant-resolution-v1",
        "author": "Younes Mouhib",
        "symmetry_group": "C_2^diag = <(12)(34)> with V_4 x C_2 = (N_{S_4}(C_2^diag)/C_2^diag) x C_2 lex-leader breaking",
        "soundness_checks_n6_7_8": sb_checks,
        "t13_C2d_inv": res_t13_inv,
        "t13_C2d_flip": res_t13_flip,
        "t14_walksat_probe": {"sat": ws_sat, "min_unsat_clauses": ws_min_unsat, "seconds": round(ws_dt, 2)},
        "T14_C2d_inv": res_t14_inv,
    }
    OUT_CERT.parent.mkdir(parents=True, exist_ok=True)
    OUT_CERT.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Saved -> {OUT_CERT}", flush=True)


if __name__ == "__main__":
    main()
