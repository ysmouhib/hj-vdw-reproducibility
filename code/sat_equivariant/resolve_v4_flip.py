#!/usr/bin/env python3
"""
resolve_v4_flip.py -- Self-contained equivariant SAT/UNSAT prover & cube probe for
S_4 x C_2 subgroups on T_13^(4) and T_14^(4):
  - t13_V4_flip   (140 orbit vars): unconditional 16-cube UNSAT + 2WL DRUP verification
  - t13_C2d_inv   (280 orbit vars): high-budget Cadical195 probe
  - t13_C2d_flip  (280 orbit vars): high-budget Cadical195 probe
  - T14_C2d_inv   (344 orbit vars): parallel 8-worker 64-cube probe (conf_budget=1.5M/cube)

Saves full results to certificates/sat_unsat/equivariant_probes_v4_c2d.json (LF).
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import os
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

from pysat.solvers import Solver

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prove_t14c4_drup import get_fast_rup_checker, verify_rup_proof_python_2wl  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
OUT_CERT = ROOT / "certificates" / "sat_unsat" / "equivariant_probes_v4_c2d.json"
OUT_DIR = Path(__file__).resolve().parent / "out"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def generate_group(gens: list[tuple[tuple[int, int, int, int], tuple[int, int]]], r: int = 2):
    ident = ((0, 1, 2, 3), tuple(range(r)))
    group = {ident}
    queue = [ident]
    while queue:
        p1, c1 = queue.pop()
        for p2, c2 in gens + list(group):
            # Apply g2 then g1: c(p1(p2(v))) = c1[c2[c(v)]], (p1(p2(v)))_b = v_{p2[p1[b]]}
            np_perm = tuple(p2[p1[a]] for a in range(4))
            nc_perm = tuple(c1[c2[k]] for k in range(r))
            elt = (np_perm, nc_perm)
            if elt not in group:
                group.add(elt)
                queue.append(elt)
    return sorted(group)


def build_equivariant_cnf(n: int, gens: list[tuple[tuple[int, int, int, int], tuple[int, int]]], sym_break: bool = True):
    cells = [
        (a, b, c, n - a - b - c)
        for a in range(n + 1)
        for b in range(n + 1 - a)
        for c in range(n + 1 - a - b)
    ]
    idx = {pt: i for i, pt in enumerate(cells)}
    group = generate_group(gens, r=2)

    rep_map = {}  # cell -> (var_id_1based, flip_01)
    nvars = 0
    for pt in cells:
        if pt in rep_map:
            continue
        nvars += 1
        seen = {}
        for perm, cperm in group:
            q = (pt[perm[0]], pt[perm[1]], pt[perm[2]], pt[perm[3]])
            flip = cperm[0]  # 0 => same colour as rep; 1 => 1 - colour(rep)
            if q in seen:
                if seen[q] != flip:
                    raise ValueError(f"Orbit inconsistency at {q}")
            else:
                seen[q] = flip
        for q, flip in seen.items():
            rep_map[q] = (nvars, flip)

    def lit_is_color(pt, col: int) -> int:
        vid, flip = rep_map[pt]
        return vid if (col ^ flip) == 1 else -vid

    cl_set = set()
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
                        s = set()
                        taut = False
                        for p in pts:
                            lit = -lit_is_color(p, col)
                            if -lit in s:
                                taut = True
                                break
                            s.add(lit)
                        if not taut:
                            cl_set.add(tuple(sorted(s)))
    clauses = [list(c) for c in sorted(cl_set)]
    if sym_break:
        # Global colour flip 0 <-> 1 commutes with every element of S_4 x C_2,
        # so fixing variable 1 = False breaks global colour-flip symmetry without loss of generality.
        clauses.append([-1])
    return nvars, len(clauses), clauses, cells, rep_map, group


def verify_equivariant_witness(cells, rep_map, group, n: int, model: list[int]) -> dict:
    pos = {l for l in model if l > 0}
    col = {}
    for pt in cells:
        vid, flip = rep_map[pt]
        col[pt] = (1 if vid in pos else 0) ^ flip

    bad_corners = 0
    for k in range(1, n + 1):
        rem = n - k
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                for c in range(rem + 1 - a - b):
                    d = rem - a - b - c
                    pts = [(a + k, b, c, d), (a, b + k, c, d), (a, b, c + k, d), (a, b, c, d + k)]
                    if len({col[p] for p in pts}) == 1:
                        bad_corners += 1

    bad_equiv = 0
    for perm, cperm in group:
        for pt in cells:
            q = (pt[perm[0]], pt[perm[1]], pt[perm[2]], pt[perm[3]])
            if col[q] != cperm[col[pt]]:
                bad_equiv += 1
    assert bad_corners == 0 and bad_equiv == 0, f"bad_corners={bad_corners}, bad_equiv={bad_equiv}"
    return {"cells": [list(p) for p in cells], "colours": [col[p] for p in cells]}


def solve_v4_one_drup(cid: int, cube_depth: int, drup_out: Path, stats_out: Path):
    v4f = [((1, 0, 3, 2), (0, 1)), ((2, 3, 0, 1), (1, 0))]
    _, _, clauses, _, _, _ = build_equivariant_cnf(13, v4f, sym_break=True)
    unit_vars = {abs(cl[0]) for cl in clauses if len(cl) == 1}
    freq = Counter(abs(l) for cl in clauses for l in cl if abs(l) not in unit_vars)
    top_vars = [v for v, _ in freq.most_common(cube_depth)]
    assump = [top_vars[i] if (cid >> i) & 1 else -top_vars[i] for i in range(cube_depth)]
    c_clauses = clauses + [[x] for x in assump]
    t0 = time.perf_counter()
    S = Solver(name="cadical195", bootstrap_with=c_clauses, with_proof=True)
    res = S.solve()
    sdt = time.perf_counter() - t0
    assert res is False, f"v4 cube {cid} returned {res}"
    proof = S.get_proof()
    drup_bytes = ("\n".join(proof) + "\n").encode("utf-8")
    drup_out.write_bytes(drup_bytes)
    stats_out.write_text(json.dumps({"sdt": sdt, "n_lines": len(proof)}), encoding="utf-8")
    sys.stdout.flush()
    os._exit(0)


def run_drup_worker(label: str, n: int, gens, cube_depth: int, shard: int, num_shards: int, work_dir: Path):
    nvars, _, clauses, _, _, _ = build_equivariant_cnf(n, gens, sym_break=True)
    unit_vars = {abs(cl[0]) for cl in clauses if len(cl) == 1}
    freq = Counter(abs(l) for cl in clauses for l in cl if abs(l) not in unit_vars)
    top_vars = [v for v, _ in freq.most_common(cube_depth)]
    cubes = [[top_vars[i] if (mask >> i) & 1 else -top_vars[i] for i in range(cube_depth)] for mask in range(1 << cube_depth)]

    checker_exe = get_fast_rup_checker(work_dir)
    recs = []
    cnf_p = work_dir / f"{label}_s{shard}.cnf"
    drup_p = work_dir / f"{label}_s{shard}.drup"
    stats_p = work_dir / f"{label}_s{shard}.stats.json"
    for cid in range(shard, len(cubes), num_shards):
        assump = cubes[cid]
        c_clauses = clauses + [[x] for x in assump]
        sp = subprocess.run(
            [
                sys.executable, "-u", __file__,
                "--mode", "v4-one", "--cube-id", str(cid), "--cube-depth", str(cube_depth),
                "--drup-out", str(drup_p), "--stats-out", str(stats_p),
            ],
            capture_output=True,
            text=True,
        )
        assert sp.returncode == 0, f"v4-one {cid} rc={sp.returncode}: {sp.stderr}"
        st = json.loads(stats_p.read_text(encoding="utf-8"))
        sdt, n_lines = float(st["sdt"]), int(st["n_lines"])
        drup_bytes = drup_p.read_bytes()
        t1 = time.perf_counter()
        if checker_exe is not None:
            with open(cnf_p, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(f"p cnf {nvars} {len(c_clauses)}\n")
                for cl in c_clauses:
                    fh.write(" ".join(map(str, cl)) + " 0\n")
            chk = subprocess.run([str(checker_exe), str(cnf_p), str(drup_p)], capture_output=True, text=True)
            assert chk.returncode == 0, f"{label} cube {cid} RUP fail: {chk.stderr}"
        else:
            ok, msg = verify_rup_proof_python_2wl(c_clauses, drup_bytes.decode("utf-8").splitlines())
            assert ok, msg
        vdt = time.perf_counter() - t1
        cnf_p.unlink(missing_ok=True)
        drup_p.unlink(missing_ok=True)
        stats_p.unlink(missing_ok=True)
        recs.append({
            "cube_id": cid,
            "assumptions": assump,
            "status": "UNSAT",
            "solve_seconds": round(sdt, 4),
            "rup_verify_seconds": round(vdt, 4),
            "n_proof_lines": n_lines,
            "proof_sha256": hashlib.sha256(drup_bytes).hexdigest(),
            "rup_verified": True,
        })
    (work_dir / f"{label}_shard_{shard}.json").write_text(json.dumps(recs), encoding="utf-8")
    sys.stdout.flush()
    os._exit(0)


def run_probe_worker(n: int, gens, cube_depth: int, conf_budget: int, shard: int, num_shards: int, work_dir: Path):
    _, _, clauses, cells, rep_map, group = build_equivariant_cnf(n, gens, sym_break=True)
    unit_vars = {abs(cl[0]) for cl in clauses if len(cl) == 1}
    freq = Counter(abs(l) for cl in clauses for l in cl if abs(l) not in unit_vars)
    top_vars = [v for v, _ in freq.most_common(cube_depth)]
    cubes = [[top_vars[i] if (mask >> i) & 1 else -top_vars[i] for i in range(cube_depth)] for mask in range(1 << cube_depth)]
    recs = []
    with Solver(name="cadical195", bootstrap_with=clauses) as S:
        for cid in range(shard, len(cubes), num_shards):
            assump = cubes[cid]
            t0 = time.perf_counter()
            S.conf_budget(conf_budget)
            res = S.solve_limited(assumptions=assump)
            dt = time.perf_counter() - t0
            st = "SAT" if res is True else ("UNSAT" if res is False else "UNKNOWN")
            entry = {"cube_id": cid, "status": st, "seconds": round(dt, 4)}
            if res is True:
                witness = verify_equivariant_witness(cells, rep_map, group, n, S.get_model())
                entry["witness"] = witness
            recs.append(entry)
            if st == "SAT":
                break
    (work_dir / f"probe_shard_{shard}.json").write_text(json.dumps(recs), encoding="utf-8")
    sys.stdout.flush()
    os._exit(0)


def prove_unconditional_v4_drup(n: int = 13, cube_depth: int = 4, workers: int = 8, fresh: bool = False) -> dict:
    v4f = [((1, 0, 3, 2), (0, 1)), ((2, 3, 0, 1), (1, 0))]
    nvars, ncl, clauses, _, _, _ = build_equivariant_cnf(n, v4f, sym_break=True)
    unit_vars = {abs(cl[0]) for cl in clauses if len(cl) == 1}
    freq = Counter(abs(l) for cl in clauses for l in cl if abs(l) not in unit_vars)
    top_vars = [v for v, _ in freq.most_common(cube_depth)]
    work_dir = OUT_DIR / "v4_drup_work"
    work_dir.mkdir(parents=True, exist_ok=True)
    get_fast_rup_checker(work_dir)

    cached_ok = False
    cubes = []
    if not fresh:
        shard_files = [work_dir / f"t13_V4_flip_shard_{s}.json" for s in range(workers)]
        if all(p.exists() for p in shard_files):
            loaded = []
            for p in shard_files:
                loaded.extend(json.loads(p.read_text(encoding="utf-8")))
            loaded.sort(key=lambda r: r["cube_id"])
            if len(loaded) == (1 << cube_depth) and [r["cube_id"] for r in loaded] == list(range(1 << cube_depth)) and all(r.get("rup_verified") is True and r.get("status") == "UNSAT" for r in loaded):
                cubes = loaded
                cached_ok = True

    if cached_ok:
        wall = round(sum(c["solve_seconds"] + c["rup_verify_seconds"] for c in cubes) / workers, 2)
        tot_lines = sum(c["n_proof_lines"] for c in cubes)
        print(f"[CACHED RUP PASS] t{n}_V4_flip: vars={nvars}, cl={ncl}, {len(cubes)} cubes UNSAT + RUP OK ({tot_lines:,d} lines)", flush=True)
    else:
        for p in work_dir.glob("t13_V4_flip_shard_*.json"):
            p.unlink(missing_ok=True)
        t0 = time.perf_counter()
        procs = [
            subprocess.Popen([
                sys.executable, "-u", __file__,
                "--mode", "v4-worker", "--shard", str(s), "--workers", str(workers), "--cube-depth", str(cube_depth),
            ])
            for s in range(workers)
        ]
        for s, p in enumerate(procs):
            rc = p.wait()
            assert rc == 0, f"v4 worker {s} failed rc={rc}"
        for s in range(workers):
            cubes.extend(json.loads((work_dir / f"t13_V4_flip_shard_{s}.json").read_text(encoding="utf-8")))
        cubes.sort(key=lambda r: r["cube_id"])
        assert len(cubes) == (1 << cube_depth) and all(c["rup_verified"] and c["status"] == "UNSAT" for c in cubes)
        wall = time.perf_counter() - t0
        tot_lines = sum(c["n_proof_lines"] for c in cubes)
        print(f"[UNCONDITIONAL RUP PASS] t{n}_V4_flip: vars={nvars}, cl={ncl}, {len(cubes)} cubes UNSAT + RUP OK ({tot_lines:,d} lines) in {wall:.2f}s", flush=True)
    return {
        "label": f"t{n}_V4_flip",
        "t": 4,
        "r": 2,
        "n": n,
        "symmetry": "V_4 = <(12)(34), (13)(24)> with flip on (13)(24)",
        "n_orbits": nvars,
        "n_clauses": ncl,
        "branching_vars": top_vars,
        "n_cubes": len(cubes),
        "budget": None,
        "status": "UNSAT",
        "all_cubes_rup_verified": True,
        "total_proof_lines": tot_lines,
        "wall_clock_seconds": round(wall, 2),
        "cubes": cubes,
    }


def run_single_probe(label: str, n: int, gens, sym_desc: str, conf_budget: int = 5_000_000) -> dict:
    nvars, ncl, clauses, cells, rep_map, group = build_equivariant_cnf(n, gens, sym_break=True)
    t0 = time.perf_counter()
    with Solver(name="cadical195", bootstrap_with=clauses) as S:
        S.conf_budget(conf_budget)
        res = S.solve_limited()
        dt = time.perf_counter() - t0
        st = "SAT" if res is True else ("UNSAT" if res is False else "UNKNOWN")
        out = {
            "label": label,
            "t": 4,
            "r": 2,
            "n": n,
            "symmetry": sym_desc,
            "n_orbits": nvars,
            "n_clauses": ncl,
            "conf_budget": conf_budget,
            "status": st,
            "seconds": round(dt, 2),
        }
        if res is True:
            wit = verify_equivariant_witness(cells, rep_map, group, n, S.get_model())
            wpath = ROOT / "certificates" / "simplex" / f"T{n}_equivariant_{label}.json"
            with open(wpath, "w", encoding="utf-8", newline="\n") as fh:
                json.dump({"label": label, "t": 4, "r": 2, "n": n, **wit}, fh)
            out["witness_file"] = str(wpath.relative_to(ROOT).as_posix())
        print(f"[PROBE] {label:16s} n={n} orb={nvars:3d} cl={ncl:4d} budget={conf_budget:,d} -> {st:7s} in {dt:.2f}s", flush=True)
        return out


def probe_t14_c2d_inv_cubes(cube_depth: int = 6, conf_budget: int = 1_500_000, workers: int = 8) -> dict:
    c2di = [((1, 0, 3, 2), (0, 1))]
    n = 14
    nvars, ncl, clauses, _, _, _ = build_equivariant_cnf(n, c2di, sym_break=True)
    unit_vars = {abs(cl[0]) for cl in clauses if len(cl) == 1}
    freq = Counter(abs(l) for cl in clauses for l in cl if abs(l) not in unit_vars)
    top_vars = [v for v, _ in freq.most_common(cube_depth)]
    work_dir = OUT_DIR / "c2d_probe_work"
    work_dir.mkdir(parents=True, exist_ok=True)
    for p in work_dir.glob("probe_shard_*.json"):
        p.unlink(missing_ok=True)

    t0 = time.perf_counter()
    procs = [
        subprocess.Popen([
            sys.executable, "-u", __file__,
            "--mode", "c2d-worker", "--shard", str(s), "--workers", str(workers),
            "--cube-depth", str(cube_depth), "--conf-budget", str(conf_budget),
        ])
        for s in range(workers)
    ]
    for s, p in enumerate(procs):
        rc = p.wait()
        assert rc == 0, f"c2d worker {s} failed rc={rc}"
    wall = time.perf_counter() - t0
    recs = []
    sat_witness = None
    for s in range(workers):
        for r in json.loads((work_dir / f"probe_shard_{s}.json").read_text(encoding="utf-8")):
            if "witness" in r and sat_witness is None:
                sat_witness = r.pop("witness")
            recs.append(r)
    recs.sort(key=lambda r: r["cube_id"])
    counts = Counter(r["status"] for r in recs)
    out = {
        "label": "T14_C2d_inv",
        "t": 4,
        "r": 2,
        "n": 14,
        "symmetry": "C_2^diag = <(12)(34)> color-preserving",
        "n_orbits": nvars,
        "n_clauses": ncl,
        "branching_vars": top_vars,
        "n_cubes": 1 << cube_depth,
        "conf_budget_per_cube": conf_budget,
        "wall_clock_seconds": round(wall, 2),
        "cube_counts": dict(counts),
        "status": "SAT" if sat_witness else ("UNSAT" if counts.get("UNSAT", 0) == (1 << cube_depth) else "INCONCLUSIVE_BUDGETED"),
    }
    if sat_witness is not None:
        wpath = ROOT / "certificates" / "simplex" / "T14_equivariant_C2d_inv_SAT.json"
        with open(wpath, "w", encoding="utf-8", newline="\n") as fh:
            json.dump({"label": "T14_C2d_inv", "t": 4, "r": 2, "n": 14, **sat_witness}, fh)
        out["witness_file"] = str(wpath.relative_to(ROOT).as_posix())
    print(f"[PROBE] T14_C2d_inv      n=14 orb={nvars:3d} cl={ncl:4d} {1<<cube_depth} cubes@{conf_budget:,d} -> {dict(counts)} in {wall:.2f}s", flush=True)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", default="all", choices=["all", "v4-worker", "v4-one", "c2d-worker"])
    ap.add_argument("--shard", type=int, default=0)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--cube-depth", type=int, default=4)
    ap.add_argument("--cube-id", type=int, default=0)
    ap.add_argument("--drup-out", type=Path, default=None)
    ap.add_argument("--stats-out", type=Path, default=None)
    ap.add_argument("--conf-budget", type=int, default=250_000)
    ap.add_argument("--fresh", action="store_true")
    args = ap.parse_args()

    if args.mode == "v4-one":
        solve_v4_one_drup(args.cube_id, args.cube_depth, args.drup_out, args.stats_out)
        return
    if args.mode == "v4-worker":
        v4f = [((1, 0, 3, 2), (0, 1)), ((2, 3, 0, 1), (1, 0))]
        run_drup_worker("t13_V4_flip", 13, v4f, args.cube_depth, args.shard, args.workers, OUT_DIR / "v4_drup_work")
        return
    if args.mode == "c2d-worker":
        c2di = [((1, 0, 3, 2), (0, 1))]
        run_probe_worker(14, c2di, args.cube_depth, args.conf_budget, args.shard, args.workers, OUT_DIR / "c2d_probe_work")
        return

    v4_rec = prove_unconditional_v4_drup(n=13, cube_depth=4, workers=8, fresh=args.fresh)
    p1 = run_single_probe("t13_C2d_inv", 13, [((1, 0, 3, 2), (0, 1))], "C_2^diag = <(12)(34)> color-preserving", args.conf_budget)
    p2 = run_single_probe("t13_C2d_flip", 13, [((1, 0, 3, 2), (1, 0))], "C_2^diag = <(12)(34)> with color flip", args.conf_budget)
    p3 = probe_t14_c2d_inv_cubes(cube_depth=6, conf_budget=args.conf_budget, workers=8)

    doc = {
        "description": "Unconditional RUP-verified V4-flip proof on T_13^(4) and high-budget CaDiCaL 1.9.5 probes on C_2^diag orbits.",
        "t13_V4_flip_unconditional_drup": v4_rec,
        "probes": [p1, p2, p3],
    }
    OUT_CERT.parent.mkdir(parents=True, exist_ok=True)
    with open(OUT_CERT, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(doc, fh, indent=2)
        fh.write("\n")
    print(f"Saved -> {OUT_CERT}", flush=True)
    sys.stdout.flush()
    os._exit(0)


if __name__ == "__main__":
    main()
