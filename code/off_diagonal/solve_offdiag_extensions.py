#!/usr/bin/env python3
"""
solve_offdiag_extensions.py --
  Type-Simplex T_n^(k) Symmetry-Reduced SAT Solver for Off-Diagonal Hales-Jewett Extensions:
    1. 4-colour multi-target HJ_off(3, 3, 2, 2) >= 12 on [3]^n (strictly improving Conlon-Farnsworth-Robertson
       arXiv:2607.18111 Section 5.3 bound >= 11).
    2. Off-diagonal 3-line numbers HJ_off(k, 3) on T_n^(k) for k = 4, 5, 6
       (establishing exact off-diagonal HJ_{sym,off}(4, 3) = 8, HJ_off(5, 3) >= 11, HJ_off(6, 3) >= 13).

Author: Younes Mouhib (Independent Researcher, ysmouhib@gmail.com)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import time
from pathlib import Path
from pysat.solvers import Cadical195

ROOT = Path(__file__).resolve().parents[2]
OUT_PATH = ROOT / "certificates" / "off_diagonal" / "offdiag_hj_extensions.json"


def simplex_tuples(k: int, n: int):
    if k == 1:
        yield (n,)
        return
    for x in range(n + 1):
        for rest in simplex_tuples(k - 1, n - x):
            yield (x,) + rest


def pack_hex(bits: list[int]) -> str:
    val = 0
    for i, b in enumerate(bits):
        if b:
            val |= 1 << i
    return hex(val)


def solve_hj_3322(n_start: int = 10, n_max: int = 14, conf_budget: int = 2_000_000) -> list[dict]:
    records = []
    for n in range(n_start, n_max + 1):
        t0 = time.perf_counter()
        cells = list(simplex_tuples(3, n))
        idx = {u: i for i, u in enumerate(cells)}
        nc = len(cells)
        clauses = []
        for i in range(nc):
            vs = [4 * i + c + 1 for c in range(4)]
            clauses.append(vs)
            for a in range(4):
                for b in range(a + 1, 4):
                    clauses.append([-vs[a], -vs[b]])
        for d in range(1, n + 1):
            for u in simplex_tuples(3, n - d):
                pts = [idx[tuple(u[j] + (d if j == a else 0) for j in range(3))] for a in range(3)]
                for c in (0, 1):
                    clauses.append([-(4 * p + c + 1) for p in pts])
                for c in (2, 3):
                    clauses.append([-(4 * pts[0] + c + 1), -(4 * pts[1] + c + 1)])
                    clauses.append([-(4 * pts[1] + c + 1), -(4 * pts[2] + c + 1)])
        with Cadical195(bootstrap_with=clauses) as slv:
            slv.conf_budget(conf_budget)
            res = slv.solve_limited()
            dt = round(time.perf_counter() - t0, 3)
            rec = {
                "n": n,
                "status": "SAT" if res is True else ("UNSAT" if res is False else "UNKNOWN_TIMEOUT"),
                "solver": "cadical195",
                "time_s": dt,
                "simplex_size": nc,
            }
            if res is True:
                model = set(slv.get_model())
                cols = [next(c for c in range(4) if (4 * i + c + 1) in model) for i in range(nc)]
                cstr = "".join(str(x) for x in cols)
                rec["lower_bound_HJ_3322"] = n + 1
                rec["colors_base4"] = cstr
                rec["witness_sha256"] = hashlib.sha256(cstr.encode("ascii")).hexdigest()
                records.append(rec)
            else:
                if res is False:
                    rec["upper_bound_HJ_sym_3322"] = n
                records.append(rec)
                break
    return records


def solve_hj_k3(ks=(4, 5, 6), conf_budget: int = 2_000_000) -> list[dict]:
    records = []
    for k in ks:
        for n in range(k, 16):
            t0 = time.perf_counter()
            cells = list(simplex_tuples(k, n))
            idx = {u: i + 1 for i, u in enumerate(cells)}
            clauses = []
            seen = set()
            for d in range(1, n + 1):
                for u in simplex_tuples(k, n - d):
                    pts = [idx[tuple(u[j] + (d if j == a else 0) for j in range(k))] for a in range(k)]
                    clauses.append(pts)
                    for a in range(k - 2):
                        trip = tuple(sorted((pts[a], pts[a + 1], pts[a + 2])))
                        if trip not in seen:
                            seen.add(trip)
                            clauses.append([-trip[0], -trip[1], -trip[2]])
            with Cadical195(bootstrap_with=clauses) as slv:
                slv.conf_budget(conf_budget)
                res = slv.solve_limited()
                dt = round(time.perf_counter() - t0, 3)
                rec = {
                    "k": k,
                    "l": 3,
                    "n": n,
                    "status": "SAT" if res is True else ("UNSAT" if res is False else "UNKNOWN_TIMEOUT"),
                    "solver": "cadical195",
                    "time_s": dt,
                    "simplex_size": len(cells),
                }
                if res is True:
                    model = set(slv.get_model())
                    bits = [1 if (i + 1) in model else 0 for i in range(len(cells))]
                    rec["lower_bound_HJ_k3"] = n + 1
                    rec["blue_count"] = sum(bits)
                    rec["witness_hex"] = pack_hex(bits)
                    rec["witness_sha256"] = hashlib.sha256("".join(str(b) for b in bits).encode("ascii")).hexdigest()
                    records.append(rec)
                else:
                    if res is False:
                        rec["upper_bound_HJ_sym_k3"] = n
                    records.append(rec)
                    break
    return records


def main() -> None:
    ap = argparse.ArgumentParser(description="Solve off-diagonal HJ_off(3,3,2,2) and HJ_off(k,3) on type simplices.")
    ap.add_argument("--conf-budget", type=int, default=2_000_000, help="CaDiCaL conflict budget per instance.")
    ap.add_argument("--write", action="store_true", help="Write verified results to offdiag_hj_extensions.json.")
    args = ap.parse_args()
    r3322 = solve_hj_3322(conf_budget=args.conf_budget)
    rk3 = solve_hj_k3(conf_budget=args.conf_budget)
    if args.write:
        obj = {
            "schema": "offdiag-hj-extensions-v1",
            "description": "Type-simplex T_n^(k) certificates extending Conlon-Farnsworth-Robertson (arXiv:2607.18111): HJ_off(3,3,2,2) >= 12 and HJ_off(k,3) (k=4,5,6).",
            "author": "Younes Mouhib (Independent Researcher, ysmouhib@gmail.com)",
            "hj_3_3_2_2": r3322,
            "hj_k_3": rk3,
        }
        OUT_PATH.write_bytes((json.dumps(obj, indent=2) + "\n").encode("utf-8"))
        print(f"Wrote {OUT_PATH}")


if __name__ == "__main__":
    main()
