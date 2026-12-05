#!/usr/bin/env python3
"""
wscan_D14_16.py -- Exhaustive One-Weight Scan on T_14^(4) for Diameters D = 14, 15, 16.
Modeled directly on code/sat_equivariant/wscan_finish_D11_12.py.

Author: Younes Mouhib (ysmouhib@gmail.com)
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import multiprocessing as mp
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from wscan_finish_D11_12 import solve_weight, verify_oneweight_coloring  # noqa: E402

ROOT = HERE.parents[1]
OUT_CERT = ROOT / "certificates" / "sat_unsat" / "one_weight_T14_D14_16.json"


def _worker(args):
    D, w, n, budget = args
    st, pal, nl, nh, dt = solve_weight(w, n, budget=budget, solver_name="cadical195")
    bad = verify_oneweight_coloring(w, n, pal) if (st == "SAT" and pal is not None) else None
    pal_save = {str(k): v for k, v in pal.items()} if (st == "SAT" and bad == 0) else None
    return D, list(w), st, bad, pal_save, nl, nh, round(dt, 4)


def enumerate_canonical_weights(D: int) -> list[tuple[int, int, int, int]]:
    weights = []
    for mid in itertools.combinations(range(1, D), 2):
        w = (0,) + mid + (D,)
        if math.gcd(*w) != 1 or w[1] + w[2] > D:
            continue
        weights.append(w)
    return weights


def main():
    ap = argparse.ArgumentParser(description="Exhaustive canonical one-weight scan on T_14^(4) for D=14,15,16.")
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--budget", type=int, default=2_000_000)
    ap.add_argument("--d-list", type=int, nargs="+", default=[14, 15, 16])
    args = ap.parse_args()

    n = 14
    budget = None if args.budget <= 0 else args.budget
    t_all = time.perf_counter()
    by_D = {}
    records = []
    sat_witnesses = []

    for D in args.d_list:
        weights = enumerate_canonical_weights(D)
        print(f"=== D={D}: {len(weights)} canonical coprime weights on T_{n}^(4) (budget={budget}, workers={args.workers}) ===", flush=True)
        tasks = [(D, w, n, budget) for w in weights]
        tD = time.perf_counter()
        counts = {"SAT": 0, "UNSAT": 0, "UNSAT_TRIVIAL": 0, "UNKNOWN": 0}
        unknowns = []
        with mp.Pool(min(args.workers, max(1, len(tasks)))) as pool:
            for _, w_list, st, bad, pal_save, nl, nh, dt in pool.imap_unordered(_worker, tasks):
                counts[st] = counts.get(st, 0) + 1
                records.append({"D": D, "w": w_list, "status": st, "n_levels": nl, "n_homs": nh, "conf_budget": budget, "time_s": dt})
                if st == "SAT":
                    print(f"  *** SAT WITNESS FOUND: w={w_list} bad_corners={bad} in {dt:.2f}s ***", flush=True)
                    assert bad == 0
                    sat_witnesses.append({"D": D, "w": w_list, "palette": pal_save})
                elif st == "UNKNOWN":
                    unknowns.append(w_list)
                    print(f"  [UNKNOWN] w={w_list} levels={nl} homs={nh} in {dt:.2f}s", flush=True)
        dtD = round(time.perf_counter() - tD, 2)
        by_D[str(D)] = {"n_canonical_weights": len(weights), "counts": counts, "unknowns": unknowns, "wall_seconds": dtD}
        print(f"  D={D} SUMMARY [{dtD:.1f}s]: {counts}, unknowns={unknowns}", flush=True)

    records.sort(key=lambda r: (r["D"], r["w"]))
    payload = {
        "schema": "hj42-one-weight-T14-scan-v1",
        "author": "Younes Mouhib",
        "n": n,
        "t": 4,
        "r": 2,
        "diameters": args.d_list,
        "conf_budget": budget,
        "total_wall_seconds": round(time.perf_counter() - t_all, 2),
        "sat_witness_found": len(sat_witnesses) > 0,
        "sat_witnesses": sat_witnesses,
        "summary_by_D": by_D,
        "weights": records,
    }
    OUT_CERT.parent.mkdir(parents=True, exist_ok=True)
    OUT_CERT.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"DONE in {payload['total_wall_seconds']}s -> {OUT_CERT}", flush=True)


if __name__ == "__main__":
    main()
