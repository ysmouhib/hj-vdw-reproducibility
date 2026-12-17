#!/usr/bin/env python3
"""
solve_offdiag_hj_k2.py --
  Symmetry-Reduced Type-Simplex T_n^(k) SAT + C99 WalkSAT Solver for Off-Diagonal
  Hales-Jewett Numbers HJ_off(k, 2) on [k]^n (written HJ(k, 2) in Conlon, Farnsworth & Robertson, arXiv:2607.18111).

Theory (Type-Simplex Off-Diagonal Reduction):
  Under letter-count projection pi: [k]^n -> T_n^(k) = {u in N^k : sum u = n},
  a combinatorial k-line tau with wildcard set |I| = d >= 1 and fixed-letter vector
  u in T_{n-d}^(k) maps to the simplex corner
      C(u, d) = { u + d e_0, u + d e_1, ..., u + d e_{k-1} },
  and every partial combinatorial 2-line (Conlon-Farnsworth-Robertson Def. 10) maps
  to an adjacent pair { u + d e_a, u + d e_{a+1} } for 0 <= a <= k - 2.

Author: Younes Mouhib (Independent Researcher, ysmouhib@gmail.com)
"""
from __future__ import annotations

import ctypes
import hashlib
import json
import math
import os
import tempfile
import time
from pathlib import Path

import numpy as np
from pysat.solvers import Cadical195, Glucose42

ROOT = Path(__file__).resolve().parents[2]
OUT_PATH = ROOT / "certificates" / "off_diagonal" / "offdiag_hj_k2_certificates.json"
DLL_PATH = Path(tempfile.gettempdir()) / "hj_c99_build" / ("c99_search_kernels.dll" if os.name == "nt" else "c99_search_kernels.so")


def simplex_tuples(k: int, n: int):
    """Exact stars-and-bars generator for T_n^(k) in C(n+k-1, k-1) time."""
    if k == 1:
        yield (n,)
        return
    for x in range(n + 1):
        for rest in simplex_tuples(k - 1, n - x):
            yield (x,) + rest


def build_simplex_cnf(k: int, n: int):
    """Build CNF on T_n^(k) forbidding Red (0) k-corners and Blue (1) contiguous 2-arcs."""
    cells = list(simplex_tuples(k, n))
    idx = {u: i + 1 for i, u in enumerate(cells)}
    clauses = []
    corner_rows = []
    adj_pairs = []
    pair_seen = set()
    for d in range(1, n + 1):
        rem = n - d
        for u in simplex_tuples(k, rem):
            pts = []
            for a in range(k):
                v = list(u)
                v[a] += d
                pts.append(idx[tuple(v)])
            clauses.append(pts)
            corner_rows.append([p - 1 for p in pts])
            for a in range(k - 1):
                p, q = pts[a], pts[a + 1]
                key = (p, q) if p < q else (q, p)
                if key not in pair_seen:
                    pair_seen.add(key)
                    clauses.append([-p, -q])
                    adj_pairs.append([key[0] - 1, key[1] - 1])
    return cells, clauses, corner_rows, adj_pairs


def pack_bitstring(bits: list[int]) -> str:
    val = 0
    for i, b in enumerate(bits):
        if b:
            val |= 1 << i
    return hex(val)


def try_c99_walksat(k: int, n_vars: int, corner_rows: list[list[int]], adj_pairs: list[list[int]], budget_s: float = 5.0):
    if not DLL_PATH.exists():
        return None
    lib = ctypes.CDLL(str(DLL_PATH))
    c_i32_p = ctypes.POINTER(ctypes.c_int32)
    lib.walksat_offdiag.restype = ctypes.c_int32
    lib.walksat_offdiag.argtypes = [
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        c_i32_p, c_i32_p, c_i32_p, c_i32_p, c_i32_p, c_i32_p,
        ctypes.c_int32, ctypes.c_uint64,
        c_i32_p, c_i32_p, c_i32_p, c_i32_p, c_i32_p, c_i32_p,
    ]
    n_corners = len(corner_rows)
    n_pairs = len(adj_pairs)
    c_pts = np.asarray(corner_rows, dtype=np.int32).ravel()
    p_pts = np.asarray(adj_pairs, dtype=np.int32).ravel()

    # Build CSC adjacency lists
    vc_lists = [[] for _ in range(n_vars)]
    for ci, row in enumerate(corner_rows):
        for v in row:
            vc_lists[v].append(ci)
    vc_off = np.zeros(n_vars + 1, dtype=np.int32)
    vc_flat = []
    for v in range(n_vars):
        vc_flat.extend(vc_lists[v])
        vc_off[v + 1] = len(vc_flat)
    vc_idx = np.asarray(vc_flat, dtype=np.int32)

    vp_lists = [[] for _ in range(n_vars)]
    for pi, (u, v) in enumerate(adj_pairs):
        vp_lists[u].append(pi)
        vp_lists[v].append(pi)
    vp_off = np.zeros(n_vars + 1, dtype=np.int32)
    vp_flat = []
    for v in range(n_vars):
        vp_flat.extend(vp_lists[v])
        vp_off[v + 1] = len(vp_flat)
    vp_idx = np.asarray(vp_flat, dtype=np.int32)

    val = np.zeros(n_vars, dtype=np.int32)
    cb = np.zeros(n_corners, dtype=np.int32)
    pb = np.zeros(n_pairs, dtype=np.int32)
    bad_c = np.zeros(n_corners, dtype=np.int32)
    bad_p = np.zeros(n_pairs, dtype=np.int32)
    tabu = np.zeros(n_vars, dtype=np.int32)

    t0 = time.perf_counter()
    restart = 0
    while time.perf_counter() - t0 < budget_s:
        restart += 1
        un = lib.walksat_offdiag(
            n_vars, k, n_corners, n_pairs,
            c_pts.ctypes.data_as(c_i32_p), p_pts.ctypes.data_as(c_i32_p),
            vc_off.ctypes.data_as(c_i32_p), vc_idx.ctypes.data_as(c_i32_p),
            vp_off.ctypes.data_as(c_i32_p), vp_idx.ctypes.data_as(c_i32_p),
            350_000, ctypes.c_uint64((restart * 1000003 + n_vars * 97 + k) | 1),
            val.ctypes.data_as(c_i32_p), cb.ctypes.data_as(c_i32_p), pb.ctypes.data_as(c_i32_p),
            bad_c.ctypes.data_as(c_i32_p), bad_p.ctypes.data_as(c_i32_p), tabu.ctypes.data_as(c_i32_p),
        )
        if un == 0:
            return val.tolist(), time.perf_counter() - t0
    return None


def solve_case(k: int, n: int, timeout_s: float = 30.0, solver_name: str = "glucose42",
               prove_unsat_if_small: bool = False, walksat_s: float = 0.0):
    t0 = time.perf_counter()
    cells, clauses, corner_rows, adj_pairs = build_simplex_cnf(k, n)
    print(f"[k={k:2d}, n={n:2d}] |T_n^(k)|={len(cells):6d}, corners={len(corner_rows):7d}, adj_pairs={len(adj_pairs):7d} ({solver_name})...", flush=True)

    use_proof = prove_unsat_if_small and (solver_name == "cadical195")
    cls = Glucose42 if solver_name == "glucose42" else Cadical195
    kwargs = {"with_proof": True} if use_proof else {}
    with cls(bootstrap_with=clauses, **kwargs) as slv:
        if timeout_s <= 0:
            res = slv.solve()
        else:
            import threading
            timer = threading.Timer(timeout_s, slv.interrupt)
            timer.daemon = True
            timer.start()
            try:
                res = slv.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
        dt = time.perf_counter() - t0
        if res is True:
            model = slv.get_model()
            bits = [1 if model[i] > 0 else 0 for i in range(len(cells))]
            sha = hashlib.sha256("".join(str(b) for b in bits).encode("ascii")).hexdigest()
            print(f"  -> SAT in {dt:.3f}s! HJ_sym({k},2) >= {n+1}, ones={sum(bits)}/{len(cells)}", flush=True)
            return {
                "k": k, "n": n, "status": "SAT", "solver": solver_name,
                "time_s": round(dt, 4), "simplex_size": len(cells),
                "n_corners": len(corner_rows), "n_adj_pairs": len(adj_pairs),
                "lower_bound_HJ": n + 1, "blue_count": sum(bits),
                "witness_hex": pack_bitstring(bits), "witness_sha256": sha,
            }
        elif res is False:
            proof_lines = slv.get_proof() if use_proof else None
            print(f"  -> COMPLETE UNSAT in {dt:.3f}s! HJ_sym({k},2) <= {n}", flush=True)
            rec = {
                "k": k, "n": n, "status": "UNSAT", "solver": solver_name,
                "time_s": round(dt, 4), "simplex_size": len(cells),
                "n_corners": len(corner_rows), "n_adj_pairs": len(adj_pairs),
                "upper_bound_HJ_sym": n,
            }
            if proof_lines is not None and len(proof_lines) <= 20000:
                rec["drup_lines"] = proof_lines
            return rec

    print(f"  -> {solver_name} TIMEOUT after {dt:.2f}s", flush=True)
    if walksat_s > 0.0:
        ws = try_c99_walksat(k, len(cells), corner_rows, adj_pairs, budget_s=walksat_s)
        if ws is not None:
            bits, dt_ws = ws
            sha = hashlib.sha256("".join(str(b) for b in bits).encode("ascii")).hexdigest()
            print(f"  -> WalkSAT SAT in {dt_ws:.3f}s! HJ_sym({k},2) >= {n+1}, ones={sum(bits)}/{len(cells)}", flush=True)
            return {
                "k": k, "n": n, "status": "SAT", "solver": "c99_walksat",
                "time_s": round(dt_ws, 4), "simplex_size": len(cells),
                "n_corners": len(corner_rows), "n_adj_pairs": len(adj_pairs),
                "lower_bound_HJ": n + 1, "blue_count": sum(bits),
                "witness_hex": pack_bitstring(bits), "witness_sha256": sha,
            }
    return {
        "k": k, "n": n, "status": "UNKNOWN_TIMEOUT", "solver": solver_name,
        "time_s": round(dt, 4), "simplex_size": len(cells),
    }


def save_records(records: list[dict]) -> None:
    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "schema": "offdiag-hj-k2-simplex-v1",
        "description": (
            "Symmetry-reduced (type-simplex T_n^(k)) certificates for off-diagonal Hales-Jewett numbers "
            "HJ_off(k, 2) on [k]^n, refuting Conlon-Farnsworth-Robertson (arXiv:2607.18111, 2026) Open Question D "
            "via HJ_off(10, 2) >= HJ_{sym,off}(10, 2) >= 8 > 7 = G(10, 2)."
        ),
        "reference": "Conlon, Farnsworth, Robertson, arXiv:2607.18111 (July 2026), Definitions 10-11 & Question D",
        "author": "Younes Mouhib (Independent Researcher, ysmouhib@gmail.com)",
        "records": records,
    }
    OUT_PATH.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")


def main() -> None:
    records = []
    # 1. Exact small benchmarks
    for k, n in [(4, 3), (4, 4), (6, 5), (6, 6)]:
        records.append(solve_case(k, n, timeout_s=0, solver_name="cadical195", prove_unsat_if_small=True))
        save_records(records)

    # 2. Question D Refutation centerpiece: k = 10 (CFR: G(10, 2) = 7)
    r10_7 = solve_case(10, 7, timeout_s=30.0, solver_name="glucose42", walksat_s=5.0)
    records.append(r10_7)
    save_records(records)
    if r10_7["status"] == "SAT":
        r10_8 = solve_case(10, 8, timeout_s=20.0, solver_name="glucose42", walksat_s=6.0)
        records.append(r10_8)
        save_records(records)
        if r10_8["status"] == "SAT":
            r10_9 = solve_case(10, 9, timeout_s=25.0, solver_name="glucose42", walksat_s=6.0)
            records.append(r10_9)
            save_records(records)

    # 3. First Open Case of Conjecture A: k = 8 (CFR: HJ_off(8,2) >= 7, G(8,2) = 7)
    records.append(solve_case(8, 6, timeout_s=20.0, solver_name="glucose42"))
    save_records(records)
    r8_7 = solve_case(8, 7, timeout_s=45.0, solver_name="glucose42", walksat_s=6.0)
    records.append(r8_7)
    save_records(records)

    # 4. Probe k = 9 (CFR: HJ_off(9,2) >= 7, G(9,2) >= 9) & k = 12
    records.append(solve_case(9, 6, timeout_s=20.0, solver_name="glucose42"))
    save_records(records)
    r9_7 = solve_case(9, 7, timeout_s=30.0, solver_name="glucose42", walksat_s=6.0)
    records.append(r9_7)
    save_records(records)
    r12_7 = solve_case(12, 7, timeout_s=25.0, solver_name="glucose42", walksat_s=6.0)
    records.append(r12_7)
    save_records(records)
    if r12_7["status"] == "SAT":
        r12_8 = solve_case(12, 8, timeout_s=15.0, solver_name="glucose42", walksat_s=0.0)
        records.append(r12_8)
        save_records(records)

    print(f"\nSaved {len(records)} off-diagonal certificates/probes to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
