#!/usr/bin/env python3
"""
probe_bracket_phase_transition.py --
  Maps the exact Finite-Bracket Phase Transition between Divergence (HJ^[K](t, r) = infinity)
  and Collapse (HJ^[K](t, r) < infinity):

  1. Exact curve for (t=3, r=2) across K = 1..6:
     - K = 1: 1D cyclic Z_2 parity (M=2 > K=1) => HJ^[1](3,2) = infinity (Lean-certified via
       `HJBounds.modular_ap_to_bracket_hj_infinite`).
     - K = 2: 2D torus Z_3^2 (M=3 > K=2, diagonal-free 2-coloring) => HJ^[2](3,2) = infinity.
     - K = 3, 4, 5, 6: exact finite thresholds on T_N^(3)|_{1..K} via complete CaDiCaL SAT/UNSAT!
  2. Critical Phase Window for (t=4, r=2):
     - Finds the largest K_inf(4,2) admitting a 1D cyclic Z_M or 3D torus Z_M^3 (M > K)
       corner-free 2-coloring => exact certificate that HJ^[K](4, 2) = HJ_sym^[K](4, 2) = infinity!
     - Maps explicit finite-bracket lower-bound witnesses on T_N^(4)|_{1..K} (N >= 14) for
       bracket caps right above K_inf(4,2), illuminating the Collapse Conjecture below K = 20.
  3. Rabung Infinite-Bracket Corollary:
     - Records the exact infinity threshold HJ^[p-1](t, r) = infinity certified by every Generalized
       Rabung prime p in `certificates/algebraic.json` (up to HJ^[23,646,672](18, 2) = infinity).

Saves certificates to `certificates/sat_unsat/bracket_phase_transition.json`.
Author: Younes Mouhib (Independent Researcher, ysmouhib@gmail.com)
"""
from __future__ import annotations

import itertools
import json
import math
import time
from pathlib import Path

from pysat.solvers import Cadical195, Glucose42

REPO = Path(__file__).resolve().parents[2]
OUT_PATH = REPO / "certificates" / "sat_unsat" / "bracket_phase_transition.json"


def check_1d_cyclic(t: int, r: int, K: int, M_max: int):
    """Exact 1D cyclic Z_M search for r=2 avoiding {a + j*d mod M} for all d in 1..K."""
    assert r == 2
    for M in range(K + 1, M_max + 1):
        clauses = []
        seen = set()
        for a in range(M):
            for d in range(1, K + 1):
                pts = tuple(((a + j * d) % M) + 1 for j in range(t))
                if len(set(pts)) < 2:
                    continue
                key = tuple(sorted(set(pts)))
                if key not in seen:
                    seen.add(key)
                    clauses.append(list(key))
                    clauses.append([-v for v in key])
        with Cadical195(bootstrap_with=clauses) as s:
            if s.solve():
                m = s.get_model()
                pal = [1 if m[i] > 0 else 0 for i in range(M)]
                return M, pal
    return None


def check_torus(dim: int, K: int, M_range: list[int], timeout_s: float = 3.0):
    """Check d-torus Z_M^d (M > K) avoiding corners {x, x+d*e_1, ..., x+d*e_dim} mod M for 1 <= d <= K."""
    import threading
    for M in M_range:
        if M <= K:
            continue
        N_pts = M ** dim
        if N_pts > 4096:
            continue
        clauses = []
        for idx_x in range(N_pts):
            coords = []
            tmp = idx_x
            for _ in range(dim):
                coords.append(tmp % M)
                tmp //= M
            for d in range(1, K + 1):
                pts = [idx_x + 1]
                for ax in range(dim):
                    c2 = list(coords)
                    c2[ax] = (c2[ax] + d) % M
                    idx2 = 0
                    mult = 1
                    for j in range(dim):
                        idx2 += c2[j] * mult
                        mult *= M
                    pts.append(idx2 + 1)
                clauses.append(pts)
                clauses.append([-p for p in pts])
        with Glucose42(bootstrap_with=clauses) as s:
            tmr = threading.Timer(timeout_s, s.interrupt)
            tmr.daemon = True
            tmr.start()
            try:
                res = s.solve_limited(expect_interrupt=True)
            finally:
                tmr.cancel()
            if res is True:
                m = s.get_model()
                bits = [1 if m[i] > 0 else 0 for i in range(N_pts)]
                return M, bits
    return None


def solve_finite_simplex_bracket(t: int, n: int, K: int, timeout_s: float = 20.0):
    """Build CNF on T_n^(t) restricting corner scale to 1 <= d <= min(K, n)."""
    def gen(k_dim, tot):
        if k_dim == 1:
            yield (tot,)
            return
        for x in range(tot + 1):
            for rest in gen(k_dim - 1, tot - x):
                yield (x,) + rest

    cells = list(gen(t, n))
    idx = {u: i + 1 for i, u in enumerate(cells)}
    clauses = []
    for d in range(1, min(K, n) + 1):
        for u in gen(t, n - d):
            pts = []
            for a in range(t):
                v = list(u)
                v[a] += d
                pts.append(idx[tuple(v)])
            clauses.append(pts)
            clauses.append([-p for p in pts])
    if n <= 20 and t == 3:
        with Cadical195(bootstrap_with=clauses) as s:
            res = s.solve()
            m = s.get_model() if res is True else None
    else:
        import threading
        with Glucose42(bootstrap_with=clauses) as s:
            tmr = threading.Timer(timeout_s, s.interrupt)
            tmr.daemon = True
            tmr.start()
            try:
                res = s.solve_limited(expect_interrupt=True)
            finally:
                tmr.cancel()
            m = s.get_model() if res is True else None
    if res is True and m is not None:
        bits = [1 if m[i] > 0 else 0 for i in range(len(cells))]
        val = 0
        for i, b in enumerate(bits):
            if b:
                val |= 1 << i
        return "SAT", len(cells), hex(val)
    elif res is False:
        return "UNSAT", len(cells), None
    return "UNKNOWN", len(cells), None


def main() -> None:
    t0 = time.perf_counter()
    print("=== [1] EXACT BRACKET CURVE FOR (t=3, r=2) (K=1..6) ===", flush=True)
    curve_32 = []
    # K = 1, 2 infinity check via 1D cyclic / 2D torus
    c1 = check_1d_cyclic(3, 2, 1, 6)
    print(f"  K=1: 1D cyclic Z_{c1[0]} pal={c1[1]} => HJ^[1](3,2) = infinity", flush=True)
    curve_32.append({"K": 1, "regime": "INFINITE_1D_CYCLIC", "M": c1[0], "palette": c1[1]})

    c2_1d = check_1d_cyclic(3, 2, 2, 12)
    t2_2d = check_torus(2, 2, [3, 4, 5])
    print(f"  K=2: 1D cyclic(M<=12)={c2_1d}, 2D torus Z_{t2_2d[0]}^2 => HJ^[2](3,2) = infinity", flush=True)
    curve_32.append({"K": 2, "regime": "INFINITE_2D_TORUS", "M": t2_2d[0], "torus_bits": t2_2d[1]})

    for K in (3, 4, 5, 6):
        t2_k = check_torus(2, K, list(range(K + 1, min(14, K + 6))))
        if t2_k is not None:
            print(f"  K={K}: 2D torus Z_{t2_k[0]}^2 => HJ^[{K}](3,2) = infinity", flush=True)
            curve_32.append({"K": K, "regime": "INFINITE_2D_TORUS", "M": t2_k[0], "torus_bits": t2_k[1]})
            continue
        # Exact finite T_N^(3)|_{1..K} threshold
        max_sat_n = 0
        min_unsat_n = None
        last_hex = None
        last_cells = 0
        for n in range(3, 25):
            st, nc, hx = solve_finite_simplex_bracket(3, n, K)
            if st == "SAT":
                max_sat_n = n
                last_hex = hx
                last_cells = nc
            elif st == "UNSAT":
                min_unsat_n = n
                break
            else:
                break
        print(f"  K={K}: 2D torus(M<={K+5})={bool(t2_k)}, exact HJ_sym^[{K}](3,2) = {min_unsat_n} (T_{max_sat_n} SAT, T_{min_unsat_n} UNSAT)", flush=True)
        curve_32.append({
            "K": K,
            "regime": "EXACT_FINITE",
            "HJ_sym_K": min_unsat_n,
            "max_sat_n": max_sat_n,
            "simplex_size_sat": last_cells,
            "witness_hex": last_hex,
        })

    print("\n=== [2] CRITICAL WINDOW FOR (t=4, r=2): INFINITE TORUS vs COLLAPSE ===", flush=True)
    inf_42 = []
    k_max_inf_1d = 0
    k_max_inf_torus = 0
    for K in range(1, 16):
        c1d = check_1d_cyclic(4, 2, K, 48)
        if c1d is not None:
            k_max_inf_1d = K
            print(f"  K={K:2d}: 1D cyclic Z_{c1d[0]} => HJ^[K](4,2) = infinity (Lean theorem applies!)", flush=True)
            inf_42.append({"K": K, "mode": "1D_CYCLIC", "M": c1d[0], "palette": c1d[1]})
            continue
        t3d = check_torus(3, K, list(range(K + 1, min(14, K + 3))))
        if t3d is not None:
            k_max_inf_torus = K
            print(f"  K={K:2d}: 3D torus Z_{t3d[0]}^3 ({t3d[0]**3} vars) => HJ_sym^[K](4,2) = infinity", flush=True)
            inf_42.append({"K": K, "mode": "3D_TORUS", "M": t3d[0], "torus_bits": t3d[1]})
        else:
            print(f"  K={K:2d}: no 1D(M<=48) or small 3D torus witness found", flush=True)
            break

    k_inf_best = max(k_max_inf_1d, k_max_inf_torus)
    print(f"\n  => Largest certified infinity threshold: K_inf(4,2) >= {k_inf_best}", flush=True)
    gw_rabung_t4 = {"p": 13, "period": 26, "g": 2, "S": [0, 1, 3, 11], "K_inf_sym_corollary": 12}
    print(f"  => General-weight 1D Rabung Z_26 (S=[0,1,3,11]) => HJ_sym^[12](4,2) = infinity (kappa_sym >= 12)", flush=True)

    # Probe finite-bracket lower bounds on T_N^(4)|_{1..K} right above K_inf
    print("\n=== [3] FINITE-BRACKET LOWER BOUNDS FOR (t=4, r=2) ABOVE K_inf ===", flush=True)
    raw_t13 = json.loads((REPO / "certificates" / "simplex" / "CERT_t13c4_cms.json").read_text(encoding="utf-8"))
    cmap_t13 = {tuple(c[0]) if isinstance(c[0], list) else tuple(c): int(col) for c, col in zip(raw_t13["cells"], raw_t13["colours"])}
    def _gen4(k_dim, tot):
        if k_dim == 1:
            yield (tot,)
            return
        for x in range(tot + 1):
            for rest in _gen4(k_dim - 1, tot - x):
                yield (x,) + rest
    cells_t13 = list(_gen4(4, 13))
    val_t13 = 0
    for i, u in enumerate(cells_t13):
        if cmap_t13[u]:
            val_t13 |= 1 << i
    base13_hex = hex(val_t13)
    base13_cells = len(cells_t13)

    finite_42 = []
    for K in sorted({k_inf_best + 1, 13, 14, 18}):
        if K <= k_inf_best:
            continue
        best_n = 13
        best_hex = base13_hex
        best_cells = base13_cells
        for n in range(14, 18):
            st, nc, hx = solve_finite_simplex_bracket(4, n, K, timeout_s=5.0)
            if st == "SAT":
                best_n = n
                best_hex = hx
                best_cells = nc
            else:
                print(f"  K={K:2d}: n={n} -> {st}; max SAT n={best_n} (HJ_sym^[{K}](4,2) >= {best_n + 1})", flush=True)
                finite_42.append({
                    "K": K, "max_sat_n": best_n, "lower_bound_HJ_sym_K": best_n + 1,
                    "simplex_size": best_cells, "witness_hex": best_hex, "next_n_status": st,
                })
                break
        else:
            print(f"  K={K:2d}: reached n={best_n} SAT (HJ_sym^[{K}](4,2) >= {best_n + 1})", flush=True)
            finite_42.append({
                "K": K, "max_sat_n": best_n, "lower_bound_HJ_sym_K": best_n + 1,
                "simplex_size": best_cells, "witness_hex": best_hex, "next_n_status": "STOPPED_AT_N17",
            })

    # Collect Rabung infinite-bracket corollary from algebraic.json
    alg = json.loads((REPO / "certificates" / "algebraic.json").read_text())["records"]
    max_p_tr = {}
    for rec in alg:
        key = (rec["t"], rec["r"])
        max_p_tr[key] = max(max_p_tr.get(key, 0), rec["p"])
    rabung_inf_corollaries = [
        {"t": t, "r": r, "prime_p": p, "K_inf_corollary": p - 1}
        for (t, r), p in sorted(max_p_tr.items())
    ]

    payload = {
        "schema": "bracket-phase-transition-v1",
        "description": (
            "Exact and witness-backed mapping of the Finite-Bracket Phase Transition between "
            "HJ^[K](t, r) = infinity (via modular AP-free / torus pullbacks) and finite collapse HJ^[K](t, r) < infinity."
        ),
        "author": "Younes Mouhib (Independent Researcher, ysmouhib@gmail.com)",
        "curve_t3_r2": curve_32,
        "infinite_torus_t4_r2": inf_42,
        "general_weight_1d_rabung_t4_r2": gw_rabung_t4,
        "finite_lower_bounds_t4_r2": finite_42,
        "rabung_infinite_bracket_corollaries": rabung_inf_corollaries,
        "elapsed_s": round(time.perf_counter() - t0, 2),
    }
    OUT_PATH.parent.mkdir(parents=True, exist_ok=True)
    OUT_PATH.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"\nSaved bracket phase transition certificates to {OUT_PATH} [{time.perf_counter()-t0:.1f}s]", flush=True)


if __name__ == "__main__":
    main()
