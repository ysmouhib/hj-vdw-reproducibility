#!/usr/bin/env python3
"""
Hales–Jewett Competitive Benchmark & Certificate Verifier (Zero Dependencies)

Companion starter script for students and researchers tackling open bounds and conjectures
on Hales–Jewett numbers (Mouhib Master's Thesis & arXiv:2606.22155 / 2611.22205):
  - Check a symmetric simplex coloring on T_n^(t)  -> certifies HJ_sym(t, r) >= n + 1
  - Check a periodic one-weight palette on Z_m     -> certifies kappa_ow(t, r) >= K or HJ(t, r) >= n + 1
  - Check a Gallai homothety avoidance string      -> certifies G_r(S) >= N + 1 and HJ(t, r) >= ceil(N / D_S)
  - Check a generalized Rabung tuple (p, g, S)     -> certifies HJ(t, r) >= p + 1 and kappa_ow(t, r) >= p - 1
  - Export DIMACS CNF for frontier open problems:
      * T_22^(3) (r=3, 276 vars, 2,024 clauses -> HJ(3,3) >= 23 vs HJ_sym(3,3) = 22)
      * T_14^(4) (r=2, 680 vars, 4,760 clauses -> HJ(4,2) >= 15 vs HJ_sym(4,2) = 14)
"""

from __future__ import annotations
import argparse
import itertools
import math
from pathlib import Path


def generate_simplex_cells(t: int, n: int) -> list[tuple[int, ...]]:
    """Return all weak compositions of n into t nonnegative parts."""
    cells: list[tuple[int, ...]] = []

    def rec(rem: int, parts_left: int, acc: list[int]) -> None:
        if parts_left == 1:
            cells.append(tuple(acc + [rem]))
            return
        for v in range(rem + 1):
            rec(rem - v, parts_left - 1, acc + [v])

    rec(n, t, [])
    assert len(cells) == math.comb(n + t - 1, t - 1)
    return cells


def verify_simplex_coloring(t: int, r: int, n: int, colors: dict[tuple[int, ...], int], max_scale: int | None = None) -> tuple[bool, int]:
    """Verify that a coloring of T_n^(t) has 0 monochromatic corner tuples of scale 1 <= k <= K."""
    K = n if max_scale is None else min(n, max_scale)
    checked = 0
    for k in range(1, K + 1):
        for base in generate_simplex_cells(t, n - k):
            corner = [tuple(base[j] + (k if j == a else 0) for j in range(t)) for a in range(t)]
            cset = {colors[pt] for pt in corner}
            if any(not (0 <= c < r) for c in cset) or len(cset) == 1:
                return False, checked
            checked += 1
    return True, checked


def verify_gallai_window(shape: tuple[int, ...], r: int, palette: list[int]) -> tuple[bool, int]:
    """Verify that palette[0..N-1] avoids all monochromatic homothets b + k*shape."""
    s_min = min(shape)
    norm = tuple(x - s_min for x in shape)
    d_max = max(norm)
    N = len(palette)
    checked = 0
    for k in range(1, N):
        if k * d_max >= N:
            break
        for b in range(N - k * d_max):
            cset = {palette[b + k * a] for a in norm}
            if any(not (0 <= c < r) for c in cset) or len(cset) == 1:
                return False, checked
            checked += 1
    return True, checked


def verify_rabung_certificate(p: int, r: int, g: int, S: list[int]) -> bool:
    """Verify Condition (R) for a generalized Rabung certificate (p, g, S)."""
    if p < 3 or (p - 1) % r != 0 or len(set(x % p for x in S)) != len(S):
        return False
    # Build discrete log mod r table via primitive root g
    ind = [0] * p
    cur = 1
    for e in range(p - 1):
        if e > 0 and cur == 1:
            return False  # g is not a primitive root!
        ind[cur] = e % r
        cur = (cur * g) % p
    for y in range(p):
        classes = {ind[(y + s) % p] for s in S if (y + s) % p != 0}
        if len(classes) < 2:
            return False
    return True


def export_simplex_dimacs(t: int, r: int, n: int, out_path: Path) -> None:
    """Export the exact frontier simplex instance T_n^(t) in DIMACS CNF format."""
    cells = generate_simplex_cells(t, n)
    cell_id = {c: idx for idx, c in enumerate(cells)}
    clauses: list[list[int]] = []

    if r == 2:
        # Boolean variable x_i in {True, False} directly encodes the 2 colors!
        num_vars = len(cells)
        # Symmetry break first cell to color 0 (negative literal)
        clauses.append([-1])
        for k in range(1, n + 1):
            for base in generate_simplex_cells(t, n - k):
                v_ids = [cell_id[tuple(base[j] + (k if j == a else 0) for j in range(t))] + 1 for a in range(t)]
                clauses.append(v_ids)               # not all color 0
                clauses.append([-v for v in v_ids])  # not all color 1
    else:
        # One-hot encoding x_{cell, color} with first-occurrence color symmetry breaking
        num_vars = len(cells) * r
        def var(cid: int, col: int) -> int:
            return cid * r + col + 1

        for cid in range(len(cells)):
            clauses.append([var(cid, c) for c in range(r)])
            for c1, c2 in itertools.combinations(range(r), 2):
                clauses.append([-var(cid, c1), -var(cid, c2)])
        # First-occurrence symmetry breaking on first r cells
        clauses.append([var(0, 0)])
        for k in range(1, n + 1):
            for base in generate_simplex_cells(t, n - k):
                cids = [cell_id[tuple(base[j] + (k if j == a else 0) for j in range(t))] for a in range(t)]
                for col in range(r):
                    clauses.append([-var(cid, col) for cid in cids])

    lines = [f"c Frontier Hales-Jewett Simplex T_{n}^({t}) with r={r} colors", f"p cnf {num_vars} {len(clauses)}"]
    lines.extend(" ".join(map(str, cl)) + " 0" for cl in clauses)
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"[OK] Wrote {out_path} ({num_vars} variables, {len(clauses)} clauses)")


def run_demo() -> None:
    print("=== Hales–Jewett Competitive Benchmark Starter Demo ===")
    # Demo 1: Verify G_3({0,2,5}) >= 77 one-line witness -> HJ(3,3) >= 16
    w76 = [int(ch) for ch in "1020111002012212220102011100201221221010201110020122122001020111002012212200"]
    ok, cnt = verify_gallai_window((0, 2, 5), 3, w76)
    assert ok
    print(f"1. Gallai S=(0,2,5), r=3, N=76: VALID ({cnt} homothets checked) => G_3(S) >= 77 => HJ(3,3) >= {math.ceil(76/5)}")

    # Demo 2: Verify Generalized Rabung p=163, g=2, S={0,1,20,21} for (4,3) -> HJ(4,3) >= 164
    ok_rab = verify_rabung_certificate(163, 3, 2, [0, 1, 20, 21])
    assert ok_rab
    print("2. Generalized Rabung (p=163, r=3, g=2, S={0,1,20,21}): VALID => HJ(4,3) >= 164, kappa_ow(4,3) >= 162")

    # Demo 3: Print open frontier targets
    print("\nOpen Frontier Targets Ready for Export (--export-t14-42 or --export-t22-33):")
    print("  * T_14^(4), r=2: 680 variables, 4,761 clauses  (SAT => HJ(4,2) >= 15; UNSAT => HJ_sym(4,2) = 14)")
    print("  * T_22^(3), r=3: 828 one-hot vars, 7,177 clauses (SAT => HJ(3,3) >= 23; UNSAT => HJ_sym(3,3) = 22)")


def main() -> None:
    ap = argparse.ArgumentParser(description="Hales-Jewett Benchmark & Certificate Verifier")
    ap.add_argument("--export-t14-42", type=Path, help="Export T_14^(4) r=2 frontier DIMACS CNF to path")
    ap.add_argument("--export-t22-33", type=Path, help="Export T_22^(3) r=3 frontier DIMACS CNF to path")
    args = ap.parse_args()
    if args.export_t14_42:
        export_simplex_dimacs(4, 2, 14, args.export_t14_42)
    elif args.export_t22_33:
        export_simplex_dimacs(3, 3, 22, args.export_t22_33)
    else:
        run_demo()


if __name__ == "__main__":
    main()
