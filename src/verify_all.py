#!/usr/bin/env python3
"""
Backward-compatible stdlib-only verifier for the arXiv:2611.22205 certificates
(`python3 src/verify_all.py`), plus pointer to the full suite with Lean 4
(`python3 code/verify_all.py`).
"""
from __future__ import annotations
import hashlib
import json
import math
from pathlib import Path


def sha256_text(s: str) -> str:
    return hashlib.sha256(s.encode("ascii")).hexdigest()


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def prime_factors(n: int) -> list[int]:
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out.append(n)
    return out


def is_primitive_root(p: int, g: int) -> bool:
    return 1 <= g < p and all(pow(g, (p - 1) // q, p) != 1 for q in prime_factors(p - 1))


def power_character(p: int, r: int, g: int) -> list[int | None]:
    chi: list[int | None] = [None] * p
    x = 1
    for e in range(p - 1):
        chi[x] = e % r
        x = (x * g) % p
    return chi


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    cert = root / "certificates"
    manifest = json.loads((cert / "manifest.json").read_text(encoding="utf-8"))
    for entry in manifest["files"]:
        path = cert / entry["path"]
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        assert digest == entry["sha256"], f"file integrity mismatch: {entry['path']}"
    print(f"OK manifest: {len(manifest['files'])} certificate files verified by SHA-256")

    alg_doc = json.loads((cert / "algebraic.json").read_text(encoding="utf-8"))
    n_alg = len(alg_doc["records"])
    for rec in alg_doc["records"]:
        t, r, p, g, S = rec["t"], rec["r"], rec["p"], rec["g"], rec["S"]
        assert is_prime(p) and (p - 1) % r == 0 and is_primitive_root(p, g)
        assert len(S) == t == len(set(S)) and len({s % 2 for s in S}) == 2
        assert rec["HJ"] == p + 1 and rec["kappa_ow"] == p - 1
        if p <= 100000:
            chi = power_character(p, r, g)
            for y in range(p):
                assert len({chi[(y + s) % p] for s in S if (y + s) % p != 0}) >= 2
        note = "" if p <= 100000 else " (translates checked by code/review/verify_rabung.py)"
        print(f"OK algebraic (t,r)=({t},{r}) p={p}: HJ>={p+1}{note}")

    n_simp = 0
    for path in sorted((cert / "simplex").glob("*.json")):
        rec = json.loads(path.read_text(encoding="utf-8"))
        if "rows" in rec:
            t, r, n, rows = rec["t"], rec["r"], rec["n"], rec["rows"]
            assert t == 3 and len(rows) == n + 1
            if "sha256_rows" in rec:
                assert sha256_text("".join(rows)) == rec["sha256_rows"]
            corners = 0
            for k in range(1, n + 1):
                for a in range(n - k + 1):
                    for b in range(n - k - a + 1):
                        corners += 1
                        assert not (rows[a + k][b] == rows[a][b + k] == rows[a][b])
            print(f"OK simplex {path.name}: HJ(3,{r})>={n+1} ({corners} corners)")
            n_simp += 1

    n_vdw = 0
    for path in sorted((cert / "vdw").glob("*.json")):
        rec = json.loads(path.read_text(encoding="utf-8"))
        r, k, N, s = rec["r"], rec["k"], rec["N"], rec["coloring"]
        assert k == 3 and len(s) == N
        cols = [ord(c) - ord("a") for c in s]
        for start in range(N - 2):
            for step in range(1, (N - 1 - start) // 2 + 1):
                assert not (cols[start] == cols[start + step] == cols[start + 2 * step])
        print(f"OK vdW W({r},3)>{N}")
        n_vdw += 1

    print(
        f"ALL CERTIFICATES VERIFIED: {n_alg} algebraic, {n_simp} t=3 simplex, "
        f"{n_vdw} van der Waerden; zero violations.\n"
        f"(For the full suite including 18-module Lean 4, HJ(4,2)<=91, HJ_sym(4,2)<=37, HJ_sym^[20](4,2)<=196 (and <=483, 448), HJ(3,3)<=571, "
        f"kappa_all(3,3)=kappa_sym(3,3)<=137 (K=137 dual barrier; HJ_sym^[138..300]<=48,978..652), kappa_sym^pm(3,3)<=58 (HJ_sym^pm<=460, tau_max<=40), "
        f"16 m-fold zippers, 44 blocks, 50 blow-ups, off-diagonal DRUPs, and PHJ, run: python3 code/verify_all.py)"
    )


if __name__ == "__main__":
    main()
