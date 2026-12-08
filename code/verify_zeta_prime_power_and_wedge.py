#!/usr/bin/env python3
"""
verify_zeta_prime_power_and_wedge.py -- Zero-float standalone verifier for prime-power shells & CRT wedges.

  [0] Strict zero-float structural check across the entire certificate JSON tree.
  [1] Lean 4.35.0 build + axiom audit of all 20 theorems in `HJBounds.PrimePowerShells` (unless `--skip-lean`).
  [2] Jordan-totient / Mobius identities (t = 3, 4, 5; 3 <= D <= 60) and canonical totals (145; [33, 44, 44]).
  [3] Brute-force re-check of every used base and polychromatic block across translates/offsets.
  [4] Recompute all 160 cascade cells (3 <= t <= 22, 2 <= r <= 9) from recipes, cross-check against
      `blowup_chain.json`, verify improvement count, and verify exact zero-float `section_E_asymptotics`.
  [5] Exhaustive homothet checks on Z_169, Z_1497, Z_5476, Z_6889, Z_15, Z_39 and boundary Z_503^2 + neg controls.
  [6] Brute-force corner enumeration on T_15^(6) and T_27^(7) with origin-punctured recolouring + neg control.

Usage:  python -u code/verify_zeta_prime_power_and_wedge.py [--skip-lean]
"""
from __future__ import annotations

import argparse
import functools
import itertools
import json
import math
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LEAN = ROOT / "lean"
CERTS = ROOT / "certificates" / "algebraic"
DATA = json.loads((CERTS / "zeta_prime_power_and_wedge_certificates.json").read_text(encoding="utf-8"))

NEW_THEOREMS = [
    "top_digit_step", "exists_pow_mul_not_dvd", "pow_pred_mul", "topDigit_lt", "shell_reduction",
    "shell_lift_polychromatic", "shell_lift_nonmono", "topDigit_zero", "shell_lift_punctured",
    "periodic_oneWeight_lower", "not_dvd_of_pos_lt", "shell_lift_HJLower", "arm_mod_Q2", "arm_mod_Q1",
    "shift_mod_cancel", "crt_wedge_arm_polychromatic", "add_mod_inj", "crt_wedge_arm_nonmono",
    "coprime_split", "punctured_origin_lower",
]


def banner(s: str) -> None:
    print(f"\n=== {s} ===", flush=True)


def check_zero_floats() -> None:
    def walk(obj, p="root"):
        assert not isinstance(obj, float), f"Unexpected float at {p}: {obj}"
        if isinstance(obj, dict):
            for k, v in obj.items():
                walk(v, f"{p}.{k}")
        elif isinstance(obj, list):
            for i, v in enumerate(obj):
                walk(v, f"{p}[{i}]")
    walk(DATA)


def check_lean() -> None:
    banner("[1] Lean 4.35.0 build + axiom audit (ZetaAndPrimePowerShells)")
    if shutil.which("lake") is None:
        raise SystemExit("lake not on PATH (use --skip-lean to skip)")
    with tempfile.TemporaryDirectory() as td:
        dst = Path(td) / "lean"
        shutil.copytree(LEAN, dst, ignore=shutil.ignore_patterns(".lake"))
        t0 = time.time()
        subprocess.run(["lake", "build", "HJBounds"], cwd=dst, check=True, capture_output=True, text=True)
        src = (dst / "HJBounds" / "ZetaAndPrimePowerShells.lean").read_text(encoding="utf-8")
        assert "sorry" not in src.replace("ZERO `sorry`", "") and "native_decide" not in src.replace("ZERO `native_decide`", "")
        code = "import HJBounds\n" + "\n".join(
            f"#print axioms HJBounds.PrimePowerShells.{n}" for n in NEW_THEOREMS) + "\n"
        out = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=dst, input=code, text=True,
                             capture_output=True, check=True)
        txt = out.stdout + out.stderr
        assert "sorryAx" not in txt and "Lean.ofReduceBool" not in txt, txt
        n = 0
        for line in txt.splitlines():
            if "depends on axioms" in line:
                axs = {a.strip() for a in line.split("[", 1)[1].rsplit("]", 1)[0].split(",")}
                assert axs <= {"propext", "Classical.choice", "Quot.sound"}, line
                n += 1
            elif "does not depend on any axioms" in line:
                n += 1
        assert n == len(NEW_THEOREMS), (n, txt)
        print(f"  [OK] lake build HJBounds ({time.time() - t0:.1f}s); {n} theorems audited, standard axioms only")


def prime_factors(n: int) -> list[int]:
    ps, d = [], 2
    while d * d <= n:
        if n % d == 0:
            ps.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        ps.append(n)
    return ps


def jordan(k: int, n: int) -> int:
    v = n ** k
    for p in prime_factors(n):
        v = v * (p ** k - 1) // p ** k
    return v


def check_jordan() -> None:
    banner("[2] Jordan-totient identities (3 <= D <= 60; t = 3, 4, 5)")
    A = DATA["section_A_jordan_zeta"]
    rows = {r["D"]: r for r in A["rows"]}
    for D in range(3, 61):
        cnt = {3: 0, 4: 0, 5: 0}
        for t in (3, 4, 5):
            for w in itertools.combinations(range(1, D), t - 2):
                g = D
                for x in w:
                    g = math.gcd(g, x)
                cnt[t] += g == 1
        phi, J2, J3 = jordan(1, D), jordan(2, D), jordan(3, D)
        assert cnt[3] == phi and 2 * cnt[4] == J2 - 3 * phi and 6 * cnt[5] == J3 - 6 * J2 + 11 * phi, D
        assert (rows[D]["N_prim_t3"], rows[D]["N_prim_t4"], rows[D]["N_prim_t5"]) == (cnt[3], cnt[4], cnt[5])
        assert 4 * rows[D]["N_can_t4"] == J2 - 2 * phi
    tot = sum((jordan(2, D) - 2 * jordan(1, D)) // 4 for D in range(3, 14))
    assert tot == 145 == A["canonical_t4_total_D3_13"]
    assert [(jordan(2, D) - 2 * jordan(1, D)) // 4 for D in (14, 15, 16)] == [33, 44, 44] == A["canonical_t4_D14_16"]
    print("  [OK] t=3,4,5 identities for D=3..60; canonical totals 145 and [33, 44, 44]")


def colours_of(b: dict) -> np.ndarray:
    M, kind = b["M"], b["kind"]
    if kind in ("rabung", "power_residue"):
        g = b["g"]
        mod = b["r"] if kind == "rabung" else b["h"]
        col = [0] * M
        x = 1
        for e in range(M - 1):
            col[x] = e % mod
            x = x * g % M
        assert x == 1 and len(set(col[1:])) == mod
        col[0] = b.get("z", 0)
        return np.array(col)
    if kind == "pigeonhole":
        return np.array([j % b["h"] for j in range(M)])
    if kind == "explicit":
        return np.array(b["m"])
    if kind == "zipper_periodic":
        p, m, r, g = b["p"], b["m"], b["r"], b["g"]
        ind = [0] * p
        x = 1
        for e in range(p - 1):
            ind[x] = e
            x = x * g % p
        out = []
        for v in range(M):
            out.append((ind[v % p] + (r // m) * (v % m)) % r if v % p else ((r // m) * ((v // p) % m)) % r)
        return np.array(out)
    raise ValueError(kind)


def brute_block(col: np.ndarray, S: list[int], M: int, ncol: int | None, mode: str, *, mult_prime: bool = False) -> bool:
    S_arr = np.array(S)
    y = np.arange(M)
    if mult_prime and M > 5000:
        # For prime M and multiplicative chi(u*v) = (chi(u) + chi(v)) mod r (with 0 -> z0 invariant under u*0=0),
        # testing all additive shifts c in Z_r of chi on (y + S) % M covers all u in F_M^* identically,
        # plus we explicitly check u in [1..min(M, 257)] directly.
        nz_mask = (y[:, None] + S_arr[None, :]) % M != 0
        base_cols = col[(y[:, None] + S_arr[None, :]) % M]
        mod_r = ncol if ncol is not None else int(col.max()) + 1
        for c_off in range(mod_r):
            shifted = np.where(nz_mask, (base_cols + c_off) % mod_r, base_cols)
            if mode == "poly":
                hit = np.zeros(M, dtype=np.int64)
                for k in range(ncol):
                    hit += (shifted == k).any(axis=1)
                if (hit < ncol).any():
                    return False
            elif (shifted.max(axis=1) == shifted.min(axis=1)).any():
                return False
        u_list = range(1, min(M, 257))
    else:
        u_list = range(1, M)
    for u in u_list:
        c = col[(y[:, None] + u * S_arr[None, :]) % M]
        if mode == "poly":
            hit = np.zeros(M, dtype=np.int64)
            for k in range(ncol):
                hit += (c == k).any(axis=1)
            if (hit < ncol).any():
                return False
        elif (c.max(axis=1) == c.min(axis=1)).any():
            return False
    return True


def punctured(col: np.ndarray, S: list[int], M: int, *, mult_prime: bool = False) -> bool:
    S_arr = np.array([s for s in S if s % M])
    if mult_prime and M > 5000:
        c0 = col[S_arr % M]
        return int(c0.max()) != int(c0.min())
    for u in range(1, M):
        c = col[(u * S_arr) % M]
        if c.max() == c.min():
            return False
    return True


def check_blocks() -> None:
    banner("[3] Brute-force re-check of every base & polychromatic block")
    for kind in ("base", "poly"):
        for bid, b in DATA["section_C_blocks"][kind].items():
            M = b["M"]
            col = colours_of(b)
            S = b["S0"]
            is_mult = b["kind"] in ("rabung", "power_residue")
            assert 0 in S and len(set(s % M for s in S)) == len(S) == b["t0"]
            if kind == "base":
                ok = brute_block(col, S, M, b.get("r"), "nonmono", mult_prime=is_mult)
                pu = punctured(col, S, M, mult_prime=is_mult)
                assert ok, bid
                assert pu == b["check"]["punctured_ok"], bid
            else:
                ok = brute_block(col, S, M, b["h"], "poly", mult_prime=is_mult)
                assert ok, bid
                pu = None
            print(f"  [OK] {kind:4s} {bid:28s} M={M:<6d} t0={len(S):<3d} punctured={pu}")


def check_cells_and_asymptotics() -> int:
    banner("[4] Recompute all 160 cascade cells & zero-float asymptotic bases")
    chain_doc = json.loads((CERTS / "blowup_chain.json").read_text(encoding="utf-8"))
    chain_cells = {(c["t"], c["r"]): c for c in chain_doc["cells"]}
    B = DATA["section_C_blocks"]
    val = {}
    cells = sorted(DATA["section_D_cells"], key=lambda c: (c["t"], c["r"]))
    assert len(cells) == 160
    for c in cells:
        t, r, rc = c["t"], c["r"], c["recipe"]
        val[(t, 1)] = 1
        cc = chain_cells[(t, r)]
        if c["improved"]:
            assert c["snapshot_value"] == cc["previous"] < cc["HJ"], (t, r, c, cc)
        else:
            assert c["snapshot_value"] == cc["HJ"], (t, r, c, cc)
        rtype = rc["type"]
        if rtype == "snapshot":
            v = c["snapshot_value"]
        elif rtype == "monotone":
            tp, rr = rc["from"]
            assert tp < t and rr == r
            v = val[(tp, rr)]
        elif rtype == "snapshot_blowup":
            v = rc["q"] * (val[(t, rc["s"])] if rc["s"] >= 2 else 1)
        elif rtype in ("base", "blowup"):
            kind = "base" if rtype == "base" else "poly"
            mods, letters = [], 1
            for bid, k in rc["components"]:
                b = B[kind][bid]
                mods.append(b["M"] ** k)
                letters += k * (b["t0"] - 1)
                if kind == "base":
                    assert b["colours"] <= r
                else:
                    assert b["h"] >= rc["h"]
            Q = math.prod(mods)
            assert Q == rc["Q"] and letters <= t
            for i, j in itertools.combinations(range(len(mods)), 2):
                assert math.gcd(mods[i], mods[j]) == 1
            if rtype == "base":
                pu = all(B["base"][bid]["check"]["punctured_ok"] for bid, _ in rc["components"])
                assert pu == rc["punctured"]
                v = Q + (1 if pu else 0)
                W = rc["omega"]
                assert len(W) == t == len(set(W)) and 0 in W and all(0 <= w < Q for w in W)
                natural = 0
                for w in W:
                    if w == 0:
                        continue
                    arms = [i for i, qi in enumerate(mods) if w % qi != 0]
                    if len(arms) != 1:
                        continue
                    i = arms[0]
                    bid, k = rc["components"][i]
                    b = B["base"][bid]
                    shell = {b["M"] ** j * s for j in range(k) for s in b["S0"]}
                    if w % mods[i] in shell:
                        natural += 1
                assert natural >= letters - 1
            else:
                s = rc["s"]
                assert s == r - math.ceil(r / rc["h"]) and rc["h"] <= r and rc["inner"] == [t, s]
                v = Q * val[(t, s)]
        elif rtype == "arc":
            assert r == 5 and t >= 12 and rc["inner"] == [t, 3]
            v = rc["q"] * val[(t, 3)]
        elif rtype in ("kneser_arc", "round_robin_palette"):
            v = rc["q"] * val[(t, rc["s"])]
        else:
            raise ValueError(rtype)
        assert v == cc["HJ"] == c["HJ_sym_lower"], (t, r, v, cc["HJ"], c["HJ_sym_lower"])
        assert v >= c["snapshot_value"]
        val[(t, r)] = v

    imp = sum(1 for c in cells if c["improved"])
    assert imp == DATA["section_D_improved_count"]

    E = DATA["section_E_asymptotics"]
    for h_str, pinfo in E["poly_block_bases"].items():
        h = int(h_str)
        b = B["poly"][pinfo["block"]]
        assert b["colours"] >= h and b["M"] == pinfo["M"] and b["t0"] - 1 == pinfo["w0"]
    for r_str, info in E["bases"].items():
        r = int(r_str)
        L = info["w0_lcm"]
        prod_M = 1
        for fac in info["factors"]:
            assert L % fac["w0"] == 0
            kind = "base" if fac["kind"] == "base" else "poly"
            b = B[kind][fac["block"]]
            assert b["M"] == fac["M"] and b["t0"] - 1 == fac["w0"]
            prod_M *= fac["M"] ** (L // fac["w0"])
        assert str(prod_M) == info["exact_M_pow_lcm"] and prod_M > r ** L
    print(f"  [OK] {len(cells)} cells recomputed ({imp} improved over v2.15.0); section_E exact integers verified")
    return imp


def lift(col: np.ndarray, M: int, k: int) -> tuple[np.ndarray, int]:
    Q = M ** k
    z = np.arange(Q)
    return col[(z // M ** (k - 1)) % M], Q


def shell(S: list[int], M: int, k: int) -> list[int]:
    return sorted({M ** j * s for j in range(k) for s in S})


def wedge(parts, ncol: int) -> tuple[np.ndarray, int, list[int]]:
    Q = math.prod(q for _, q, _ in parts)
    z = np.arange(Q)
    col = np.zeros(Q, dtype=np.int64)
    W = {0}
    for c, q, S in parts:
        col = (col + c[z % q]) % ncol
        cof = Q // q
        inv = pow(cof % q, -1, q) if q > 1 else 0
        for s in S:
            W.add(s * cof * inv % Q)
    return col, Q, sorted(W)


def homothets_ok(col: np.ndarray, Q: int, W: list[int], ncol: int, mode: str, steps=None) -> bool:
    W_arr = np.array(W, dtype=np.int64)
    y = np.arange(Q, dtype=np.int64)
    step_list = list(steps if steps is not None else range(1, Q))
    chunk = max(1, min(64, 2_000_000 // max(1, Q)))
    for i in range(0, len(step_list), chunk):
        d_arr = np.array(step_list[i:i + chunk], dtype=np.int64)
        idx = (y[None, :, None] + (d_arr[:, None] * W_arr[None, :])[:, None, :]) % Q
        c = col[idx]
        if mode == "poly":
            for k in range(ncol):
                if not np.all((c == k).any(axis=2)):
                    return False
        elif not np.all(c.max(axis=2) != c.min(axis=2)):
            return False
    return True


def check_concrete() -> None:
    banner("[5] Exhaustive homothet checks of concrete lifted / wedged palettes")

    def index_mod(p: int, g: int, r: int) -> np.ndarray:
        col = [0] * p
        x = 1
        for e in range(p - 1):
            col[x] = e % r
            x = x * g % p
        return np.array(col)

    def rab(p: int, g: int, S: list[int], r: int = 2) -> tuple[np.ndarray, list[int]]:
        s0 = S[0]
        return index_mod(p, g, r), sorted({(s - s0) % p for s in S})

    tests = []
    c83, S83 = rab(83, 2, [0, 1, 2, 10, 75])
    tests.append(("Z_83^2  (t=9,  r=2) shell lift of Rabung p=83", *lift(c83, 83, 2), shell(S83, 83, 2), 2, "nonmono"))
    c13 = index_mod(13, 2, 3)
    S13 = [0, 1, 2, 3, 6, 10]
    tests.append(("Z_13^2  (t=11, h=3) shell lift of cubic block q=13", *lift(c13, 13, 2), shell(S13, 13, 2), 3, "poly"))

    p = 37
    i37 = index_mod(p, 2, p - 1)
    zcol = np.array([(i37[v % p] + v % 2) % 2 if v % p else ((v // p) % 2) for v in range(74)])
    zipW = json.loads((CERTS / "mfold_zipper_certificates.json").read_text(encoding="utf-8"))["records"]
    W74 = next(r_["crt_weights"] for r_ in zipW if r_["modulus_mp"] == 74)
    W74 = sorted({(w - W74[0]) % 74 for w in W74})
    tests.append(("Z_74^2  (t=9,  r=2) shell lift of periodic zipper M=74", *lift(zcol, 74, 2), shell(W74, 74, 2), 2, "nonmono"))

    c499 = index_mod(499, 7, 3)
    S499 = [0, 1, 52, 71, 135, 254, 285, 328, 335, 371]
    col, Q, W = wedge([(np.arange(3) % 3, 3, [0, 1, 2]), (c499, 499, S499)], 3)
    tests.append(("Z_1497  (t=12, h=3) CRT wedge Z_3 x Z_499", col, Q, W, 3, "poly"))

    col, Q, W = wedge([(np.array([0, 0, 1]), 3, [0, 1, 2]), (np.array([0, 0, 1, 1, 0]), 5, [0, 1, 2, 3])], 2)
    tests.append(("Z_15    (t=6,  r=2) CRT wedge Z_3 x Z_5", col, Q, W, 2, "nonmono"))
    col, Q, W = wedge([(np.array([0, 0, 1]), 3, [0, 1, 2]), (index_mod(13, 2, 2), 13, [0, 1, 3, 11])], 2)
    tests.append(("Z_39    (t=6,  r=2) CRT wedge Z_3 x Z_13", col, Q, W, 2, "nonmono"))

    for name, col, Q, W, ncol, mode in tests:
        t0 = time.time()
        assert homothets_ok(col, Q, W, ncol, mode), name
        bad = col.copy()
        d0, y0 = 1, 0
        for w in W:
            bad[(y0 + d0 * w) % Q] = 0
        assert not homothets_ok(bad, Q, W, ncol, mode, steps=[d0]), "negative control failed: " + name
        print(f"  [OK] {name}: all {(Q - 1) * Q:,} homothets, |W|={len(W)} ({time.time() - t0:.1f}s); defect caught")

    c503, S503 = rab(503, 5, [0, 1, 11, 12, 170, 345])
    col, Q = lift(c503, 503, 2)
    W = shell(S503, 503, 2)
    steps = [503 * j for j in range(1, 503)] + list(range(1, 501))
    t0 = time.time()
    assert homothets_ok(col, Q, W, 2, "nonmono", steps=steps)
    print(f"  [OK] Z_503^2 (t=11, r=2): {len(steps)} steps x {Q:,} translates ({time.time() - t0:.1f}s)")


@functools.lru_cache(maxsize=None)
def compositions(m: int, t: int) -> np.ndarray:
    if t == 1:
        return np.array([[m]], dtype=np.int16)
    out = []
    for a in range(m + 1):
        rest = compositions(m - a, t - 1)
        out.append(np.hstack([np.full((len(rest), 1), a, dtype=np.int16), rest]))
    return np.vstack(out)


def corner_free(n: int, t: int, omega: list[int], col: np.ndarray, Q: int, rc: int) -> tuple[int, int]:
    om = np.array(omega, dtype=np.int64)
    total = bad = 0
    for k in range(1, n + 1):
        U = compositions(n - k, t).astype(np.int64)
        base = U @ om
        cs = []
        for a in range(t):
            lev = (base + k * om[a]) % Q
            c = col[lev]
            if a == 0:
                at_vertex = (U[:, 0] == n - k) & (U.sum(axis=1) == U[:, 0])
                c = np.where(at_vertex, rc, c)
            cs.append(c)
        cs_arr = np.stack(cs, axis=1)
        bad += int((cs_arr.max(axis=1) == cs_arr.min(axis=1)).sum())
        total += len(U)
    return total, bad


def check_simplex() -> None:
    banner("[6] Brute-force corner enumeration with origin-punctured recolouring")
    col, Q, W = wedge([(np.array([0, 0, 1]), 3, [0, 1, 2]), (np.array([0, 0, 1, 1, 0]), 5, [0, 1, 2, 3])], 2)
    tot, bad = corner_free(Q, len(W), W, col, Q, 1 - int(col[0]))
    assert bad == 0 and tot == math.comb(Q + len(W) - 1, len(W))
    print(f"  [OK] T_15^(6): {tot:,} corners, 0 monochromatic => HJ_sym(6,2) >= 16")

    base = np.array([0, 0, 1])
    z = np.arange(27)
    col27 = base[(z // 9) % 3]
    W27 = sorted({3 ** j * s for j in range(3) for s in (0, 1, 2)})
    t0 = time.time()
    tot, bad = corner_free(27, len(W27), W27, col27, 27, 1 - int(col27[0]))
    assert bad == 0 and tot == math.comb(27 + len(W27) - 1, len(W27))
    print(f"  [OK] T_27^(7): {tot:,} corners, 0 monochromatic ({time.time() - t0:.1f}s) => HJ_sym(7,2) >= 28")

    tot, bad = corner_free(Q, len(W), W, col, Q, int(col[0]))
    assert bad >= 1
    print(f"  [OK] negative control: without recolouring T_15^(6) has {bad} monochromatic corner(s)")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--skip-lean", action="store_true")
    args = ap.parse_args()
    t0 = time.time()
    check_zero_floats()
    if not args.skip_lean:
        check_lean()
    check_jordan()
    check_blocks()
    check_cells_and_asymptotics()
    check_concrete()
    check_simplex()
    print(f"\nALL PRIME-POWER SHELL & CRT WEDGE CHECKS PASSED ({time.time() - t0:.1f}s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
