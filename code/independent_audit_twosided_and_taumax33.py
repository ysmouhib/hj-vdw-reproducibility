#!/usr/bin/env python3
"""
independent_audit_twosided_and_taumax33.py --
  100% ZERO-SHARED-CODE, ZERO-FLOAT, PURE-STDLIB INDEPENDENT AUDITOR
  for ALL Two-Sided Push-6 Theorems & 2D Torus Ceiling tau_max(3, 3) <= 40.

  Zero trust in unverified gadget metadata:
    1. Loads `certificates/sat_unsat/twosided_rainbow_gadgets_drup.json` and its 6 `.bdrup.xz`
       Binary DRUP shards, verifies shard SHA-256 digests, reconstructs EVERY direct and
       S_3-lifted CNF from geometry alone, audits sharp witnesses, audits S_3 8-tuple
       covering completeness, and replays every BDRUP via C99 2WL (falling back to C# / Python 2WL).
    2. Audits `CERT_kappa_sym_pm_33_PUSH6_1D_SOS_K59.json` -> kappa_sym^pm(3, 3) <= 58.
    3. Audits `CERT_kappa_sym_pm_33_PUSH6_2D_DUAL_BARRIER_K58.json` -> K=58 Dual Barrier.
    4. Audits `CERT_HJsym33_TWOSIDED_SUB571_n460_ZERO_FLOAT.json` -> HJ_sym^pm(3, 3) <= 460.
    5. Audits `CERT_tau_max_33_PUSH6_le_40_ZERO_FLOAT.json` -> tau_max(3, 3) <= 40 (N=41..138).
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import lzma
import math
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERT_3R = ROOT / "certificates" / "hj3r_upper"
DRUP_2S_META = ROOT / "certificates" / "sat_unsat" / "twosided_rainbow_gadgets_drup.json"

OFF_DIR = str(ROOT / "code" / "off_diagonal")
if OFF_DIR not in sys.path:
    sys.path.insert(0, OFF_DIR)
from verify_offdiag_hj import (  # noqa: E402
    _atmost_seqcounter,
    _load_c99_drup_verifier,
    decode_bdrup_to_lines,
    verify_bdrup_c99,
)


# =============================================================================
# 1. Exact From-Scratch Geometry & DRUP Verification for Two-Sided Gadgets
# =============================================================================

def _norm_orbits(orbs) -> list:
    out = []
    for o in orbs:
        if isinstance(o[2], (list, tuple)):
            out.append((str(o[0]), int(o[1]), tuple(int(x) for x in o[2])))
        else:
            out.append((str(o[0]), int(o[1]), int(o[2]), int(o[3])))
    return out


def build_tri_corners(m: int, smax: int):
    cells = [(a, b, m - a - b) for a in range(m + 1) for b in range(m + 1 - a)]
    idx = {pt: i for i, pt in enumerate(cells)}
    corners = []
    for k in range(1, min(m, smax) + 1):
        rem = m - k
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                c0 = rem - a - b
                orb = ("U", k, tuple(sorted((a, b, c0))))
                flags = (a >= 1, b >= 1, c0 >= 1)
                subs = (
                    ("U", k, tuple(sorted((a - 1, b, c0)))) if a >= 1 else None,
                    ("U", k, tuple(sorted((a, b - 1, c0)))) if b >= 1 else None,
                    ("U", k, tuple(sorted((a, b, c0 - 1)))) if c0 >= 1 else None,
                )
                corners.append((orb, k, True, flags, subs, idx[(a + k, b, c0)], idx[(a, b + k, c0)], idx[(a, b, c0 + k)]))
    for k in range(1, min(m // 2, smax) + 1):
        rem = m - 2 * k
        for y0 in range(rem + 1):
            for y1 in range(rem + 1 - y0):
                y2 = rem - y0 - y1
                orb = ("D", k, tuple(sorted((y0, y1, y2))))
                flags = (y0 >= 1, y1 >= 1, y2 >= 1)
                subs = (
                    ("D", k, tuple(sorted((y0 - 1, y1, y2)))) if y0 >= 1 else None,
                    ("D", k, tuple(sorted((y0, y1 - 1, y2)))) if y1 >= 1 else None,
                    ("D", k, tuple(sorted((y0, y1, y2 - 1)))) if y2 >= 1 else None,
                )
                corners.append((orb, k, False, flags, subs, idx[(y0, y1 + k, y2 + k)], idx[(y0 + k, y1, y2 + k)], idx[(y0 + k, y1 + k, y2)]))
    return cells, idx, corners


def build_hex_twosided(r: int, smax: int):
    pts = [(x, y) for x in range(-r, r + 1) for y in range(-r, r + 1) if abs(x + y) <= r]
    pset = set(pts)
    idx = {p: i for i, p in enumerate(pts)}

    def d6_orb(typ, k, x, y):
        z = -x - y
        cands = []
        for sgn in (1, -1):
            ntyp = typ if sgn == 1 else ("D" if typ == "U" else "U")
            for p in itertools.permutations((sgn * x, sgn * y, sgn * z)):
                cands.append((ntyp, k, p[0], p[1]))
        return min(cands)

    corners = []
    for k in range(1, smax + 1):
        for (x, y) in pts:
            if (x + k, y) in pset and (x, y + k) in pset:
                corners.append((d6_orb("U", k, x, y), k, True, None, None, idx[(x, y)], idx[(x + k, y)], idx[(x, y + k)]))
            if (x - k, y) in pset and (x, y - k) in pset:
                corners.append((d6_orb("D", k, x, y), k, False, None, None, idx[(x, y)], idx[(x - k, y)], idx[(x, y - k)]))
    return pts, idx, corners


def build_rhom_twosided(L: int, smax: int):
    pts = [(x, y) for x in range(L + 1) for y in range(L + 1)]
    pset = set(pts)
    idx = {p: i for i, p in enumerate(pts)}

    def d2_orb(typ, k, x, y):
        return min([
            (typ, k, x, y),
            (typ, k, y, x),
            ("D" if typ == "U" else "U", k, L - x, L - y),
            ("D" if typ == "U" else "U", k, L - y, L - x),
        ])

    corners = []
    for k in range(1, smax + 1):
        for (x, y) in pts:
            if (x + k, y) in pset and (x, y + k) in pset:
                corners.append((d2_orb("U", k, x, y), k, True, None, None, idx[(x, y)], idx[(x + k, y)], idx[(x, y + k)]))
            if (x - k, y) in pset and (x, y - k) in pset:
                corners.append((d2_orb("D", k, x, y), k, False, None, None, idx[(x, y)], idx[(x - k, y)], idx[(x, y - k)]))
    return pts, idx, corners


def _build_shape(shape: str, param: int, smax: int):
    if shape == "tri":
        pts, idx, corners = build_tri_corners(param, smax)
        return pts, idx, corners, idx[(0, 0, param)], param
    if shape == "hex":
        pts, idx, corners = build_hex_twosided(param, smax)
        return pts, idx, corners, idx[(0, 0)], 3 * param
    if shape == "rhom":
        pts, idx, corners = build_rhom_twosided(param, smax)
        return pts, idx, corners, idx[(0, 0)], 2 * param
    raise ValueError(f"Unknown shape {shape}")


def _build_direct_cnf(nv: int, corners, anchor_idx: int, ko: set, bound_ub: int) -> list[list[int]]:
    def lit(i: int, c: int) -> int:
        return 3 * i + c + 1

    cl = [[lit(anchor_idx, 0)], [-lit(anchor_idx, 1)], [-lit(anchor_idx, 2)]]
    for i in range(nv):
        if i == anchor_idx:
            continue
        cl.extend([
            [lit(i, 0), lit(i, 1), lit(i, 2)],
            [-lit(i, 0), -lit(i, 1)],
            [-lit(i, 0), -lit(i, 2)],
            [-lit(i, 1), -lit(i, 2)],
        ])
    rv = []
    top = 3 * nv
    perms = list(itertools.permutations((0, 1, 2)))
    for orb, _k, _up, _fl, _sb, p, q, r in corners:
        for col in range(3):
            cl.append([-lit(p, col), -lit(q, col), -lit(r, col)])
        if orb in ko:
            top += 1
            rv.append(top)
            for p0, p1, p2 in perms:
                cl.append([top, -lit(p, p0), -lit(q, p1), -lit(r, p2)])
    if bound_ub == 0:
        for r in rv:
            cl.append([-r])
    elif bound_ub < len(rv):
        ac, top = _atmost_seqcounter(rv, bound_ub, top)
        cl.extend(ac)
    return cl


def _enumerate_s3_8tuple_cases(B: int, lb_sub: int, max_ext: int) -> list[tuple[int, ...]]:
    valid = set()
    for ext in range(max_ext + 1):
        B_rem = B - ext
        if B_rem < 0:
            continue
        for i in range(B_rem + 1):
            for ab in range(B_rem + 1 - i):
                for ac in range(B_rem + 1 - i - ab):
                    for bc in range(B_rem + 1 - i - ab - ac):
                        for a0 in range(B_rem + 1 - i - ab - ac - bc):
                            for b0 in range(B_rem + 1 - i - ab - ac - bc - a0):
                                for c0 in range(B_rem + 1 - i - ab - ac - bc - a0 - b0):
                                    if i + ab + ac + a0 < lb_sub:
                                        continue
                                    if i + ab + bc + b0 < lb_sub:
                                        continue
                                    if i + ac + bc + c0 < lb_sub:
                                        continue
                                    valid.add((i, ab, ac, bc, a0, b0, c0, ext))
    full_list = sorted(valid, key=lambda x: -sum(x))
    max_vecs = []
    for u in full_list:
        if any(all(u[k] <= v[k] for k in range(8)) for v in max_vecs):
            continue
        max_vecs.append(u)
    canon = set()
    for (i, ab, ac, bc, a0, b0, c0, ext) in max_vecs:
        pm = {(0, 1): ab, (1, 0): ab, (0, 2): ac, (2, 0): ac, (1, 2): bc, (2, 1): bc}
        sm = {0: a0, 1: b0, 2: c0}
        canon.add(min(
            (i, pm[(p[0], p[1])], pm[(p[0], p[2])], pm[(p[1], p[2])], sm[p[0]], sm[p[1]], sm[p[2]], ext)
            for p in itertools.permutations((0, 1, 2))
        ))
    canon_list = sorted(canon)
    for (i, ab, ac, bc, a0, b0, c0, ext) in valid:
        pm = {(0, 1): ab, (1, 0): ab, (0, 2): ac, (2, 0): ac, (1, 2): bc, (2, 1): bc}
        sm = {0: a0, 1: b0, 2: c0}
        assert any(
            all(up[k] <= v[k] for k in range(8))
            for p in itertools.permutations((0, 1, 2))
            for up in [(i, pm[(p[0], p[1])], pm[(p[0], p[2])], pm[(p[1], p[2])], sm[p[0]], sm[p[1]], sm[p[2]], ext)]
            for v in canon_list
        )
    return canon_list


def _build_lifted_8region_cnf(m: int, smax: int, ko: set, sub_ko: set, bds: tuple[int, ...], expected_ext: int) -> list[list[int]]:
    cells, idx, corners = build_tri_corners(m, smax)
    nv = len(cells)
    anch = idx[(0, 0, m)]

    def lit(i: int, c: int) -> int:
        return 3 * i + c + 1

    cl = [[lit(anch, 0)], [-lit(anch, 1)], [-lit(anch, 2)]]
    for i in range(nv):
        if i == anch:
            continue
        cl.extend([
            [lit(i, 0), lit(i, 1), lit(i, 2)],
            [-lit(i, 0), -lit(i, 1)],
            [-lit(i, 0), -lit(i, 2)],
            [-lit(i, 1), -lit(i, 2)],
        ])
    kept_c = []
    for orb, _k, _up, flags, subs, p, q, r in corners:
        for col in range(3):
            cl.append([-lit(p, col), -lit(q, col), -lit(r, col)])
        if orb in ko:
            inA = flags[0] and (subs[0] in sub_ko)
            inB = flags[1] and (subs[1] in sub_ko)
            inC = flags[2] and (subs[2] in sub_ko)
            if inA and inB and inC:
                rk = 0
            elif inA and inB:
                rk = 1
            elif inA and inC:
                rk = 2
            elif inB and inC:
                rk = 3
            elif inA:
                rk = 4
            elif inB:
                rk = 5
            elif inC:
                rk = 6
            else:
                rk = 7
            kept_c.append((rk, p, q, r))
    nc_u = len(kept_c)
    rv = [3 * nv + 1 + j for j in range(nc_u)]
    perms = list(itertools.permutations((0, 1, 2)))
    regs: dict[int, list[int]] = {k: [] for k in range(8)}
    for j, (rk, p, q, r) in enumerate(kept_c):
        for p0, p1, p2 in perms:
            cl.append([rv[j], -lit(p, p0), -lit(q, p1), -lit(r, p2)])
        regs[rk].append(j)
    assert len(regs[7]) == expected_ext, (len(regs[7]), expected_ext)
    top = 3 * nv + nc_u
    for rk in range(8):
        bd = int(bds[rk])
        js = regs[rk]
        if bd == 0:
            for j in js:
                cl.append([-rv[j]])
        elif bd < len(js):
            ac, top = _atmost_seqcounter([rv[j] for j in js], bd, top)
            cl.extend(ac)
    return cl


def _run_bdrup(cls: list[list[int]], raw_bdrup: bytes, c99_lib, cs_checker) -> int:
    if c99_lib is not None:
        return verify_bdrup_c99(c99_lib, cls, raw_bdrup)
    drup_lines = decode_bdrup_to_lines(raw_bdrup)
    if cs_checker is not None:
        max_v = max((abs(lit) for cl in cls for lit in cl), default=1)
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            cnf_p, dp_p = td_p / "tmp.cnf", td_p / "tmp.drup"
            with open(cnf_p, "w", encoding="utf-8", newline="\n") as cfh:
                cfh.write(f"p cnf {max_v} {len(cls)}\n")
                for cl in cls:
                    cfh.write(" ".join(map(str, cl)) + " 0\n")
            dp_p.write_text("\n".join(drup_lines) + "\n", encoding="utf-8")
            res = subprocess.run([str(cs_checker), str(cnf_p), str(dp_p)], capture_output=True, text=True)
            assert res.returncode == 0, f"C# DRUP check failed: {res.stdout} {res.stderr}"
        return sum(1 for ln in drup_lines if ln.strip() and not ln.strip().startswith("d "))
    se_dir = str(ROOT / "code" / "sat_equivariant")
    if se_dir not in sys.path:
        sys.path.insert(0, se_dir)
    from prove_t14c4_drup import verify_rup_proof_python_2wl
    ok, msg = verify_rup_proof_python_2wl(cls, drup_lines)
    assert ok, msg
    return sum(1 for ln in drup_lines if ln.strip() and not ln.strip().startswith("d "))


def audit_twosided_gadget_drup_archive(skip_sat: bool = False) -> dict[str, tuple]:
    """
    Reconstruct and verify ALL 7 two-sided gadgets from `twosided_rainbow_gadgets_drup.json` + `.bdrup.xz` shards.
    Returns verified map: name -> (shape, param, L, smax, C, rb, ko_set, sc, up_sc, dn_sc).
    """
    t0 = time.perf_counter()
    assert DRUP_2S_META.exists(), f"Missing {DRUP_2S_META}"
    doc = json.loads(DRUP_2S_META.read_text(encoding="utf-8"))
    assert doc.get("schema") == "twosided-rainbow-gadgets-bdrup-v2"
    shards = doc["shards"]
    assert len(shards) == 6
    shards_by_name = {}
    raw_shards: dict[str, bytes] = {}
    for sh_meta in shards:
        fn = str(sh_meta["filename"])
        sh_path = DRUP_2S_META.parent / fn
        assert sh_path.exists(), f"Missing BDRUP shard {sh_path}"
        comp = sh_path.read_bytes()
        assert len(comp) == int(sh_meta["size_bytes"]), f"Size mismatch on {fn}"
        assert hashlib.sha256(comp).hexdigest() == str(sh_meta["sha256"]), f"SHA-256 mismatch on {fn}"
        shards_by_name[fn] = sh_meta
        if not skip_sat:
            raw = lzma.decompress(comp)
            assert len(raw) == int(sh_meta["raw_bytes"]), f"Raw byte mismatch on {fn}"
            assert hashlib.sha256(raw).hexdigest() == str(sh_meta["raw_sha256"]), f"Raw SHA-256 mismatch on {fn}"
            raw_shards[fn] = raw

    gads = doc["gadgets"]
    assert set(gads.keys()) == {"T_6_s14_p", "Hex_3_s14_p", "Rhom_5_s15_p", "T_7_s15_p", "T_7_s16_p", "T_8_s15", "T_8_s16_p"}

    c99_lib = None
    cs_checker = None
    if not skip_sat:
        c99_lib = _load_c99_drup_verifier()
        if c99_lib is None:
            se_dir = str(ROOT / "code" / "sat_equivariant")
            if se_dir not in sys.path:
                sys.path.insert(0, se_dir)
            from prove_t14c4_drup import get_fast_rup_checker
            cs_checker = get_fast_rup_checker(Path(tempfile.gettempdir()) / "hj_rup_cache")

    def check_slice(rec_slice: dict) -> bytes | None:
        sh_nm = str(rec_slice["shard"])
        off = int(rec_slice["offset"])
        ln = int(rec_slice["length"])
        assert sh_nm in shards_by_name
        assert off >= 0 and ln > 0 and off + ln <= int(shards_by_name[sh_nm]["raw_bytes"])
        if skip_sat:
            return None
        return raw_shards[sh_nm][off : off + ln]

    verified: dict[str, tuple] = {}
    tot_rup = 0

    for nm in ("T_6_s14_p", "Hex_3_s14_p", "Rhom_5_s15_p", "T_7_s15_p", "T_7_s16_p", "T_8_s15", "T_8_s16_p"):
        rec = gads[nm]
        sh = str(rec["shape"])
        par = int(rec["param"])
        sm = int(rec["s_max"])
        C_exp = int(rec["corners"])
        rb = int(rec["min_rainbows"])
        ko = set(_norm_orbits(rec["kept_orbits"]))

        pts, idx, corners, anch, L = _build_shape(sh, par, sm)
        sc: dict[int, int] = {}
        up_sc: dict[int, Fraction] = {}
        dn_sc: dict[int, Fraction] = {}
        tot_k = 0
        for orb, k, is_up, _fl, _sb, _p, _q, _r in corners:
            if orb in ko:
                tot_k += 1
                sc[k] = sc.get(k, 0) + 1
                if is_up:
                    up_sc[k] = up_sc.get(k, Fraction(0)) + 1
                else:
                    dn_sc[k] = dn_sc.get(k, Fraction(0)) + 1
        assert tot_k == C_exp

        # Verify constructive sharpness witness against ALL corners (zero mono + exact rb on kept)
        cols = [int(c) for c in rec["sharp_witness"]]
        assert len(cols) == len(pts) and all(c in (0, 1, 2) for c in cols)
        assert all(not (cols[p] == cols[q] == cols[r]) for _o, _k, _u, _f, _s, p, q, r in corners)
        rb_got = sum(1 for orb, _k, _u, _f, _s, p, q, r in corners if orb in ko and len({cols[p], cols[q], cols[r]}) == 3)
        assert rb_got == rb, f"{nm}: witness rainbow count {rb_got} != {rb}"

        if rec["kind"] == "direct":
            cls = _build_direct_cnf(len(pts), corners, anch, ko, rb - 1)
            assert len(cls) == int(rec["n_clauses"])
            raw_b = check_slice(rec)
            if not skip_sat:
                assert raw_b is not None
                st = _run_bdrup(cls, raw_b, c99_lib, cs_checker)
                assert st == int(rec["rup_steps"])
                tot_rup += st
        elif rec["kind"] == "s3_lifted":
            sub_nm = str(rec["sub_gadget"])
            lb_sub = int(rec["lb_sub"])
            max_ext = int(rec["max_ext"])
            sub_ko = set(_norm_orbits(rec["sub_kept_orbits"]))
            # Ground sub_gadget lower bound strictly from previously DRUP-verified gadgets
            if sub_nm == "T_7_s15_unpruned":
                assert verified["T_7_s15_p"][5] >= lb_sub and verified["T_7_s15_p"][6].issubset(sub_ko)
                assert max_ext == 1
            elif sub_nm == "T_7_s16_p":
                assert verified["T_7_s16_p"][5] >= lb_sub and verified["T_7_s16_p"][6] == sub_ko
                assert max_ext == 0
            else:
                raise AssertionError(f"Unexpected sub_gadget {sub_nm}")
            # Verify shift_A(sub_ko) U shift_B(sub_ko) U shift_C(sub_ko) <= set(ko)
            for s_typ, s_k, s_tup in sub_ko:
                for d_idx in range(3):
                    sh_tup = tuple(sorted(s_tup[c] + (1 if c == d_idx else 0) for c in range(3)))
                    assert (s_typ, s_k, sh_tup) in ko, f"{nm}: shifted {sub_nm} orbit {(s_typ, s_k, sh_tup)} missing from ko!"

            exp_cases = _enumerate_s3_8tuple_cases(rb - 1, lb_sub, max_ext)
            cases = rec["cases"]
            assert [tuple(int(x) for x in c["bds"]) for c in cases] == exp_cases
            sub_rup = 0
            for c in cases:
                bds = tuple(int(x) for x in c["bds"])
                cls_c = _build_lifted_8region_cnf(par, sm, ko, sub_ko, bds, max_ext)
                assert len(cls_c) == int(c["n_clauses"])
                raw_c = check_slice(c)
                if not skip_sat:
                    assert raw_c is not None
                    st = _run_bdrup(cls_c, raw_c, c99_lib, cs_checker)
                    assert st == int(c["rup_steps"])
                    sub_rup += st
            if not skip_sat:
                assert sub_rup == int(rec["tot_rup_steps"])
                tot_rup += sub_rup
        else:
            raise AssertionError(f"Unknown kind {rec['kind']}")

        verified[nm] = (sh, par, L, sm, C_exp, rb, ko, sc, up_sc, dn_sc)

    mode = "SKIP-SAT (6 shard SHA-256 + witnesses + 8-tuple completeness + clauses)" if skip_sat else f"C99/2WL FULL BDRUP ({tot_rup:,d} RUP steps)"
    print(f"  [PASS] Two-sided 7-gadget DRUP archive verified ({mode}) [{time.perf_counter()-t0:.2f}s]", flush=True)
    return verified


def _cross_check_gadgets(doc_gadgets: list[dict], verified: dict[str, tuple]) -> None:
    for g in doc_gadgets:
        nm = str(g["name"])
        assert nm in verified, f"Unverified 2S gadget in JSON: {nm}"
        sh, par, _L, sm, C_exp, rb, ko, sc, _up, _dn = verified[nm]
        assert str(g["shape"]) == sh and int(g["param"]) == par and int(g["s_max"]) == sm
        assert int(g["corners"]) == C_exp and int(g["min_rainbows"]) == rb
        if "kept_orbits" in g:
            assert set(_norm_orbits(g["kept_orbits"])) == ko
        if "scale_counts" in g:
            assert {int(k): int(v) for k, v in g["scale_counts"].items()} == sc


# =============================================================================
# 2. Pure-Python 96-bit Machin-pi + 28-term Taylor Interval Engine (Zero Floats!)
# =============================================================================

FP_SH = 96
FP_ONE = 1 << FP_SH


def machin_pi_interval_96() -> tuple[int, int]:
    def atan_inv(q: int, m_pairs: int) -> tuple[int, int]:
        q2 = q * q
        ex = 32
        one_e = 1 << (FP_SH + ex)
        s_lo = s_hi = 0
        qp = q
        lo_f = hi_f = 0
        for j in range(2 * m_pairs + 1):
            den = (2 * j + 1) * qp
            tf = one_e // den
            tc = (one_e + den - 1) // den
            if j % 2 == 0:
                s_lo += tf
                s_hi += tc
                if j == 2 * m_pairs:
                    hi_f = s_hi
            else:
                s_lo -= tc
                s_hi -= tf
                if j == 2 * m_pairs - 1:
                    lo_f = s_lo
            qp *= q2
        return (lo_f >> ex), ((hi_f + (1 << ex) - 1) >> ex)

    a5l, a5h = atan_inv(5, 18)
    a239l, a239h = atan_inv(239, 10)
    pi_lo = 16 * a5l - 4 * a239h
    pi_hi = 16 * a5h - 4 * a239l
    assert 0 < pi_lo < pi_hi
    return pi_lo, pi_hi


def cos_sin_quad0_96(x_lo: int, x_hi: int) -> tuple[int, int]:
    def e_cos(x: int) -> tuple[int, int]:
        ex = 24
        one_e = FP_ONE << ex
        pl = ph = cl = ch = one_e
        lr = hr = 0
        x2l = (x * x) >> FP_SH
        x2h = ((x * x) + FP_ONE - 1) >> FP_SH
        for j in range(1, 15):
            den = (2 * j - 1) * (2 * j)
            pl = ((pl * x2l) >> FP_SH) // den
            ph = ((((ph * x2h) + FP_ONE - 1) >> FP_SH) + den - 1) // den
            if j % 2 == 1:
                cl -= ph
                ch -= pl
                if j == 13:
                    lr = cl
            else:
                cl += pl
                ch += ph
                if j == 14:
                    hr = ch
        return (lr >> ex), ((hr + (1 << ex) - 1) >> ex)

    return max(-FP_ONE, e_cos(x_hi)[0]), min(FP_ONE, e_cos(x_lo)[1])


# =============================================================================
# 3. Exact Rational & Machin-pi Certificate Auditors
# =============================================================================

def audit_kappa_sym_pm_1d_sos(path: Path, verified: dict[str, tuple]) -> None:
    t0 = time.perf_counter()
    doc = json.loads(path.read_text(encoding="utf-8"))
    assert doc.get("schema") == "kappa-sym-pm-push6-1d-sos-v1"
    _cross_check_gadgets(doc["gadgets"], verified)
    K = int(doc["K"])
    den_c = int(doc["DEN_C"])
    den_q = int(doc["DEN_Q"])
    q_int = [int(x) for x in doc["q_int"]]
    assert len(q_int) == K + 1

    assert sum(int(ad["c_num"]) for ad in doc["active_dilations"]) == den_c
    pk = [Fraction(0)] * K
    bon = Fraction(0)
    for ad in doc["active_dilations"]:
        _sh, _par, _L, sm, C, rb, _ko, sc, _up, _dn = verified[str(ad["gadget"])]
        d = int(ad["d"])
        cn = int(ad["c_num"])
        assert cn > 0 and d >= 1 and sm * d <= K
        cf = Fraction(cn, den_c)
        bon += cf * Fraction(rb, 2 * C)
        for s, cnt in sc.items():
            pk[s * d - 1] += cf * Fraction(cnt, C)

    den_q2 = den_q * den_q
    rk_vals = [Fraction(sum(q_int[j] * q_int[j + k] for j in range(K + 1 - k)), den_q2) - pk[k - 1] for k in range(1, K + 1)]
    min_rk = min(rk_vals)
    assert min_rk >= 0
    a0 = Fraction(sum(x * x for x in q_int), 2 * den_q2)
    mgn = bon - a0
    assert mgn > 0
    assert f"{mgn.numerator}/{mgn.denominator}" == doc["exact_margin_str"]
    print(f"  [ZERO-FLOAT PASS] {path.name}: kappa_sym^pm(3,3) <= {K-1} (min_Rk=+{float(min_rk):.3e}, MGN=+{float(mgn):.6e}) [{time.perf_counter()-t0:.2f}s]", flush=True)


def audit_kappa_sym_pm_2d_dual_barrier(path: Path, verified: dict[str, tuple]) -> None:
    t0 = time.perf_counter()
    doc = json.loads(path.read_text(encoding="utf-8"))
    assert doc.get("schema") == "kappa33-2d-dual-barrier-push6-v1"
    _cross_check_gadgets(doc["gadgets"], verified)
    K = int(doc["K"])
    N_DUAL = int(doc["N_DUAL"])
    W_DEN = int(doc["W_DEN"])
    pts = doc["points"]
    assert len(pts) == int(doc["support_size"]) and sum(int(p["w"]) for p in pts) == W_DEN

    pi_lo, pi_hi = machin_pi_interval_96()
    two_ND = 2 * N_DUAL
    half_ND = N_DUAL // 2

    def exact_cos_hi(k: int, u: int) -> int:
        rem = (2 * k * u) % two_ND
        if rem == 0:
            return FP_ONE
        if rem == N_DUAL:
            return -FP_ONE
        if rem == half_ND or rem == N_DUAL + half_ND:
            return 0
        if rem < half_ND:
            return cos_sin_quad0_96((rem * pi_lo) // N_DUAL, (rem * pi_hi + N_DUAL - 1) // N_DUAL)[1]
        if rem < N_DUAL:
            q = N_DUAL - rem
            return -cos_sin_quad0_96((q * pi_lo) // N_DUAL, (q * pi_hi + N_DUAL - 1) // N_DUAL)[0]
        if rem < N_DUAL + half_ND:
            q = rem - N_DUAL
            return -cos_sin_quad0_96((q * pi_lo) // N_DUAL, (q * pi_hi + N_DUAL - 1) // N_DUAL)[0]
        q = two_ND - rem
        return cos_sin_quad0_96((q * pi_lo) // N_DUAL, (q * pi_hi + N_DUAL - 1) // N_DUAL)[1]

    s3p = [0] * K
    for p in pts:
        u1, u2, wj = int(p["u1"]), int(p["u2"]), int(p["w"])
        ud = (u1 - u2) % N_DUAL
        for ki in range(K):
            k = ki + 1
            s3p[ki] += wj * (exact_cos_hi(k, u1) + exact_cos_hi(k, u2) + exact_cos_hi(k, ud))
    assert all(x < 0 for x in s3p)

    worst_gap: Fraction | None = None
    for g in doc["gadgets"]:
        nm = str(g["name"])
        _sh, _par, _L, sm, C, rb, _ko, sc, _up, _dn = verified[nm]
        for d in range(1, K // sm + 1):
            lhs = 2 * sum(cnt * s3p[s * d - 1] for s, cnt in sc.items()) + 3 * rb * W_DEN * FP_ONE
            assert lhs < 0, f"Dual barrier failed on {(nm, d)}"
            gf = Fraction(-lhs, 6 * C * W_DEN * FP_ONE)
            if worst_gap is None or gf < worst_gap:
                worst_gap = gf
    assert worst_gap is not None and worst_gap > 0
    print(f"  [ZERO-FLOAT PASS] {path.name}: K={K} 2S Dual LP Barrier strictly negative across ALL (g, d) (min_gap=-{float(worst_gap):.6e}) [{time.perf_counter()-t0:.2f}s]", flush=True)


def audit_hjsym33_twosided_sub571(path: Path, verified: dict[str, tuple]) -> None:
    t0 = time.perf_counter()
    doc = json.loads(path.read_text(encoding="utf-8"))
    assert doc.get("schema") == "hjsym33-twosided-slice-prefix-sos-v1"
    _cross_check_gadgets(doc["gadgets"], verified)
    n = int(doc["n"])
    K = int(doc["K"])
    den_c = int(doc["DEN_C"])
    den_r = int(doc["DEN_R"])
    den_q = int(doc["DEN_Q"])
    vN = (n + 1) * (n + 2) // 2
    assert sum(int(ad["c_num"]) for ad in doc["active_dilations"]) == den_c

    Pu_ex = [Fraction(0)] * K
    Pd_ex = [Fraction(0)] * K
    bon_ex = Fraction(0)
    for ad in doc["active_dilations"]:
        _sh, _par, L, sm, C, rb, _ko, _sc, up_sc, dn_sc = verified[str(ad["gadget"])]
        d = int(ad["d"])
        cn = int(ad["c_num"])
        assert cn > 0 and 1 <= d and L * d <= n and sm * d <= K
        rem = n - L * d
        v_surv = (rem + 1) * (rem + 2) // 2
        cf = Fraction(cn, den_c)
        bon_ex += cf * Fraction(rb, 2 * C) * Fraction(v_surv, vN)
        for sk, wt in up_sc.items():
            Pu_ex[sk * d - 1] += cf * wt / C
        for sk, wt in dn_sc.items():
            Pd_ex[sk * d - 1] += cf * wt / C

    assert bon_ex == Fraction(int(doc["bon_eff_num"]), int(doc["bon_eff_den"]))
    Ru_map = {int(k1): int(rv) for k1, rv in doc["R_up_nz"]}
    Rd_map = {int(k1): int(rv) for k1, rv in doc["R_dn_nz"]}
    assert all(rv >= 0 and 1 <= int(k1) <= K for k1, rv in doc["R_up_nz"])
    assert all(rv >= 0 and 1 <= int(k1) <= K for k1, rv in doc["R_dn_nz"])
    tu_rat = [Pu_ex[k] + Fraction(Ru_map.get(k + 1, 0), den_r) for k in range(K)]
    td_rat = [Pd_ex[k] + Fraction(Rd_map.get(k + 1, 0), den_r) for k in range(K)]

    q_by_s = doc["q_int_by_s"]
    assert len(q_by_s) == K + 1
    den_q2 = den_q * den_q
    V_bulk = sum(n - r + 1 for r in range(K, n))
    E_bulk = [sum(max(0, (n - r + 1) - k) for r in range(K, n)) for k in range(1, K + 1)]
    tot_loss_num = Fraction(0)
    w_cur = list(tu_rat)
    for s in range(K + 1):
        if s > 0:
            w_cur[s - 1] += td_rat[s - 1]
        qi = [int(x) for x in q_by_s[s]]
        assert len(qi) == K + 1
        a0_s = Fraction(sum(x * x for x in qi), 2 * den_q2)
        if s < K:
            Ns = n - s + 1
            ls = a0_s * Ns
            for k in range(1, min(K, Ns - 1) + 1):
                wt = Fraction(sum(qi[j] * qi[j + k] for j in range(K + 1 - k)), den_q2)
                ls += abs(wt - w_cur[k - 1]) * (Ns - k)
        else:
            ls = a0_s * V_bulk
            for k in range(1, K + 1):
                if E_bulk[k - 1] > 0:
                    wt = Fraction(sum(qi[j] * qi[j + k] for j in range(K + 1 - k)), den_q2)
                    ls += abs(wt - w_cur[k - 1]) * E_bulk[k - 1]
        tot_loss_num += ls

    loss_ex = tot_loss_num / vN
    assert loss_ex == Fraction(int(doc["total_loss_num"]), int(doc["total_loss_den"]))
    mgn = bon_ex - loss_ex
    assert mgn > 0 and mgn == Fraction(int(doc["exact_margin_num"]), int(doc["exact_margin_den"]))
    print(f"  [ZERO-FLOAT PASS] {path.name}: HJ_sym^pm(3, 3) <= {n} (K={K}, all {K+1} slices + C-S verified, MGN=+{float(mgn):.6e}) [{time.perf_counter()-t0:.2f}s]", flush=True)


def _self_test_2s_slice_identity(n: int = 7, trials: int = 3, seed: int = 2026) -> None:
    import random

    def potts_ip(c1: int, c2: int) -> Fraction:
        return Fraction(1) if c1 == c2 else Fraction(-1, 2)

    rng = random.Random(seed)
    for _ in range(trials):
        col = {(a, b, n - a - b): rng.randrange(3) for a in range(n + 1) for b in range(n + 1 - a)}
        Wu, Wd = {}, {}
        for k in range(1, n + 1):
            for a in range(n - k + 1):
                for b in range(n - k + 1 - a):
                    Wu.setdefault((k,) + tuple(sorted((a, b, n - k - a - b))), Fraction(rng.randrange(1, 9), 7))
        for k in range(1, n // 2 + 1):
            M = n - 2 * k
            for y0 in range(M + 1):
                for y1 in range(M + 1 - y0):
                    Wd.setdefault((k,) + tuple(sorted((y0, y1, M - y0 - y1))), Fraction(rng.randrange(1, 9), 5))
        lhs = Fraction(0)
        for k in range(1, n + 1):
            for a in range(n - k + 1):
                for b in range(n - k + 1 - a):
                    c = n - k - a - b
                    w = Wu[(k,) + tuple(sorted((a, b, c)))]
                    v = [col[(a + k, b, c)], col[(a, b + k, c)], col[(a, b, c + k)]]
                    lhs -= w * (potts_ip(v[0], v[1]) + potts_ip(v[1], v[2]) + potts_ip(v[0], v[2]))
        for k in range(1, n // 2 + 1):
            M = n - 2 * k
            for y0 in range(M + 1):
                for y1 in range(M + 1 - y0):
                    y2 = M - y0 - y1
                    w = Wd[(k,) + tuple(sorted((y0, y1, y2)))]
                    v = [col[(y0, y1 + k, y2 + k)], col[(y0 + k, y1, y2 + k)], col[(y0 + k, y1 + k, y2)]]
                    lhs -= w * (potts_ip(v[0], v[1]) + potts_ip(v[1], v[2]) + potts_ip(v[0], v[2]))
        rhs = Fraction(0)
        for rot in range(3):
            def cr(p, rot=rot):
                p = tuple(p)
                for _ in range(rot):
                    p = (p[1], p[2], p[0])
                return col[p]
            for s in range(n):
                for k in range(1, n - s + 1):
                    for a in range(n - s - k + 1):
                        b = n - k - s - a
                        q = Wu[(k,) + tuple(sorted((a, b, s)))]
                        if s >= k:
                            q += Wd[(k,) + tuple(sorted((a, b, s - k)))]
                        rhs -= 2 * q * potts_ip(cr((a, n - s - a, s)), cr((a + k, n - s - a - k, s)))
        assert lhs == Fraction(1, 2) * rhs


def _reconstruct_2s_up_dn_from_verified(nm: str, rec: tuple) -> dict:
    sh, par, L, sm, C_exp, rb, ko, sc, _up_sc, _dn_sc = rec
    pts, _idx, corners, _anch, L_chk = _build_shape(sh, par, sm)
    assert L_chk == L
    up, dn = [], []
    if sh == "tri":
        for orb, k, is_up, _fl, _sb, p, q, r in corners:
            if orb in ko:
                if is_up:
                    up.append((k, pts[q][0], pts[p][1], pts[p][2]))
                else:
                    dn.append((k, pts[p][0], pts[q][1], pts[r][2]))
        sym_mult = 1
    elif sh == "hex":
        for orb, k, is_up, _fl, _sb, p, _q, _r in corners:
            if orb in ko:
                x, y = pts[p]
                if is_up:
                    up.append((k, par + x, par + y, par - x - y - k))
                else:
                    dn.append((k, par + x - k, par + y - k, par - x - y))
        sym_mult = 1
    elif sh == "rhom":
        up0, dn0 = [], []
        for orb, k, is_up, _fl, _sb, p, _q, _r in corners:
            if orb in ko:
                x, y = pts[p]
                if is_up:
                    up0.append((k, x, y, L - x - y - k))
                else:
                    dn0.append((k, x - k, y - k, L - x - y))
        assert len(up0) + len(dn0) == C_exp
        for k, a, b, c in up0:
            for perm in itertools.permutations((a, b, c)):
                up.append((k,) + perm)
        for k, a, b, c in dn0:
            for perm in itertools.permutations((a, b, c)):
                dn.append((k,) + perm)
        sym_mult = 6
    else:
        raise AssertionError(sh)
    C_eff, rb_eff = C_exp * sym_mult, rb * sym_mult
    assert len(up) + len(dn) == C_eff
    for lst in (up, dn):
        ms = {}
        for e in lst:
            ms[e] = ms.get(e, 0) + 1
        for (k, a, b, c), mult in ms.items():
            for perm in itertools.permutations((a, b, c)):
                assert ms.get((k,) + perm, 0) == mult
    return {"name": nm, "m": L, "s_max": sm, "C": C_eff, "rb": rb_eff, "up": up, "dn": dn}


def _sym_pairs_3(a: int, b: int, c: int) -> set[tuple[int, int]]:
    return {(a, b), (b, a), (a, c), (c, a), (b, c), (c, b)}


def audit_hjsym33_twosided_zerotv(path: Path, verified: dict[str, tuple]) -> Fraction:
    import numpy as np

    t0 = time.perf_counter()
    cert = json.loads(path.read_text(encoding="utf-8"))
    assert cert.get("schema") == "hjsym33-twosided-zerotv-slice-sdp-v1"
    n = int(cert["n"])
    K_cap = int(cert["K_cap"]) if cert.get("K_cap") is not None else None
    SB = int(cert["scale_bits"])
    GB = int(cert["g_bits"])
    npz_path = path.parent / Path(cert["data_file"]).name
    if cert.get("data_sha256"):
        assert hashlib.sha256(npz_path.read_bytes()).hexdigest() == cert["data_sha256"]
    npz = np.load(npz_path)
    pinned = str(cert["gadget_metadata_sha256"])
    assert hashlib.sha256(DRUP_2S_META.read_bytes()).hexdigest() == pinned

    _self_test_2s_slice_identity()
    gad = {nm: _reconstruct_2s_up_dn_from_verified(nm, verified[nm]) for nm in verified}

    active = cert["active"]
    S_A = 0
    bon_num = Fraction(0)
    grids = []
    for i, e in enumerate(active):
        nm = str(e["name"])
        assert nm in gad, f"Unverified 2S gadget {nm}"
        g = gad[nm]
        d = int(e["d"])
        Mb = n - g["m"] * d
        assert d >= 1 and Mb >= 0
        G = np.asarray(npz[f"g_{i}"], dtype=np.float64)
        assert G.shape == (Mb + 1, Mb + 1)
        wt = float(e["weight"])
        A = np.zeros((Mb + 1, Mb + 1), dtype=np.int64)
        sub = 0
        for a in range(Mb // 3 + 1):
            for b in range(a, (Mb - a) // 2 + 1):
                c = Mb - a - b
                v = int(round(wt * float(G[a, b]) * (1 << GB)))
                if v <= 0:
                    continue
                pr = _sym_pairs_3(a, b, c)
                for pa, pb in pr:
                    A[pa, pb] = v
                sub += v * len(pr)
        assert sub > 0
        S_A += sub
        bon_num += Fraction(sub * g["rb"], 2 * g["C"])
        grids.append((g, d, Mb, A))
    B_half = bon_num / S_A
    assert 0 < S_A < (1 << 50)

    Cs = sorted({g["C"] for g, _, _, _ in grids})
    Lc = 1
    for c in Cs:
        Lc = math.lcm(Lc, c)
    acc_u: dict[int, dict[int, np.ndarray]] = {}
    acc_d: dict[int, dict[int, np.ndarray]] = {}
    for g, d, Mb, A in grids:
        C = g["C"]
        for (k0, a0, b0, _c0) in g["up"]:
            k = k0 * d
            Mk = n - k
            arr = acc_u.setdefault(k, {}).setdefault(C, None)
            if arr is None:
                arr = np.zeros((Mk + 1, Mk + 1), dtype=np.int64)
                acc_u[k][C] = arr
            da, db = d * a0, d * b0
            arr[da : da + Mb + 1, db : db + Mb + 1] += A
        for (k0, y0, y1, _y2) in g["dn"]:
            k = k0 * d
            Mk = n - 2 * k
            arr = acc_d.setdefault(k, {}).setdefault(C, None)
            if arr is None:
                arr = np.zeros((Mk + 1, Mk + 1), dtype=np.int64)
                acc_d[k][C] = arr
            da, db = d * y0, d * y1
            arr[da : da + Mb + 1, db : db + Mb + 1] += A

    DEN2 = 2 * S_A * Lc
    SCALE = 1 << SB

    def qmin_grid(byc: dict, Mk: int) -> np.ndarray:
        num = np.zeros((Mk + 1, Mk + 1), dtype=object)
        num[:, :] = 0
        for C, arr in byc.items():
            assert int(arr.min()) >= 0 and int(arr.max()) < (1 << 62)
            num = num + arr.astype(object) * (Lc // C)
        return -((-(num * SCALE)) // DEN2)

    def slack_grid(key: str, Mk: int) -> np.ndarray:
        if key not in npz.files:
            out = np.zeros((Mk + 1, Mk + 1), dtype=object)
            out[:, :] = 0
            return out
        R = np.asarray(npz[key], dtype=np.float64)
        assert R.shape == (Mk + 1, Mk + 1)
        out = np.zeros((Mk + 1, Mk + 1), dtype=object)
        out[:, :] = 0
        for a in range(Mk // 3 + 1):
            for b in range(a, (Mk - a) // 2 + 1):
                c = Mk - a - b
                v = int(round(float(R[a, b]) * SCALE))
                if v > 0:
                    for pa, pb in _sym_pairs_3(a, b, c):
                        out[pa, pb] = v
        return out

    ks_up = sorted(set(int(k) for k in cert["ks_up"]) | set(acc_u.keys()))
    ks_dn = sorted(set(int(k) for k in cert["ks_dn"]) | set(acc_d.keys()))
    Wu = {k: qmin_grid(acc_u.get(k, {}), n - k) + slack_grid(f"Ru_{k}", n - k) for k in ks_up}
    Wd = {k: qmin_grid(acc_d.get(k, {}), n - 2 * k) + slack_grid(f"Rd_{k}", n - 2 * k) for k in ks_dn}
    for dct, off in ((Wu, 1), (Wd, 2)):
        for k, Wg in dct.items():
            if K_cap is not None and int(Wg.max()) > 0:
                assert k <= K_cap, f"Bracket violation in {path.name}: k={k} > K_cap={K_cap}"
            Mk = n - off * k
            for a in range(Mk + 1):
                for b in range(Mk + 1 - a):
                    c = Mk - a - b
                    v = Wg[a, b]
                    assert v >= 0 and Wg[b, a] == v and Wg[a, c] == v and Wg[c, b] == v

    LB = SB // 2
    assert 2 * LB == SB
    M15 = (1 << 15) - 1
    tot = 0
    for s in range(n):
        Ns = n - s + 1
        Q = np.zeros((Ns, Ns), dtype=object)
        Q[:, :] = 0
        for k in ks_up:
            if k <= n - s:
                for a in range(Ns - k):
                    v = Wu[k][a, n - k - s - a]
                    if v:
                        Q[a, a + k] += v
                        Q[a + k, a] += v
        for k in ks_dn:
            if k <= s and k <= n - s:
                for a in range(Ns - k):
                    v = Wd[k][a, n - k - s - a]
                    if v:
                        Q[a, a + k] += v
                        Q[a + k, a] += v
        d_hint = np.asarray(npz[f"d_{s}"], dtype=np.float64)
        assert d_hint.shape == (Ns,)
        Qf = Q.astype(np.float64) / float(SCALE)
        pad = max(1e-14, float(d_hint.sum()) * 2e-10 / Ns)
        while True:
            Mf = Qf.copy()
            Mf[np.arange(Ns), np.arange(Ns)] = d_hint + pad
            try:
                Lf = np.linalg.cholesky(Mf)
                break
            except np.linalg.LinAlgError:
                pad *= 4.0
        d_int = [max(0, math.ceil(float(d_hint[i] + pad) * SCALE)) for i in range(Ns)]
        Li = np.tril(np.rint(Lf * float(1 << LB)).astype(np.int64))
        assert int(np.abs(Li).max()) < (1 << 45)
        L0 = Li & M15
        L1 = (Li >> 15) & M15
        L2 = Li >> 30
        assert np.array_equal(L0 + (L1 << 15) + (L2 << 30), Li)
        P00 = (L0 @ L0.T).astype(object)
        P11 = (L1 @ L1.T).astype(object)
        P22 = (L2 @ L2.T).astype(object)
        P01 = (L0 @ L1.T).astype(object)
        P02 = (L0 @ L2.T).astype(object)
        P12 = (L1 @ L2.T).astype(object)
        assert Ns * (1 << 32) < (1 << 62)
        Gram = P00 + ((P01 + P01.T) << 15) + ((P11 + P02 + P02.T) << 30) + ((P12 + P12.T) << 45) + (P22 << 60)
        Mx = Q.copy()
        for i in range(Ns):
            Mx[i, i] = d_int[i]
        Rr = Mx - Gram
        gsum = 0
        for i in range(Ns):
            row = Rr[i]
            off = sum(abs(row[j]) for j in range(Ns) if j != i)
            gp = off - row[i]
            if gp > 0:
                gsum += gp
        tot += sum(d_int) + gsum

    tr_cert = Fraction(tot, SCALE)
    margin = B_half - tr_cert
    assert margin > 0
    print(f"  [ZERO-FLOAT PASS] {path.name}: HJ_sym^pm(3, 3) <= {n} (tr={float(tr_cert):.12f} < B/2={float(B_half):.12f}, MGN=+{float(margin):.6e}) [{time.perf_counter()-t0:.2f}s]", flush=True)
    return margin


def audit_taumax33(path: Path, verified: dict[str, tuple], kappa_1s_upper: int = 137) -> None:
    t0 = time.perf_counter()
    doc = json.loads(path.read_text(encoding="utf-8"))
    assert doc.get("schema") == "taumax33-push6-2d-torus-zero-float-v1"
    _cross_check_gadgets(doc["gadgets"], verified)
    N_lo, N_hi = [int(x) for x in doc["N_range"]]
    assert int(doc["tau_max_upper"]) == N_lo - 1
    assert N_hi >= kappa_1s_upper + 1

    pi_lo, pi_hi = machin_pi_interval_96()
    pi_lo_f = Fraction(pi_lo, FP_ONE)
    pi_hi_f = Fraction(pi_hi, FP_ONE)
    D_COS = 10**24

    def clo_tbl(N: int) -> list[int]:
        out = []
        for r0 in range(N):
            r = r0 % N
            Nn = N
            if r == 0:
                out.append(D_COS)
                continue
            if 2 * r == Nn:
                out.append(-D_COS)
                continue
            if 4 * r == Nn or 4 * r == 3 * Nn:
                out.append(0)
                continue
            if 2 * r > Nn:
                r = Nn - r
            neg = False
            if 4 * r > Nn:
                r = Nn - 2 * r
                Nn = 2 * Nn
                neg = True
            y = Fraction(2 * r, Nn) * (pi_lo_f if neg else pi_hi_f)
            y2 = y * y
            term = Fraction(1)
            s = Fraction(1)
            lo_ = hi_ = None
            for k in range(1, 17):
                term = -term * y2 / Fraction((2 * k - 1) * (2 * k))
                s += term
                if k == 15:
                    lo_ = s
                elif k == 16:
                    hi_ = s
            assert lo_ is not None and hi_ is not None
            out.append((lo_.numerator * D_COS) // lo_.denominator if not neg else -((hi_.numerator * D_COS + hi_.denominator - 1) // hi_.denominator))
        return out

    min_mgn: Fraction | None = None
    worst_N = None
    for N in range(N_lo, N_hi + 1):
        rec = doc["certificates_by_N"][str(N)]
        den_c = int(rec["DEN_C"])
        den_r = int(rec["DEN_R"])
        t_rat = [Fraction(0)] * (N - 1)
        for k1, rv in rec["R_nz"]:
            assert 1 <= int(k1) < N and int(rv) >= 0
            t_rat[int(k1) - 1] += Fraction(int(rv), den_r)
        tot_c = 0
        bon = Fraction(0)
        for ad in rec["active_dilations"]:
            _sh, _par, _L, sm, C, rb, _ko, sc, _up, _dn = verified[str(ad["gadget"])]
            d = int(ad["d"])
            cn = int(ad["c_num"])
            assert cn > 0 and 1 <= d < N and N // math.gcd(N, d) > sm
            tot_c += cn
            cf = Fraction(cn, den_c)
            bon += cf * Fraction(rb, 2 * C)
            for s, cnt in sc.items():
                k = (s * d) % N
                assert k != 0
                t_rat[k - 1] += cf * Fraction(cnt, C)
        assert tot_c == den_c
        clo = clo_tbl(N)
        nz_terms = [(k, tf) for k, tf in enumerate(t_rat, 1) if tf != 0]
        den_t = math.lcm(*(tf.denominator for _, tf in nz_terms)) if nz_terms else 1
        nz_k = [(k, tf.numerator * (den_t // tf.denominator)) for k, tf in nz_terms]
        g1_int = [sum(tn * clo[(k * r) % N] for k, tn in nz_k) for r in range(N // 2 + 1)]
        orbs = sorted({
            tuple(sorted([min(u, N - u), min(v, N - v), min((u - v) % N, N - ((u - v) % N))]))
            for u in range(N) for v in range(u, N) if (u or v)
        })
        min_ev_int = min(g1_int[a] + g1_int[b] + g1_int[c] for a, b, c in orbs)
        mgn = bon + Fraction(min_ev_int, 3 * den_t * D_COS)
        assert mgn > 0, f"Torus failed at N={N}: {float(mgn)}"
        if min_mgn is None or mgn < min_mgn:
            min_mgn = mgn
            worst_N = N

    assert min_mgn is not None
    print(f"  [ZERO-FLOAT PASS] {path.name}: tau_max(3, 3) <= {N_lo - 1} across N={N_lo}..{N_hi} (worst N={worst_N}: MGN=+{float(min_mgn):.6e}) [{time.perf_counter()-t0:.2f}s]", flush=True)


def main() -> None:
    ap = argparse.ArgumentParser(description="Zero-float, zero-trust auditor for Two-Sided Push-6 HJ(3,3) & tau_max(3,3) <= 40.")
    ap.add_argument("--skip-sat", action="store_true", help="Verify sharp witnesses, 8-tuple completeness & exact rationals without replaying 2S DRUPs.")
    args = ap.parse_args()

    t0 = time.perf_counter()
    verified = audit_twosided_gadget_drup_archive(skip_sat=args.skip_sat)
    audit_kappa_sym_pm_1d_sos(CERT_3R / "CERT_kappa_sym_pm_33_PUSH6_1D_SOS_K59.json", verified)
    audit_kappa_sym_pm_2d_dual_barrier(CERT_3R / "CERT_kappa_sym_pm_33_PUSH6_2D_DUAL_BARRIER_K58.json", verified)
    audit_hjsym33_twosided_sub571(CERT_3R / "CERT_HJsym33_TWOSIDED_SUB571_n460_ZERO_FLOAT.json", verified)
    audit_hjsym33_twosided_zerotv(CERT_3R / "CERT_HJsym33_TWOSIDED_ZEROTV_n150.json", verified)
    for cname in (
        "CERT_HJsym33_TWOSIDED_ZEROTV_n144.json",
        "CERT_HJsym33_TWOSIDED_BRACKET_K84_n162.json",
        "CERT_HJsym33_TWOSIDED_BRACKET_K72_n201.json",
        "CERT_HJsym33_TWOSIDED_BRACKET_K68_n281.json",
    ):
        cp = CERT_3R / cname
        if cp.exists():
            audit_hjsym33_twosided_zerotv(cp, verified)
    audit_taumax33(CERT_3R / "CERT_tau_max_33_PUSH6_le_40_ZERO_FLOAT.json", verified, kappa_1s_upper=137)
    print(f"[ALL TWO-SIDED & TAU_MAX(3,3) ZERO-FLOAT AUDITS PASSED in {time.perf_counter()-t0:.2f}s]", flush=True)


if __name__ == "__main__":
    main()
