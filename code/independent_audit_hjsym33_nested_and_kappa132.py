#!/usr/bin/env python3
"""
independent_audit_hjsym33_nested_and_kappa132.py --
  100% Standalone Zero-Float, Zero-Cholesky, Pure Python `int`/`Fraction` Auditor for:
    1. Nested-Simplex 3-Color Parity Theorem:
         - CERT_HJsym33_NESTED_n241.json        (HJ_sym(3, 3) <= 241)
         - CERT_HJsym33_PUSH7_NESTED_n229.json  (HJ_sym(3, 3) = HJ_ow(3, 3) <= 229)
    2. 1D Rational Fejer-Riesz SOS + Sharp Finite-N Brackets:
         - CERT_KAPPA33_LE_132_PUSH8_1D_SOS.json
           (kappa_all(3, 3) = kappa_sym(3, 3) <= 132; HJ_sym^[133..135] <= 1,757,357; 30,065; 15,446)

Zero shared solver code, zero floats, zero Cholesky, zero hardcoded local paths.
Pass `--verify-sat` to replay independent CaDiCaL 1.9.5 7-Venn UNSAT proofs for
T12_s5_p >= 2, T11_s6 >= 5, T11_s7 >= 5, and all 7 gadgets in PUSH8_ALL_PROVED_GADGETS.json.
"""
from __future__ import annotations

import os
for _k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_k, "1")

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import itertools
import json
import math
from pathlib import Path
import sys
import time

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates" / "hj3r_upper"

# Hardcoded SAT-proved gadget whitelist: name -> (m, s_max, mono_req, C_exp, rb_exp, dropped_frozenset)
TRUSTED_1S_PUSH8 = {
    "T12_s5_p":    (12, 5,  5, 277, 2, frozenset([(1, (0, 0, 11))])),
    "T11_s8":      (11, 8,  8, 276, 7, frozenset()),
    "T10_s8":      (10, 8,  8, 216, 5, frozenset()),
    "T11_s7":      (11, 7,  7, 266, 5, frozenset()),
    "T10_s7":      (10, 7,  7, 210, 4, frozenset()),
    "T11_s6":      (11, 6,  6, 251, 5, frozenset()),
    "T10_s6":      (10, 6,  6, 200, 3, frozenset()),
    "T11_s5_p":    (11, 5,  5, 166, 1, frozenset([
        (1, (0, 0, 10)), (2, (0, 0, 9)), (2, (0, 1, 8)), (3, (0, 0, 8)), (3, (1, 2, 5)), (3, (2, 3, 3)),
        (4, (0, 0, 7)), (4, (0, 1, 6)), (4, (0, 2, 5)), (4, (0, 3, 4)), (4, (2, 2, 3)),
        (5, (0, 0, 6)), (5, (0, 1, 5)), (5, (0, 2, 4)), (5, (2, 2, 2)),
    ])),
    "T9_s6_p":     (9,  6,  6, 145, 2, frozenset([(3, (0, 0, 6)), (3, (2, 2, 2)), (5, (1, 1, 2)), (6, (0, 0, 3))])),
    "T9_s7_p":     (9,  7,  7, 142, 2, frozenset([(1, (0, 4, 4)), (3, (0, 0, 6)), (3, (0, 1, 5)), (3, (0, 3, 3)), (6, (0, 0, 3)), (6, (1, 1, 1))])),
    "T8_s6_p":     (8,  6,  6, 106, 1, frozenset([(1, (0, 3, 4)), (2, (2, 2, 2)), (5, (0, 0, 3))])),
    "T8_pB_k134":  (8,  8,  8, 111, 1, frozenset([(1, (0, 0, 7)), (3, (0, 0, 5)), (4, (0, 0, 4))])),
    "T9_pB_k134":  (9,  8,  8, 155, 3, frozenset([(1, (0, 0, 8)), (3, (0, 0, 6)), (4, (0, 0, 5))])),
    "T10_pB_k134": (10, 8, 10, 207, 5, frozenset([(1, (0, 0, 9)), (3, (0, 0, 7)), (4, (0, 0, 6))])),
    "T8_k34":      (8,  8,  8, 114, 1, frozenset([(3, (0, 0, 5)), (4, (0, 0, 4))])),
    "T9_k34":      (9,  8,  9, 158, 3, frozenset([(3, (0, 0, 6)), (4, (0, 0, 5))])),
    "T10_k34":     (10, 8, 10, 210, 5, frozenset([(3, (0, 0, 7)), (4, (0, 0, 6))])),
    "T11_k34":     (11, 8, 11, 270, 7, frozenset([(3, (0, 0, 8)), (4, (0, 0, 7))])),
}


def build_gadget_from_spec(name: str, m: int, sm: int, C_exp: int, rb: int, drops: frozenset) -> dict:
    kept = []
    sc: dict[int, int] = {}
    for k in range(1, sm + 1):
        rem = m - k
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                c = rem - a - b
                if (k, tuple(sorted((a, b, c)))) not in drops:
                    kept.append((k, a, b, c))
                    sc[k] = sc.get(k, 0) + 1
    assert len(kept) == C_exp and len(set(kept)) == C_exp, f"{name}: got {len(kept)} != {C_exp}"
    kept_set = set(kept)
    for k, a, b, c in kept:
        assert a >= 0 and b >= 0 and c >= 0 and a + b + c == m - k and k >= 1
        for pa, pb, pc in ((a, b, c), (b, a, c), (a, c, b), (c, a, b), (b, c, a), (c, b, a)):
            assert (k, pa, pb, pc) in kept_set, f"{name}: S_3 symmetry broken at {(k, a, b, c)}"
    return {"name": name, "m": m, "s_max": sm, "rb": rb, "C": C_exp, "kept": kept, "sc": sc, "dropped": drops}


def load_all_verified_gadgets(push8_json: Path | None) -> dict[str, dict]:
    g_by_name: dict[str, dict] = {}
    for nm, (m, sm, mreq, C_exp, rb, drops) in TRUSTED_1S_PUSH8.items():
        g = build_gadget_from_spec(nm, m, sm, C_exp, rb, drops)
        g["mono_req"] = mreq
        g_by_name[nm] = g

    if push8_json is not None:
        d8 = json.loads(push8_json.read_text(encoding="utf-8"))
        for g_rec in d8.get("gadgets", []):
            nm = str(g_rec["name"])
            assert nm in g_by_name, f"Unknown Push-8 gadget: {nm}"
            exp = g_by_name[nm]
            drops = frozenset((int(k), tuple(int(x) for x in abc)) for k, abc in g_rec["dropped"])
            assert (int(g_rec["m"]), int(g_rec["s_max"]), int(g_rec["C"]), int(g_rec["rb"]), drops) == (
                exp["m"], exp["s_max"], exp["C"], exp["rb"], exp["dropped"]
            )
    return g_by_name


def _C_3par_twice_int(n: int, r: int) -> int:
    Lmax = n + 1 - 3 * r
    if Lmax < 2:
        return 0
    return sum(L - (1 if (L % 3) != 0 else 0) for L in range(2, Lmax + 1))


def _verify_3color_parity_lemma_exhaustive() -> None:
    for L in range(1, 25):
        min_sq2 = 10**9
        for n0 in range(L + 1):
            for n1 in range(L + 1 - n0):
                n2 = L - n0 - n1
                sq2 = (n0 - n1) ** 2 + (n1 - n2) ** 2 + (n2 - n0) ** 2
                if sq2 < min_sq2:
                    min_sq2 = sq2
        assert min_sq2 == (0 if (L % 3 == 0) else 2)


def audit_nested_simplex(cert_path: Path, g_by_name: dict[str, dict]) -> Fraction:
    t0 = time.perf_counter()
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    npz = np.load(cert_path.with_name(cert["weights_file"]))
    n = int(cert["n"])
    active = cert["active"]

    C_lcm = 1
    for entry in active:
        nm = str(entry["name"])
        assert nm in g_by_name, f"Unknown gadget {nm}"
        g = g_by_name[nm]
        assert g["m"] == int(entry["m"]) and g["C"] == int(entry["C"]) and g["rb"] == int(entry["rb"])
        d_g = int(entry["d"])
        assert d_g >= 1 and n - g["m"] * d_g >= 0
        C_lcm = math.lcm(C_lcm, g["C"])

    A_grids = []
    S_A = 0
    bon_num = Fraction(0)
    for idx, entry in enumerate(active):
        g = g_by_name[str(entry["name"])]
        d_g = int(entry["d"])
        Mb = n - g["m"] * d_g
        a_arr = npz[f"a_{idx}"]
        b_arr = npz[f"b_{idx}"]
        w_arr = npz[f"w_{idx}"]
        assert len(a_arr) == len(b_arr) == len(w_arr)
        A = [[0] * (Mb + 1 - a) for a in range(Mb + 1)]
        sub_sum = 0
        seen_orbs = set()
        for ii in range(len(w_arr)):
            a0 = int(a_arr[ii])
            b0 = int(b_arr[ii])
            val = int(w_arr[ii])
            c0 = Mb - a0 - b0
            assert 0 <= a0 <= b0 <= c0 and val > 0 and (a0, b0) not in seen_orbs
            seen_orbs.add((a0, b0))
            perms = {(a0, b0), (b0, a0), (a0, c0), (c0, a0), (b0, c0), (c0, b0)}
            for pa, pb in perms:
                A[pa][pb] = val
            sub_sum += val * len(perms)
        if sub_sum == 0:
            continue
        S_A += sub_sum
        bon_num += Fraction(sub_sum * g["rb"], 2 * g["C"])
        A_grids.append((g, d_g, Mb, A))

    assert S_A > 0
    B_exact = bon_num / S_A
    DEN_P = S_A * C_lcm
    P_num: dict[int, list[list[int]]] = {}
    for g, d_g, Mb, A in A_grids:
        mult_C = C_lcm // g["C"]
        nz_pts = [(a, b, A[a][b]) for a in range(Mb + 1) for b in range(Mb + 1 - a) if A[a][b] > 0]
        by_k: dict[int, list[tuple[int, int]]] = {}
        for sk, ag, bg, _ in g["kept"]:
            by_k.setdefault(sk * d_g, []).append((d_g * ag, d_g * bg))
        for kk, shifts in by_k.items():
            Mk = n - kk
            assert Mk >= 0
            Pk = P_num.get(kk)
            if Pk is None:
                Pk = [[0] * (Mk + 1 - a) for a in range(Mk + 1)]
                P_num[kk] = Pk
            for da, db in shifts:
                for a, b, aval in nz_pts:
                    Pk[a + da][b + db] += aval * mult_C

    assert sum(sum(row) for Pk in P_num.values() for row in Pk) == DEN_P
    R_max = (n - 1) // 3
    M_int = [0] * (R_max + 1)
    n_orbs_checked = 0
    for k in range(1, n + 1):
        Mk = n - k
        Pk = P_num.get(k)
        for a in range(Mk // 3 + 1):
            rem = Mk - a
            for b in range(a, rem // 2 + 1):
                c = rem - b
                n_orbs_checked += 1
                if Pk is None:
                    continue
                pv = Pk[a][b]
                assert Pk[b][a] == pv and Pk[a][c] == pv and Pk[c][a] == pv and Pk[b][c] == pv and Pk[c][b] == pv
                if pv > M_int[a]:
                    M_int[a] = pv

    L_int = [0] * (R_max + 1)
    cur_m = 0
    for r in range(R_max + 1):
        if M_int[r] > cur_m:
            cur_m = M_int[r]
        L_int[r] = cur_m
    lam_int = [L_int[0]] + [L_int[r] - L_int[r - 1] for r in range(1, R_max + 1)]
    assert all(x >= 0 for x in lam_int)

    ub_twice_num = sum(lam_int[r] * _C_3par_twice_int(n, r) for r in range(R_max + 1))
    UB_exact = Fraction(ub_twice_num, 2 * DEN_P)
    margin = B_exact - UB_exact
    assert margin > 0, f"{cert_path.name} failed: margin={float(margin)}"
    print(
        f"  [PASS NESTED n={n:3d}] {len(A_grids):3d} blocks, {n_orbs_checked:,} S_3 orbits, "
        f"B={float(B_exact):.9f} > UB={float(UB_exact):.9f} (Q mgn={float(margin):+.6e}) [{time.perf_counter()-t0:.2f}s]",
        flush=True,
    )
    return margin


def audit_kappa33_le_132_sos(cert_path: Path, g_by_name: dict[str, dict]) -> None:
    t0 = time.perf_counter()
    top = json.loads(cert_path.read_text(encoding="utf-8"))
    certs = top["certificates_by_K"]
    assert "133" in certs
    for k_str in sorted(certs.keys(), key=int):
        doc = certs[k_str]
        K = int(doc["K"])
        assert K == int(k_str)
        den_c = int(doc["DEN_C"])
        den_q = int(doc["DEN_Q"])
        q_int = [int(x) for x in doc["q_int"]]
        assert den_c > 0 and den_q > 0 and len(q_int) == K + 1
        assert sum(int(ad["c_num"]) for ad in doc["active_dilations"]) == den_c

        pk = [Fraction(0)] * K
        bon = Fraction(0)
        for ad in doc["active_dilations"]:
            nm = str(ad["gadget"])
            d = int(ad["d"])
            cn = int(ad["c_num"])
            g = g_by_name[nm]
            assert cn > 0 and d >= 1
            assert g["s_max"] * d <= g["mono_req"] * d <= K
            cf = Fraction(cn, den_c)
            bon += cf * Fraction(g["rb"], 2 * g["C"])
            for s, cnt in g["sc"].items():
                pk[s * d - 1] += cf * Fraction(cnt, g["C"])

        den_q2 = den_q * den_q
        min_rk_slack = min(
            Fraction(sum(q_int[j] * q_int[j + k] for j in range(K + 1 - k)), den_q2) - pk[k - 1]
            for k in range(1, K + 1)
        )
        assert min_rk_slack >= 0
        a0 = Fraction(sum(x * x for x in q_int), 2 * den_q2)
        mgn = bon - a0
        assert mgn > 0

        N_sharp = int(doc["HJ_sym_bracket_K_upper"])

        def fgap(Nv: int) -> Fraction:
            vN = (Nv + 1) * (Nv + 2) // 2
            lhs = Fraction(0)
            for ad in doc["active_dilations"]:
                gg = g_by_name[str(ad["gadget"])]
                rem = Nv - gg["m"] * int(ad["d"])
                if rem >= 0:
                    lhs += Fraction(int(ad["c_num"]) * gg["rb"], 2 * gg["C"] * den_c) * Fraction((rem + 1) * (rem + 2) // 2, vN)
            return lhs - a0

        assert fgap(N_sharp - 1) <= 0 and fgap(N_sharp) > 0
        print(
            f"  [PASS SOS    K={K:3d}] kappa_all(3,3) <= {K-1:3d} & HJ_sym^[{K:3d}](3,3) <= {N_sharp:9,d} | "
            f"dils={len(doc['active_dilations']):2d} | min(R-P)={float(min_rk_slack):+.2e} | asym={float(mgn):+.6e}",
            flush=True,
        )
    print(f"  Verified {cert_path.name} in {time.perf_counter()-t0:.2f}s", flush=True)


# ==============================================================================
# Optional Independent CaDiCaL 1.9.5 7-Venn SAT Replay (--verify-sat)
# ==============================================================================
def _build_Tm3_cnf(m: int, sm: int, drops: frozenset):
    cells = [(a, b, m - a - b) for a in range(m + 1) for b in range(m + 1 - a)]
    idx = {pt: i for i, pt in enumerate(cells)}
    N = len(cells)
    def v(i, c): return 3 * i + c + 1
    base_cl = []
    for i in range(N):
        base_cl.extend([[v(i, 0), v(i, 1), v(i, 2)], [-v(i, 0), -v(i, 1)], [-v(i, 0), -v(i, 2)], [-v(i, 1), -v(i, 2)]])
    kept = []
    for k in range(1, m + 1):
        rem = m - k
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                c0 = rem - a - b
                p, q, r = idx[(a + k, b, c0)], idx[(a, b + k, c0)], idx[(a, b, c0 + k)]
                for col in range(3):
                    base_cl.append([-v(p, col), -v(q, col), -v(r, col)])
                orb = (k, tuple(sorted((a, b, c0))))
                if k <= sm and orb not in drops:
                    kept.append((k, (a, b, c0), orb, p, q, r))
    top = 3 * N
    r_vars = []
    for _, _, _, p, q, r in kept:
        top += 1
        rv = top
        r_vars.append(rv)
        for c0, c1, c2 in itertools.permutations((0, 1, 2)):
            base_cl.append([-v(p, c0), -v(q, c1), -v(r, c2), rv])
    return idx, kept, base_cl, r_vars, top, v


def _venn_regions(corners, sub_kept_orbs):
    regs = {k: [] for k in ("int", "ab", "ac", "bc", "a0", "b0", "c0", "out")}
    for j, (k, (a, b, c), _, *_) in enumerate(corners):
        inA = (a >= 1) and ((k, tuple(sorted((a - 1, b, c)))) in sub_kept_orbs)
        inB = (b >= 1) and ((k, tuple(sorted((a, b - 1, c)))) in sub_kept_orbs)
        inC = (c >= 1) and ((k, tuple(sorted((a, b, c - 1)))) in sub_kept_orbs)
        if inA and inB and inC: regs["int"].append(j)
        elif inA and inB: regs["ab"].append(j)
        elif inA and inC: regs["ac"].append(j)
        elif inB and inC: regs["bc"].append(j)
        elif inA: regs["a0"].append(j)
        elif inB: regs["b0"].append(j)
        elif inC: regs["c0"].append(j)
        else: regs["out"].append(j)
    return regs


def _enumerate_s3_maximal_cases(B: int, lb_sub: int) -> list[tuple[int, ...]]:
    full = set()
    for i in range(B + 1):
        for ab in range(B + 1 - i):
            for ac in range(B + 1 - i - ab):
                for bc in range(B + 1 - i - ab - ac):
                    for a0 in range(B + 1 - i - ab - ac - bc):
                        for b0 in range(B + 1 - i - ab - ac - bc - a0):
                            for c0 in range(B + 1 - i - ab - ac - bc - a0 - b0):
                                if i + ab + ac + a0 < lb_sub: continue
                                if i + ab + bc + b0 < lb_sub: continue
                                if i + ac + bc + c0 < lb_sub: continue
                                full.add((i, ab, ac, bc, a0, b0, c0))
    max_vecs = []
    for u in sorted(full, key=lambda x: -sum(x)):
        if not any(all(u[k] <= v[k] for k in range(7)) for v in max_vecs):
            max_vecs.append(u)
    canon = set()
    for (i, ab, ac, bc, a0, b0, c0) in max_vecs:
        pm = {(0, 1): ab, (1, 0): ab, (0, 2): ac, (2, 0): ac, (1, 2): bc, (2, 1): bc}
        sm = {0: a0, 1: b0, 2: c0}
        canon.add(min(
            (i, pm[(p[0], p[1])], pm[(p[0], p[2])], pm[(p[1], p[2])], sm[p[0]], sm[p[1]], sm[p[2]])
            for p in itertools.permutations((0, 1, 2))
        ))
    return sorted(canon)


def _venn_worker(args):
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Cadical195
    m, sm, drops, sub_orbs, bds, pin_reg = args
    idx, corners, base_cl, r_vars, top, v = _build_Tm3_cnf(m, sm, drops)
    regs = _venn_regions(corners, sub_kept_orbs=sub_orbs)
    cl = list(base_cl)
    if pin_reg is not None:
        ps, qs, rs = corners[pin_reg][3:]
        cl.extend([[v(ps, 0)], [v(qs, 1)], [v(rs, 2)]])
    else:
        cl.append([v(idx[(0, 0, m)], 0)])
    names = ("int", "ab", "ac", "bc", "a0", "b0", "c0")
    for rk, bd in zip(names, bds):
        js = regs[rk]
        if bd == 0:
            for j in js:
                cl.append([-r_vars[j]])
        elif bd < len(js):
            ce = CardEnc.atmost(lits=[r_vars[j] for j in js], bound=bd, top_id=top, encoding=EncType.seqcounter)
            cl.extend(ce.clauses)
            top = max(top, ce.nv)
    for j in regs["out"]:
        cl.append([-r_vars[j]])
    with Cadical195(bootstrap_with=cl) as s:
        res = s.solve()
    return bds, res


def replay_all_non_bdrup_sat(g_by_name: dict[str, dict]) -> None:
    from pysat.solvers import Cadical195
    t0 = time.perf_counter()
    print("\n=== Standalone CaDiCaL 1.9.5 7-Venn SAT Replay for Push-6/7/8 Gadgets ===", flush=True)
    # 1. T11_s5_p >= 1 (0-rainbow SAT) -> T12_s5_p >= 2 (1 case int<=1)
    g11p = g_by_name["T11_s5_p"]
    idx11, _, bcl11, rv11, _, v11 = _build_Tm3_cnf(11, g11p["s_max"], g11p["dropped"])
    with Cadical195(bootstrap_with=bcl11 + [[v11(idx11[(0, 0, 11)], 0)]] + [[-rv] for rv in rv11]) as s:
        assert s.solve() is False
    print("  [SAT PASS] T11_s5_p >= 1 (rb>=1) verified", flush=True)

    with ProcessPoolExecutor(max_workers=12) as pool:
        for nm, prev_nm, lb_sub in [
            ("T12_s5_p", "T11_s5_p", 1),
            ("T11_s6", "T10_s6", 3),
            ("T11_s7", "T10_s7", 4),
        ]:
            g = g_by_name[nm]
            sub_orbs = {c[2] for c in g_by_name[prev_nm]["kept"]}
            cases = _enumerate_s3_maximal_cases(g["rb"] - 1, lb_sub=lb_sub)
            jobs = [(g["m"], g["s_max"], g["dropped"], sub_orbs, bds, None) for bds in cases]
            for bds, res in pool.map(_venn_worker, jobs):
                assert res is False, f"{nm} failed case {bds}"
            print(f"  [SAT PASS] {nm:12s} (m={g['m']}, C={g['C']}, rb>={g['rb']}) {len(cases)} Venn cases UNSAT", flush=True)

        # Replay all 7 Push-8 gadgets
        for base_fam in ("pB_k134", "k34"):
            g8 = g_by_name[f"T8_{base_fam}"]
            idx8, _, bcl8, rv8, _, v8 = _build_Tm3_cnf(8, g8["s_max"], g8["dropped"])
            vA, vB, vC = idx8[(8, 0, 0)], idx8[(0, 8, 0)], idx8[(0, 0, 8)]
            sym = [[v8(vA, 0)], [-v8(vB, 2)], [-v8(vC, 0)], [-v8(vB, 0), -v8(vC, 2)], [-v8(vB, 1), -v8(vC, 1)]]
            with Cadical195(bootstrap_with=bcl8 + sym + [[-rv] for rv in rv8]) as s:
                assert s.solve() is False
            print(f"  [SAT PASS] T8_{base_fam:9s} (m=8, C={g8['C']}, rb>=1) UNSAT", flush=True)
            max_m = 11 if base_fam == "k34" else 10
            for m in range(9, max_m + 1):
                g = g_by_name[f"T{m}_{base_fam}"]
                sub_orbs = {c[2] for c in g_by_name[f"T{m-1}_{base_fam}"]["kept"]}
                cases = _enumerate_s3_maximal_cases(g["rb"] - 1, lb_sub=g_by_name[f"T{m-1}_{base_fam}"]["rb"])
                jobs = [(m, g["s_max"], g["dropped"], sub_orbs, bds, None) for bds in cases]
                for bds, res in pool.map(_venn_worker, jobs):
                    assert res is False, f"T{m}_{base_fam} failed case {bds}"
                print(f"  [SAT PASS] T{m}_{base_fam:9s} (m={m}, C={g['C']}, rb>={g['rb']}) {len(cases)} Venn cases UNSAT", flush=True)

    print(f"  All CaDiCaL 1.9.5 7-Venn SAT proofs verified in {time.perf_counter()-t0:.1f}s", flush=True)


def main() -> None:
    ap = argparse.ArgumentParser(description="Zero-float Nested-Simplex HJ_sym(3,3)<=229 & kappa_all(3,3)<=132 auditor.")
    ap.add_argument("--verify-sat", action="store_true", help="Replay CaDiCaL 1.9.5 7-Venn UNSAT proofs for Push-6/7/8 gadgets.")
    args = ap.parse_args()

    t0 = time.perf_counter()
    print("=" * 96, flush=True)
    print("=== ZERO-FLOAT NESTED-SIMPLEX HJ_sym(3,3)<=229 & KAPPA_ALL(3,3)<=132 AUDIT ===", flush=True)
    print("=" * 96, flush=True)
    _verify_3color_parity_lemma_exhaustive()
    g_by_name = load_all_verified_gadgets(CERT_DIR / "PUSH8_ALL_PROVED_GADGETS.json")
    if args.verify_sat:
        replay_all_non_bdrup_sat(g_by_name)
    audit_nested_simplex(CERT_DIR / "CERT_HJsym33_NESTED_n241.json", g_by_name)
    audit_nested_simplex(CERT_DIR / "CERT_HJsym33_PUSH7_NESTED_n229.json", g_by_name)
    audit_kappa33_le_132_sos(CERT_DIR / "CERT_KAPPA33_LE_132_PUSH8_1D_SOS.json", g_by_name)
    print("=" * 96, flush=True)
    print(f"ALL (3, 3) NESTED-SIMPLEX & SOS AUDITS PASSED IN {time.perf_counter()-t0:.2f}s!", flush=True)
    print("=" * 96, flush=True)


if __name__ == "__main__":
    main()
