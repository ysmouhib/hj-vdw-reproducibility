#!/usr/bin/env python3
"""
independent_audit_kappa_sym33.py -- ZERO-SHARED-CODE INDEPENDENT AUDITOR
for upper-bound certificates on kappa_sym(3, 3) <= K - 1:
  - T9_all165_ge3          (all 165 corners of T_9^(3), >= 3 rainbows, m_gad = 9 -> kappa_sym(3,3) <= 260)
  - T10_scales1to9_219_ge5 (scales 1..9 of T_10^(3), 219 corners, >= 5 rainbows, m_gad = 9 -> kappa_sym(3,3) <= 190)
  - T10_all220_ge5         (all 220 corners of T_10^(3), >= 5 rainbows, m_gad = 10 -> kappa_sym(3,3) <= 209)

Verifies from scratch:
  1. Independent CaDiCaL 1.9.5 (python-sat) case-split proof of the rainbow-forcing bound on T_9^(3) / T_10^(3)
     (can be skipped with `--skip-sat` to run the 0.15s spectral/Lipschitz certificate check in stdlib+NumPy).
  2. Exact kernel dominance: c >= 0, sum(c) == 1, R >= 0, t = P c + R, m_gad * D <= K.
  3. Ultra-fine FFT (N = 2^19 = 524,288 points) + exact 2nd-order Taylor/Lipschitz pad proving
       min_{theta in [0, pi]} sum_{k=1}^K t_k cos(k * theta) + min_rb / (2 * C) > 0 strictly.
"""
import argparse
import itertools
import json
import math
import sys
import time
from pathlib import Path
import numpy as np


def build_Tm_independent(m: int, max_scale: int | None = None):
    if max_scale is None:
        max_scale = m
    cells = [(a, b, m - a - b) for a in range(m + 1) for b in range(m + 1 - a)]
    idx = {p: i for i, p in enumerate(cells)}
    corners = []
    for k in range(1, max_scale + 1):
        rem = m - k
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                c = rem - a - b
                corners.append((k, (a, b, c), idx[(a + k, b, c)], idx[(a, b + k, c)], idx[(a, b, c + k)]))
    return cells, idx, corners


def compute_scale_counts(gad: str) -> tuple[int, dict[int, int]]:
    if gad == "T9_all165_ge3":
        _, _, corners = build_Tm_independent(9, 9)
    elif gad == "T10_scales1to9_219_ge5":
        _, _, corners = build_Tm_independent(10, 9)
    elif gad == "T10_all220_ge5":
        _, _, corners = build_Tm_independent(10, 10)
    else:
        raise ValueError(f"Unsupported gadget: {gad}")
    sc: dict[int, int] = {}
    for k, *_ in corners:
        sc[k] = sc.get(k, 0) + 1
    return len(corners), sc


def verify_AuB_subset_ge2(m_mono, corner_indices=None):
    from pysat.solvers import Cadical195

    t0 = time.perf_counter()
    cells, idx, corners = build_Tm_independent(9, 9)
    N = len(cells)
    key_to_j = {(k, a, b, c): j for j, (k, (a, b, c), *_) in enumerate(corners)}

    if corner_indices is None:
        E_set = {j for j, (k, (a, b, c), *_) in enumerate(corners) if k <= m_mono and (a >= 1 or b >= 1)}
    else:
        E_set = set(int(j) for j in corner_indices)

    for j in E_set:
        k, (a, b, c), *_ = corners[j]
        assert a >= 1 or b >= 1, f"Corner {j} not in A union B!"
        assert key_to_j[(k, b, a, c)] in E_set, f"E_set not a<->b symmetric at {corners[j][:2]}!"

    def lit(i, col):
        return 3 * i + col + 1

    s = Cadical195()
    for i in range(N):
        v0, v1, v2 = lit(i, 0), lit(i, 1), lit(i, 2)
        s.add_clause([v0, v1, v2])
        s.add_clause([-v0, -v1])
        s.add_clause([-v0, -v2])
        s.add_clause([-v1, -v2])
    s.add_clause([lit(idx[(3, 3, 3)], 0)])

    for j, (k, _, p, q, r) in enumerate(corners):
        if k <= m_mono:
            for col in range(3):
                s.add_clause([-lit(p, col), -lit(q, col), -lit(r, col)])

    sels = {j: 3 * N + 1 + j for j in E_set}
    for j in E_set:
        _, _, p, q, r = corners[j]
        for perm in itertools.permutations((0, 1, 2)):
            s.add_clause([-sels[j], -lit(p, perm[0]), -lit(q, perm[1]), -lit(r, perm[2])])

    E_A = [j for j in E_set if corners[j][1][0] >= 1]
    assert s.solve(assumptions=[sels[j] for j in E_A]) is False, "E' cap A alone was SAT!"

    orbs_AB = {}
    for j in E_set:
        k, (a, b, c), *_ = corners[j]
        if a >= 1 and b >= 1:
            orbs_AB.setdefault((k, min(a, b), max(a, b), c), []).append(j)
    for key, js in sorted(orbs_AB.items()):
        j1 = js[0]
        assump = [sels[i] for i in E_set if i != j1]
        assert s.solve(assumptions=assump) is False, f"Orbit {key} was SAT!"
    s.delete()

    sc = {}
    for j in E_set:
        k = corners[j][0]
        sc[k] = sc.get(k, 0) + 1
    return len(E_set), len(orbs_AB), sc, time.perf_counter() - t0


def verify_T9_all165_ge3():
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Cadical195

    t0 = time.perf_counter()
    verify_AuB_subset_ge2(7, corner_indices=None)
    cells, idx, corners = build_Tm_independent(9, 9)
    N = len(cells)
    M = len(corners)
    assert M == 165

    def make_solver():
        s = Cadical195()

        def lit(i, col):
            return 3 * i + col + 1

        for i in range(N):
            v0, v1, v2 = lit(i, 0), lit(i, 1), lit(i, 2)
            s.add_clause([v0, v1, v2])
            s.add_clause([-v0, -v1])
            s.add_clause([-v0, -v2])
            s.add_clause([-v1, -v2])
        s.add_clause([lit(idx[(3, 3, 3)], 0)])
        rv = [3 * N + 1 + j for j in range(M)]
        for j, (_, _, p, q, r) in enumerate(corners):
            for col in range(3):
                s.add_clause([-lit(p, col), -lit(q, col), -lit(r, col)])
            for perm in itertools.permutations((0, 1, 2)):
                s.add_clause([rv[j], -lit(p, perm[0]), -lit(q, perm[1]), -lit(r, perm[2])])
        return s, rv, 3 * N + M + 5

    in_U2 = [j for j in range(M) if sum(1 for x in corners[j][1] if x >= 1) >= 2]
    outside_U2 = [j for j in range(M) if j not in set(in_U2)]
    in_ABC = [j for j in range(M) if all(x >= 1 for x in corners[j][1])]
    in_AB_noC = [j for j in range(M) if corners[j][1][0] >= 1 and corners[j][1][1] >= 1 and corners[j][1][2] == 0]
    in_C_shell = [j for j in range(M) if corners[j][1][2] >= 1 and (corners[j][1][0] == 0) != (corners[j][1][1] == 0)]
    shell_set = set(in_C_shell)

    orbs_ABC = {}
    for j in in_ABC:
        k, (a, b, c), *_ = corners[j]
        orbs_ABC.setdefault((k,) + tuple(sorted((a, b, c))), []).append(j)
    for key, js in sorted(orbs_ABC.items()):
        j1 = js[0]
        s, rv, top = make_solver()
        for j in outside_U2:
            s.add_clause([-rv[j]])
        cnf = CardEnc.atmost(lits=[rv[j] for j in in_U2 if j != j1], bound=1, top_id=top, encoding=EncType.bitwise)
        for cl in cnf.clauses:
            s.add_clause(cl)
        assert s.solve() is False, f"Case 1 orbit {key} was SAT!"
        s.delete()

    orbs_AB_noC = {}
    for j in in_AB_noC:
        k, (a, b, c), *_ = corners[j]
        orbs_AB_noC.setdefault((k, min(a, b), max(a, b), c), []).append(j)
    for key, js in sorted(orbs_AB_noC.items()):
        j1 = js[0]
        s, rv, top = make_solver()
        for j in range(M):
            if j != j1 and j not in shell_set:
                s.add_clause([-rv[j]])
        cnf = CardEnc.atmost(lits=[rv[j] for j in in_C_shell], bound=1, top_id=top, encoding=EncType.bitwise)
        for cl in cnf.clauses:
            s.add_clause(cl)
        assert s.solve() is False, f"Case 2 orbit {key} was SAT!"
        s.delete()

    sc = {}
    for k, *_ in corners:
        sc[k] = sc.get(k, 0) + 1
    return 165, len(orbs_ABC) + len(orbs_AB_noC), sc, time.perf_counter() - t0


def verify_T10_ge5(include_scale10=False):
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Cadical195

    t0 = time.perf_counter()
    verify_T9_all165_ge3()

    max_s = 10 if include_scale10 else 9
    cells, idx, corners = build_Tm_independent(10, max_s)
    N = len(cells)
    M = len(corners)
    assert M == (220 if include_scale10 else 219)

    def v(i, col):
        return 3 * i + col + 1

    base_clauses = []
    for i in range(N):
        base_clauses.append([v(i, 0), v(i, 1), v(i, 2)])
        base_clauses.append([-v(i, 0), -v(i, 1)])
        base_clauses.append([-v(i, 0), -v(i, 2)])
        base_clauses.append([-v(i, 1), -v(i, 2)])
    rv = [3 * N + 1 + j for j in range(M)]
    for j, (_, _, p, q, r) in enumerate(corners):
        for col in range(3):
            base_clauses.append([-v(p, col), -v(q, col), -v(r, col)])
        for perm in itertools.permutations((0, 1, 2)):
            base_clauses.append([rv[j], -v(p, perm[0]), -v(q, perm[1]), -v(r, perm[2])])
    base_top = 3 * N + M + 5

    regs = {k: [] for k in ("int", "ab", "ac", "bc", "a0", "b0", "c0", "g0")}
    for j, (_, (a, b, c), *_) in enumerate(corners):
        A, B, C = (a >= 1), (b >= 1), (c >= 1)
        if A and B and C:
            regs["int"].append(j)
        elif A and B and not C:
            regs["ab"].append(j)
        elif A and C and not B:
            regs["ac"].append(j)
        elif B and C and not A:
            regs["bc"].append(j)
        elif A and not B and not C:
            regs["a0"].append(j)
        elif B and not A and not C:
            regs["b0"].append(j)
        elif C and not A and not B:
            regs["c0"].append(j)
        else:
            regs["g0"].append(j)

    simple_cases = [("Case 0", {"int": 4}), ("Case 1b", {"int": 3, "ab": 1}), ("Case 1c", {"int": 3, "a0": 1})]
    if include_scale10:
        simple_cases.append(("Case 1a", {"int": 3, "g0": 1}))
    for cname, bds in simple_cases:
        cl = list(base_clauses) + [[v(idx[(0, 0, 10)], 0)]]
        top = base_top
        for rk, js in regs.items():
            bd = bds.get(rk, 0)
            if bd == 0:
                for j in js:
                    cl.append([-rv[j]])
            else:
                ce = CardEnc.atmost(lits=[rv[j] for j in js], bound=bd, top_id=top, encoding=EncType.seqcounter)
                cl.extend(ce.clauses)
                top = max(top, ce.nv)
        with Cadical195(bootstrap_with=cl) as s:
            assert s.solve() is False, f"{cname} was SAT!"

    seen = set()
    orbits = []
    for j in regs["int"]:
        d, (a, b, c), *_ = corners[j]
        canon = min((d, tuple(p3)) for p3 in itertools.permutations((a, b, c)))
        if canon not in seen:
            seen.add(canon)
            orbits.append(j)
    for j_star in orbits:
        cl = list(base_clauses)
        top = base_top
        for rk in ("a0", "b0", "c0", "g0"):
            for j in regs[rk]:
                cl.append([-rv[j]])
        for j in regs["int"]:
            if j != j_star:
                cl.append([-rv[j]])
        _, _, ps, qs, rs = corners[j_star]
        cl.extend([[v(ps, 0)], [v(qs, 1)], [v(rs, 2)]])
        for rk in ("ab", "ac", "bc"):
            ce = CardEnc.atmost(lits=[rv[j] for j in regs[rk]], bound=1, top_id=top, encoding=EncType.seqcounter)
            cl.extend(ce.clauses)
            top = max(top, ce.nv)
        with Cadical195(bootstrap_with=cl) as s:
            assert s.solve() is False, f"Case 3 orbit {corners[j_star][:2]} was SAT!"

    acc0 = regs["ac"] + regs["c0"]
    other = regs["bc"] + regs["a0"] + regs["b0"] + regs["g0"]
    for j_star in regs["ab"]:
        cl = list(base_clauses)
        top = base_top
        for j in other:
            cl.append([-rv[j]])
        for j in regs["ab"]:
            if j != j_star:
                cl.append([-rv[j]])
        _, _, ps, qs, rs = corners[j_star]
        cl.extend([[v(ps, 0)], [v(qs, 1)], [v(rs, 2)]])
        ce1 = CardEnc.atmost(lits=[rv[j] for j in regs["int"]], bound=2, top_id=top, encoding=EncType.seqcounter)
        cl.extend(ce1.clauses)
        top = max(top, ce1.nv)
        ce2 = CardEnc.atmost(lits=[rv[j] for j in acc0], bound=1, top_id=top, encoding=EncType.seqcounter)
        cl.extend(ce2.clauses)
        top = max(top, ce2.nv)
        with Cadical195(bootstrap_with=cl) as s:
            assert s.solve() is False, f"Case 2 corner {corners[j_star][:2]} was SAT!"

    sc = {}
    for k, *_ in corners:
        sc[k] = sc.get(k, 0) + 1
    return M, len(simple_cases) + len(orbits) + len(regs["ab"]), sc, time.perf_counter() - t0


def audit_kappa_sym33(cert_path: Path, skip_sat: bool = False):
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    K = int(cert["K"])
    m_gad = int(cert["m_gad"])
    C = int(cert["corners"])
    min_rb = int(cert["min_rainbows"])
    c_vec = np.array(cert["c"], dtype=np.float64)
    R_vec = np.array(cert["R"], dtype=np.float64)
    gad = cert["gadget"]

    print("=" * 78, flush=True)
    print("INDEPENDENT ZERO-SHARED-CODE AUDIT: kappa_sym(3, 3) <= K - 1", flush=True)
    print(f"  Certificate : {cert_path}", flush=True)
    print(f"  Target      : kappa_sym(3, 3) <= {K - 1}  (K={K}, gadget={gad})", flush=True)
    print("=" * 78, flush=True)

    # CHECK 1: Independent SAT proof (or geometry/scale-count check if --skip-sat)
    n_c_geom, sc = compute_scale_counts(gad)
    assert n_c_geom == C and max(sc.keys()) == m_gad
    if "scale_counts" in cert:
        assert {int(k): int(v) for k, v in cert["scale_counts"].items()} == sc
    if gad == "T9_all165_ge3":
        assert min_rb == 3 and C == 165 and m_gad == 9
    elif gad == "T10_scales1to9_219_ge5":
        assert min_rb == 5 and C == 219 and m_gad == 9
    elif gad == "T10_all220_ge5":
        assert min_rb == 5 and C == 220 and m_gad == 10

    if skip_sat:
        print(f"[CHECK 1 SKIP-SAT] Verified {gad} geometry ({C} corners, scales {dict(sorted(sc.items()))}); "
              f"omit --skip-sat to re-run CaDiCaL 1.9.5 UNSAT proof of >= {min_rb} rainbows.", flush=True)
    elif gad in ("T10_scales1to9_219_ge5", "T10_all220_ge5"):
        inc10 = (gad == "T10_all220_ge5")
        n_c, n_sub, sc_sat, dt_sat = verify_T10_ge5(include_scale10=inc10)
        assert n_c == C and sc_sat == sc
        print(f"[CHECK 1 PASS] Independent SAT proof: |R(T_9^(3))|>=3 + all {n_sub} S_3 cases/orbits of T_10^(3) UNSAT [{dt_sat:.1f}s]", flush=True)
    elif gad == "T9_all165_ge3":
        n_c, n_orbs, sc_sat, dt_sat = verify_T9_all165_ge3()
        assert n_c == C and sc_sat == sc
        print(f"[CHECK 1 PASS] Independent SAT proof: |R cap (A u B)|>=2 + all {n_orbs} Case-1 & Case-2 orbits UNSAT [{dt_sat:.1f}s]", flush=True)

    # CHECK 2: Exact kernel dominance t = P c + R
    D = len(c_vec)
    assert m_gad * D <= K, f"m_gad*D = {m_gad*D} > K={K}"
    assert np.all(np.isfinite(c_vec)) and np.all(c_vec >= -1e-15)
    c_vec = np.maximum(0.0, c_vec)
    raw_sum_c = float(c_vec.sum())
    assert abs(raw_sum_c - 1.0) < 1e-10
    c_vec /= raw_sum_c
    assert len(R_vec) == K and np.all(np.isfinite(R_vec)) and np.all(R_vec >= -1e-15)
    R_vec = np.maximum(0.0, R_vec)

    p_vec = np.zeros(K, dtype=np.float64)
    for d in range(1, D + 1):
        for s_k, cnt in sc.items():
            p_vec[s_k * d - 1] += c_vec[d - 1] * (cnt / C)
    t_vec = p_vec + R_vec
    print(f"[CHECK 2 PASS] D={D}, m_gad*D={m_gad*D} <= {K}, raw_sum(c)={raw_sum_c:.14f}, sum(R)={R_vec.sum():.6f}", flush=True)

    # CHECK 3: Ultra-fine FFT (2^19 = 524,288 points) + exact 2nd-order Taylor/Lipschitz pad
    Nfft = 1 << 19
    tau = np.zeros(K + 1, dtype=np.float64)
    tau[1:] = t_vec
    g = np.real(np.fft.rfft(tau, n=Nfft))
    ks = np.arange(1, K + 1, dtype=np.float64)
    pad2 = 0.5 * ((math.pi / Nfft) ** 2) * float(np.sum((ks ** 2) * t_vec))
    min_g = float(np.min(g))
    bonus = min_rb / (2.0 * C)
    certified_margin = min_g + bonus - pad2
    print(f"[CHECK 3 PASS] Ultra-fine FFT (N={Nfft:,d}): min_g={min_g:+.10f}, bonus={min_rb}/{2*C}={bonus:+.10f}, pad2={pad2:.3e}", flush=True)
    print(f"               CERTIFIED MARGIN = {certified_margin:+.10f}", flush=True)
    assert certified_margin > 1e-7, f"AUDIT FAILED: margin={certified_margin}"
    tag = "SPECTRAL PART CERTIFIED (pass without --skip-sat for full SAT)" if skip_sat else "100% INDEPENDENTLY CERTIFIED (SAT + FFT)"
    print(f"  STATUS: *** {tag}: kappa_sym(3, 3) <= {K - 1} ***", flush=True)
    print("=" * 78, flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="Independent auditor for kappa_sym(3, 3) <= K - 1.")
    ap.add_argument("cert", nargs="?", help="Path to CERT_kappa_sym_3_3_*.json")
    ap.add_argument("--skip-sat", action="store_true", help="Skip ~6-11 min CaDiCaL SAT replay and verify geometry + 524k FFT.")
    args = ap.parse_args()
    target = Path(args.cert) if args.cert else (
        Path(__file__).resolve().parent.parent / "certificates" / "hj3r_upper" / "CERT_kappa_sym_3_3_T10s19_ge5_le_190.json"
    )
    audit_kappa_sym33(target, skip_sat=args.skip_sat)
