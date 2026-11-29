#!/usr/bin/env python3
"""
solve_kappa_sym33_weighted_sos.py --
  Unconditional S_3-Case-Split SAT + Exact Rational Fejer-Riesz SOS Certifier
  for kappa_sym(3, 3) <= 175 (via T_10^(3)|_{1..8}: 216 corners, >= 5 rainbows).

Method:
  1. Partition-free geometric reduction on T_9^(3)|_{1..8} (33 UNSAT subcases):
       - Lemma A (verify_AuB_subset_ge2(7)): |R_{<=7}(T_9^(3)) cap (A u B)| >= 2.
       - By S_3 symmetry and T9_C_nonempty (forbid<=8, no rainbow in C -> UNSAT),
         any 3-coloring of T_9^(3) with 0 monochromatic corners of scale <= 8 has
         |R_{<=8}(T_9^(3))| >= 3 (all 33 orbit subcases unconditionally UNSAT).
  2. Embedding T_A, T_B, T_C ~= T_9^(3) inside T_10^(3)|_{1..8} (216 corners, all
     with a+b+c >= 2) forces |R_{<=8} cap A|, |R_{<=8} cap B|, |R_{<=8} cap C| >= 3.
     Exhausting the 15 feasible region-count patterns for |R_{<=8}| <= 4 modulo S_3
     gives 62 subcases (Case 0, 1b, 1c, 20 Case-3 interior orbits, 39 Case-2 ab corners),
     ALL 62 proved unconditionally UNSAT in ~90s across 8 workers.
  3. 1D Fourier Cutting-Plane LP on K=176 (D=22, 8*22=176 <= 176; bonus = 5/(2*216) = 5/432)
     + spectral factorization + rational rounding into exact Fraction arrays (den = 10^9),
     emitting certificates/hj3r_upper/CERT_kappa_sym_3_3_T10s18_exact_sos_le_175.json.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
OUT_CERT_DIR = ROOT / "certificates" / "hj3r_upper"
PY_SYS = "python"

_WORKER_SCRIPT = r"""
import json, sys, time
from pysat.solvers import Cadical195
jobs = json.loads(sys.stdin.read())
out = []
for tag, cl in jobs:
    t0 = time.perf_counter()
    with Cadical195(bootstrap_with=cl) as s:
        res = s.solve()
    out.append([tag, res, round(time.perf_counter() - t0, 3)])
    if res is not False:
        break
print(json.dumps(out), flush=True)
"""


def build_Tm3(m: int, max_scale: int):
    cells = [(a, b, m - a - b) for a in range(m + 1) for b in range(m + 1 - a)]
    idx = {v: i for i, v in enumerate(cells)}
    corners = []
    for k in range(1, max_scale + 1):
        rem = m - k
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                c = rem - a - b
                corners.append(
                    (k, (a, b, c), idx[(a + k, b, c)], idx[(a, b + k, c)], idx[(a, b, c + k)])
                )
    return cells, idx, corners


def verify_case_cover_math() -> None:
    """Exhaustively check that every 7-tuple (ni,nab,nac,nbc,na0,nb0,nc0) with sum<=4, nA,nB,nC>=3 is S_3-covered."""
    for t in itertools.product(range(5), repeat=7):
        if sum(t) > 4:
            continue
        ni, nab, nac, nbc, na0, nb0, nc0 = t
        nA = ni + nab + nac + na0
        nB = ni + nab + nbc + nb0
        nC = ni + nac + nbc + nc0
        if not (nA >= 3 and nB >= 3 and nC >= 3):
            continue
        ok = False
        for perm in itertools.permutations((0, 1, 2)):
            def p2(u, v):
                s = {perm[u], perm[v]}
                return nab if s == {0, 1} else (nac if s == {0, 2} else nbc)

            ab, ac, bc = p2(0, 1), p2(0, 2), p2(1, 2)
            a0, b0, c0 = [na0, nb0, nc0][perm[0]], [na0, nb0, nc0][perm[1]], [na0, nb0, nc0][perm[2]]
            if ni <= 4 and ab + ac + bc + a0 + b0 + c0 == 0:
                ok = True
            elif ni <= 3 and ab <= 1 and ac + bc + a0 + b0 + c0 == 0:
                ok = True
            elif ni <= 3 and a0 <= 1 and ab + ac + bc + b0 + c0 == 0:
                ok = True
            elif ni == 1 and ab <= 1 and ac <= 1 and bc <= 1 and a0 + b0 + c0 == 0:
                ok = True
            elif ab == 1 and ni <= 2 and ac + c0 <= 1 and bc + a0 + b0 == 0:
                ok = True
            if ok:
                break
        assert ok, f"Uncovered region tuple {t}"


def run_sat_jobs_parallel(jobs: list[tuple[str, list[list[int]]]], nw: int = 8) -> float:
    """Dispatch SAT jobs across `nw` independent Python/Cadical195 worker processes concurrently."""
    # Sort longest first heuristic: keep deterministic round-robin slicing after writing all stdins first
    buckets = [jobs[i::nw] for i in range(nw) if jobs[i::nw]]
    procs = []
    for b in buckets:
        p = subprocess.Popen(
            [PY_SYS, "-c", _WORKER_SCRIPT],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        assert p.stdin is not None
        p.stdin.write(json.dumps(b))
        p.stdin.close()
        procs.append(p)

    max_dt = 0.0
    for p in procs:
        assert p.stdout is not None and p.stderr is not None
        out = p.stdout.read()
        err = p.stderr.read()
        rc = p.wait()
        if rc != 0:
            raise RuntimeError(f"SAT worker failed (rc={rc}): {err}")
        for tag, res, dt in json.loads(out.strip().splitlines()[-1]):
            max_dt = max(max_dt, float(dt))
            if res is not False:
                raise AssertionError(f"SAT subcase {tag} returned {res} (expected UNSAT)")
    return max_dt


def sat_worker_main(max_scale: int, forbid_scale: int, nw: int) -> None:
    """Self-contained pysat worker proving |R(T_9)|>=3, |R(T_10)|>=5, and constructing a valid witness."""
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Cadical195

    verify_case_cover_math()
    t0 = time.perf_counter()

    # Step 1: Lemma A on T_9^(3): |R_{<=7}(T_9^(3)) cap (A u B)| >= 2 (forbid<=7)
    cells9, idx9, corners9_all = build_Tm3(9, 9)
    N9 = len(cells9)

    def l9(i, col):
        return 3 * i + col + 1

    E_set = [j for j, (k, (a, b, _), *_) in enumerate(corners9_all) if k <= 7 and (a >= 1 or b >= 1)]
    sA = Cadical195()
    for i in range(N9):
        v0, v1, v2 = l9(i, 0), l9(i, 1), l9(i, 2)
        sA.add_clause([v0, v1, v2])
        sA.add_clause([-v0, -v1])
        sA.add_clause([-v0, -v2])
        sA.add_clause([-v1, -v2])
    sA.add_clause([l9(idx9[(3, 3, 3)], 0)])
    for j, (k, _, p, q, r) in enumerate(corners9_all):
        if k <= 7:
            for col in range(3):
                sA.add_clause([-l9(p, col), -l9(q, col), -l9(r, col)])
    sels = {j: 3 * N9 + 1 + j for j in E_set}
    for j in E_set:
        _, _, p, q, r = corners9_all[j]
        for pm in itertools.permutations((0, 1, 2)):
            sA.add_clause([-sels[j], -l9(p, pm[0]), -l9(q, pm[1]), -l9(r, pm[2])])
    E_in_A = [j for j in E_set if corners9_all[j][1][0] >= 1]
    assert sA.solve(assumptions=[sels[j] for j in E_in_A]) is False
    orbs_AB = {}
    for j in E_set:
        k, (a, b, c), *_ = corners9_all[j]
        if a >= 1 and b >= 1:
            orbs_AB.setdefault((k, min(a, b), max(a, b), c), []).append(j)
    for key, js in sorted(orbs_AB.items()):
        j1 = js[0]
        assert sA.solve(assumptions=[sels[i] for i in E_set if i != j1]) is False, f"Lemma A orbit {key} SAT"
    sA.delete()

    # Step 2: Lemma B on T_9^(3): |R_{<=max_scale}(T_9)| >= 3 under forbid <= forbid_scale (33 UNSAT jobs)
    _, _, cf9 = build_Tm3(9, forbid_scale)
    ca9 = [c for c in cf9 if c[0] <= max_scale]
    M9 = len(ca9)
    base9 = []
    for i in range(N9):
        v0, v1, v2 = l9(i, 0), l9(i, 1), l9(i, 2)
        base9.extend([[v0, v1, v2], [-v0, -v1], [-v0, -v2], [-v1, -v2]])
    base9.append([l9(idx9[(3, 3, 3)], 0)])
    for _, _, p, q, r in cf9:
        for col in range(3):
            base9.append([-l9(p, col), -l9(q, col), -l9(r, col)])
    rv9 = [3 * N9 + 1 + j for j in range(M9)]
    for j, (_, _, p, q, r) in enumerate(ca9):
        for pm in itertools.permutations((0, 1, 2)):
            base9.append([rv9[j], -l9(p, pm[0]), -l9(q, pm[1]), -l9(r, pm[2])])
    top9 = 3 * N9 + M9 + 5
    in_U2 = [j for j in range(M9) if sum(1 for x in ca9[j][1] if x >= 1) >= 2]
    out_U2 = [j for j in range(M9) if j not in set(in_U2)]
    in_ABC = [j for j in range(M9) if all(x >= 1 for x in ca9[j][1])]
    in_AB_noC = [j for j in range(M9) if ca9[j][1][0] >= 1 and ca9[j][1][1] >= 1 and ca9[j][1][2] == 0]
    in_C_sh = [j for j in range(M9) if ca9[j][1][2] >= 1 and (ca9[j][1][0] == 0) != (ca9[j][1][1] == 0)]
    sh_set = set(in_C_sh)
    in_C_all = [j for j in range(M9) if ca9[j][1][2] >= 1]

    jobs9 = [("T9_C_nonempty", list(base9) + [[-rv9[j]] for j in in_C_all])]
    orbs_ABC = {}
    for j in in_ABC:
        k, (a, b, c), *_ = ca9[j]
        orbs_ABC.setdefault((k,) + tuple(sorted((a, b, c))), []).append(j)
    for key, js in sorted(orbs_ABC.items()):
        cl = list(base9) + [[-rv9[j]] for j in out_U2]
        cnf = CardEnc.atmost(lits=[rv9[j] for j in in_U2 if j != js[0]], bound=1, top_id=top9, encoding=EncType.bitwise)
        jobs9.append((f"T9_C1_{key}", cl + cnf.clauses))
    orbs_AB9 = {}
    for j in in_AB_noC:
        k, (a, b, c), *_ = ca9[j]
        orbs_AB9.setdefault((k, min(a, b), max(a, b), c), []).append(j)
    for key, js in sorted(orbs_AB9.items()):
        cl = list(base9) + [[-rv9[j]] for j in range(M9) if j != js[0] and j not in sh_set]
        cnf = CardEnc.atmost(lits=[rv9[j] for j in in_C_sh], bound=1, top_id=top9, encoding=EncType.bitwise)
        jobs9.append((f"T9_C2_{key}", cl + cnf.clauses))
    slow9 = run_sat_jobs_parallel(jobs9, nw=nw)

    # Step 3: Lemma C on T_10^(3): |R_{<=max_scale}(T_10)| >= 5 under forbid <= forbid_scale (62 UNSAT jobs)
    cells10, idx10, cf10 = build_Tm3(10, forbid_scale)
    N10 = len(cells10)
    ca10 = [c for c in cf10 if c[0] <= max_scale]
    M10 = len(ca10)

    def l10(i, col):
        return 3 * i + col + 1

    base10 = []
    for i in range(N10):
        v0, v1, v2 = l10(i, 0), l10(i, 1), l10(i, 2)
        base10.extend([[v0, v1, v2], [-v0, -v1], [-v0, -v2], [-v1, -v2]])
    for _, _, p, q, r in cf10:
        for col in range(3):
            base10.append([-l10(p, col), -l10(q, col), -l10(r, col)])
    rv10 = [3 * N10 + 1 + j for j in range(M10)]
    for j, (_, _, p, q, r) in enumerate(ca10):
        for pm in itertools.permutations((0, 1, 2)):
            base10.append([rv10[j], -l10(p, pm[0]), -l10(q, pm[1]), -l10(r, pm[2])])
    top10 = 3 * N10 + M10 + 5

    regs = {k: [] for k in ("int", "ab", "ac", "bc", "a0", "b0", "c0", "g0")}
    for j, (_, (a, b, c), *_) in enumerate(ca10):
        A, B, C = (a >= 1), (b >= 1), (c >= 1)
        if A and B and C:
            regs["int"].append(j)
        elif A and B:
            regs["ab"].append(j)
        elif A and C:
            regs["ac"].append(j)
        elif B and C:
            regs["bc"].append(j)
        elif A:
            regs["a0"].append(j)
        elif B:
            regs["b0"].append(j)
        elif C:
            regs["c0"].append(j)
        else:
            regs["g0"].append(j)
    assert len(regs["g0"]) == 0, "Expected empty g0 on T_10|_{1..8}!"

    jobs10 = []
    for cname, bds in [("Case0", {"int": 4}), ("Case1b", {"int": 3, "ab": 1}), ("Case1c", {"int": 3, "a0": 1})]:
        cl = list(base10) + [[l10(idx10[(0, 0, 10)], 0)]]
        top = top10
        for rk, js in regs.items():
            bd = bds.get(rk, 0)
            if bd == 0:
                cl.extend([[-rv10[j]] for j in js])
            else:
                ce = CardEnc.atmost(lits=[rv10[j] for j in js], bound=bd, top_id=top, encoding=EncType.seqcounter)
                cl.extend(ce.clauses)
                top = max(top, ce.nv)
        jobs10.append((cname, cl))

    seen_orbs = set()
    int_orbits = []
    for j in regs["int"]:
        d, (a, b, c), *_ = ca10[j]
        can = min((d, tuple(p3)) for p3 in itertools.permutations((a, b, c)))
        if can not in seen_orbs:
            seen_orbs.add(can)
            int_orbits.append(j)
    for j_star in int_orbits:
        cl = list(base10)
        top = top10
        for rk in ("a0", "b0", "c0", "g0"):
            cl.extend([[-rv10[j]] for j in regs[rk]])
        cl.extend([[-rv10[j]] for j in regs["int"] if j != j_star])
        _, _, ps, qs, rs = ca10[j_star]
        cl.extend([[l10(ps, 0)], [l10(qs, 1)], [l10(rs, 2)]])
        for rk in ("ab", "ac", "bc"):
            ce = CardEnc.atmost(lits=[rv10[j] for j in regs[rk]], bound=1, top_id=top, encoding=EncType.seqcounter)
            cl.extend(ce.clauses)
            top = max(top, ce.nv)
        jobs10.append((f"Case3_{ca10[j_star][:2]}", cl))

    acc0 = regs["ac"] + regs["c0"]
    other = regs["bc"] + regs["a0"] + regs["b0"] + regs["g0"]
    for j_star in regs["ab"]:
        cl = list(base10)
        top = top10
        cl.extend([[-rv10[j]] for j in other])
        cl.extend([[-rv10[j]] for j in regs["ab"] if j != j_star])
        _, _, ps, qs, rs = ca10[j_star]
        cl.extend([[l10(ps, 0)], [l10(qs, 1)], [l10(rs, 2)]])
        ce1 = CardEnc.atmost(lits=[rv10[j] for j in regs["int"]], bound=2, top_id=top, encoding=EncType.seqcounter)
        cl.extend(ce1.clauses)
        top = max(top, ce1.nv)
        ce2 = CardEnc.atmost(lits=[rv10[j] for j in acc0], bound=1, top_id=top, encoding=EncType.seqcounter)
        cl.extend(ce2.clauses)
        top = max(top, ce2.nv)
        jobs10.append((f"Case2_{ca10[j_star][:2]}", cl))

    slow10 = run_sat_jobs_parallel(jobs10, nw=nw)

    # Step 4: Construct a concrete valid 3-coloring witness of T_10^(3)|_{1..forbid_scale} (non-vacuity)
    w_clauses = list(base10) + [[l10(idx10[(0, 0, 10)], 0)], [-l10(idx10[(0, 1, 9)], 2)]]
    with Cadical195(bootstrap_with=w_clauses) as S_wit:
        assert S_wit.solve() is True, "No valid coloring of T_10|_{1..forbid_scale} found!"
        ms = {lit for lit in S_wit.get_model() if lit > 0}
        witness = [next(c for c in range(3) if l10(i, c) in ms) for i in range(N10)]

    assert all(len({witness[p], witness[q], witness[r]}) >= 2 for _, _, p, q, r in cf10)
    wit_rb = sum(1 for _, _, p, q, r in ca10 if len({witness[p], witness[q], witness[r]}) == 3)
    assert wit_rb >= 5

    print(
        json.dumps(
            {
                "n_t9_jobs": len(jobs9),
                "n_t10_jobs": len(jobs10),
                "slow9_s": slow9,
                "slow10_s": slow10,
                "witness_coloring": witness,
                "witness_rainbows": wit_rb,
                "total_sat_s": round(time.perf_counter() - t0, 2),
            }
        ),
        flush=True,
    )


def solve_fourier_lp(sc_cnt: dict[int, int], C_tot: int, forbid_scale: int, K: int):
    from scipy.optimize import linprog
    from scipy.sparse import csc_matrix

    D = K // forbid_scale
    rows, cols, vals = [], [], []
    for d in range(1, D + 1):
        for s, cnt in sc_cnt.items():
            if s * d <= K:
                rows.append(s * d - 1)
                cols.append(d - 1)
                vals.append(cnt / C_tot)
    P_sp = csc_matrix((vals, (rows, cols)), shape=(K, D))
    nv = D + K + 1
    obj = np.zeros(nv)
    obj[D : D + K] = 1e-11
    obj[-1] = 1.0
    A_eq = csc_matrix((np.ones(D), (np.zeros(D, dtype=int), np.arange(D))), shape=(1, nv))
    ks = np.arange(1, K + 1, dtype=np.float64)
    ths = list(np.linspace(0.0, math.pi, max(1200, 6 * K)))
    Nfft = 1 << 18
    P_dense = P_sp.toarray()
    best_a0 = 1.0
    best_c = best_R = None

    for _ in range(30):
        cos_M = -np.cos(np.array(ths)[:, None] * ks[None, :])
        A_ub = np.hstack([cos_M @ P_dense, cos_M, -np.ones((len(ths), 1))])
        res = linprog(
            obj,
            A_ub=A_ub,
            b_ub=np.zeros(len(ths)),
            A_eq=A_eq,
            b_eq=np.array([1.0]),
            bounds=(0, None),
            method="highs",
        )
        if not res.success:
            break
        c = np.maximum(0.0, res.x[:D])
        c /= c.sum()
        R = np.maximum(0.0, res.x[D : D + K])
        lam_lp = float(res.x[-1])
        t_v = P_dense @ c + R
        tau = np.zeros(K + 1)
        tau[1:] = t_v
        g = np.real(np.fft.rfft(tau, n=Nfft))
        min_g = float(np.min(g))
        a0_ex = max(0.0, -min_g) + 0.5 * float(np.sum((ks ** 2) * t_v)) * (math.pi / Nfft) ** 2
        if a0_ex < best_a0:
            best_a0, best_c, best_R = a0_ex, c.copy(), R.copy()
        if (-min_g) - lam_lp < 1e-10:
            break
        gl, gr = np.roll(g, 1), np.roll(g, -1)
        locs = np.where((g <= gl) & (g <= gr) & (g < -lam_lp - 1e-10))[0]
        locs = locs[np.argsort(g[locs])[:16]] if len(locs) else np.array([int(np.argmin(g))])
        for ii in locs:
            ths.append(2.0 * math.pi * int(ii) / Nfft)
    return best_c, best_R, best_a0


def spectral_factor_trig(a0: float, t_vec: np.ndarray) -> np.ndarray:
    """Factor a0 + sum_{k=1}^K t_k cos(k theta) > 0 as |sum_{j=0}^K p_j e^{i j theta}|^2."""
    K = len(t_vec)
    N = 1 << 16
    tau_s = np.zeros(K + 1)
    tau_s[0] = a0
    tau_s[1:] = t_vec
    S_half = np.real(np.fft.rfft(tau_s, n=N))
    if np.min(S_half) <= 0.0:
        raise ValueError(f"Non-positive spectrum min={np.min(S_half)}")
    S_full = np.concatenate([S_half, S_half[-2:0:-1]])
    c_cep = np.fft.rfft(0.5 * np.log(S_full)) / N
    C_caus = np.zeros(N, dtype=np.complex128)
    C_caus[0] = c_cep[0]
    C_caus[1 : N // 2] = 2.0 * c_cep[1 : N // 2]
    C_caus[N // 2] = c_cep[N // 2]
    H_freq = np.exp(np.fft.fft(C_caus))
    return np.real(np.fft.ifft(H_freq))[: K + 1]


def build_exact_sos_for_K(sc_cnt: dict[int, int], C_tot: int, B_min: int, forbid_scale: int, K: int):
    D = K // forbid_scale
    assert forbid_scale * D <= K
    bonus_f = Fraction(B_min, 2 * C_tot)
    c_f0, R_f0, a0_lp = solve_fourier_lp(sc_cnt, C_tot, forbid_scale, K)
    print(f"  [LP K={K}, D={D}] float a0={a0_lp:.9f}, target bonus={float(bonus_f):.9f}, diff={float(bonus_f)-a0_lp:+.9f}", flush=True)
    if c_f0 is None or float(bonus_f) - a0_lp <= 1e-7:
        return None

    den_c = 1_000_000_000
    den_p = 1_000_000_000
    c_norm = np.maximum(0.0, c_f0)
    c_norm /= c_norm.sum()
    c_nums = [int(round(x * den_c)) for x in c_norm]
    c_nums[int(np.argmax(c_nums))] += den_c - sum(c_nums)
    assert sum(c_nums) == den_c and all(x >= 0 for x in c_nums)
    c_fracs = [Fraction(x, den_c) for x in c_nums]

    Pc_frac = [Fraction(0)] * K
    for d in range(1, D + 1):
        for s, cnt in sc_cnt.items():
            if s * d <= K:
                Pc_frac[s * d - 1] += c_fracs[d - 1] * Fraction(cnt, C_tot)

    P_dense = np.zeros((K, D), dtype=np.float64)
    for d in range(1, D + 1):
        for s, cnt in sc_cnt.items():
            if s * d <= K:
                P_dense[s * d - 1, d - 1] += cnt / C_tot
    Pc_float = np.array([float(x) for x in Pc_frac], dtype=np.float64)
    t_base = np.maximum(Pc_float, P_dense @ c_norm + R_f0)
    ks = np.arange(1, K + 1, dtype=np.float64)
    Nfft = 1 << 18

    for pad in (5e-9, 1.5e-8, 4e-8, 1e-7, 3e-7, 1e-6, 3e-6):
        t_pad = t_base + pad
        tau = np.zeros(K + 1)
        tau[1:] = t_pad
        g = np.real(np.fft.rfft(tau, n=Nfft))
        a0_pad = max(0.0, -float(np.min(g))) + 0.5 * float(np.sum((ks ** 2) * t_pad)) * (math.pi / Nfft) ** 2 + pad
        if a0_pad >= float(bonus_f):
            continue
        p_real = spectral_factor_trig(a0_pad, t_pad)
        p_nums = [int(round(x * den_p)) for x in p_real]
        p_fracs = [Fraction(x, den_p) for x in p_nums]
        a0_ex = sum(x * x for x in p_fracs)
        t_ex = [2 * sum(p_fracs[j] * p_fracs[j + k] for j in range(K + 1 - k)) for k in range(1, K + 1)]
        if all(t_ex[k] >= Pc_frac[k] for k in range(K)) and a0_ex < bonus_f:
            margin_ex = bonus_f - a0_ex
            return {
                "K": K,
                "D": D,
                "kappa_sym_bound": K - 1,
                "den_c": den_c,
                "c_nums": c_nums,
                "den_p": den_p,
                "p_nums": p_nums,
                "a0_rat": f"{a0_ex.numerator}/{a0_ex.denominator}",
                "bonus_rat": f"{bonus_f.numerator}/{bonus_f.denominator}",
                "exact_margin": float(margin_ex),
                "min_t_minus_Pc": float(min(t_ex[k] - Pc_frac[k] for k in range(K))),
                "c": [float(x) for x in c_fracs],
                "R": [float(t_ex[k] - Pc_frac[k]) for k in range(K)],
            }
    return None


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--sat-worker", nargs=3, metavar=("MAX_S", "FORBID_S", "NW"))
    ap.add_argument("--skip-sat", action="store_true", help="Build exact SOS cert only (still run independent auditor without --skip-sat).")
    ap.add_argument("--workers", type=int, default=8)
    args = ap.parse_args()

    if args.sat_worker:
        ms, fs, nw = map(int, args.sat_worker)
        sat_worker_main(ms, fs, nw)
        return

    m, max_scale, forbid_scale, B_min = 10, 8, 8, 5
    _, _, ca10 = build_Tm3(m, max_scale)
    C_tot = len(ca10)
    sc_cnt: dict[int, int] = {}
    for k, *_ in ca10:
        sc_cnt[k] = sc_cnt.get(k, 0) + 1
    assert C_tot == 216

    sos_cert = None
    for K_try in (176, 177):
        sos_cert = build_exact_sos_for_K(sc_cnt, C_tot, B_min, forbid_scale, K_try)
        if sos_cert is not None:
            print(
                f"  *** EXACT FRACTION SOS PASSED at K={K_try} (kappa_sym(3,3) <= {K_try-1}, "
                f"margin=+{sos_cert['exact_margin']:.3e}) ***",
                flush=True,
            )
            break
    if sos_cert is None:
        raise RuntimeError("Exact rational SOS failed at both K=176 and K=177!")

    if args.skip_sat:
        raise RuntimeError("Refusing to emit certified JSON with --skip-sat; run unconditional SAT proof!")

    print(f"\n[SAT] Running 8-worker unconditional S_3-split SAT proof for T_{m}^(3)|_{{1..{max_scale}}} (forbid<={forbid_scale}) >= {B_min}...", flush=True)
    proc = subprocess.run(
        [PY_SYS, "-u", __file__, "--sat-worker", str(max_scale), str(forbid_scale), str(args.workers)],
        text=True,
        capture_output=True,
        check=True,
    )
    sat_res = json.loads(proc.stdout.strip().splitlines()[-1])
    print(
        f"  [SAT PASS] T_9 {sat_res['n_t9_jobs']} subcases (slowest={sat_res['slow9_s']}s) + "
        f"T_10 {sat_res['n_t10_jobs']} subcases (slowest={sat_res['slow10_s']}s) ALL UNSAT; "
        f"witness rb={sat_res['witness_rainbows']} [{sat_res['total_sat_s']}s]",
        flush=True,
    )

    cert = {
        "method": "T10_scales1to8_216_ge5_exact_sos",
        "gadget": "T10_scales1to8_216_ge5",
        "m": m,
        "max_scale": max_scale,
        "forbid_scale": forbid_scale,
        "corners": C_tot,
        "m_gad": forbid_scale,
        "min_rainbows": B_min,
        "scale_counts": {str(k): int(v) for k, v in sorted(sc_cnt.items())},
        "sat_proof": {
            "t9_lemmaA_forbid": 7,
            "t9_subcases_unsat": sat_res["n_t9_jobs"],
            "t10_subcases_unsat": sat_res["n_t10_jobs"],
            "budget": None,
        },
        "witness_coloring": sat_res["witness_coloring"],
        **sos_cert,
    }
    out_path = OUT_CERT_DIR / f"CERT_kappa_sym_3_3_T10s18_exact_sos_le_{cert['kappa_sym_bound']}.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_path, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(cert, fh, indent=2)
        fh.write("\n")
    print(f"Saved certificate -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
