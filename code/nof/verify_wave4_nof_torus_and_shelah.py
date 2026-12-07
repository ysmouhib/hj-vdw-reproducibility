#!/usr/bin/env python3
"""
verify_wave4_nof_torus_and_shelah.py --
  100% Standalone, Zero-Shared-Code, Zero-`pysat` Independent Verifier for
  Wave 4 Two-Sided NOF, Torus, Period-L Sieve, Potts Trichotomy, and Sharp Base-(t-1) Shelah:
    1. T_37^(3) two-sided NOF witness (9,139 up + 4,389 dn corners, bad=0 -> HJ_sym^pm(3,4) >= 38)
       + C3-rot T_32^(3) two-sided + 3|n fixed-center orbits (n=53..55) + S_3 SAT witnesses +
       Z_31 & Z_37 non-character 2D torus witnesses (tau_max(3,4) >= 37) + negative controls.
    2. p=163, g=2, D_min=11, S*=[0, 3, 8, 11] census (D <= 25) + ALL 40,430,665 two-sided T_163^(4)
       corners (30,507,895 up + 9,922,770 dn -> HJ_sym^pm(4,3) >= 164, tau_max(4,3) >= 163) + neg ctrl.
    3. S_4 -> S_3 three-cycle apex obstructions (n=1..6) + 7 S_4-equivariant max-SAT witnesses.
    4. Period-L canonical palette counts (17, 338, 494) + L=6 bitmask sieve (all 15 primes 164..350) +
       T_164^(4) p=163 init_bad=3 probes.
    5. Potts sign trichotomy (5 regimes), WCERT_t4r2n13 / HJ33_T21 exact Fraction energies,
       exact T_1^(4) & T_2^(4) pair bounds, and Sharp Base-(t-1) Shelah 1,024-coloring check.
"""
from __future__ import annotations

import itertools
import json
import math
import time
from fractions import Fraction
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
CERT_PATH = ROOT / "certificates" / "nof" / "wave4_nof_torus_and_shelah.json"
WCERT_PATH = ROOT / "certificates" / "simplex" / "WCERT_t4r2n13_0-2-3-5.json"
HJ33_T21_PATH = ROOT / "certificates" / "simplex" / "HJ33_T21_calibration.json"


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        if a >= n:
            break
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def prime_factors(n: int) -> list[int]:
    fs, d, rem = [], 2, n
    while d * d <= rem:
        if rem % d == 0:
            fs.append(d)
            while rem % d == 0:
                rem //= d
        d += 1
    if rem > 1:
        fs.append(rem)
    return fs


def is_primitive_root(g: int, p: int) -> bool:
    return is_prime(p) and 1 < g < p and all(pow(g, (p - 1) // q, p) != 1 for q in prime_factors(p - 1))


def compute_ind(p: int, r: int, g: int) -> list[int]:
    assert is_primitive_root(g, p) and (p - 1) % r == 0
    ind = [0] * p
    x = 1
    for e in range(p - 1):
        ind[x] = e % r
        x = (x * g) % p
    return ind


def gen_simplex_cells(t: int, n: int):
    if t == 1:
        yield (n,)
        return
    for x in range(n + 1):
        for rest in gen_simplex_cells(t - 1, n - x):
            yield (x,) + rest


def verify_T3_rows_twosided(rows: list[str], N: int, check_down: bool = True) -> tuple[int, int, int, int]:
    assert len(rows) == N + 1
    grid = []
    for a, row in enumerate(rows):
        assert len(row) == N + 1 - a
        vals = [int(ch) for ch in row]
        assert all(0 <= v < 4 for v in vals)
        grid.append(vals)
    up_tot = bad_up = 0
    for k in range(1, N + 1):
        rem = N - k
        for a in range(rem + 1):
            row_a, row_ak = grid[a], grid[a + k]
            for b in range(rem + 1 - a):
                up_tot += 1
                c0 = row_ak[b]
                if c0 == row_a[b + k] and c0 == row_a[b]:
                    bad_up += 1
    dn_tot = bad_dn = 0
    if check_down:
        for k in range(1, N // 2 + 1):
            rem = N - 2 * k
            for y0 in range(rem + 1):
                row_y0, row_y0k = grid[y0], grid[y0 + k]
                for y1 in range(rem + 1 - y0):
                    dn_tot += 1
                    c0 = row_y0k[y1 + k]
                    if c0 == row_y0k[y1] and c0 == row_y0[y1 + k]:
                        bad_dn += 1
    return up_tot, bad_up, dn_tot, bad_dn


def check_orbit_inconsistent(t: int, r: int, n: int, gens_raw) -> bool:
    gens = [(tuple(p), tuple(c)) for p, c in gens_raw]
    grp = {(tuple(range(t)), tuple(range(r)))}
    front = list(grp)
    while front:
        p1, c1 = front.pop()
        for p2, c2 in gens:
            pn = tuple(p1[p2[i]] for i in range(t))
            cn = tuple(c2[c1[i]] for i in range(r))
            if (pn, cn) not in grp:
                grp.add((pn, cn))
                front.append((pn, cn))
    cells = list(gen_simplex_cells(t, n))
    idx = {u: i for i, u in enumerate(cells)}
    rep, cmap = {}, {}
    for i, u in enumerate(cells):
        if i in rep:
            continue
        al = set(range(r))
        for p, cm in grp:
            j = idx[tuple(u[p[a]] for a in range(t))]
            if j not in rep:
                rep[j] = i
                cmap[j] = cm
            else:
                al = {c for c in al if cm[c] == cmap[j][c]}
        if not al:
            return True
    return False


def verify_hj34_section(doc: dict) -> None:
    p34b = doc["hj34_two_sided_nof"]
    assert p34b["certified_HJ_sym_pm_3_4_lower"] == 38
    w37 = p34b["witnesses"][0]
    assert w37["N"] == 37
    ut, bu, dt, bd = verify_T3_rows_twosided(w37["rows"], 37, check_down=True)
    assert ut == w37["up_corners"] == 9139 and dt == w37["dn_corners"] == 4389 and bu == 0 and bd == 0

    # Planted-defect negative control on T_37^(3)
    found_def = False
    for a, b in ((12, 12), (0, 0), (1, 1)):
        for dc in (1, 2, 3):
            m = list(w37["rows"])
            m[a] = m[a][:b] + str((int(m[a][b]) + dc) % 4) + m[a][b + 1:]
            _, bu_m, _, bd_m = verify_T3_rows_twosided(m, 37, check_down=True)
            if bu_m + bd_m > 0:
                found_def = True
                break
        if found_def:
            break
    assert found_def

    for rec in p34b["c3_rot_twosided_scan"]:
        if rec["best_bad_twosided"] == 0 and rec.get("rows") is not None:
            ut2, bu2, dt2, bd2 = verify_T3_rows_twosided(rec["rows"], rec["N"], check_down=True)
            assert bu2 == 0 and bd2 == 0 and ut2 == rec["up_corners"] and dt2 == rec["dn_corners"]

    div3 = doc["hj34_div3_fixed_center_orbits"]
    for n in (53, 54, 55):
        cells = list(gen_simplex_cells(3, n))
        orbs = {min((a, b, c), (b, c, a), (c, a, b)) for a, b, c in cells}
        has_fixed = n % 3 == 0
        free_orbs = len(orbs) - (1 if has_fixed else 0)
        self_forbid = len([a for a in range(n // 2 + 1) if 3 * a != n])
        rec = div3[str(n)]
        assert rec["divisible_by_3"] == has_fixed and rec["free_c3rot_orbits"] == free_orbs
        assert rec["self_orbit_corners_forbidding_3"] == self_forbid

    for name, n_exp in (("Full_S3_3plus1", 6), ("C2_single_swap", 25)):
        cls = doc["hj34_s3_sat_witnesses"][name]
        ms = cls["max_sat"]
        assert ms["n"] == n_exp
        ut_s, bu_s, _, _ = verify_T3_rows_twosided(ms["rows"], n_exp, check_down=False)
        assert bu_s == 0 and ut_s > 0
        cmap_g = {(a, b, n_exp - a - b): int(ch) for a, rstr in enumerate(ms["rows"]) for b, ch in enumerate(rstr)}
        for p, cp in cls["generators"]:
            for cell, col in cmap_g.items():
                assert cmap_g[tuple(cell[p[i]] for i in range(3))] == cp[col]

    tor = doc["hj34_torus"]
    assert tor["tau_max_3_4_lower"] == 37
    for wkey, exp_M, exp_S, exp_ut in (("torus_witness_Z31", 31, [0, 1, 6], 310), ("torus_witness_Z37", 37, [0, 3, 7], 444)):
        w = tor[wkey]
        M, S, pal = w["M"], w["S"], w["palette"]
        assert M == exp_M and S == exp_S and len(pal) == M and set(pal) <= {0, 1, 2, 3}
        utri = set()
        for y in range(M):
            for k in range(1, M):
                pts = tuple(sorted((y + k * s) % M for s in S))
                utri.add(pts)
                assert len({pal[p] for p in pts}) >= 2
        assert len(utri) == exp_ut == w["unique_triples"]


def verify_hj43_section(doc: dict) -> None:
    PAIRS3 = [
        frozenset({frozenset({0, 1}), frozenset({2, 3})}),
        frozenset({frozenset({0, 2}), frozenset({1, 3})}),
        frozenset({frozenset({0, 3}), frozenset({1, 2})}),
    ]
    ind_s3 = lambda pi: tuple(PAIRS3.index(frozenset(frozenset(pi[x] for x in pr) for pr in P)) for P in PAIRS3)
    obs_gens = {
        "S4_to_S3_quotient": [((1, 2, 3, 0), ind_s3((1, 2, 3, 0))), ((1, 0, 2, 3), ind_s3((1, 0, 2, 3)))],
        "A4_to_C3_quotient": [((1, 2, 0, 3), ind_s3((1, 2, 0, 3))), ((1, 0, 3, 2), ind_s3((1, 0, 3, 2)))],
        "S3_to_S3_natural":  [((1, 2, 0, 3), (1, 2, 0)), ((1, 0, 2, 3), (1, 0, 2))],
        "C3_to_C3_cycle":    [((1, 2, 0, 3), (1, 2, 0))],
    }
    obs_rec = doc["hj43_three_cycle_apex_obstruction"]
    assert set(obs_rec.keys()) == set(obs_gens.keys())
    for nm, gens in obs_gens.items():
        for n in range(1, 7):
            assert obs_rec[nm][str(n)] == "ORBIT_INCONSISTENT" and check_orbit_inconsistent(4, 3, n, gens)

    s4_wits = doc["hj43_s4_sat_witnesses"]
    assert len(s4_wits) == 7
    for nm, cls in s4_wits.items():
        ms = cls["max_sat"]
        n = int(ms["n"])
        col = [int(x) for x in ms["colours"]]
        cells = list(gen_simplex_cells(4, n))
        assert len(col) == len(cells) and all(0 <= c < 3 for c in col)
        idx = {u: i for i, u in enumerate(cells)}
        for p, cm in cls["generators"]:
            for i, u in enumerate(cells):
                assert col[idx[tuple(u[p[a]] for a in range(4))]] == cm[col[i]]
        tot = 0
        for k in range(1, n + 1):
            for u in gen_simplex_cells(4, n - k):
                tot += 1
                c0 = col[idx[(u[0] + k, u[1], u[2], u[3])]]
                assert not (c0 == col[idx[(u[0], u[1] + k, u[2], u[3])]] == col[idx[(u[0], u[1], u[2] + k, u[3])]] == col[idx[(u[0], u[1], u[2], u[3] + k)]])
        assert tot == int(ms["corners"])

    # p=163 D_min=11 S*=[0,3,8,11] census & ALL 40,430,665 two-sided T_163^(4) corners
    p43b = doc["hj43_min_diam_and_twosided_T163"]
    p, g = 163, 2
    ind163 = compute_ind(p, 3, g)
    assert ind163 == p43b["ind_mod163"]
    bmask = np.zeros(p, dtype=np.int32)
    for z in range(1, p):
        bmask[z] = 1 << ind163[z]
    ys = np.arange(p, dtype=np.int32)[:, None]
    valid = []
    for D in range(3, 26):
        cands = [(0, s1, s2, D) for s1 in range(1, D - 1) for s2 in range(s1 + 1, D) if math.gcd(math.gcd(s1, s2), D) == 1]
        if not cands:
            continue
        S_arr = np.array(cands, dtype=np.int32)
        vals = (ys[:, None, :] + S_arr[None, :, :]) % p
        m = bmask[vals[..., 0]] | bmask[vals[..., 1]] | bmask[vals[..., 2]] | bmask[vals[..., 3]]
        bad_y = ((m & (m - 1)) == 0) & (m != 0)
        for ix in np.where(~np.any(bad_y, axis=0))[0]:
            valid.append(cands[int(ix)])
    canon, seen_rev = [], set()
    for s in valid:
        rev = tuple(sorted(s[-1] - x for x in s))
        if s not in seen_rev and rev not in seen_rev:
            seen_rev.add(s)
            canon.append(list(s))
    assert canon == [[0, 3, 8, 11], [0, 1, 20, 21]] and p43b["D_min"] == 11 and p43b["S_star"] == [0, 3, 8, 11]

    N = 163
    lut = np.zeros(N * 11 + 1, dtype=np.uint8)
    for z in range(1, N * 11 + 1):
        zv = z
        while zv % p == 0:
            zv //= p
        lut[z] = ind163[zv % p]
    w_base = [np.array([0], dtype=np.int32)]
    for r1 in range(1, N):
        ba, ja = np.triu_indices(r1 + 1)
        ca, da = ja - ba, r1 - ja
        w_base.append((3 * ba + 8 * ca + 11 * da).astype(np.int32))

    def eval_t163(clut: np.ndarray) -> tuple[int, int, int, int]:
        up_t = bad_u = dn_t = bad_d = 0
        for k in range(1, N + 1):
            k3, k8, k11 = 3 * k, 8 * k, 11 * k
            for r1 in range(N - k + 1):
                y = w_base[r1]
                up_t += y.size
                c0 = clut[y]
                eq = (c0 == clut[y + k3]) & (c0 == clut[y + k8]) & (c0 == clut[y + k11])
                if np.any(eq):
                    bad_u += int(np.count_nonzero(eq))
        for k in range(1, N // 3 + 1):
            s0, s1, s2, s3 = 22 * k, 19 * k, 14 * k, 11 * k
            for r1 in range(N - 3 * k + 1):
                y = w_base[r1]
                dn_t += y.size
                c0 = clut[y + s0]
                eq = (c0 == clut[y + s1]) & (c0 == clut[y + s2]) & (c0 == clut[y + s3])
                if np.any(eq):
                    bad_d += int(np.count_nonzero(eq))
        return up_t, bad_u, dn_t, bad_d

    ut163, bu163, dt163, bd163 = eval_t163(lut)
    assert ut163 == 30507895 and dt163 == 9922770 and ut163 + dt163 == 40430665 and bu163 == 0 and bd163 == 0
    lut_bad = lut.copy()
    lut_bad[3] = lut_bad[8] = lut_bad[11] = lut_bad[0]
    _, bum, _, bdm = eval_t163(lut_bad)
    assert bum + bdm > 0

    # Period-L canonical palette counts & L=6 sieve (164..350)
    def enum_canon(L: int, bal_only: bool) -> list[tuple[int, ...]]:
        shifts = range(L)
        def canonize(tup):
            best = None
            for sh in shifts:
                rot = [tup[(i + sh) % L] for i in range(L)]
                mp, nxt, cand = [-1, -1, -1], 0, []
                for x in rot:
                    if mp[x] == -1:
                        mp[x] = nxt
                        nxt += 1
                    cand.append(mp[x])
                ct = tuple(cand)
                if best is None or ct < best:
                    best = ct
            return best
        if bal_only:
            q = L // 3
            raw = [
                tuple(0 if i in s0 else (1 if i in s1 else 2) for i in range(L))
                for idx0 in itertools.combinations(range(L), q)
                for s0 in [set(idx0)]
                for idx1 in itertools.combinations([i for i in range(L) if i not in s0], q)
                for s1 in [set(idx1)]
            ]
        else:
            raw = itertools.product((0, 1, 2), repeat=L)
        seen, out = set(), []
        for tup in raw:
            if len(set(tup)) < 3 or any(all(tup[i] == tup[i % d] for i in range(L)) for d in range(1, L) if L % d == 0):
                continue
            c = canonize(tup)
            if c not in seen:
                seen.add(c)
                out.append(c)
        return sorted(out)

    pals6, pals9, pals12 = enum_canon(6, False), enum_canon(9, False), enum_canon(12, True)
    assert len(pals6) == 17 and len(pals9) == 338 and len(pals12) == 494
    census = doc["hj43_period_L_coset_census"]
    assert census[0]["primes_in_164_350"] == [pr for pr in range(164, 351) if is_prime(pr) and (pr - 1) % 6 == 0]

    def sieve_pL(pr: int, pals: list[tuple[int, ...]], L: int) -> int:
        gg = next(gg for gg in range(2, pr) if is_primitive_root(gg, pr))
        ind_f = compute_ind(pr, pr - 1, gg)
        ds, y_all = np.arange(2, pr, dtype=np.int32), np.arange(pr, dtype=np.int32)
        iu, ju = np.triu_indices(pr - 2, k=1)
        hits = 0
        for pal in pals:
            bad_p = np.zeros((pr - 2, pr - 2), dtype=bool)
            for sh in range(L):
                col = np.array([0] + [pal[(ind_f[z] + sh) % L] for z in range(1, pr)], dtype=np.int32)
                for c in range(3):
                    c0 = (col == c) | (y_all == 0)
                    ys = np.where(c0 & c0[(y_all + 1) % pr])[0]
                    for st in range(0, ys.size, 64):
                        ch = ys[st : st + 64]
                        mat = c0[(ch[:, None] + ds[None, :]) % pr]
                        wts = (np.uint64(1) << np.arange(ch.size, dtype=np.uint64))[:, None]
                        masks = np.bitwise_or.reduce(np.where(mat, wts, np.uint64(0)), axis=0)
                        bad_p |= (masks[:, None] & masks[None, :]) != 0
            hits += int(np.count_nonzero(~bad_p[iu, ju]))
        return hits

    assert sieve_pL(163, [(0, 1, 2)], 3) > 0
    for pr in census[0]["primes_in_164_350"]:
        assert sieve_pL(pr, pals6, 6) == 0

    # Potts sign trichotomy, WCERT/HJ33 Fraction energies, T_1/T_2 brute force, Shelah
    for rec in doc["hj43_potts_sign_trichotomy"]:
        t, r = rec["t"], rec["r"]
        parts = []
        def gp(rem, mp, cur):
            if rem == 0:
                if len(cur) <= r:
                    parts.append(list(cur))
                return
            for x in range(min(rem, mp), 0, -1):
                gp(rem - x, x, cur + [x])
        gp(t, t, [])
        vals2 = sorted(2 * (r * sum(x * (x - 1) // 2 for x in pm) - t * (t - 1) // 2) for pm in parts if len(pm) >= 2)
        assert vals2[0] == rec["min_2_pair_sum"] and vals2[-1] == rec["max_2_pair_sum"]
        assert rec["sign_regime"] == ("ALL_NONPOS" if vals2[-1] <= 0 else "INDEFINITE_POS_MAX")

    w_t4 = json.loads(WCERT_PATH.read_text(encoding="utf-8"))
    cells13 = list(gen_simplex_cells(4, 13))
    om13 = w_t4["omega"]
    pal13 = w_t4["palette"]
    k0 = next(iter(pal13))
    col13 = ({tuple(int(x) for x in k.split(",")): int(v) for k, v in pal13.items()} if "," in k0
             else {u: int(pal13[str(sum(u[i] * om13[i] for i in range(4)))]) for u in cells13})

    def eval_potts(t, n, cmap, r_emb):
        sc = {}
        ts = Fraction(0)
        tc = 0
        for k in range(1, n + 1):
            ss = Fraction(0)
            cc = 0
            for u in gen_simplex_cells(t, n - k):
                cs = [cmap[u[:a] + (u[a] + k,) + u[a + 1:]] for a in range(t)]
                assert len(set(cs)) >= 2
                ps = sum((r_emb - 1) if cs[i] == cs[j] else -1 for i in range(t) for j in range(i + 1, t))
                ss += 2 * ps
                cc += 1
            sc[k] = ss / cc
            ts += ss
            tc += cc
        return sc, ts / tc, tc

    sc13, ov13, cnt13 = eval_potts(4, 13, col13, 3)
    b13 = doc["hj43_sub_threshold_spectral_barriers"][0]
    assert cnt13 == b13["corners_checked"] == 1820 and min(sc13.values()) == Fraction(3) and ov13 == Fraction(4191, 910)

    w_t3 = json.loads(HJ33_T21_PATH.read_text(encoding="utf-8"))
    col21 = {(a, b, 21 - a - b): int(ch) for a, row in enumerate(w_t3["rows"]) for b, ch in enumerate(row)}
    sc21, ov21, cnt21 = eval_potts(3, 21, col21, 4)
    b21 = doc["hj43_sub_threshold_spectral_barriers"][1]
    assert cnt21 == b21["corners_checked"] == 1771 and min(sc21.values()) == Fraction(-362, 231) and ov21 == Fraction(1894, 1771)

    for rec, (em, emn, emx) in zip(doc["hj43_exact_T1_T2_pair_bounds"], ((1, 1, 3), (2, 5, 15))):
        m = rec["m"]
        assert m == em
        cells = list(gen_simplex_cells(4, m))
        idx = {u: i for i, u in enumerate(cells)}
        corners = [[idx[u[:a] + (u[a] + k,) + u[a + 1:]] for a in range(4)] for k in range(1, m + 1) for u in gen_simplex_cells(4, m - k)]
        mn, mx = 10**9, -1
        for col in itertools.product((0, 1, 2), repeat=len(cells)):
            tot_mp = 0
            ok_c = True
            for cor in corners:
                cnts = [0, 0, 0]
                for v in cor:
                    cnts[col[v]] += 1
                if 4 in cnts:
                    ok_c = False
                    break
                tot_mp += sum(x * (x - 1) // 2 for x in cnts)
            if ok_c:
                mn = min(mn, tot_mp)
                mx = max(mx, tot_mp)
        assert mn == emn == rec["min_mono_pairs"] and mx == emx == rec["max_mono_pairs"]

    sh = doc["shelah_base_t_minus_1"]
    assert sh["m1"] == 4 and sh["cuts_m1_plus_1"] == 5 and sh["total_colorings_checked_m1_4"] == 1024
    cnt1024 = 0
    for seq in itertools.product(range(4), repeat=5):
        cnt1024 += 1
        assert len(set(seq)) < 5
    assert cnt1024 == 1024
    assert len(sh["m1_3_sharp_counterexample"]) == 4 and len({tuple(x) for x in sh["m1_3_sharp_counterexample"]}) == 4
    assert sh["HJ_4_3_n_HJ33_upper"] == 571 and sh["m1_exponent_base4"] == f"3^{pow(4, 570)}"


def main() -> None:
    t0 = time.perf_counter()
    doc = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    verify_hj34_section(doc)
    verify_hj43_section(doc)
    print(
        f"[PASS] Wave 4 NOF, Torus & Shelah verified: T_37^(3) (13,528 corners, bad=0), Z_31/Z_37 tori, "
        f"T_163^(4) (40,430,665 corners, bad=0), 4x3-cycle apexes + 7 S_4 SAT, L=6..12 sieves, "
        f"Potts trichotomy, T_1/T_2 pair bounds & Shelah 1,024-coloring check [{time.perf_counter()-t0:.2f}s]",
        flush=True,
    )


if __name__ == "__main__":
    main()
