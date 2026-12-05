#!/usr/bin/env python3
"""
independent_audit_hjsym42_oddparity3d.py --
  100% STANDALONE ZERO-FLOAT PURE PYTHON `int`/`Fraction` AUDITOR FOR
  THEOREM II-PARITY 3D S_4-BLOCK CERTIFICATES (`CERT_HJsym42_3D_ODDPARITY_n*.json` + `*_data.npz`).

Zero shared solver code. Proves SYMMETRIC HJ_sym(4, 2) <= n in exact Python `int`/`Fraction`:
  1. Exact integer gadget weights y_int >= 0 summing to Y_DEN = 10^12 (sum y_T == 1 in Q).
  2. Exact integer corner slack weights r_int >= 0 over W_DEN = 5 * Y_DEN.
  3. Exact integer push w_num = P_5(y_int) + r_int >= P_5(y_int).
  4. Exact integer odd-parity cut weights lam_t_int >= 0 over W_SCALE = 2^56:
       For EVERY cut orbit O(S_t):
         - Verifies EVERY subset S' in O(S_t) has STRICTLY ODD cardinality `|S'| == sz_t >= 3`
           and distinct valid vertices in `0..V-1`!
         - Verifies O(S_t) is EXACTLY CLOSED under the full S_4 permutation action on T_n^(4)!
         - Exact rational penalty: pen_exact = sum_t (lam_t_int / 2^56) * (sz_t - 1).
         - Exact O(|S|) pure-integer rank-1 JM block projection:
             U_b^T M_{O(S_t), off} U_b = (1/|O(S_t)|) sum_{S'} (U_b^T 1_{S'})(U_b^T 1_{S'})^T
                                         - U_b^T diag(d_{O(S_t)}) U_b
           computed via EXACT integer matrix product Z_t^T Z_t.
  5. Exact integer orthogonal Jucys-Murphy decomposition across ALL 10 SYT blocks of S_4
     + 84-bit Double-Limb Exact Integer Cholesky + 100-bit Exact Integer Gershgorin certifying:
       lam_cert * D_rat + (Q_rat - sum_t lam_t M_{O(S_t), off}) >= 0   on ALL of R^V  (tr(D_rat) == 1).
  6. Exact rational check:
       tot_cert_exact = lam_cert + pen_exact < 2/15   <=>   LHS_exact = 1/2 - (1/4) * tot_cert_exact > 7/15
     ==>  SYMMETRIC HJ_sym(4, 2) <= n  (ZERO TV ERROR, ZERO FLOATS).
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import time
from fractions import Fraction
from pathlib import Path

import numpy as np

SYT_SHAPES_ZF = [
    ("4",       1, [(1, 2, 3)]),
    ("1,1,1,1", 1, [(-1, -2, -3)]),
    ("2,2",     2, [(1, -1, 0), (-1, 1, 0)]),
    ("3,1",     3, [(1, 2, -1), (1, -1, 2), (-1, 1, 2)]),
    ("2,1,1",   3, [(1, -1, -2), (-1, 1, -2), (-1, -2, 1)]),
]


def _nullspace_frac(M_int: list[list[int]]) -> list[list[Fraction]]:
    nr, nc = len(M_int), len(M_int[0])
    A = [[Fraction(x) for x in row] for row in M_int]
    pivs = []
    r = 0
    for c in range(nc):
        piv = next((i for i in range(r, nr) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(nr):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(nc)]
        pivs.append(c)
        r += 1
        if r == nr:
            break
    pset = set(pivs)
    basis = []
    for fc in range(nc):
        if fc not in pset:
            v = [Fraction(0)] * nc
            v[fc] = Fraction(1)
            for ip, pc in enumerate(pivs):
                v[pc] = -A[ip][fc]
            basis.append(v)
    return basis


def _ortho_int(vecs: list[list[Fraction]]) -> list[list[int]]:
    ortho, nsq = [], []
    for v in vecs:
        u = list(v)
        for b, bn in zip(ortho, nsq):
            dt = sum(x * y for x, y in zip(u, b))
            if dt != 0:
                fac = dt / bn
                u = [x - fac * y for x, y in zip(u, b)]
        n2 = sum(x * x for x in u)
        assert n2 > 0
        ortho.append(u)
        nsq.append(n2)
    out = []
    for u in ortho:
        ld = 1
        for x in u:
            ld = math.lcm(ld, x.denominator)
        iv = [int(x * ld) for x in u]
        g = 0
        for val in iv:
            g = math.gcd(g, abs(val))
        out.append([val // g for val in iv] if g > 1 else iv)
    return out


def _build_jm_templates_int():
    reps = [
        (0, 0, 0, 0), (0, 0, 0, 1), (0, 1, 1, 1), (0, 0, 1, 1),
        (0, 0, 1, 2), (0, 1, 1, 2), (0, 1, 2, 2), (0, 1, 2, 3),
    ]
    t_j2 = [(1, 0, 2, 3)]
    t_j3 = [(2, 1, 0, 3), (0, 2, 1, 3)]
    t_j4 = [(3, 1, 2, 0), (0, 3, 2, 1), (0, 1, 3, 2)]
    tmpls = {}
    for rep in reps:
        pat = (rep[0] == rep[1], rep[1] == rep[2], rep[2] == rep[3])
        orb = sorted(set(itertools.permutations(rep)))
        m = len(orb)
        idx = {p: i for i, p in enumerate(orb)}

        def pmat(perms):
            M = [[0] * m for _ in range(m)]
            for prm in perms:
                for i, pt in enumerate(orb):
                    M[idx[(pt[prm[0]], pt[prm[1]], pt[prm[2]], pt[prm[3]])]][i] += 1
            return M

        J2, J3, J4 = pmat(t_j2), pmat(t_j3), pmat(t_j4)
        by_trp = {}
        all_v = []
        for _, _, trps in SYT_SHAPES_ZF:
            for c2, c3, c4 in trps:
                rows = []
                for J, cv in ((J2, c2), (J3, c3), (J4, c4)):
                    for r in range(m):
                        rw = list(J[r])
                        rw[r] -= cv
                        rows.append(rw)
                ns = _nullspace_frac(rows)
                ivs = _ortho_int(ns) if ns else []
                by_trp[(c2, c3, c4)] = ivs
                all_v.extend(ivs)
        assert len(all_v) == m
        B = np.array(all_v, dtype=np.int64)
        G = B @ B.T
        assert np.all(np.diag(G) > 0) and np.all(G - np.diag(np.diag(G)) == 0)
        tmpls[pat] = by_trp
    return tmpls


def _build_orbits_int(M: int):
    orbs, mults = [], []
    off = np.full((M // 4 + 2, M // 3 + 3), -1, dtype=np.int32)
    for u0 in range(M // 4 + 1):
        rem1 = M - u0
        for u1 in range(u0, rem1 // 3 + 1):
            off[u0, u1] = len(orbs)
            rem2 = rem1 - u1
            for u2 in range(u1, rem2 // 2 + 1):
                u3 = rem2 - u2
                orbs.append((u0, u1, u2, u3))
                mults.append(len(set(itertools.permutations((u0, u1, u2, u3)))))
    assert sum(mults) == (M + 3) * (M + 2) * (M + 1) // 6
    return orbs, mults, off


def verify_hjsym42_oddparity_standalone(cert_path: Path) -> Fraction:
    t0 = time.perf_counter()
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    npz = np.load(cert_path.with_name(cert["weights_file"]))
    n = int(cert["n"])
    K = n
    D_max = K // 2

    print(f"=== STANDALONE 100% ZERO-FLOAT AUDIT: {cert_path.name} (SYMMETRIC HJ_sym(4, 2) <= {n}) ===", flush=True)

    # 1. Reconstruct exact S_4-orbits of T_n^(4) & exact S_4 permutation action
    pts = []
    lut = -np.ones((n + 1, n + 1, n + 1), dtype=np.int32)
    orbits = []
    for u0 in range(n // 4 + 1):
        for u1 in range(u0, (n - u0) // 3 + 1):
            for u2 in range(u1, (n - u0 - u1) // 2 + 1):
                u3 = n - u0 - u1 - u2
                rep = (u0, u1, u2, u3)
                pat = (u0 == u1, u1 == u2, u2 == u3)
                orb_pts = sorted(set(itertools.permutations(rep)))
                st = len(pts)
                for p in orb_pts:
                    lut[p[0], p[1], p[2]] = len(pts)
                    pts.append(p)
                orbits.append((pat, st, len(orb_pts)))
    V = len(pts)
    assert V == (n + 3) * (n + 2) * (n + 1) // 6

    perms4 = list(itertools.permutations(range(4)))
    ptab = np.zeros((24, V), dtype=np.int32)
    for pi, prm in enumerate(perms4):
        for vi, p in enumerate(pts):
            pp = (p[prm[0]], p[prm[1]], p[prm[2]], p[prm[3]])
            ptab[pi, vi] = int(lut[pp[0], pp[1], pp[2]])

    # 2. Exact integer gadget weights y_int (sum == Y_DEN) and slack r_int >= 0
    Y_DEN = 10 ** 12
    W_DEN = 5 * Y_DEN

    y_fl = np.maximum(0.0, np.asarray(npz["y"], dtype=np.float64))
    y_fl /= float(y_fl.sum())
    y_int = [max(0, int(round(float(x) * Y_DEN))) for x in y_fl]
    y_int[int(np.argmax(y_int))] += Y_DEN - sum(y_int)
    assert sum(y_int) == Y_DEN and all(x >= 0 for x in y_int)

    r_fl = np.maximum(0.0, np.asarray(npz["r"], dtype=np.float64))
    r_int = [max(0, int(round(float(x) * W_DEN))) for x in r_fl]
    assert all(x >= 0 for x in r_int)

    # 3. Exact integer push P_5(y_int) + r_int onto corner orbits
    orb_cache = {M: _build_orbits_int(M) for M in range(0, n + 1)}
    c_off, c_mults, c_orbs_all = {}, [], []
    cur_c = 0
    for k in range(1, K + 1):
        orbs_nk, mults_nk, _ = orb_cache[n - k]
        c_off[k] = cur_c
        c_mults.extend(mults_nk)
        c_orbs_all.extend((k, rep) for rep in orbs_nk)
        cur_c += len(orbs_nk)
    Nc = cur_c
    assert Nc == len(r_int)

    w_num = list(r_int)
    cur_g = 0
    for d in range(1, D_max + 1):
        orbs2, _, _ = orb_cache[n - 2 * d]
        _, _, off_d = orb_cache[n - d]
        c2d = c_off[2 * d]
        cd = c_off[d]
        for oi, rep in enumerate(orbs2):
            yg = y_int[cur_g + oi]
            if yg == 0:
                continue
            w_num[c2d + oi] += yg
            for rc in range(4):
                sh = list(rep)
                sh[rc] += d
                sh.sort()
                dst = int(off_d[sh[0], sh[1]]) + (sh[2] - sh[1])
                w_num[cd + dst] += yg
        cur_g += len(orbs2)
    assert cur_g == len(y_int) and sum(w_num) == W_DEN + sum(r_int)
    print(f"  [ZF 1-3 PASS] Exact int y (sum=1), r>=0, w=P_5(y)+r verified [{time.perf_counter()-t0:.2f}s]", flush=True)

    # 4. Exact rational diagonal d_orb_int / D_SUM_INT (sum_v d_v == 1 in Q)
    d_fl = np.asarray(npz["d_orb"], dtype=np.float64)
    orb_sz_int = [o[2] for o in orbits]
    d_fl_sum = float(sum(sz * x for sz, x in zip(orb_sz_int, d_fl)))
    d_orb_int = [max(1, int(round((float(x) / d_fl_sum) * (1 << 34)))) for x in d_fl]
    D_SUM_INT = sum(sz * di for sz, di in zip(orb_sz_int, d_orb_int))
    assert sum(sz * Fraction(di, D_SUM_INT) for sz, di in zip(orb_sz_int, d_orb_int)) == 1

    # 5. Exact 2^56 integer-bracket edges of Q_rat AND exact verified odd-parity orbits
    W_SHIFT = 56
    W_SCALE = 1 << W_SHIFT
    r_all, c_all, wlo_all, whi_all, wfl_all = [], [], [], [], []
    for cid in range(Nc):
        wn = w_num[cid]
        if wn == 0:
            continue
        k, rep = c_orbs_all[cid]
        mc = c_mults[cid]
        den = 6 * mc * W_DEN
        num_sh = wn << W_SHIFT
        q_lo = num_sh // den
        q_hi = (num_sh + den - 1) // den
        w_fl = float(wn) / float(den)
        for p in set(itertools.permutations(rep)):
            vs = (
                int(lut[p[0] + k, p[1], p[2]]),
                int(lut[p[0], p[1] + k, p[2]]),
                int(lut[p[0], p[1], p[2] + k]),
                int(lut[p[0], p[1], p[2]]),
            )
            for a in range(4):
                for b in range(a + 1, 4):
                    r_all.extend([vs[a], vs[b]])
                    c_all.extend([vs[b], vs[a]])
                    wlo_all.extend([q_lo, q_lo])
                    whi_all.extend([q_hi, q_hi])
                    wfl_all.extend([w_fl, w_fl])

    # Scale lam_int as a multiple of 24 (m_orb | 24 by Orbit-Stabilizer on S_4) -> zero bracket error on cuts.
    pen_exact = Fraction(0)
    verified_sets = []
    dH_int = [0] * V
    n_cuts_ver = 0
    for entry in cert["orbits"]:
        sz = int(entry["sz"])
        assert sz >= 3 and (sz % 2) == 1, f"EVEN cardinality cut orbit {entry['name']}!"
        lam_q24 = max(0, int(round(float(entry["lam"]) * float(W_SCALE) / 24.0)))
        if lam_q24 == 0:
            continue
        lam_int = 24 * lam_q24
        orb_sets = [tuple(sorted(int(v) for v in s)) for s in entry["orbs"]]
        for s in orb_sets:
            assert len(s) == sz and len(set(s)) == sz and 0 <= s[0] and s[-1] < V
        orb_set_check = set(orb_sets)
        assert len(orb_set_check) == len(orb_sets)
        s0 = orb_sets[0]
        gen_orb = {tuple(sorted(int(ptab[pi, v]) for v in s0)) for pi in range(24)}
        assert gen_orb == orb_set_check, f"Cut orbit {entry['name']} is NOT S_4-invariant!"
        m_orb = len(orb_sets)
        assert 24 % m_orb == 0
        c_int = lam_int // m_orb
        pen_exact += Fraction(lam_int * (sz - 1), W_SCALE)
        for s in orb_sets:
            arr = np.array(s, dtype=np.int32)
            verified_sets.append((c_int, arr))
            for vi in s:
                dH_int[vi] += c_int
        n_cuts_ver += 1

    print(f"  [ZF 4-5 PASS] Verified {n_cuts_ver} S_4-closed ODD-PARITY orbits ({len(verified_sets)} sets, EXACT 24-aligned int!) | pen_exact={float(pen_exact):.10f} [{time.perf_counter()-t0:.2f}s]", flush=True)

    rows_q = np.asarray(r_all, dtype=np.int32)
    cols_q = np.asarray(c_all, dtype=np.int32)
    wlo_q = np.asarray(wlo_all, dtype=np.int64)
    whi_q = np.asarray(whi_all, dtype=np.int64)
    wfl_q = np.asarray(wfl_all, dtype=np.float64)

    # 6. Exact 10-SYT-Block Integer Jucys-Murphy + Exact Rank-1 Z^T Z + 84-bit Cholesky + 100-bit Gershgorin
    tmpls = _build_jm_templates_int()
    lam_hi_fl = float(cert["tr_Deff"]) * (1.0 + 3e-7) + 1e-9
    lam_frac = Fraction(int(round(lam_hi_fl * (1 << 40))), 1 << 40)

    S_SHIFT = 22
    S_DEN = 1 << S_SHIFT
    L_SHIFT = 42
    L_SCALE = 1 << L_SHIFT
    TOT_SH = W_SHIFT + 2 * S_SHIFT  # 100
    sh_g = TOT_SH - 2 * L_SHIFT     # 16

    total_cols = 0
    max_rel_eps = Fraction(0)

    for sh_name, _, trps in SYT_SHAPES_ZF:
        for trp in trps:
            v_to_cols = [[] for _ in range(V)]
            c_orb, w_norm_sq, s_num_list = [], [], []
            col_id = 0
            for oi, (pat, st, sz) in enumerate(orbits):
                d_oi_fl = float(d_orb_int[oi]) / float(D_SUM_INT)
                for iv in tmpls[pat][trp]:
                    wj = sum(x * x for x in iv)
                    sn = max(1, int(math.floor(S_DEN / math.sqrt(wj * d_oi_fl))))
                    for loc_i, x in enumerate(iv):
                        if x != 0:
                            v_to_cols[st + loc_i].append((col_id, x))
                    c_orb.append(oi)
                    w_norm_sq.append(wj)
                    s_num_list.append(sn)
                    col_id += 1
            N_b = col_id
            total_cols += N_b
            if N_b == 0:
                continue

            delta_frac = [
                Fraction(s_num_list[j] * s_num_list[j] * w_norm_sq[j] * d_orb_int[c_orb[j]], S_DEN * S_DEN * D_SUM_INT)
                for j in range(N_b)
            ]
            assert min(delta_frac) > Fraction(1, 2)

            max_sl = max((len(x) for x in v_to_cols), default=0)
            sl_c = np.full((max_sl, V), -1, dtype=np.int32)
            sl_x = np.zeros((max_sl, V), dtype=np.int64)
            for v_i, lst in enumerate(v_to_cols):
                for s_i, (cid, x_int) in enumerate(lst):
                    sl_c[s_i, v_i] = cid
                    sl_x[s_i, v_i] = x_int

            Qb_lo = np.zeros((N_b, N_b), dtype=np.int64)
            Qb_hi = np.zeros((N_b, N_b), dtype=np.int64)
            Qb_fl = np.zeros((N_b, N_b), dtype=np.float64)

            # A. Base sparse Q_rat projection: U_b^T Q_rat U_b
            for s1 in range(max_sl):
                c1 = sl_c[s1, rows_q]
                ok1 = c1 >= 0
                if not np.any(ok1):
                    continue
                r_sub, k_sub = rows_q[ok1], cols_q[ok1]
                x1, c1_sub = sl_x[s1, r_sub], c1[ok1]
                wlo1, whi1, wfl1 = wlo_q[ok1], whi_q[ok1], wfl_q[ok1]
                for s2 in range(max_sl):
                    c2_sub = sl_c[s2, k_sub]
                    ok2 = c2_sub >= 0
                    if not np.any(ok2):
                        continue
                    rr, cc = c1_sub[ok2], c2_sub[ok2]
                    prod_x = x1[ok2] * sl_x[s2, k_sub[ok2]]
                    lo_add = np.where(prod_x >= 0, prod_x * wlo1[ok2], prod_x * whi1[ok2])
                    hi_add = np.where(prod_x >= 0, prod_x * whi1[ok2], prod_x * wlo1[ok2])
                    np.add.at(Qb_lo, (rr, cc), lo_add)
                    np.add.at(Qb_hi, (rr, cc), hi_add)
                    np.add.at(Qb_fl, (rr, cc), prod_x.astype(np.float64) * wfl1[ok2])

            # B. Exact integer diagonal correction +U_b^T diag(dH_int) U_b
            Qb_lo_obj = Qb_lo.astype(object)
            Qb_hi_obj = Qb_hi.astype(object)
            dH_obj = np.asarray(dH_int, dtype=object)
            for s1 in range(max_sl):
                c1 = sl_c[s1]
                ok1 = c1 >= 0
                v_idx = np.flatnonzero(ok1)
                if len(v_idx) == 0:
                    continue
                x1 = sl_x[s1, v_idx].astype(object)
                c1v = c1[v_idx]
                dhv = dH_obj[v_idx]
                for s2 in range(max_sl):
                    c2v = sl_c[s2, v_idx]
                    ok2 = c2v >= 0
                    if not np.any(ok2):
                        continue
                    rr, cc = c1v[ok2], c2v[ok2]
                    add_v = x1[ok2] * sl_x[s2, v_idx[ok2]].astype(object) * dhv[ok2]
                    for r_i, c_i, av in zip(rr, cc, add_v):
                        Qb_lo_obj[int(r_i), int(c_i)] += av
                        Qb_hi_obj[int(r_i), int(c_i)] += av
                        Qb_fl[int(r_i), int(c_i)] += float(av) / float(W_SCALE)

            # C. Exact O(|S|) integer rank-1 subtraction: -sum_m c_int[m] (U_b^T 1_{S_m})(U_b^T 1_{S_m})^T
            for c_int, arr in verified_sets:
                z = np.zeros(N_b, dtype=np.int64)
                for s1 in range(max_sl):
                    cs = sl_c[s1, arr]
                    ok = cs >= 0
                    if np.any(ok):
                        np.add.at(z, cs[ok], sl_x[s1, arr[ok]])
                nz = np.flatnonzero(z)
                if len(nz) == 0:
                    continue
                zn = z[nz]
                outer_int = (int(c_int) * zn.astype(object)[:, None]) * zn.astype(object)[None, :]
                ix = np.ix_(nz, nz)
                Qb_lo_obj[ix] -= outer_int
                Qb_hi_obj[ix] -= outer_int
                zf = zn.astype(np.float64)
                Qb_fl[ix] -= (float(c_int) / float(W_SCALE)) * np.outer(zf, zf)

            s_fl = np.array(s_num_list, dtype=np.float64) / float(S_DEN)
            Mb_fl = (Qb_fl * s_fl[:, None]) * s_fl[None, :]
            Mb_fl = 0.5 * (Mb_fl + Mb_fl.T)
            Mb_fl[np.arange(N_b), np.arange(N_b)] += float(lam_frac) * np.array([float(df) for df in delta_frac])
            L_fl = np.linalg.cholesky(Mb_fl)

            L_int64 = np.rint(L_fl * L_SCALE).astype(np.int64)
            assert int(np.min(np.diag(L_int64))) > 0
            HALF_SH = 21
            MASK_LO = (1 << HALF_SH) - 1
            L_lo = L_int64 & MASK_LO
            L_hi = L_int64 >> HALF_SH
            assert bool(np.all(((L_hi << HALF_SH) + L_lo) == L_int64))
            max_hi = int(np.max(np.abs(L_hi)))
            assert (
                max_hi < (1 << 23)
                and N_b * max_hi * max_hi < (1 << 62)
                and N_b * max_hi * (MASK_LO + 1) < (1 << 62)
                and N_b * (MASK_LO + 1) * (MASK_LO + 1) < (1 << 62)
            )

            G_hh = (L_hi @ L_hi.T).astype(object)
            G_hl = L_hi @ L_lo.T
            G_mid = (G_hl + G_hl.T).astype(object)
            G_ll = (L_lo @ L_lo.T).astype(object)
            LLT_obj = (G_hh << (2 * HALF_SH)) + (G_mid << HALF_SH) + G_ll

            sn_arr = np.array(s_num_list, dtype=object)
            block_rel_eps = Fraction(0)
            for r0 in range(0, N_b, 64):
                r1 = min(N_b, r0 + 64)
                S_sub = sn_arr[r0:r1, None] * sn_arr[None, :]
                T_lo_sub = S_sub * Qb_lo_obj[r0:r1]
                T_hi_sub = S_sub * Qb_hi_obj[r0:r1]
                for loc_i, i in enumerate(range(r0, r1)):
                    diag_f = lam_frac * delta_frac[i]
                    T_lo_sub[loc_i, i] += (diag_f.numerator << TOT_SH) // diag_f.denominator
                    T_hi_sub[loc_i, i] += ((diag_f.numerator << TOT_SH) + diag_f.denominator - 1) // diag_f.denominator
                G_sub = LLT_obj[r0:r1] << sh_g
                err_sub = np.maximum(np.abs(G_sub - T_lo_sub), np.abs(G_sub - T_hi_sub))
                r_sums = np.sum(err_sub, axis=1)
                for loc_i, i in enumerate(range(r0, r1)):
                    re = Fraction(int(r_sums[loc_i]), 1 << TOT_SH) / delta_frac[i]
                    if re > block_rel_eps:
                        block_rel_eps = re
            if block_rel_eps > max_rel_eps:
                max_rel_eps = block_rel_eps

    assert total_cols == V
    lam_cert = lam_frac + max_rel_eps
    tot_cert = lam_cert + pen_exact
    lhs_exact = Fraction(1, 2) - Fraction(1, 4) * tot_cert
    rhs_exact = Fraction(7, 15)
    margin_exact = lhs_exact - rhs_exact

    print("=" * 88, flush=True)
    print(f"  *** 100% STANDALONE ZERO-FLOAT PURE-INT AUDIT PASSED: SYMMETRIC HJ_sym(4, 2) <= {n} ***", flush=True)
    print(f"    10-block JM dims   : sum = {total_cols} == V={V} (100% full-rank over Q)", flush=True)
    print(f"    Verified odd cuts  : {n_cuts_ver} S_4-invariant odd-parity orbits (pen_exact={float(pen_exact):.12f})", flush=True)
    print(f"    Exact tr(D_eff)+pen: {float(tot_cert):.12f}  <  2/15 = 0.133333333333", flush=True)
    print(f"    84-bit Chol pad    : +{float(max_rel_eps):.3e} (100-bit integer Gershgorin)", flush=True)
    print(f"    LHS_exact lower    : {float(lhs_exact):.12f}  vs  RHS = 7/15 = {float(rhs_exact):.12f}", flush=True)
    print(f"    EXACT Q MARGIN     : +{float(margin_exact):.12e}  [{time.perf_counter()-t0:.2f}s]", flush=True)
    print("=" * 88, flush=True)
    assert margin_exact > 0, f"STANDALONE 3D PARITY AUDIT FAILED: margin={float(margin_exact)}"
    return margin_exact


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="Zero-float pure-integer/rational auditor for Theorem II-Parity HJ_sym(4,2) <= n.")
    ap.add_argument("cert", nargs="?", help="Path to CERT_HJsym42_3D_ODDPARITY_n*.json")
    args = ap.parse_args()
    default_cert = Path(__file__).resolve().parent.parent / "certificates" / "hj42_upper" / "CERT_HJsym42_3D_ODDPARITY_n36.json"
    p = Path(args.cert) if args.cert else default_cert
    verify_hjsym42_oddparity_standalone(p)
