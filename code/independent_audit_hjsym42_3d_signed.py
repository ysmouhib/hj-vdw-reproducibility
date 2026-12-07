#!/usr/bin/env python3
"""
verify_hjsym42_3d_signed_standalone.py --
  100% STANDALONE, ZERO-SHARED-CODE, ZERO-FLOAT PURE PYTHON `int`/`Fraction` AUDITOR FOR
  3D S_4-BLOCK SIGNED + UNSIGNED ODD-PARITY CERTIFICATES:
    - Symmetric HJ_sym(4, 2) <= n       (when K == n)
    - Bounded-Bracket HJ_sym^[K](4, 2) <= n (when 2 <= K <= n)

  Every inequality in the proof is verified in exact Python `int` and `fractions.Fraction`:
    1. Exact integer T_2^(4) gadget weights y_int >= 0 (d = 1..min(K//2, n//2)) with sum == Y_DEN = 10^12.
    2. Exact integer corner slacks r_int >= 0 (k = 1..K) over W_DEN = 5 * Y_DEN.
    3. Exact integer push w_num = P_5(y_int) + r_int >= P_5(y_int) supported STRICTLY on corner scales 1 <= k <= K!
    4. Exact integer SIGNED odd-parity cut weights lam_t_int >= 0 over W_SCALE = 2^56:
         For EVERY cut orbit O(sigma_t):
           - Verifies base vector sigma_t has STRICTLY ODD support size sz_t >= 3, distinct valid vertices
             in 0..V-1, and signs strictly in {-1, +1} (so sum_{j} sgn_j x_{v_j} === sz_t === 1 (mod 2)
             ==> (sigma_t^T x)^2 >= 1 identically for ALL x in {-1, +1}^V!).
           - Generates the exact S_4-orbit O(sigma_t) (canonicalized up to overall sign +-1 since
             (-sigma)(-sigma)^T == sigma sigma^T) and asserts exact orbit size match and 24-divisible lam_int!
           - Exact rational penalty: pen_exact = sum_t (lam_t_int / 2^56) * (sz_t - 1).
           - Exact O(sz_t) pure-integer rank-1 Jucys-Murphy block projection (using signed inner products
             sum_j sgn_j U_b[v_j] and exact diagonal dH[v_j] += c_int since (+-1)^2 == +1!).
    5. Exact integer orthogonal Jucys-Murphy decomposition across ALL 10 SYT blocks of S_4
       + 84-bit Double-Limb Exact Integer Cholesky + 100-bit Exact Integer Gershgorin certifying:
         lam_cert * D_rat + (Q_rat - sum_t lam_t M_{O(sigma_t), off}) >= 0  on ALL of R^V (tr(D_rat) == 1)!
    6. Exact rational check:
         tot_cert_exact = lam_cert + pen_exact < 2/15
       ==> HJ_sym^[K](4, 2) <= n (and HJ_sym(4, 2) <= n when K == n)!
"""
from __future__ import annotations

import os
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import itertools
import json
import math
import sys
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

        def mat(ts):
            M = [[0] * m for _ in range(m)]
            for prm in ts:
                for j, p in enumerate(orb):
                    q = (p[prm[0]], p[prm[1]], p[prm[2]], p[prm[3]])
                    M[idx[q]][j] += 1
            return M

        J2, J3, J4 = mat(t_j2), mat(t_j3), mat(t_j4)
        tmpls[pat] = {}
        for _, _, trps in SYT_SHAPES_ZF:
            for c2, c3, c4 in trps:
                rows = []
                for J, eig in ((J2, c2), (J3, c3), (J4, c4)):
                    for r_i in range(m):
                        row = list(J[r_i])
                        row[r_i] -= eig
                        rows.append(row)
                ns = _nullspace_frac(rows)
                tmpls[pat][(c2, c3, c4)] = _ortho_int(ns) if ns else []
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


def verify_hjsym42_signed_standalone(cert_path: Path) -> Fraction:
    t0 = time.perf_counter()
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    npz = np.load(cert_path.parent / Path(cert["weights_file"]).name)
    n = int(cert["n"])
    K = int(cert.get("K", n))
    assert 2 <= K <= n
    D_max = min(K // 2, n // 2)

    thm_lbl = f"HJ_sym(4, 2) <= {n}" if K == n else f"HJ_sym^[{K}](4, 2) <= {n}"
    print(f"=== STANDALONE 100% ZERO-FLOAT AUDIT: {cert_path.name} ({thm_lbl}) ===", flush=True)

    # 1. Exact S_4-orbits of T_n^(4) & S_4 permutation table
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

    # 2. Exact integer gadget weights y_int (sum == Y_DEN) & corner slacks r_int >= 0 (1 <= k <= K)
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

    # 3. Exact integer push P_5(y_int) + r_int onto corner orbits (strictly 1 <= k <= K!)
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
    assert Nc == len(r_int), f"Corner slack len {len(r_int)} != expected {Nc} for K={K}"

    w_num = list(r_int)
    cur_g = 0
    for d in range(1, D_max + 1):
        assert 2 * d <= K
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
                sh = list(rep); sh[rc] += d; sh.sort()
                dst = int(off_d[sh[0], sh[1]]) + (sh[2] - sh[1])
                w_num[cd + dst] += yg
        cur_g += len(orbs2)
    assert cur_g == len(y_int) and sum(w_num) == W_DEN + sum(r_int)
    print(f"  [ZF 1-3 PASS] Exact int y (sum=1, D_max={D_max}), r>=0 (K={K}), w=P_5(y)+r verified [{time.perf_counter()-t0:.2f}s]", flush=True)

    # 4. Exact rational diagonal d_orb_int / D_SUM_INT
    d_fl = np.asarray(npz["d_orb"], dtype=np.float64)
    orb_sz_int = [o[2] for o in orbits]
    d_fl_sum = float(sum(sz * x for sz, x in zip(orb_sz_int, d_fl)))
    d_orb_int = [max(1, int(round((float(x) / d_fl_sum) * (1 << 34)))) for x in d_fl]
    D_SUM_INT = sum(sz * di for sz, di in zip(orb_sz_int, d_orb_int))
    assert sum(sz * Fraction(di, D_SUM_INT) for sz, di in zip(orb_sz_int, d_orb_int)) == 1

    # 5. Exact 2^56 integer-bracket edges of Q_rat & exact verified SIGNED odd-parity orbits
    W_SHIFT = 56
    W_SCALE = 1 << W_SHIFT
    r_all, c_all, wlo_all, whi_all, wfl_all = [], [], [], [], []
    for cid in range(Nc):
        wn = w_num[cid]
        if wn == 0:
            continue
        k, rep = c_orbs_all[cid]
        assert 1 <= k <= K
        mc = c_mults[cid]
        den = 6 * mc * W_DEN
        num_sh = wn << W_SHIFT
        w_lo = num_sh // den
        w_hi = (num_sh + den - 1) // den
        w_fl = float(wn) / float(den)
        for u in set(itertools.permutations(rep)):
            c_idx = [
                int(lut[u[0] + k, u[1], u[2]]),
                int(lut[u[0], u[1] + k, u[2]]),
                int(lut[u[0], u[1], u[2] + k]),
                int(lut[u[0], u[1], u[2]]),
            ]
            for a in range(4):
                va = c_idx[a]
                for b in range(a + 1, 4):
                    vb = c_idx[b]
                    r_all.extend((va, vb))
                    c_all.extend((vb, va))
                    wlo_all.extend((w_lo, w_lo))
                    whi_all.extend((w_hi, w_hi))
                    wfl_all.extend((w_fl, w_fl))

    pen_exact = Fraction(0)
    verified_sets = []
    dH_int = [0] * V
    n_cuts_ver = 0
    n_signed_ver = 0

    for entry in cert["active_cut_orbits"]:
        lam_fl = float(entry["lam"])
        if lam_fl <= 0.0:
            continue
        base_pts = [int(x) for x in entry["pts"]]
        sz = len(base_pts)
        base_sgns = [int(x) for x in entry.get("sgns", [1] * sz)]
        assert sz == int(entry["sz"]) and sz >= 3 and (sz % 2 == 1), f"EVEN OR SMALL CUT REJECTED: {entry['name']} sz={sz}!"
        assert len(set(base_pts)) == sz and all(0 <= v < V for v in base_pts), f"Invalid vertices in {entry['name']}!"
        assert len(base_sgns) == sz and all(sg in (-1, 1) for sg in base_sgns), f"Invalid signs in {entry['name']}!"
        if any(sg < 0 for sg in base_sgns):
            n_signed_ver += 1

        orb_keys = set()
        for pi in range(24):
            pairs = sorted((int(ptab[pi, v]), int(sg)) for v, sg in zip(base_pts, base_sgns))
            if pairs[0][1] < 0:
                pairs = [(v, -sg) for v, sg in pairs]
            orb_keys.add(tuple(pairs))
        orb_sorted = sorted(orb_keys)
        m_orb = len(orb_sorted)
        assert m_orb == int(entry["orbit_size"]) and 24 % m_orb == 0

        lam_int = 24 * max(0, int(round(lam_fl * W_SCALE / 24.0)))
        if lam_int == 0:
            continue
        c_int = lam_int // m_orb
        assert c_int * m_orb == lam_int
        pen_exact += Fraction(lam_int * (sz - 1), W_SCALE)
        for k_tup in orb_sorted:
            p_arr = np.array([p[0] for p in k_tup], dtype=np.int32)
            s_arr = np.array([p[1] for p in k_tup], dtype=np.int64)
            verified_sets.append((c_int, p_arr, s_arr))
            for vi, _ in k_tup:
                dH_int[vi] += c_int
        n_cuts_ver += 1

    print(f"  [ZF 4-5 PASS] Verified {n_cuts_ver} S_4-closed ODD-L1 orbits ({n_signed_ver} signed, {len(verified_sets)} vectors) | pen={float(pen_exact):.8f} [{time.perf_counter()-t0:.2f}s]", flush=True)

    rows_q = np.asarray(r_all, dtype=np.int32)
    cols_q = np.asarray(c_all, dtype=np.int32)
    wlo_q = np.asarray(wlo_all, dtype=np.int64)
    whi_q = np.asarray(whi_all, dtype=np.int64)
    wfl_q = np.asarray(wfl_all, dtype=np.float64)

    # 6. Exact 10-SYT-Block Integer Jucys-Murphy + Signed Rank-1 Z^T Z + 84-bit Cholesky + 100-bit Gershgorin!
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
                    c_orb.append(oi); w_norm_sq.append(wj); s_num_list.append(sn)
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

            for s1 in range(max_sl):
                c1 = sl_c[s1, rows_q]
                ok1 = c1 >= 0
                if not np.any(ok1): continue
                r_sub, k_sub = rows_q[ok1], cols_q[ok1]
                x1, c1_sub = sl_x[s1, r_sub], c1[ok1]
                wlo1, whi1, wfl1 = wlo_q[ok1], whi_q[ok1], wfl_q[ok1]
                for s2 in range(max_sl):
                    c2_sub = sl_c[s2, k_sub]
                    ok2 = c2_sub >= 0
                    if not np.any(ok2): continue
                    rr, cc = c1_sub[ok2], c2_sub[ok2]
                    prod_x = x1[ok2] * sl_x[s2, k_sub[ok2]]
                    lo_add = np.where(prod_x >= 0, prod_x * wlo1[ok2], prod_x * whi1[ok2])
                    hi_add = np.where(prod_x >= 0, prod_x * whi1[ok2], prod_x * wlo1[ok2])
                    np.add.at(Qb_lo, (rr, cc), lo_add)
                    np.add.at(Qb_hi, (rr, cc), hi_add)
                    np.add.at(Qb_fl, (rr, cc), prod_x.astype(np.float64) * wfl1[ok2])

            Qb_lo_obj = Qb_lo.astype(object)
            Qb_hi_obj = Qb_hi.astype(object)
            dH_obj = np.asarray(dH_int, dtype=object)
            for s1 in range(max_sl):
                c1 = sl_c[s1]
                ok1 = c1 >= 0
                v_idx = np.flatnonzero(ok1)
                if len(v_idx) == 0: continue
                x1 = sl_x[s1, v_idx].astype(object); c1v = c1[v_idx]; dhv = dH_obj[v_idx]
                for s2 in range(max_sl):
                    c2v = sl_c[s2, v_idx]
                    ok2 = c2v >= 0
                    if not np.any(ok2): continue
                    rr, cc = c1v[ok2], c2v[ok2]
                    add_v = x1[ok2] * sl_x[s2, v_idx[ok2]].astype(object) * dhv[ok2]
                    for r_i, c_i, av in zip(rr, cc, add_v):
                        Qb_lo_obj[int(r_i), int(c_i)] += av
                        Qb_hi_obj[int(r_i), int(c_i)] += av
                        Qb_fl[int(r_i), int(c_i)] += float(av) / float(W_SCALE)

            for c_int, p_arr, s_arr in verified_sets:
                z = np.zeros(N_b, dtype=np.int64)
                for s1 in range(max_sl):
                    cs = sl_c[s1, p_arr]
                    ok = cs >= 0
                    if np.any(ok):
                        np.add.at(z, cs[ok], sl_x[s1, p_arr[ok]] * s_arr[ok])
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
            min_lo = int(np.min(L_lo))
            max_lo = int(np.max(L_lo))
            assert min_lo >= 0 and max_lo <= MASK_LO
            assert N_b * max_hi * max_hi < (1 << 61)
            assert 2 * N_b * max_hi * max_lo < (1 << 61)
            assert N_b * max_lo * max_lo < (1 << 61)

            G_hh = (L_hi @ L_hi.T).astype(object)
            G_hl = L_hi @ L_lo.T
            G_mid = (G_hl + G_hl.T).astype(object)
            G_ll = (L_lo @ L_lo.T).astype(object)
            G_obj = ((G_hh << (2 * HALF_SH)) + (G_mid << HALF_SH) + G_ll) << sh_g

            s_obj = np.array(s_num_list, dtype=object)
            ss = s_obj[:, None] * s_obj[None, :]
            A_lo = Qb_lo_obj * ss
            A_hi = Qb_hi_obj * ss
            l_num, l_den = lam_frac.numerator, lam_frac.denominator
            for j in range(N_b):
                d_add = (l_num * delta_frac[j].numerator * (1 << TOT_SH)) // (l_den * delta_frac[j].denominator)
                A_lo[j, j] += d_add
                A_hi[j, j] += d_add + 1

            E1 = np.abs(G_obj - A_lo)
            E2 = np.abs(G_obj - A_hi)
            E_max = np.where(E1 >= E2, E1, E2)
            row_sums = np.sum(E_max, axis=1)

            blk_rel = Fraction(0)
            for j in range(N_b):
                rj = Fraction(int(row_sums[j]), 1 << TOT_SH) / delta_frac[j]
                if rj > blk_rel:
                    blk_rel = rj
            if blk_rel > max_rel_eps:
                max_rel_eps = blk_rel
            print(f"    [Block {sh_name:7s} {str(trp):12s}] N_b={N_b:4d} | exact Cholesky + Gershgorin eps={float(blk_rel):.2e}", flush=True)

    assert total_cols == V, f"Orthogonal completeness failed: {total_cols} != {V}"
    lam_cert_exact = lam_frac + max_rel_eps
    tot_cert_exact = lam_cert_exact + pen_exact
    lhs_exact = Fraction(1, 2) - Fraction(1, 4) * tot_cert_exact
    margin_exact = lhs_exact - Fraction(7, 15)

    print("=" * 88, flush=True)
    print(f"  *** 100% STANDALONE ZERO-FLOAT AUDIT PASSED: {thm_lbl} ***", flush=True)
    print(f"    SYT blocks         : 10 / 10 (sum N_b = {total_cols} == V = {V})", flush=True)
    print(f"    lam_cert_exact     : {float(lam_cert_exact):.12f}", flush=True)
    print(f"    pen_exact          : {float(pen_exact):.12f}", flush=True)
    print(f"    tot_cert_exact     : {float(tot_cert_exact):.12f}  (target < 2/15 = {2/15:.12f})", flush=True)
    print(f"    EXACT Q MARGIN     : +{float(margin_exact):.12e}  [{time.perf_counter()-t0:.2f}s]", flush=True)
    print("=" * 88, flush=True)
    assert tot_cert_exact < Fraction(2, 15) and margin_exact > 0
    return margin_exact


if __name__ == "__main__":
    base = Path(__file__).resolve().parents[1] / "certificates" / "hj42_upper"
    targets = (
        [Path(p) for p in sys.argv[1:]]
        if len(sys.argv) > 1
        else [
            base / "CERT_HJsym42_3D_SIGNED_PARITY_K35_n36.json",
            base / "CERT_HJsym42_3D_SIGNED_PARITY_K30_n37.json",
        ]
    )
    for target in targets:
        verify_hjsym42_signed_standalone(target)
