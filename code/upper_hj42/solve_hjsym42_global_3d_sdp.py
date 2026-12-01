#!/usr/bin/env python3
"""Global Free-(d, y, r) Zero-TV 3D S_4-Block SDP Solver for HJ_sym(4, 2) <= n.

Replaces fixed product profiles by directly optimizing S_4-orbit weights:
  - y >= 0 with sum(y) = 1 on T_2^(4) gadgets (v, d), pushed onto corners via P(y),
  - r >= 0 corner slack,
  - d_o > 0 per-vertex diagonal weights,
subject to D(d) + Q(P(y) + r) >= 0 (certified across all 5 distinct Jucys-Murphy irreps
by dense Cholesky + Gershgorin) with tr(D) < 2/15 = 0.13333333...

Usage:
  python code/upper_hj42/solve_hjsym42_global_3d_sdp.py
"""

from __future__ import annotations

import itertools
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.linalg import eigh as sp_eigh
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, coo_matrix, csr_matrix, vstack

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(Path(__file__).resolve().parent))
from solve_hjsym42_T2_sdp import build_orbits

OUT_DIR = ROOT / "certificates" / "hj42_upper"

SYT_SHAPES = [
    ("4", 1, [(1, 2, 3)]),
    ("1,1,1,1", 1, [(-1, -2, -3)]),
    ("2,2", 2, [(1, -1, 0), (-1, 1, 0)]),
    ("3,1", 3, [(1, 2, -1), (1, -1, 2), (-1, 1, 2)]),
    ("2,1,1", 3, [(1, -1, -2), (-1, 1, -2), (-1, -2, 1)]),
]


def _rref_nullspace_fraction(M_int: list[list[int]]) -> list[list[Fraction]]:
    nrows, ncols = len(M_int), len(M_int[0])
    A = [[Fraction(x) for x in row] for row in M_int]
    pivots: list[int] = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, nrows) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(nrows):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(ncols)]
        pivots.append(c)
        r += 1
        if r == nrows:
            break
    piv_set = set(pivots)
    basis: list[list[Fraction]] = []
    for fc in range(ncols):
        if fc not in piv_set:
            vec = [Fraction(0)] * ncols
            vec[fc] = Fraction(1)
            for idx_p, pc in enumerate(pivots):
                vec[pc] = -A[idx_p][fc]
            basis.append(vec)
    return basis


def _orthogonalize_integer_basis(vecs: list[list[Fraction]]) -> list[list[int]]:
    ortho: list[list[Fraction]] = []
    norms_sq: list[Fraction] = []
    for v in vecs:
        u = list(v)
        for b, b_nsq in zip(ortho, norms_sq):
            dot = sum(x * y for x, y in zip(u, b))
            if dot != 0:
                fac = dot / b_nsq
                u = [x - fac * y for x, y in zip(u, b)]
        nsq = sum(x * x for x in u)
        assert nsq > 0
        ortho.append(u)
        norms_sq.append(nsq)
    int_vecs: list[list[int]] = []
    for u in ortho:
        lcm_d = 1
        for x in u:
            lcm_d = math.lcm(lcm_d, x.denominator)
        iv = [int(x * lcm_d) for x in u]
        g = 0
        for val in iv:
            g = math.gcd(g, abs(val))
        if g > 1:
            iv = [val // g for val in iv]
        int_vecs.append(iv)
    return int_vecs


def precompute_orbit_jm_templates():
    """Exact integer orthogonal Jucys-Murphy basis for each S_4 orbit equality pattern."""
    reps = [
        (0, 0, 0, 0),
        (0, 0, 0, 1),
        (0, 1, 1, 1),
        (0, 0, 1, 1),
        (0, 0, 1, 2),
        (0, 1, 1, 2),
        (0, 1, 2, 2),
        (0, 1, 2, 3),
    ]
    templates = {}
    trans_j2 = [(1, 0, 2, 3)]
    trans_j3 = [(2, 1, 0, 3), (0, 2, 1, 3)]
    trans_j4 = [(3, 1, 2, 0), (0, 3, 2, 1), (0, 1, 3, 2)]
    for rep in reps:
        pat = (rep[0] == rep[1], rep[1] == rep[2], rep[2] == rep[3])
        orb = sorted(set(itertools.permutations(rep)))
        m = len(orb)
        idx = {p: i for i, p in enumerate(orb)}

        def perm_sum_mat(perms):
            M = [[0] * m for _ in range(m)]
            for prm in perms:
                for i, pt in enumerate(orb):
                    q = (pt[prm[0]], pt[prm[1]], pt[prm[2]], pt[prm[3]])
                    M[idx[q]][i] += 1
            return M

        J2, J3, J4 = perm_sum_mat(trans_j2), perm_sum_mat(trans_j3), perm_sum_mat(trans_j4)
        by_triple = {}
        all_cols = []
        for _, _, triples in SYT_SHAPES:
            for c2, c3, c4 in triples:
                rows = []
                for J, cval in ((J2, c2), (J3, c3), (J4, c4)):
                    for r in range(m):
                        row = list(J[r])
                        row[r] -= cval
                        rows.append(row)
                ns = _rref_nullspace_fraction(rows)
                ivecs = _orthogonalize_integer_basis(ns) if ns else []
                by_triple[(c2, c3, c4)] = ivecs
                all_cols.extend(ivecs)
        assert len(all_cols) == m
        templates[pat] = (orb, by_triple)
    return templates


JM_TEMPLATES = precompute_orbit_jm_templates()


def mixing_3d_diag_fast(Q: csr_matrix, rank: int = 24, n_sweeps: int = 90, seed: int = 1) -> np.ndarray:
    """Riemannian Burer-Monteiro mixing diagonal for min tr(D) s.t. D + Q >= 0."""
    V = Q.shape[0]
    rng = np.random.default_rng(seed)
    Vm = rng.standard_normal((V, rank))
    Vm /= np.linalg.norm(Vm, axis=1, keepdims=True)
    perm = rng.permutation(V)
    batches = np.array_split(perm, 16)
    Q_batches = [Q[b] for b in batches]
    for _ in range(n_sweeps):
        for b, Qb in zip(batches, Q_batches):
            G = Qb @ Vm
            nrm = np.linalg.norm(G, axis=1, keepdims=True)
            ok = (nrm > 1e-15).ravel()
            if np.any(ok):
                Vm[b[ok]] = -G[ok] / nrm[ok]
    d_raw = np.linalg.norm(Q @ Vm, axis=1)
    return np.maximum(d_raw, 1e-12)


class Global3DS4Model:
    """Profile-free S_4-invariant 3D simplex geometry and 5-block Jucys-Murphy decomposition."""

    def __init__(self, n: int, K: int | None = None):
        t0 = time.perf_counter()
        self.n = n
        self.K = n if K is None else min(n, K)
        self.D_max = self.K // 2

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
                    orbits.append((rep, pat, st, len(orb_pts)))

        self.V = len(pts)
        self.pts = np.asarray(pts, dtype=np.int32)
        self.lut = lut
        self.orbits = orbits
        self.Nv = len(orbits)
        self.orb_sizes = np.array([o[3] for o in orbits], dtype=np.float64)
        self.v_to_orb = np.empty(self.V, dtype=np.int32)
        for oi, (_, _, st, sz) in enumerate(orbits):
            self.v_to_orb[st : st + sz] = oi

        self.U_hat = []
        self.col_orb = []
        self.mults = [sh[1] for sh in SYT_SHAPES]
        self.shape_names = [sh[0] for sh in SYT_SHAPES]
        for _, _, triples in SYT_SHAPES:
            t0_triple = triples[0]
            rows, cols, vals, c_orb = [], [], [], []
            col_id = 0
            for oi, (_, pat, st, _) in enumerate(orbits):
                _, by_triple = JM_TEMPLATES[pat]
                for iv in by_triple[t0_triple]:
                    nrm = math.sqrt(float(sum(x * x for x in iv)))
                    for loc_i, x in enumerate(iv):
                        if x != 0:
                            rows.append(st + loc_i)
                            cols.append(col_id)
                            vals.append(x / nrm)
                    c_orb.append(oi)
                    col_id += 1
            self.U_hat.append(csc_matrix((vals, (rows, cols)), shape=(self.V, col_id), dtype=np.float64))
            self.col_orb.append(np.array(c_orb, dtype=np.int32))
        assert sum(m * U.shape[1] for m, U in zip(self.mults, self.U_hat)) == self.V

        self.orb_cache = {M: build_orbits(M) for M in range(0, n + 1)}
        self.c_k_off = {}
        c_cursor = 0
        c_orb_sizes_l, v0_l, v1_l, v2_l, v3_l, corb_l = [], [], [], [], [], []
        for k in range(1, self.K + 1):
            orbs_nk, mults_nk, _ = self.orb_cache[n - k]
            Lk = len(orbs_nk)
            self.c_k_off[k] = (c_cursor, Lk)
            c_orb_sizes_l.append(mults_nk.astype(np.float64))
            u_exp, oid_exp = [], []
            for oi in range(Lk):
                rep = tuple(int(x) for x in orbs_nk[oi])
                cid = c_cursor + oi
                for p in set(itertools.permutations(rep)):
                    u_exp.append(p)
                    oid_exp.append(cid)
            u_arr = np.asarray(u_exp, dtype=np.int32)
            v0_l.append(lut[u_arr[:, 0] + k, u_arr[:, 1], u_arr[:, 2]])
            v1_l.append(lut[u_arr[:, 0], u_arr[:, 1] + k, u_arr[:, 2]])
            v2_l.append(lut[u_arr[:, 0], u_arr[:, 1], u_arr[:, 2] + k])
            v3_l.append(lut[u_arr[:, 0], u_arr[:, 1], u_arr[:, 2]])
            corb_l.append(np.asarray(oid_exp, dtype=np.int32))
            c_cursor += Lk

        self.Nc = c_cursor
        self.c_orb_sizes = np.concatenate(c_orb_sizes_l)
        self.C_v0 = np.concatenate(v0_l)
        self.C_v1 = np.concatenate(v1_l)
        self.C_v2 = np.concatenate(v2_l)
        self.C_v3 = np.concatenate(v3_l)
        self.C_orb_id = np.concatenate(corb_l)

        self.g_d_off = {}
        g_cursor = 0
        p_rows, p_cols, p_vals = [], [], []
        for d in range(1, self.D_max + 1):
            orbs2, _, _ = self.orb_cache[n - 2 * d]
            _, _, off_d = self.orb_cache[n - d]
            L2 = len(orbs2)
            self.g_d_off[d] = (g_cursor, L2)
            g_ids = np.arange(g_cursor, g_cursor + L2, dtype=np.int32)
            c2d_start, _ = self.c_k_off[2 * d]
            p_rows.append(np.arange(c2d_start, c2d_start + L2, dtype=np.int32))
            p_cols.append(g_ids)
            p_vals.append(np.full(L2, 0.2, dtype=np.float64))
            cd_start, _ = self.c_k_off[d]
            for rc in range(4):
                sh = orbs2.copy()
                sh[:, rc] += d
                sh = np.sort(sh, axis=1)
                dst = off_d[sh[:, 0], sh[:, 1]] + (sh[:, 2] - sh[:, 1])
                p_rows.append(cd_start + dst)
                p_cols.append(g_ids)
                p_vals.append(np.full(L2, 0.2, dtype=np.float64))
            g_cursor += L2

        self.Ng = g_cursor
        self.P_mat = csc_matrix(
            (np.concatenate(p_vals), (np.concatenate(p_rows), np.concatenate(p_cols))),
            shape=(self.Nc, self.Ng),
            dtype=np.float64,
        )
        assert np.max(np.abs(np.asarray(self.P_mat.sum(axis=0)).ravel() - 1.0)) < 1e-12
        self.build_time = time.perf_counter() - t0

    def cut_coeffs_for_u(self, u: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        d_coeff = np.bincount(self.v_to_orb, weights=u * u, minlength=self.Nv)
        s0, s1, s2, s3 = u[self.C_v0], u[self.C_v1], u[self.C_v2], u[self.C_v3]
        q_c = ((s0 + s1 + s2 + s3) ** 2 - (s0 * s0 + s1 * s1 + s2 * s2 + s3 * s3)) * (1.0 / 6.0)
        w_coeff = np.bincount(self.C_orb_id, weights=q_c, minlength=self.Nc) / self.c_orb_sizes
        return d_coeff, w_coeff

    def build_Q_from_w(self, w_orb_total: np.ndarray) -> csr_matrix:
        wt_per_corner = (w_orb_total / self.c_orb_sizes)[self.C_orb_id]
        nz = wt_per_corner > 1e-16
        wt6 = wt_per_corner[nz] * (1.0 / 6.0)
        v_arrs = [self.C_v0[nz], self.C_v1[nz], self.C_v2[nz], self.C_v3[nz]]
        rows_l, cols_l, vals_l = [], [], []
        for a in range(4):
            for b in range(a + 1, 4):
                rows_l.append(v_arrs[a]); cols_l.append(v_arrs[b]); vals_l.append(wt6)
                rows_l.append(v_arrs[b]); cols_l.append(v_arrs[a]); vals_l.append(wt6)
        return coo_matrix(
            (np.concatenate(vals_l), (np.concatenate(rows_l), np.concatenate(cols_l))),
            shape=(self.V, self.V),
            dtype=np.float64,
        ).tocsr()

    def eval_blocks_scaled(self, Q: csr_matrix, d_orb: np.ndarray, k_eigs: int = 3):
        d_safe = np.maximum(d_orb, 1e-11)
        lam_max = 0.0
        bad_us = []
        for s_idx, U_s in enumerate(self.U_hat):
            N_s = U_s.shape[1]
            if N_s == 0:
                continue
            Qs = (U_s.T @ (Q @ U_s)).toarray()
            Qs = 0.5 * (Qs + Qs.T)
            inv_sq = 1.0 / np.sqrt(d_safe[self.col_orb[s_idx]])
            Ms = -(Qs * inv_sq[:, None]) * inv_sq[None, :]
            k_req = min(k_eigs, N_s)
            evals, evecs = sp_eigh(
                Ms,
                subset_by_index=[N_s - k_req, N_s - 1],
                driver="evr",
                check_finite=False,
            )
            if float(evals[-1]) > lam_max:
                lam_max = float(evals[-1])
            for j in range(k_req - 1, -1, -1):
                ev = float(evals[j])
                if ev > 1.0 + 1e-5:
                    z = evecs[:, j] * inv_sq
                    u = U_s @ z
                    nrm = float(np.linalg.norm(u))
                    if nrm > 1e-15:
                        bad_us.append((ev, u / nrm))
        return lam_max, bad_us

    def certify_cholesky(self, Q: csr_matrix, d_orb: np.ndarray):
        d_norm = np.maximum(d_orb, 1e-14)
        d_norm /= float(np.dot(self.orb_sizes, d_norm))
        Qs_dense = []
        for U_s in self.U_hat:
            if U_s.shape[1] == 0:
                Qs_dense.append(None)
            else:
                Qs = (U_s.T @ (Q @ U_s)).toarray()
                Qs_dense.append(0.5 * (Qs + Qs.T))

        lam_exact = 0.0
        for s_idx, Qs in enumerate(Qs_dense):
            if Qs is None:
                continue
            inv_sq = 1.0 / np.sqrt(d_norm[self.col_orb[s_idx]])
            Ms = -(Qs * inv_sq[:, None]) * inv_sq[None, :]
            ev = float(
                sp_eigh(
                    Ms,
                    subset_by_index=[Qs.shape[0] - 1, Qs.shape[0] - 1],
                    eigvals_only=True,
                    driver="evr",
                    check_finite=False,
                )[0]
            )
            if ev > lam_exact:
                lam_exact = ev

        hi = lam_exact * (1.0 + 1e-11) + 1e-13
        while True:
            ok = True
            eps_max = 0.0
            for s_idx, Qs in enumerate(Qs_dense):
                if Qs is None:
                    continue
                N_s = Qs.shape[0]
                inv_sq = 1.0 / np.sqrt(d_norm[self.col_orb[s_idx]])
                Ad = (Qs * inv_sq[:, None]) * inv_sq[None, :]
                Ad[np.arange(N_s), np.arange(N_s)] += hi
                try:
                    L = np.linalg.cholesky(Ad)
                except np.linalg.LinAlgError:
                    ok = False
                    break
                eps_s = float(np.max(np.sum(np.abs(L @ L.T - Ad), axis=1)))
                if eps_s > eps_max:
                    eps_max = eps_s
            if ok:
                break
            hi = hi * 1.0001 + 1e-11
        tr_D_cert = hi + eps_max
        margin = (0.5 - 0.25 * tr_D_cert) - 7.0 / 15.0
        return margin, tr_D_cert, d_norm, hi, eps_max


def solve_global_3d_sdp(n: int, K: int | None = None, max_iters: int = 85, r_cap: float = 3.0, bm_every: int = 5):
    t0 = time.perf_counter()
    mod = Global3DS4Model(n, K)
    Nv, Ng, Nc = mod.Nv, mod.Ng, mod.Nc
    nv_tot = Nv + Ng + Nc
    obj = np.zeros(nv_tot, dtype=np.float64)
    obj[:Nv] = mod.orb_sizes
    obj[Nv + Ng :] = 1e-9

    A_eq = csc_matrix((np.ones(Ng), (np.zeros(Ng, dtype=np.int32), np.arange(Nv, Nv + Ng, dtype=np.int32))), shape=(1, nv_tot))
    b_eq = np.array([1.0], dtype=np.float64)
    A_rcap = csc_matrix((np.ones(Nc), (np.zeros(Nc, dtype=np.int32), np.arange(Nv + Ng, nv_tot, dtype=np.int32))), shape=(1, nv_tot))

    rng = np.random.default_rng(42)
    init_us = []
    pts_f = mod.pts.astype(np.float64)
    freqs = []
    for f0 in (0.15, 0.35, 0.65, 1.0, 1.4, 1.9, 2.5, math.pi):
        freqs.extend([(f0, 0.0, 0.0, 0.0), (f0, -f0, 0.0, 0.0), (f0, f0, -f0, -f0), (f0, 0.5 * f0, -0.5 * f0, -f0)])
    for w_f in freqs:
        ph = pts_f @ np.asarray(w_f, dtype=np.float64)
        for vec in (np.cos(ph), np.sin(ph)):
            for U_s in mod.U_hat:
                if U_s.shape[1] == 0:
                    continue
                proj = U_s @ (U_s.T @ vec)
                nrm = float(np.linalg.norm(proj))
                if nrm > 1e-10:
                    init_us.append(proj / nrm)
    for U_s in mod.U_hat:
        if U_s.shape[1] == 0:
            continue
        for _ in range(12):
            u = U_s @ rng.standard_normal(U_s.shape[1])
            init_us.append(u / float(np.linalg.norm(u)))

    cut_rows_d, cut_rows_y, cut_rows_r = [], [], []

    def add_cut_u(u: np.ndarray) -> None:
        dc, wc = mod.cut_coeffs_for_u(u)
        cut_rows_d.append(-dc)
        cut_rows_y.append(-(mod.P_mat.T @ wc))
        cut_rows_r.append(-wc)

    for u in init_us:
        add_cut_u(u)

    y_avg = r_avg = w_avg = None
    best_ub_tr, best_lb_tr, best_sol = 1e9, 0.0, None
    target_tr = 2.0 / 15.0
    bounds = [(1e-10, None)] * Nv + [(0.0, 1.0)] * Ng + [(0.0, None)] * Nc

    for it in range(1, max_iters + 1):
        A_cuts = csc_matrix(np.hstack([np.vstack(cut_rows_d), np.vstack(cut_rows_y), np.vstack(cut_rows_r)]))
        A_ub = vstack([A_rcap, A_cuts], format="csc")
        b_ub = np.zeros(1 + len(cut_rows_d), dtype=np.float64)
        b_ub[0] = r_cap

        res = linprog(obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        if not res.success:
            break
        x = res.x
        d_lp = np.maximum(1e-10, x[:Nv])
        y_lp = np.maximum(0.0, x[Nv : Nv + Ng])
        y_lp /= float(y_lp.sum())
        r_lp = np.maximum(0.0, x[Nv + Ng :])
        tr_lp = float(np.dot(mod.orb_sizes, d_lp))
        best_lb_tr = max(best_lb_tr, tr_lp)

        w_lp = mod.P_mat @ y_lp + r_lp
        Q_lp = mod.build_Q_from_w(w_lp)
        lam_max, bad_us = mod.eval_blocks_scaled(Q_lp, d_lp, k_eigs=4)
        ub_direct = lam_max * tr_lp

        if it >= 6:
            if w_avg is None:
                y_avg, r_avg, w_avg = y_lp.copy(), r_lp.copy(), w_lp.copy()
            else:
                y_avg = 0.75 * y_avg + 0.25 * y_lp
                r_avg = 0.75 * r_avg + 0.25 * r_lp
                w_avg = mod.P_mat @ y_avg + r_avg

        if ub_direct < best_ub_tr:
            best_ub_tr = ub_direct
            best_sol = (y_lp.copy(), r_lp.copy(), d_lp.copy())

        if it % bm_every == 0 or ub_direct < target_tr + 0.012 or it == max_iters:
            cands = [(y_lp, r_lp, Q_lp)]
            if w_avg is not None:
                cands.append((y_avg, r_avg, mod.build_Q_from_w(w_avg)))
            for yc, rc, Qc in cands:
                d_v = mixing_3d_diag_fast(Qc, rank=36, n_sweeps=140, seed=1)
                d_bm = np.bincount(mod.v_to_orb, weights=d_v, minlength=Nv) / mod.orb_sizes
                lam_bm, bad_bm = mod.eval_blocks_scaled(Qc, d_bm, k_eigs=2)
                tr_bm = lam_bm * float(np.dot(mod.orb_sizes, d_bm))
                if tr_bm < best_ub_tr:
                    best_ub_tr = tr_bm
                    best_sol = (yc.copy(), rc.copy(), d_bm.copy())
                for _, u_b in bad_bm[:4]:
                    add_cut_u(u_b)

        if best_ub_tr < target_tr - 2e-5 and best_sol is not None:
            y_f, r_f, d_f = best_sol
            Q_f = mod.build_Q_from_w(mod.P_mat @ y_f + r_f)
            d_v = mixing_3d_diag_fast(Q_f, rank=44, n_sweeps=220, seed=7)
            d_bm = np.bincount(mod.v_to_orb, weights=d_v, minlength=Nv) / mod.orb_sizes
            mgn_lp, tr_lp_c, dn_lp, _, _ = mod.certify_cholesky(Q_f, d_f)
            mgn_bm, tr_bm_c, dn_bm, _, _ = mod.certify_cholesky(Q_f, d_bm)
            mgn_c, tr_c, dn_c = (mgn_bm, tr_bm_c, dn_bm) if mgn_bm > mgn_lp else (mgn_lp, tr_lp_c, dn_lp)
            if mgn_c > 1e-6:
                return True, best_lb_tr, tr_c, mgn_c

        if tr_lp >= target_tr + 1e-5 and float(r_lp.sum()) < r_cap - 1e-3:
            return False, tr_lp, best_ub_tr, (0.5 - 0.25 * best_ub_tr) - 7.0 / 15.0

        bad_us.sort(key=lambda t: t[0], reverse=True)
        for _, u_v in bad_us[:16]:
            add_cut_u(u_v)
        if not bad_us:
            break

    return False, best_lb_tr, best_ub_tr, (0.5 - 0.25 * best_ub_tr) - 7.0 / 15.0


if __name__ == "__main__":
    ok13, lb13, ub13, _ = solve_global_3d_sdp(13, max_iters=45, r_cap=6.0, bm_every=5)
    assert not ok13, "Soundness check failed on T_13^(4)!"
    print(f"n=13 soundness check passed: ok={ok13}, LB={lb13:.6f}, UB={ub13:.6f} >= 2/15")
