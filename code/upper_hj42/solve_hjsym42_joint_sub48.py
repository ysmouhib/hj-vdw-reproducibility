#!/usr/bin/env python3
"""
solve_hjsym42_joint_sub48.py --
  Untruncated Full-D (D = n // 2 = 23) Exact Global Joint Cutting-Plane LP for HJ_sym(4, 2)
  at n = 47, 46, linearizing g_tilde_d(u) = c_d * g_d(u) >= 0 so pooled 3D TV and finite-slice
  spectral constraints optimize jointly with exact per-slice SDP diagonals d_m.

Author: Younes Mouhib (ysmouhib@gmail.com)
"""
from __future__ import annotations

import json
import math
import sys
import time
import warnings
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csc_matrix, eye, hstack, lil_matrix, vstack

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from solve_hjsym42_T2_sdp import (  # noqa: E402
    build_orbits,
    eval_sdp_lhs,
    exact_lp_nonparam_tv,
    make_dirichlet_profile,
    make_profile,
    precompute_slice_bases,
    sort4_vec,
)

ROOT = HERE.parents[1]
CERT_DIR = ROOT / "certificates" / "hj42_upper"


def build_joint_tv_matrices(n: int, f_prof: np.ndarray, D: int, K_R: int):
    cache = {}

    def get_M(M: int):
        if M not in cache:
            orbs, mults, off = build_orbits(M)
            raw = f_prof[orbs[:, 0]] * f_prof[orbs[:, 1]] * f_prof[orbs[:, 2]] * f_prof[orbs[:, 3]]
            hM = raw / float(np.dot(mults, raw))
            cache[M] = (orbs, mults, off, hM)
        return cache[M]

    g_off = {}
    cur_g = 0
    for d in range(1, D + 1):
        orbs, _, _, _ = get_M(n - 2 * d)
        g_off[d] = (cur_g, len(orbs))
        cur_g += len(orbs)
    N_g = cur_g

    ks_used = sorted(set([d for d in range(1, D + 1)] + [2 * d for d in range(1, D + 1)]))
    e_off = {}
    cur_e = 0
    e_mults_parts = []
    for k in ks_used:
        orbs, mults, _, _ = get_M(n - k)
        e_off[k] = (cur_e, len(orbs))
        e_mults_parts.append(mults)
        cur_e += len(orbs)
    N_e = cur_e
    e_mults = np.concatenate(e_mults_parts)

    eq_r, eq_c, eq_v = [], [], []
    for d in range(1, D + 1):
        _, mults, _, _ = get_M(n - 2 * d)
        go, ng = g_off[d]
        eq_r.append(np.full(ng, d - 1, dtype=np.int32))
        eq_c.append(np.arange(go, go + ng, dtype=np.int32))
        eq_v.append(mults)
    G_norm_eq = coo_matrix((np.concatenate(eq_v), (np.concatenate(eq_r), np.concatenate(eq_c))), shape=(D, N_g)).tocsc()

    cr, cc, cv = [], [], []
    pr, pc, pv = [], [], []
    for d in range(1, D + 1):
        go, ng = g_off[d]
        k2 = 2 * d
        eo2, ne2 = e_off[k2]
        _, _, _, h2 = get_M(n - k2)
        rows2 = np.arange(eo2, eo2 + ne2, dtype=np.int32)
        cr.append(rows2)
        cc.append(np.full(ne2, d - 1, dtype=np.int32))
        cv.append(0.2 * h2)
        pr.append(rows2)
        pc.append(np.arange(go, go + ng, dtype=np.int32))
        pv.append(np.full(ng, -0.2, dtype=np.float64))

        k1 = d
        eo1, ne1 = e_off[k1]
        o1, _, _, h1 = get_M(n - k1)
        _, _, off2, _ = get_M(n - 2 * d)
        rows1 = np.arange(eo1, eo1 + ne1, dtype=np.int32)
        cr.append(rows1)
        cc.append(np.full(ne1, d - 1, dtype=np.int32))
        cv.append(0.8 * h1)
        for r in range(4):
            ok = o1[:, r] >= d
            if not np.any(ok):
                continue
            idx_ok = np.where(ok)[0]
            y = [o1[idx_ok, j].copy() for j in range(4)]
            y[r] -= d
            s0, s1, s2, _ = sort4_vec(*y)
            g_idx = go + off2[s0, s1] + (s2 - s1)
            pr.append(eo1 + idx_ok)
            pc.append(g_idx)
            pv.append(np.full(len(idx_ok), -0.2, dtype=np.float64))

    C_tv = coo_matrix((np.concatenate(cv), (np.concatenate(cr), np.concatenate(cc))), shape=(N_e, D)).tocsc()
    Push_tv = coo_matrix((np.concatenate(pv), (np.concatenate(pr), np.concatenate(pc))), shape=(N_e, N_g)).tocsc()
    return N_g, N_e, g_off, e_mults, G_norm_eq, C_tv, Push_tv


def solve_exact_joint_lp(n: int, f_prof: np.ndarray, D: int, K_R: int, outer_rounds: int = 2, cp_rounds: int = 8):
    t0 = time.perf_counter()
    bases = precompute_slice_bases(n, f_prof, K_R)
    ms = sorted(bases.keys())
    M_cnt = len(ms)
    m_to_idx = {m: i for i, m in enumerate(ms)}

    rows_P, cols_P, vals_P = [], [], []
    for d in range(1, D + 1):
        rows_P.append(d - 1)
        cols_P.append(d - 1)
        vals_P.append(0.8)
        rows_P.append(2 * d - 1)
        cols_P.append(d - 1)
        vals_P.append(0.2)
    P_sp = csc_matrix((vals_P, (rows_P, cols_P)), shape=(K_R, D))

    N_g, N_e, _, e_mults, G_norm_eq, C_tv, Push_tv = build_joint_tv_matrices(n, f_prof, D, K_R)
    nv = D + K_R + M_cnt + N_g + N_e

    A_eq_0 = hstack([csc_matrix(np.ones((1, D))), csc_matrix((1, K_R + M_cnt + N_g + N_e))], format="csc")
    A_eq_g = hstack([-eye(D, format="csc"), csc_matrix((D, K_R + M_cnt)), G_norm_eq, csc_matrix((D, N_e))], format="csc")
    A_eq = vstack([A_eq_0, A_eq_g], format="csc")
    b_eq = np.zeros(1 + D)
    b_eq[0] = 1.0

    A_link = hstack([P_sp, -eye(K_R, format="csc"), csc_matrix((K_R, M_cnt + N_g + N_e))], format="csc")
    A_tv = hstack([C_tv, csc_matrix((N_e, K_R + M_cnt)), Push_tv, -eye(N_e, format="csc")], format="csc")

    obj = np.zeros(nv, dtype=np.float64)
    obj[D : D + K_R] = 1e-7
    obj[D + K_R : D + K_R + M_cnt] = 0.25
    obj[D + K_R + M_cnt + N_g :] = (1.0 / 6.0) * e_mults

    d_map = {}
    for m in ms:
        N = m + 1
        dn = np.maximum(f_prof[:N] * f_prof[m::-1], 1e-12)
        d_map[m] = dn / dn.sum()

    best_mgn = -1e9
    best_state = None
    c = np.ones(D) / D
    t_vec = P_sp @ c

    for out_r in range(outer_rounds):
        cut_rows = []
        ths_init = np.linspace(0.05, math.pi, 14)
        for m in ms:
            mi = m_to_idx[m]
            N = m + 1
            d_vec = d_map[m]
            idx = np.arange(N, dtype=np.float64)
            cos_M = np.cos(ths_init[:, None] * idx[None, :])
            norms = np.sqrt(np.maximum(1e-24, (cos_M ** 2) @ d_vec))
            U = cos_M / norms[:, None]
            C_q = np.zeros((len(ths_init), K_R), dtype=np.float64)
            for k, wv in bases[m].items():
                C_q[:, k - 1] = -2.0 * ((U[:, : N - k] * U[:, k:]) @ wv)
            for ri in range(len(ths_init)):
                cut_rows.append((mi, C_q[ri]))
            if out_r > 0:
                inv_sq = 1.0 / np.sqrt(d_vec)
                Q = np.zeros((N, N), dtype=np.float64)
                for k, wv in bases[m].items():
                    tk = t_vec[k - 1]
                    if tk <= 1e-15:
                        continue
                    wk = tk * wv
                    ar = np.arange(N - k)
                    Q[ar, ar + k] = wk
                    Q[ar + k, ar] = wk
                A = (Q * inv_sq[:, None]) * inv_sq[None, :]
                evals, evecs = np.linalg.eigh(A)
                for je in range(min(3, N)):
                    if evals[je] < -1e-12 or je == 0:
                        u = evecs[:, je] * inv_sq
                        coeffs = np.zeros(K_R, dtype=np.float64)
                        for k, wv in bases[m].items():
                            coeffs[k - 1] = -2.0 * float(np.dot(wv, u[: N - k] * u[k:]))
                        cut_rows.append((mi, coeffs))

        tv_lp = 1e9
        for _ in range(cp_rounds):
            nc = len(cut_rows)
            C_t = np.vstack([r[1] for r in cut_rows])
            C_l = lil_matrix((nc, M_cnt), dtype=np.float64)
            for ri, (mi, _) in enumerate(cut_rows):
                C_l[ri, mi] = -1.0
            A_cuts = hstack([csc_matrix((nc, D)), csc_matrix(C_t), C_l.tocsc(), csc_matrix((nc, N_g + N_e))], format="csc")
            A_ub = vstack([A_link, A_tv, A_cuts], format="csc")
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                res = linprog(
                    obj,
                    A_ub=A_ub,
                    b_ub=np.zeros(A_ub.shape[0]),
                    A_eq=A_eq,
                    b_eq=b_eq,
                    bounds=(0, None),
                    method="highs-ipm",
                    options={"run_crossover": "off"},
                )
            if not res.success:
                break
            x = res.x
            c_new = x[:D]
            t_new = x[D : D + K_R]
            lam_lp = x[D + K_R : D + K_R + M_cnt]
            tv_lp = float(np.dot(e_mults, x[D + K_R + M_cnt + N_g :]))
            added = 0
            max_viol = 0.0
            for m in ms:
                mi = m_to_idx[m]
                N = m + 1
                inv_sq = 1.0 / np.sqrt(d_map[m])
                Q = np.zeros((N, N), dtype=np.float64)
                for k, wv in bases[m].items():
                    tk = t_new[k - 1]
                    if tk <= 1e-15:
                        continue
                    wk = tk * wv
                    ar = np.arange(N - k)
                    Q[ar, ar + k] = wk
                    Q[ar + k, ar] = wk
                A = (Q * inv_sq[:, None]) * inv_sq[None, :]
                evals, evecs = np.linalg.eigh(A)
                lam_true = max(0.0, -float(evals[0]))
                viol = lam_true - lam_lp[mi]
                if viol > max_viol:
                    max_viol = viol
                if viol > 1.5e-5:
                    for je in range(min(2, N)):
                        if -float(evals[je]) > lam_lp[mi] + 1.5e-5:
                            u = evecs[:, je] * inv_sq
                            coeffs = np.zeros(K_R, dtype=np.float64)
                            for k, wv in bases[m].items():
                                coeffs[k - 1] = -2.0 * float(np.dot(wv, u[: N - k] * u[k:]))
                            cut_rows.append((mi, coeffs))
                            added += 1
            c = np.maximum(0.0, c_new)
            c /= c.sum()
            t_vec = np.maximum(t_new, P_sp @ c)
            if added == 0 or max_viol < 2.5e-5:
                break

        lhs_cur, d_vecs_cur, _ = eval_sdp_lhs(n, f_prof, c, t_vec, sdp_iters=80, full_audit=False)
        for m, dv in d_vecs_cur.items():
            d_map[m] = np.array(dv[0], dtype=np.float64)
        mgn_cur = lhs_cur - (7.0 / 15.0 + tv_lp / 6.0)
        if mgn_cur > best_mgn:
            best_mgn = mgn_cur
            best_state = (lhs_cur, tv_lp, c.copy(), t_vec.copy())
        if mgn_cur > 5e-5:
            break

    return best_mgn, best_state, time.perf_counter() - t0


def build_profiles(n: int):
    return [
        ("gauss_c30_s55", make_profile(n, 0.30, 0.55, 0.0)),
        ("gauss_c35_s65", make_profile(n, 0.35, 0.65, 0.0)),
        ("gauss_c30_s85", make_profile(n, 0.30, 0.85, 0.0)),
        ("gauss_c40_s75", make_profile(n, 0.40, 0.75, 0.0)),
        ("gauss_c28_s50_lp15", make_profile(n, 0.28, 0.50, 0.15)),
        ("dirichlet_a1.4_d0.6", make_dirichlet_profile(n, 1.4, 0.6)),
        ("dirichlet_a1.8_d2.0", make_dirichlet_profile(n, 1.8, 2.0)),
        ("dir_beta_a1.5_d1.0_b1.2", make_dirichlet_profile(n, 1.5, 1.0, beta=1.2, mu_frac=0.25)),
    ]


def main():
    audit_rows = []
    best_certified_n = 48
    for n in (47, 46):
        D = n // 2  # Full untruncated D = 23 at n = 47!
        print(f"\n=== FULL-D={D} EXACT GLOBAL JOINT LP AT HJ_sym(4, 2) n={n} ===", flush=True)
        certified_here = False
        best_m_here = -1e9
        best_lbl_here = ""
        for lbl, f_prof in build_profiles(n):
            mgn, st, dt = solve_exact_joint_lp(n, f_prof, D=D, K_R=n, outer_rounds=2, cp_rounds=8)
            if st is None:
                continue
            lhs, tv_lp, c_opt, t_opt = st
            lhs_a, d_a, eps_a = eval_sdp_lhs(n, f_prof, c_opt, t_opt, sdp_iters=140, full_audit=True)
            tv_a, _, g_a = exact_lp_nonparam_tv(n, f_prof, c_opt, return_g=True)
            mgn_a = lhs_a - (7.0 / 15.0 + tv_a / 6.0)
            print(
                f"  n={n} D={D} [{lbl:24s}]: LHS={lhs_a:.7f} | TV/6={tv_a/6:.6f} | "
                f"MGN={mgn_a:+.7f} | Gersh={eps_a:.2e} [{dt:.1f}s]",
                flush=True,
            )
            row = {
                "n": n,
                "D": D,
                "profile": lbl,
                "lhs_lower": round(lhs_a, 9),
                "tv_exact": round(tv_a, 9),
                "rhs_upper": round(7.0 / 15.0 + tv_a / 6.0, 9),
                "margin": round(mgn_a, 9),
                "gershgorin_pad": eps_a,
                "sum_t": round(float(t_opt.sum()), 6),
                "active_c_nonzero": [[int(d + 1), round(float(c_opt[d]), 6)] for d in range(D) if c_opt[d] > 1e-6],
                "elapsed_seconds": round(dt, 2),
            }
            audit_rows.append(row)
            if mgn_a > best_m_here:
                best_m_here = mgn_a
                best_lbl_here = lbl
            if mgn_a > 1e-6:
                CERT_DIR.mkdir(parents=True, exist_ok=True)
                stem = f"CERT_HJsym42_T2_FINSDP_n{n}"
                cert = {
                    "method": "symmetric_T2_finite_sdp_cp_exactLP",
                    "kind": f"jointLP_fullD{D}_{lbl}",
                    "author": "Younes Mouhib",
                    "n": n,
                    "D": D,
                    "K_R": n,
                    "f_profile": f_prof.tolist(),
                    "c": c_opt.tolist(),
                    "t_vec": t_opt.tolist(),
                    "lhs_lower": lhs_a,
                    "rhs_upper": 7.0 / 15.0 + tv_a / 6.0,
                    "exact_pooled_tv": tv_a,
                    "margin": mgn_a,
                    "gershgorin_pad": eps_a,
                    "d_vecs": {str(k): v for k, v in d_a.items()},
                }
                (CERT_DIR / f"{stem}.json").write_text(json.dumps(cert), encoding="utf-8")
                np.savez_compressed(CERT_DIR / f"{stem}_g.npz", **{f"g_{d}": arr for d, arr in g_a.items()})
                print(f"  *** CERTIFIED HJ_sym(4, 2) <= {n}!! SAVED {CERT_DIR / f'{stem}.json'} ***", flush=True)
                best_certified_n = n
                certified_here = True
                break
        if not certified_here:
            print(f"  n={n} D={D} PARETO CLIFF: best MGN = {best_m_here:+.7f} ({best_lbl_here})", flush=True)
            break

    pareto_path = CERT_DIR / "HJsym42_n47_D23_joint_LP_pareto_audit.json"
    pareto_payload = {
        "schema": "hjsym42-full-D-joint-lp-audit-v1",
        "author": "Younes Mouhib",
        "best_certified_HJ_sym_4_2": best_certified_n,
        "notes": (
            "Untruncated D = n // 2 = 23 exact global joint cutting-plane LP across 8 profile families "
            "simultaneously optimizing c_d, t_k, g_tilde_d, and slice diagonals d_m."
        ),
        "trials": audit_rows,
    }
    pareto_path.write_text(json.dumps(pareto_payload, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved full-D Pareto audit -> {pareto_path}", flush=True)


if __name__ == "__main__":
    main()
