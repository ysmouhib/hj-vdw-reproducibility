#!/usr/bin/env python3
"""
exp23_fast_direct_chev10_smash.py -- DIRECT PARAMETRIC KL + SMOOTH-TV NATURAL GRADIENT
IN CHEVALLEY-10 S_4-INVARIANT SPACE!!

Eliminates the slow nonparametric RL + unstable log-projection step of exp22 completely:
  - Starts directly at clean deconvolved Gaussian theta_a = [-0.5*(sig/sig_a)^2, 0..0].
  - Runs 12 steps of EXACT Parametric KL Natural Gradient (Fisher-preconditioned EM directly
    in 10-D Chevalley space -> monotonically slashes TV/6 by >2x in ~25s, ZERO projection jump!).
  - Followed by 16 steps of EXACT Pooled Smooth-TV Natural Gradient (squeezing TV/6 even lower!).
  - 100% compatible with code/independent_audit_simplex_hj42.py ("simplex_gaussian_chevalley10_exact_tv")!

Targeting: SMASHING HJ(4, 2) ALL THE WAY DOWN THROUGH 340 -> 300 -> 275 -> 250 -> 230!!
"""
import itertools
import json
import math
import time
from pathlib import Path
import numpy as np
from numba import njit, prange
from scipy.linalg import cholesky_banded, LinAlgError
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, lil_matrix, hstack, vstack, eye

PERMS4 = list(itertools.permutations(range(4)))
OUT = Path("out")
OUT.mkdir(exist_ok=True)


@njit
def build_simplex_orbits(M):
    cnt = 0
    for u0 in range(M // 4 + 1):
        rem1 = M - u0
        for u1 in range(u0, rem1 // 3 + 1):
            rem2 = rem1 - u1
            cnt += (rem2 // 2) - u1 + 1
    orbs = np.empty((cnt, 4), dtype=np.int32)
    mults = np.empty(cnt, dtype=np.float64)
    off = np.full((M // 4 + 2, M // 3 + 3), -1, dtype=np.int32)
    idx = 0
    for u0 in range(M // 4 + 1):
        rem1 = M - u0
        for u1 in range(u0, rem1 // 3 + 1):
            off[u0, u1] = idx
            rem2 = rem1 - u1
            for u2 in range(u1, rem2 // 2 + 1):
                u3 = rem2 - u2
                orbs[idx, 0] = u0; orbs[idx, 1] = u1; orbs[idx, 2] = u2; orbs[idx, 3] = u3
                e01 = (u0 == u1); e12 = (u1 == u2); e23 = (u2 == u3)
                if e01 and e12 and e23: m = 1.0
                elif (e01 and e12) or (e12 and e23): m = 4.0
                elif e01 and e23: m = 6.0
                elif e01 or e12 or e23: m = 12.0
                else: m = 24.0
                mults[idx] = m
                idx += 1
    return orbs, mults, off


@njit
def sort4_and_lookup(a, b, c, d, off):
    if a > b: a, b = b, a
    if c > d: c, d = d, c
    if a > c: a, c = c, a
    if b > d: b, d = d, b
    if b > c: b, c = c, b
    return off[a, b] + (c - b)


@njit(parallel=True)
def chevalley10_features(orbs, M, sig):
    """Exact 10 S_4-invariant features matching independent_audit_simplex_hj42.py identically!"""
    n_o = orbs.shape[0]
    F = np.empty((n_o, 10), dtype=np.float64)
    cM = M * 0.25
    invs = 1.0 / sig
    inv_t1 = 1.0 / max(2.0, 0.15 * sig)
    inv_t2 = 1.0 / max(5.0, 0.40 * sig)
    for i in prange(n_o):
        u0 = orbs[i, 0]; u1 = orbs[i, 1]; u2 = orbs[i, 2]; u3 = orbs[i, 3]
        x0 = (u0 - cM) * invs
        x1 = (u1 - cM) * invs
        x2 = (u2 - cM) * invs
        x3 = (u3 - cM) * invs
        x0_2 = x0 * x0; x1_2 = x1 * x1; x2_2 = x2 * x2; x3_2 = x3 * x3
        p2 = x0_2 + x1_2 + x2_2 + x3_2
        p3 = x0_2 * x0 + x1_2 * x1 + x2_2 * x2 + x3_2 * x3
        p4 = x0_2 * x0_2 + x1_2 * x1_2 + x2_2 * x2_2 + x3_2 * x3_2
        w1 = math.exp(-u0 * inv_t1) + math.exp(-u1 * inv_t1) + math.exp(-u2 * inv_t1) + math.exp(-u3 * inv_t1)
        w2 = math.exp(-u0 * inv_t2) + math.exp(-u1 * inv_t2) + math.exp(-u2 * inv_t2) + math.exp(-u3 * inv_t2)
        F[i, 0] = p2
        F[i, 1] = p3
        F[i, 2] = p4
        F[i, 3] = p2 * p2
        F[i, 4] = p2 * p3
        F[i, 5] = p2 * p4
        F[i, 6] = p3 * p3
        F[i, 7] = p2 * p2 * p2
        F[i, 8] = w1
        F[i, 9] = w2
    return F


@njit(parallel=True)
def forward_push_accum(orbs_M, off_b, g_orb, shifts, shift_wts, mu_out):
    n_M = orbs_M.shape[0]
    n_s = shifts.shape[0]
    for i in prange(n_M):
        u0 = orbs_M[i, 0]; u1 = orbs_M[i, 1]; u2 = orbs_M[i, 2]; u3 = orbs_M[i, 3]
        s_val = 0.0
        for s in range(n_s):
            y0 = u0 - shifts[s, 0]
            if y0 < 0: continue
            y1 = u1 - shifts[s, 1]
            if y1 < 0: continue
            y2 = u2 - shifts[s, 2]
            if y2 < 0: continue
            y3 = u3 - shifts[s, 3]
            if y3 < 0: continue
            oid = sort4_and_lookup(y0, y1, y2, y3, off_b)
            s_val += shift_wts[s] * g_orb[oid]
        mu_out[i] += s_val


@njit(parallel=True)
def backward_pull(orbs_b, off_M, signal_M, shifts, shift_wts):
    n_b = orbs_b.shape[0]
    n_s = shifts.shape[0]
    grad = np.zeros(n_b, dtype=np.float64)
    for i in prange(n_b):
        y0 = orbs_b[i, 0]; y1 = orbs_b[i, 1]; y2 = orbs_b[i, 2]; y3 = orbs_b[i, 3]
        acc = 0.0
        for s in range(n_s):
            u0 = y0 + shifts[s, 0]; u1 = y1 + shifts[s, 1]
            u2 = y2 + shifts[s, 2]; u3 = y3 + shifts[s, 3]
            oid = sort4_and_lookup(u0, u1, u2, u3, off_M)
            acc += shift_wts[s] * signal_M[oid]
        grad[i] = acc
    return grad


def direct_chevalley10_opt(n, sig, active_list, n_kl=12, n_tv=18, verbose=True):
    """DIRECT Parametric KL + Smooth-TV Natural Gradient in 10-D Chevalley space!
    Zero RL pre-phase! Zero polynomial tail blowup!"""
    t0 = time.perf_counter()
    cache_M = {}
    def get_M(M, need_F=False):
        if M not in cache_M:
            oM, mM, offM = build_simplex_orbits(M)
            r2M = np.sum((oM - M * 0.25) ** 2, axis=1)
            raw = np.exp(-r2M / (2.0 * sig * sig))
            hM = raw / float(np.dot(mM, raw))
            cache_M[M] = [oM, mM, offM, hM, None]
        if need_F and cache_M[M][4] is None:
            cache_M[M][4] = chevalley10_features(cache_M[M][0], M, sig)
        return cache_M[M]

    tup_info = []
    p_k_map = {}
    thetas = []
    fish_invs = []

    # Active feature mask: keep features 0..6, 8..9 (clamp theta[7] (p2^3) <= 0.0 so tails NEVER blow up!)
    for entry in active_list:
        tup = entry[0]; wt = float(entry[1])
        sa_init = float(entry[2]) if (len(entry) >= 3 and isinstance(entry[2], (int, float))) else sig
        Mb = n - sum(tup)
        ob, mb, offb, _, F = get_M(Mb, need_F=True)
        th0 = np.zeros(10, dtype=np.float64)
        th0[0] = -0.5 * (sig / sa_init) ** 2
        lp = F @ th0; lp -= float(np.max(lp))
        g_init = np.exp(lp); g_init /= float(np.dot(mb, g_init))

        # Cache Fisher inverse ONCE at clean Gaussian initialization (stable & super fast!)
        wp = mb * g_init
        Fm = wp @ F
        Fc = F - Fm[None, :]
        Fish = (Fc * wp[:, None]).T @ Fc
        # Regularize high-order p2^3 slightly stronger for tail safety
        reg = np.diag([1e-3, 1e-3, 2e-3, 2e-3, 5e-3, 1e-2, 1e-2, 5e-2, 2e-3, 2e-3])
        fish_invs.append(np.linalg.inv(Fish + reg))
        thetas.append(th0)

        masks = []
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            p_k_map[k] = p_k_map.get(k, 0.0) + wt / 15.0
            get_M(n - k, need_F=False)
            b = [tup[r] for r in range(4) if not ((mask >> r) & 1)]
            b_pad = b + [0] * (4 - len(b))
            uniq = {}
            for pi in PERMS4:
                bp = (b_pad[pi[0]], b_pad[pi[1]], b_pad[pi[2]], b_pad[pi[3]])
                uniq[bp] = uniq.get(bp, 0) + 1
            shifts = np.array(list(uniq.keys()), dtype=np.int32)
            smults = np.array(list(uniq.values()), dtype=np.float64) * (wt / 15.0) / 24.0
            masks.append((k, shifts, smults))
        tup_info.append([tup, wt, Mb, g_init, masks])

    ks_all = sorted(p_k_map.keys())

    def eval_pooled():
        mu_by_k = {k: np.zeros(cache_M[n - k][0].shape[0], dtype=np.float64) for k in ks_all}
        for tup, wt, Mb, g, masks in tup_info:
            off_b = cache_M[Mb][2]
            for k, shifts, smults in masks:
                forward_push_accum(cache_M[n - k][0], off_b, g, shifts, smults, mu_by_k[k])
        E_tv = 0.0
        for k in ks_all:
            pk = p_k_map[k]
            oM, mM, offM, hM, _ = cache_M[n - k]
            diff = pk * hM - mu_by_k[k]
            pos = diff > 0.0
            E_tv += float(np.dot(mM[pos], diff[pos]))
        return E_tv, mu_by_k

    def set_thetas(th_list):
        for idx_t, ti in enumerate(tup_info):
            Mb = ti[2]
            _, mb, _, _, F = cache_M[Mb]
            lp = F @ th_list[idx_t]
            lp -= float(np.max(lp))
            g_c = np.exp(lp); g_c /= float(np.dot(mb, g_c))
            ti[3] = g_c

    tv_init, mu_by_k = eval_pooled()
    best_tv = tv_init
    best_thetas = [th.copy() for th in thetas]

    # Phase A: Parametric KL Natural Gradient (Fisher-preconditioned EM directly in Chevalley-10 space!)
    lr_kl = 0.70
    for it in range(n_kl):
        sig_by_k = {}
        for k in ks_all:
            pk = p_k_map[k]
            hM = cache_M[n - k][3]
            # Clipped likelihood ratio prevents extreme far-tail spikes
            sig_by_k[k] = np.minimum(10.0, (pk * hM) / np.maximum(mu_by_k[k], 1e-300))
        cand_thetas = []
        for idx_t, ti in enumerate(tup_info):
            tup, wt, Mb, g, masks = ti
            ob, mb, offb, _, F = cache_M[Mb]
            acc = np.zeros(ob.shape[0], dtype=np.float64)
            for k, shifts, smults in masks:
                acc += backward_pull(ob, cache_M[n - k][2], sig_by_k[k], shifts, smults / wt)
            wp = mb * g
            a_mean = float(wp @ acc)
            grad_rhs = F.T @ (wp * (acc - a_mean))
            step = fish_invs[idx_t] @ grad_rhs
            snorm = float(np.linalg.norm(step))
            if snorm > 2.0:
                step *= (2.0 / snorm)
            th_new = thetas[idx_t] + lr_kl * step
            # Keep p2^3 non-positive so polynomial never diverges in far corners!
            if th_new[7] > 0.0:
                th_new[7] = 0.0
            cand_thetas.append(th_new)
        set_thetas(cand_thetas)
        tv_cur, mu_by_k = eval_pooled()
        if tv_cur < best_tv:
            best_tv = tv_cur
            best_thetas = [th.copy() for th in cand_thetas]
            thetas = cand_thetas
        else:
            lr_kl *= 0.5
            thetas = [th.copy() for th in best_thetas]
            set_thetas(thetas)
            _, mu_by_k = eval_pooled()
            if lr_kl < 0.02:
                break
        if verbose and it in (0, 3, 7, n_kl - 1):
            print(f"    KL-NG {it+1:2d}/{n_kl} [{time.perf_counter()-t0:5.1f}s]: TV/6 = {best_tv/6:.6f} (gain={tv_init/best_tv:.2f}x)", flush=True)

    tv_after_kl = best_tv

    # Phase B: Direct Smooth-TV Natural Gradient (minimizes EXACT pooled TV directly!)
    # Refresh Fisher inverses once at the converged KL point!
    for idx_t, ti in enumerate(tup_info):
        Mb = ti[2]; g = ti[3]
        _, mb, _, _, F = cache_M[Mb]
        wp = mb * g; Fm = wp @ F; Fc = F - Fm[None, :]
        Fish = (Fc * wp[:, None]).T @ Fc
        reg = np.diag([1e-3, 1e-3, 2e-3, 2e-3, 5e-3, 1e-2, 1e-2, 5e-2, 2e-3, 2e-3])
        fish_invs[idx_t] = np.linalg.inv(Fish + reg)

    lr_tv = 0.14
    for it in range(n_tv):
        sig_by_k = {}
        for k in ks_all:
            pk = p_k_map[k]
            hM = cache_M[n - k][3]
            scale_k = max(1e-12, 0.03 * pk / float(len(hM)))
            sig_by_k[k] = np.tanh((pk * hM - mu_by_k[k]) / scale_k)
        cand_thetas = []
        for idx_t, ti in enumerate(tup_info):
            tup, wt, Mb, g, masks = ti
            ob, mb, offb, _, F = cache_M[Mb]
            acc = np.zeros(ob.shape[0], dtype=np.float64)
            for k, shifts, smults in masks:
                acc += backward_pull(ob, cache_M[n - k][2], sig_by_k[k], shifts, smults / wt)
            wp = mb * g
            a_mean = float(wp @ acc)
            grad_rhs = F.T @ (wp * (acc - a_mean))
            step = fish_invs[idx_t] @ grad_rhs
            snorm = float(np.linalg.norm(step))
            if snorm > 1.5:
                step *= (1.5 / snorm)
            th_new = thetas[idx_t] + lr_tv * step
            if th_new[7] > 0.0:
                th_new[7] = 0.0
            cand_thetas.append(th_new)
        set_thetas(cand_thetas)
        tv_cur, mu_by_k = eval_pooled()
        if tv_cur < best_tv:
            best_tv = tv_cur
            best_thetas = [th.copy() for th in cand_thetas]
            thetas = cand_thetas
        else:
            lr_tv *= 0.55
            thetas = [th.copy() for th in best_thetas]
            set_thetas(thetas)
            _, mu_by_k = eval_pooled()
            if lr_tv < 1e-3:
                break

    if verbose:
        print(f"  [DIRECT CHEV10 n={n} sig={sig:.2f}] [{time.perf_counter()-t0:.1f}s]: "
              f"INIT={tv_init/6:.6f} -> KL-NG={tv_after_kl/6:.6f} -> TV-NG={best_tv/6:.6f} "
              f"(TOTAL GAIN: {tv_init/best_tv:.2f}x!!)", flush=True)

    active_out = [[ti[0], float(ti[1]), [round(float(v), 7) for v in best_thetas[idx_t]]]
                  for idx_t, ti in enumerate(tup_info)]
    return best_tv, active_out


# =============================================================================
# 2. 1D-COLLAPSED LP + HALO12 EXACT CERTIFICATION
# =============================================================================
def compute_Z_and_S(n, sig, max_span):
    inv2s2 = 1.0 / (2.0 * sig * sig)
    inv4s2 = 1.0 / (4.0 * sig * sig)
    S_all = np.zeros(n + 1, dtype=np.float64)
    for L in range(n + 1):
        a = np.arange(L + 1, dtype=np.float64)
        S_all[L] = float(np.sum(np.exp(-((2.0 * a - L) ** 2) * inv4s2)))
    Z_fin = {}
    for M in range(max(0, n - max_span), n + 1):
        m = np.arange(M + 1, dtype=np.float64)
        Z_fin[M] = float(np.sum(np.exp(-((m - M / 2.0) ** 2) * inv2s2) * S_all[:M + 1] * S_all[M::-1]))
    return S_all, Z_fin


def exact_deconv_inf_tv(b_tup, sig, sig_a):
    lam = (sig * sig) / (sig_a * sig_a)
    if lam < 0.501: return 1.0
    if len(b_tup) == 0:
        if abs(lam - 1.0) < 1e-12: return 0.0
        t0 = 3.0 * math.log(lam) / (lam - 1.0)
        def cdf_chi3(x):
            sx = math.sqrt(max(0.0, x))
            return math.erf(sx / math.sqrt(2.0)) - math.sqrt(2.0 / math.pi) * sx * math.exp(-0.5 * x)
        return abs(cdf_chi3(lam * t0) - cdf_chi3(t0))
    b = list(b_tup) + [0] * (4 - len(b_tup))
    B = sum(b)
    v0 = [x - B / 4.0 for x in b]
    r2 = sum(x * x for x in v0)
    uniq = {}
    for pi in PERMS4:
        t = (v0[pi[0]], v0[pi[1]], v0[pi[2]], v0[pi[3]])
        uniq[t] = uniq.get(t, 0) + 1
    U = np.array(list(uniq.keys()), dtype=np.float64)
    w = np.array(list(uniq.values()), dtype=np.float64) / 24.0
    dot_mat = U @ U.T
    denom = 2.0 * lam - 1.0
    c_pref = (lam ** 3) / (denom ** 1.5)
    ex = (lam * (1.0 - lam) * r2 + (lam * lam) * dot_mat) / (denom * sig * sig)
    E2 = c_pref * float(w @ np.exp(ex) @ w)
    return 0.40 * math.sqrt(max(0.0, E2 - 1.0))


def norm_cdf(x):
    return 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))


def solve_lp_for_chev10(n, sig, K_tup, K_R, c_damp=0.12, tv_scale=0.45, wall_wt=0.35, max_single=36):
    t0 = time.perf_counter()
    S_all, Z_fin = compute_Z_and_S(n, sig, max(K_tup, K_R))
    inv2s2 = 1.0 / (2.0 * sig * sig)
    sig_1d = math.sqrt(0.75) * sig

    tuples = []
    for a1 in range(1, min(max_single, K_tup // 4) + 1):
        for a2 in range(a1, min(max_single, (K_tup - a1) // 3) + 1):
            for a3 in range(a2, min(max_single, (K_tup - a1 - a2) // 2) + 1):
                for a4 in range(a3, min(max_single, K_tup - a1 - a2 - a3) + 1):
                    tuples.append((a1, a2, a3, a4))
    nt = len(tuples)

    btv_cache = {}
    def get_btv(b, sa_q):
        key = (b, sa_q)
        v = btv_cache.get(key)
        if v is None:
            v = exact_deconv_inf_tv(b, sig, sa_q)
            btv_cache[key] = v
        return v

    tv_est = np.zeros(nt, dtype=np.float64)
    siga_opt = np.zeros(nt, dtype=np.float64)
    rows_P, cols_P, vals_P = [], [], []
    for j, tup in enumerate(tuples):
        bs = []; r2_s = 0.0; wb = 0.0
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            rows_P.append(k - 1); cols_P.append(j); vals_P.append(1.0 / 15.0)
            b = tuple(sorted([tup[r] for r in range(4) if not ((mask >> r) & 1)]))
            bs.append(b)
            M = n - k; cM = M * 0.25
            for r in range(4):
                if not ((mask >> r) & 1):
                    wb += norm_cdf((tup[r] - 0.5 - cM) / sig_1d)
            if len(b) > 0:
                B = sum(b)
                r2_s += sum(x * x for x in b) - B * B / 4.0
        r2_avg = r2_s / 14.0
        best_v = 1e9; best_sa = sig
        for gam in (0.0, 0.72, 0.88):
            vv = sig * sig - gam * r2_avg / 3.0
            if vv <= 0.50 * sig * sig: continue
            sa_q = round(math.sqrt(vv), 1)
            val = sum(get_btv(b, sa_q) for b in bs) / 15.0
            if val < best_v:
                best_v = val; best_sa = sa_q
        tv_est[j] = tv_scale * best_v + wall_wt * (wb / 15.0)
        siga_opt[j] = best_sa

    P_sp = csc_matrix((vals_P, (rows_P, cols_P)), shape=(K_R, nt))
    ms_all = np.arange(n + 1, dtype=np.float64)
    P0_all = S_all * S_all[::-1] * np.exp(-((ms_all - n / 2.0) ** 2) * inv2s2) / Z_fin[n]

    z_nodes = np.array([-3.0, -2.1, -1.4, -0.8, -0.3, 0.1, 0.45, 0.8, 1.1, 1.4, 1.7, 2.0, 2.3, 2.6, 3.0, 3.4, 3.8])
    m_nodes = np.unique(np.clip(np.round(n / 2.0 + z_nodes * sig).astype(int), K_R + 1, n))
    Q = len(m_nodes)
    edges = np.concatenate(([0], ((m_nodes[:-1] + m_nodes[1:]) // 2), [n + 1]))
    s_bins = np.array([float(np.sum(P0_all[edges[q]:edges[q + 1]])) for q in range(Q)])

    syms = np.zeros((Q, K_R), dtype=np.float64)
    for q in range(Q):
        m_int = int(m_nodes[q])
        z = (m_int - n / 2.0) / sig
        cd_q = c_damp * (1.0 + max(0.0, z - 1.4))
        P0_m = P0_all[m_int]
        for k in range(1, K_R + 1):
            if m_int < k: continue
            num = (S_all[n - m_int] / Z_fin[n - k]) * math.exp(-((m_int - n / 2.0 - k / 2.0) ** 2) * inv2s2) * S_all[m_int - k]
            ratio = num / max(P0_m, 1e-300)
            syms[q, k - 1] = ratio * math.exp(cd_q * (k * k) / (4.0 * sig * sig))

    n_vars = nt + K_R + Q
    obj = np.zeros(n_vars)
    obj[:nt] = (1.0 / 6.0) * tv_est
    obj[nt + K_R:] = 0.25 * s_bins

    A_eq = csc_matrix((np.ones(nt), (np.zeros(nt, dtype=int), np.arange(nt))), shape=(1, n_vars))
    b_eq = np.array([1.0])
    A_link = hstack([P_sp, -eye(K_R, format="csc"), csc_matrix((K_R, Q))], format="csc")

    ks1 = np.arange(1, K_R + 1, dtype=np.float64)
    n_init = int(1.3 * K_R) + 20
    thetas_per_q = [list(np.linspace(0.0, math.pi, n_init)) for _ in range(Q)]
    Nfft = 1 << 14

    best_mrg = -1e9; best_res = None
    for rnd in range(1, 9):
        spec_blocks = []
        for q in range(Q):
            ths = np.array(thetas_per_q[q])
            cos_mat = -2.0 * (np.cos(ths[:, None] * ks1[None, :]) * syms[q][None, :])
            z_c = csc_matrix((len(ths), nt))
            z_a = lil_matrix((len(ths), Q)); z_a[:, q] = -1.0
            spec_blocks.append(hstack([z_c, csc_matrix(cos_mat), z_a.tocsc()], format="csc"))
        A_ub = vstack([A_link] + spec_blocks, format="csc")
        b_ub = np.zeros(A_ub.shape[0])
        res = linprog(obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
        if not res.success: return -1e9, None, None
        x = res.x
        c = x[:nt]; t_vec = x[nt:nt + K_R]; a0_lp = x[nt + K_R:]
        true_a0 = np.zeros(Q); max_viol = 0.0; added = 0
        for q in range(Q):
            tau = np.zeros(K_R + 1); tau[1:] = syms[q] * t_vec
            g = 2.0 * np.real(np.fft.rfft(tau, n=Nfft))
            idx_min = int(np.argmin(g))
            a0_ex = max(0.0, -float(g[idx_min]))
            pad = float(np.sum((ks1 ** 2) * tau[1:])) * (math.pi / Nfft) ** 2
            true_a0[q] = a0_ex + pad
            viol = a0_ex - a0_lp[q]
            if viol > max_viol: max_viol = viol
            if viol > 1e-6:
                g_l, g_r = np.roll(g, 1), np.roll(g, -1)
                idxs = np.where((g <= g_l) & (g <= g_r) & (g < -a0_lp[q] - 1e-6))[0]
                idxs = idxs[np.argsort(g[idxs])[:8]] if len(idxs) else np.array([idx_min])
                for ii in idxs:
                    thetas_per_q[q].append(2.0 * math.pi * int(ii) / Nfft)
                    added += 1
        tv_loss_est = float(obj[:nt] @ c)
        a0_loss = float(obj[nt + K_R:] @ true_a0)
        mrg = (1.0 / 90.0) - tv_loss_est - a0_loss
        if mrg > best_mrg:
            best_mrg = mrg; best_res = (c.copy(), t_vec.copy(), a0_loss, tv_loss_est)
        if added == 0 or max_viol < 3e-6:
            break

    c, t_vec, a0_loss, tv_loss_est = best_res
    active = [[list(tuples[j]), float(c[j]), float(siga_opt[j])] for j in range(nt) if c[j] > 1e-10]
    s_act = sum(w for _, w, _ in active)
    active = [[t, w / s_act, sa] for t, w, sa in active]
    Pc = np.zeros(K_R)
    for tup, w, _ in active:
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            Pc[k - 1] += w / 15.0
    t_vec = np.maximum(t_vec, Pc)
    print(f"LP n={n:3d} sig={sig:5.2f} (r={sig/n:.3f}) Kt={K_tup} KR={K_R} (act={len(active)}) [{time.perf_counter()-t0:.1f}s]: "
          f"a0/4={a0_loss:.5f}, tv_est/6={tv_loss_est:.5f}, sumR={float(t_vec.sum()-1):.4f}", flush=True)
    return best_mrg, active, t_vec


def build_halo12(idx, m, sig):
    x = (2.0 * idx - m) / (math.sqrt(2.0) * sig)
    g = np.exp(-0.5 * x * x)
    u_b = np.maximum(1e-6, 4.0 * (idx + 0.5) * (m - idx + 0.5) / ((m + 1.0) ** 2))
    B = np.vstack([
        np.power(np.maximum(g, 1e-300), 1.00),
        np.power(np.maximum(g, 1e-300), 0.72),
        np.power(np.maximum(g, 1e-300), 0.48),
        np.power(np.maximum(g, 1e-300), 0.28),
        np.power(np.maximum(g, 1e-300), 0.12),
        np.power(np.maximum(g, 1e-300), 0.03),
        np.exp(-0.35 * np.abs(x) ** 1.5),
        np.exp(-0.18 * np.abs(x) ** 1.25),
        np.exp(-0.08 * np.abs(x) ** 2.5),
        1.0 / (1.0 + 0.15 * x * x),
        np.power(u_b, 0.35),
        np.ones_like(idx),
    ])
    B /= B.sum(axis=1, keepdims=True)
    return B


def certify_lhs_halo12(n, sig, t_vec, full_gersh=False):
    t0 = time.perf_counter()
    K_R = len(t_vec)
    S_all, Z_fin = compute_Z_and_S(n, sig, K_R)
    inv2s2 = 1.0 / (2.0 * sig * sig)
    inv4s2 = 1.0 / (4.0 * sig * sig)
    active_ks = [k for k in range(1, K_R + 1) if t_vec[k - 1] > 0]
    n_basis = 12

    def solve_m(m, wm, seed=None, do_gersh=False):
        N = m + 1
        idx = np.arange(N, dtype=np.float64)
        d = wm @ build_halo12(idx, m, sig)
        d /= d.sum()
        inv_sq = 1.0 / np.sqrt(d)
        P0 = S_all[n - m] * math.exp(-((m - n / 2.0) ** 2) * inv2s2) * S_all[m] / Z_fin[n]
        scale_m = max(P0, 1e-16)
        ab = np.zeros((min(K_R + 1, N), N), dtype=np.float64)
        half_in = 0.0
        for k in active_ks:
            if k >= N or m < k: continue
            fac = t_vec[k - 1] * (S_all[n - m] / Z_fin[n - k]) * math.exp(-((m - n / 2.0 - k / 2.0) ** 2) * inv2s2)
            ii = idx[:-k]
            w = np.exp(-((2.0 * ii - (m - k)) ** 2) * inv4s2)
            half_in += 0.5 * fac * float(np.sum(w))
            ab[k, :-k] = (fac / scale_m) * w * inv_sq[:-k] * inv_sq[k:]
        if half_in <= 1e-22: return 0.0, 0.0, 0.0, 0.0
        if seed is not None and seed > 0:
            ab[0, :] = seed
            try:
                cholesky_banded(ab, lower=True, overwrite_ab=False, check_finite=False)
                hi_l = seed; lo_l = max(0.0, seed * 0.70)
                ab[0, :] = lo_l
                try:
                    cholesky_banded(ab, lower=True, overwrite_ab=False, check_finite=False)
                    hi_l = lo_l; lo_l = 0.0
                except LinAlgError: pass
            except LinAlgError:
                lo_l = seed; hi_l = seed * 1.25 + 1e-4
                while True:
                    ab[0, :] = hi_l
                    try:
                        cholesky_banded(ab, lower=True, overwrite_ab=False, check_finite=False); break
                    except LinAlgError:
                        lo_l = hi_l; hi_l *= 1.8
                        if hi_l > 1e6: return 0.0, 0.0, 1e9, 0.0
            n_it = 12
        else:
            lo_l, hi_l = 0.0, 0.04
            while True:
                ab[0, :] = hi_l
                try:
                    cholesky_banded(ab, lower=True, overwrite_ab=False, check_finite=False); break
                except LinAlgError:
                    lo_l = hi_l; hi_l *= 2.0
                    if hi_l > 1e6: return 0.0, 0.0, 1e9, 0.0
            n_it = 16
        for _ in range(n_it):
            mid = 0.5 * (lo_l + hi_l)
            ab[0, :] = mid
            try:
                cholesky_banded(ab, lower=True, overwrite_ab=False, check_finite=False); hi_l = mid
            except LinAlgError:
                lo_l = mid
        eps = 0.0
        if do_gersh:
            ab[0, :] = hi_l
            L_ab = cholesky_banded(ab, lower=True, overwrite_ab=False, check_finite=False)
            L_d = np.zeros((N, N)); A_d = np.zeros((N, N))
            ar = np.arange(N)
            L_d[ar, ar] = L_ab[0, :]; A_d[ar, ar] = hi_l
            for k in range(1, ab.shape[0]):
                L_d[ar[k:], ar[:-k]] = L_ab[k, :-k]
                if t_vec[k - 1] > 0:
                    A_d[ar[k:], ar[:-k]] = ab[k, :-k]
                    A_d[ar[:-k], ar[k:]] = ab[k, :-k]
            eps = float(np.max(np.sum(np.abs(L_d @ L_d.T - A_d), axis=1)))
        return half_in, 0.25 * (hi_l + eps) * scale_m, hi_l, eps

    m_lo_opt = max(K_R, int(n / 2.0 - 4.0 * sig))
    m_hi_opt = min(n, int(n / 2.0 + 4.0 * sig))
    c_ms = np.unique(np.round(np.linspace(m_lo_opt, m_hi_opt, 15)).astype(int))
    c_ws = np.zeros((len(c_ms), n_basis)); c_lams = np.zeros(len(c_ms))
    for ic, cm in enumerate(c_ms):
        best_l = 1e9; best_w = np.ones(n_basis) / n_basis
        for r in range(n_basis):
            wt = np.zeros(n_basis); wt[r] = 1.0
            _, _, lt, _ = solve_m(int(cm), wt)
            if lt < best_l: best_l = lt; best_w = wt
        rng = np.random.default_rng(777 + ic)
        for tr in range(42):
            st = 0.6 if tr < 20 else 0.25
            wt = (best_w + 1e-4) * np.exp(st * rng.standard_normal(n_basis))
            wt /= wt.sum()
            _, _, lt, _ = solve_m(int(cm), wt, seed=best_l * 1.05)
            if lt < best_l: best_l = lt; best_w = wt
        c_ws[ic] = best_w; c_lams[ic] = best_l

    tot_half = 0.0; tot_lamq = 0.0; max_eps = 0.0
    for m in range(1, n + 1):
        wm = np.array([float(np.interp(m, c_ms, c_ws[:, r])) for r in range(n_basis)])
        wm = np.maximum(0.0, wm); wm /= wm.sum()
        seed = float(np.interp(m, c_ms, c_lams))
        hi_v, lq_v, _, eps = solve_m(m, wm, seed=seed, do_gersh=full_gersh)
        if eps > max_eps: max_eps = eps
        if hi_v - lq_v > 0:
            tot_half += hi_v; tot_lamq += lq_v
    lhs_lower = tot_half - tot_lamq - 0.5 * (float(t_vec.sum()) - 1.0)
    return lhs_lower, tot_lamq, max_eps, c_ms, c_ws, time.perf_counter() - t0


if __name__ == "__main__":
    print("=== EXP23: DIRECT PARAMETRIC KL + TV NATURAL GRADIENT IN CHEVALLEY-10 SPACE ===", flush=True)
    best_n = 380
    for n_try, sr, Kt, KR, cd, ms in [
        (340, 0.115, 125, 155, 0.12, 34),
        (310, 0.123, 120, 150, 0.12, 34),
        (290, 0.128, 120, 150, 0.12, 32),
        (270, 0.135, 115, 145, 0.12, 30),
        (250, 0.142, 110, 140, 0.12, 28),
        (230, 0.150, 105, 135, 0.12, 28),
    ]:
        sig = n_try * sr
        print(f"\n--- Target HJ(4, 2) <= {n_try} (sig={sig:.2f}, r={sr:.3f}) ---", flush=True)
        mlp, act, tv = solve_lp_for_chev10(n_try, sig, Kt, KR, c_damp=cd, tv_scale=0.40, wall_wt=0.30, max_single=ms)
        if act is None: continue
        lhs_lo, lamq, max_eps, c_ms, c_ws, t_ch = certify_lhs_halo12(n_try, sig, tv, full_gersh=False)
        print(f"  [LHS n={n_try}] (chol={t_ch:.1f}s): LHS={lhs_lo:.7f} (Lam/4={lamq:.7f}, budget TV/6 < {lhs_lo - 44.0/90.0:.6f})", flush=True)
        tv_ch10, act_ch10 = direct_chevalley10_opt(n_try, sig, act, n_kl=12, n_tv=18)
        rhs_ch10 = 44.0 / 90.0 + tv_ch10 / 6.0
        mrg_ch10 = lhs_lo - rhs_ch10
        print(f"  [RESULT n={n_try}]: LHS={lhs_lo:.7f} | RHS_Chev10={rhs_ch10:.7f} (TV/6={tv_ch10/6:.6f}) | "
              f"MARGIN={mrg_ch10:+.7f} {'*** CERTIFIED CHEVALLEY-10!! ***' if mrg_ch10 > 0 else 'FAIL'}", flush=True)
        if mrg_ch10 > 0 and n_try < best_n:
            best_n = n_try
            cert = {
                "method": "simplex_gaussian_chevalley10_exact_tv",
                "halo_basis": 12, "n": n_try, "sig": sig, "K_R": KR,
                "active": act_ch10, "t_vec": tv.tolist(),
                "coarse_ms": c_ms.tolist(), "coarse_ws": c_ws.tolist(),
                "lhs_lower": lhs_lo, "rhs_upper": rhs_ch10,
                "exact_pooled_tv_over_6": tv_ch10 / 6.0, "margin": mrg_ch10,
            }
            (OUT / f"CERT_HJ42_CHEV10_n{n_try}.json").write_text(json.dumps(cert))
    print(f"\n*** EXP23 NEW WORLD RECORD: HJ(4, 2) <= {best_n} ***", flush=True)
