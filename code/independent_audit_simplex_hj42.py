#!/usr/bin/env python3
"""
independent_audit_simplex_hj42.py -- ZERO-SHARED-CODE INDEPENDENT AUDITOR
for Simplex-Reweighted, Deconvolved-Background, Chevalley-10, & Joint Nonparametric
Lavrov Certificates of HJ(4, 2) <= n!

Imports NOTHING from any solver script. Runs in 100% pure Python stdlib + NumPy
(uses scipy.linalg.cholesky_banded if installed, otherwise falls back automatically
to pure NumPy np.linalg.cholesky!).

Supports all Simplex-Reweighted certificate families:
  1. "simplex_gaussian_exact_tv"             (fixed background width sig_a == sig)
  2. "simplex_gaussian_deconv_exact_tv"      (per-tuple deconvolved background width sig_a <= sig)
  3. "simplex_gaussian_chevalley10_exact_tv" (per-tuple 10-param S_4-invariant Chevalley density g_a)
  4. "simplex_gaussian_sym16_exact_tv"       (per-tuple 16-param S_4-invariant density g_a)
  5. "simplex_gaussian_nonparam_exact_tv"    (joint pooled nonparametric S_4-orbit density g_a via .npz)
  6. "simplex_product_nonparam_exact_tv"     (general M-independent product target + nonparametric g_a)
"""
import itertools
import json
import math
import sys
import time
from pathlib import Path
import numpy as np

try:
    from scipy.linalg import cholesky_banded as _scipy_cholesky_banded
except ImportError:
    _scipy_cholesky_banded = None

PERMS4 = list(itertools.permutations(range(4)))


def _banded_to_dense(ab, K_loc, N, t_vec):
    A_d = np.zeros((N, N), dtype=np.float64)
    ar = np.arange(N)
    A_d[ar, ar] = ab[0, :]
    for k in range(1, K_loc + 1):
        if t_vec[k - 1] > 0.0:
            A_d[ar[k:], ar[:-k]] = ab[k, :-k]
            A_d[ar[:-k], ar[k:]] = ab[k, :-k]
    return A_d


def build_halo_independent(idx, m, sig, n_basis=10):
    x = (2.0 * idx - m) / (math.sqrt(2.0) * sig)
    g = np.exp(-0.5 * x * x)
    rows = [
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
    ]
    if n_basis == 12:
        u_b = np.maximum(1e-6, 4.0 * (idx + 0.5) * (m - idx + 0.5) / ((m + 1.0) ** 2))
        rows.append(np.power(u_b, 0.35))
        rows.append(np.ones_like(idx))
    elif n_basis != 10:
        raise ValueError(f"Unsupported halo basis count: {n_basis}")
    B = np.vstack(rows)
    B /= B.sum(axis=1, keepdims=True)
    return B


def compute_Z_gauss_exact(M, sig):
    u = np.arange(M + 1, dtype=np.float64)
    psi = np.exp(-((u - M * 0.25) ** 2) / (2.0 * sig * sig))
    S2 = np.convolve(psi, psi)[:M + 1]
    return float(np.dot(S2, S2[::-1]))


def build_orbits_pure_numpy(M):
    """Builds exact sorted-orbit table (u0 <= u1 <= u2 <= u3, sum = M) in 100% pure NumPy."""
    u0_chunks, u1_chunks, u2_chunks, u3_chunks = [], [], [], []
    off = np.full((M // 4 + 2, M // 3 + 3), -1, dtype=np.int32)
    cur = 0
    for u0 in range(M // 4 + 1):
        rem1 = M - u0
        for u1 in range(u0, rem1 // 3 + 1):
            off[u0, u1] = cur
            rem2 = rem1 - u1
            u2_hi = rem2 // 2
            L = u2_hi - u1 + 1
            if L <= 0:
                continue
            u2 = np.arange(u1, u2_hi + 1, dtype=np.int32)
            u0_chunks.append(np.full(L, u0, dtype=np.int32))
            u1_chunks.append(np.full(L, u1, dtype=np.int32))
            u2_chunks.append(u2)
            u3_chunks.append(rem2 - u2)
            cur += L
    orbs = np.column_stack([
        np.concatenate(u0_chunks),
        np.concatenate(u1_chunks),
        np.concatenate(u2_chunks),
        np.concatenate(u3_chunks),
    ])
    e01 = orbs[:, 0] == orbs[:, 1]
    e12 = orbs[:, 1] == orbs[:, 2]
    e23 = orbs[:, 2] == orbs[:, 3]
    mults = np.full(orbs.shape[0], 24.0, dtype=np.float64)
    mults[e01 | e12 | e23] = 12.0
    mults[e01 & e23] = 6.0
    mults[(e01 & e12) | (e12 & e23)] = 4.0
    mults[e01 & e12 & e23] = 1.0
    expected_card = (M + 3) * (M + 2) * (M + 1) // 6
    assert int(round(float(mults.sum()))) == expected_card, f"|T_{M}^(4)| mismatch!"
    return orbs, mults, off


def sym_features_pure_numpy(orbs, M, sig, n_feat=10):
    """Exact S_4-invariant features on T_M^(4) in pure vectorized NumPy (n_feat = 10 or 16)."""
    cM = M * 0.25
    x = (orbs.astype(np.float64) - cM) / sig
    x2 = x * x
    p2 = np.sum(x2, axis=1)
    p3 = np.sum(x2 * x, axis=1)
    p4 = np.sum(x2 * x2, axis=1)
    t1 = max(2.0, 0.15 * sig)
    t2 = max(5.0, 0.40 * sig)
    u_f = orbs.astype(np.float64)
    w1 = np.sum(np.exp(-u_f / t1), axis=1)
    w2 = np.sum(np.exp(-u_f / t2), axis=1)
    cols = [p2, p3, p4, p2 * p2, p2 * p3, p2 * p4, p3 * p3, p2 * p2 * p2, w1, w2]
    if n_feat == 16:
        x0 = x[:, 0]; x3 = x[:, 3]
        u0 = u_f[:, 0]
        cols.extend([x0, x3, x0 * x0, x3 * x3, np.exp(-u0 / 3.0), np.exp(-u0 / 8.0)])
    elif n_feat != 10:
        raise ValueError(f"Unsupported feature count: {n_feat}")
    return np.column_stack(cols)


def sort4_vec_pure_numpy(a, b, c, d):
    """5-comparator vectorized pure-NumPy sorting network for 4 1D int arrays."""
    a, b = np.minimum(a, b), np.maximum(a, b)
    c, d = np.minimum(c, d), np.maximum(c, d)
    a, c = np.minimum(a, c), np.maximum(a, c)
    b, d = np.minimum(b, d), np.maximum(b, d)
    b, c = np.minimum(b, c), np.maximum(b, c)
    return a, b, c, d


def exact_tv_sym_pure_numpy(n, sig, active_sym, n_feat=10):
    cache_M = {}
    def get_M(M):
        if M not in cache_M:
            orbs, mults, off = build_orbits_pure_numpy(M)
            r2 = np.sum((orbs.astype(np.float64) - M * 0.25) ** 2, axis=1)
            raw = np.exp(-r2 / (2.0 * sig * sig))
            hM = raw / float(np.dot(mults, raw))
            assert abs(float(np.dot(mults, hM)) - 1.0) < 1e-12
            cache_M[M] = [orbs, mults, off, hM, None]
        return cache_M[M]

    g_by_k_Mb_bp = {}
    p_k_map = {}
    max_g_err = 0.0

    for tup, wt, theta in active_sym:
        Mb = n - sum(tup)
        entry_b = get_M(Mb)
        ob, mb, _ = entry_b[0], entry_b[1], entry_b[2]
        if entry_b[4] is None:
            entry_b[4] = sym_features_pure_numpy(ob, Mb, sig, n_feat=n_feat)
        F = entry_b[4]
        lp = F @ np.array(theta, dtype=np.float64)
        lp -= float(np.max(lp))
        g_orb = np.exp(lp)
        g_orb /= float(np.dot(mb, g_orb))
        max_g_err = max(max_g_err, abs(float(np.dot(mb, g_orb)) - 1.0))
        assert np.all(g_orb >= 0.0) and np.all(np.isfinite(g_orb))

        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            p_k_map[k] = p_k_map.get(k, 0.0) + wt / 15.0
            get_M(n - k)
            b = [tup[r] for r in range(4) if not ((mask >> r) & 1)]
            b_pad = b + [0] * (4 - len(b))
            uniq = {}
            for pi in PERMS4:
                bp = (b_pad[pi[0]], b_pad[pi[1]], b_pad[pi[2]], b_pad[pi[3]])
                uniq[bp] = uniq.get(bp, 0) + 1
            for bp, cnt in uniq.items():
                key = (k, Mb, bp)
                fac = (wt / 15.0) * (cnt / 24.0)
                if key not in g_by_k_Mb_bp:
                    g_by_k_Mb_bp[key] = fac * g_orb
                else:
                    g_by_k_Mb_bp[key] += fac * g_orb

    mu_by_k = {k: np.zeros(cache_M[n - k][0].shape[0], dtype=np.float64) for k in p_k_map}
    for (k, Mb, bp), g_acc in g_by_k_Mb_bp.items():
        oM = cache_M[n - k][0]
        offb = cache_M[Mb][2]
        b0, b1, b2, b3 = bp
        y0 = oM[:, 0] - b0; y1 = oM[:, 1] - b1; y2 = oM[:, 2] - b2; y3 = oM[:, 3] - b3
        ok = (y0 >= 0) & (y1 >= 0) & (y2 >= 0) & (y3 >= 0)
        if not np.any(ok):
            continue
        s0, s1, s2, _ = sort4_vec_pure_numpy(y0[ok], y1[ok], y2[ok], y3[ok])
        oid = offb[s0, s1] + (s2 - s1)
        mu_by_k[k][ok] += g_acc[oid]

    E_tv = 0.0; max_h_err = 0.0; max_mu_err = 0.0
    for k in sorted(p_k_map.keys()):
        pk = p_k_map[k]
        oM, mM, _, hM, _ = cache_M[n - k]
        max_h_err = max(max_h_err, abs(float(np.dot(mM, hM)) - 1.0))
        max_mu_err = max(max_mu_err, abs(float(np.dot(mM, mu_by_k[k])) / pk - 1.0))
        diff = pk * hM - mu_by_k[k]
        pos = diff > 0.0
        if np.any(pos):
            E_tv += float(np.dot(mM[pos], diff[pos]))
    assert max_g_err < 1e-12, f"g_a norm error {max_g_err}"
    assert max_h_err < 1e-11, f"h_M norm error {max_h_err}"
    assert max_mu_err < 1e-11, f"mu_k norm error {max_mu_err}"
    return E_tv, max_g_err, max_h_err, max_mu_err


def exact_tv_nonparam_pure_numpy(n, sig, active_list, npz_path: Path, f_profile=None):
    cache_M = {}
    def get_M(M):
        if M not in cache_M:
            orbs, mults, off = build_orbits_pure_numpy(M)
            if f_profile is None:
                r2 = np.sum((orbs.astype(np.float64) - M * 0.25) ** 2, axis=1)
                raw = np.exp(-r2 / (2.0 * sig * sig))
            else:
                raw = f_profile[orbs[:, 0]] * f_profile[orbs[:, 1]] * f_profile[orbs[:, 2]] * f_profile[orbs[:, 3]]
            hM = raw / float(np.dot(mults, raw))
            assert abs(float(np.dot(mults, hM)) - 1.0) < 1e-12
            cache_M[M] = (orbs, mults, off, hM)
        return cache_M[M]

    npz = np.load(npz_path)
    g_by_k_Mb_bp = {}
    p_k_map = {}
    max_g_err = 0.0

    for idx_t, entry in enumerate(active_list):
        tup, wt = entry[0], float(entry[1])
        Mb = n - sum(tup)
        ob, mb, _, _ = get_M(Mb)
        g_raw = np.asarray(npz[f"g_{idx_t}"], dtype=np.float64)
        assert g_raw.shape == (ob.shape[0],), f"g_{idx_t} shape {g_raw.shape} != ({ob.shape[0]},)"
        assert np.all(np.isfinite(g_raw)) and np.all(g_raw >= 0.0), f"Invalid g_{idx_t}"
        tot_g = float(np.dot(mb, g_raw))
        assert tot_g > 0.0, f"Zero mass in g_{idx_t}"
        g_orb = g_raw / tot_g
        max_g_err = max(max_g_err, abs(float(np.dot(mb, g_orb)) - 1.0))

        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            p_k_map[k] = p_k_map.get(k, 0.0) + wt / 15.0
            get_M(n - k)
            b = [tup[r] for r in range(4) if not ((mask >> r) & 1)]
            b_pad = b + [0] * (4 - len(b))
            uniq = {}
            for pi in PERMS4:
                bp = (b_pad[pi[0]], b_pad[pi[1]], b_pad[pi[2]], b_pad[pi[3]])
                uniq[bp] = uniq.get(bp, 0) + 1
            for bp, cnt in uniq.items():
                key = (k, Mb, bp)
                fac = (wt / 15.0) * (cnt / 24.0)
                if key not in g_by_k_Mb_bp:
                    g_by_k_Mb_bp[key] = fac * g_orb
                else:
                    g_by_k_Mb_bp[key] += fac * g_orb

    mu_by_k = {k: np.zeros(cache_M[n - k][0].shape[0], dtype=np.float64) for k in p_k_map}
    for (k, Mb, bp), g_acc in g_by_k_Mb_bp.items():
        oM = cache_M[n - k][0]
        offb = cache_M[Mb][2]
        b0, b1, b2, b3 = bp
        y0 = oM[:, 0] - b0; y1 = oM[:, 1] - b1; y2 = oM[:, 2] - b2; y3 = oM[:, 3] - b3
        ok = (y0 >= 0) & (y1 >= 0) & (y2 >= 0) & (y3 >= 0)
        if not np.any(ok):
            continue
        s0, s1, s2, _ = sort4_vec_pure_numpy(y0[ok], y1[ok], y2[ok], y3[ok])
        oid = offb[s0, s1] + (s2 - s1)
        mu_by_k[k][ok] += g_acc[oid]

    E_tv = 0.0; max_h_err = 0.0; max_mu_err = 0.0
    for k in sorted(p_k_map.keys()):
        pk = p_k_map[k]
        oM, mM, _, hM = cache_M[n - k]
        max_h_err = max(max_h_err, abs(float(np.dot(mM, hM)) - 1.0))
        max_mu_err = max(max_mu_err, abs(float(np.dot(mM, mu_by_k[k])) / pk - 1.0))
        diff = pk * hM - mu_by_k[k]
        pos = diff > 0.0
        if np.any(pos):
            E_tv += float(np.dot(mM[pos], diff[pos]))
    assert max_g_err < 1e-12 and max_h_err < 1e-11 and max_mu_err < 1e-11
    return E_tv, max_g_err, max_h_err, max_mu_err


def exact_tv_one_k_pure_numpy(M, sig, Z_M, shifts, shift_g, shift_wts, siga_arr):
    cM = M * 0.25
    u_all = np.arange(M + 1, dtype=np.float64)
    psi_M = np.exp(-((u_all - cM) ** 2) / (2.0 * sig * sig))
    inv_ZM = 1.0 / Z_M

    n_g = len(siga_arr)
    psi_bg = np.zeros((n_g, M + 2), dtype=np.float64)
    for g in range(n_g):
        sa = siga_arr[g]
        psi_bg[g, :M + 1] = np.exp(-((u_all - cM) ** 2) / (2.0 * sa * sa))

    s0, s1, s2, s3 = shifts[:, 0], shifts[:, 1], shifts[:, 2], shifts[:, 3]
    neg_sentinel = M + 1

    tv_tot = 0.0; sum_h = 0.0; sum_mu = 0.0
    for u0 in range(M // 4 + 1):
        f0 = psi_M[u0]
        ok0 = (u0 >= s0)
        s0_0 = s0[ok0]; s1_0 = s1[ok0]; s2_0 = s2[ok0]; s3_0 = s3[ok0]
        g_0 = shift_g[ok0]; w_0 = shift_wts[ok0]
        f0_s = w_0 * psi_bg[g_0, u0 - s0_0]

        rem1 = M - u0
        for u1 in range(u0, rem1 // 3 + 1):
            f01 = f0 * psi_M[u1]
            rem2 = rem1 - u1
            u2_hi = rem2 // 2
            if u2_hi < u1:
                continue
            u2 = np.arange(u1, u2_hi + 1, dtype=np.int64)
            u3 = rem2 - u2
            L = len(u2)
            hu = (f01 * inv_ZM) * psi_M[u2] * psi_M[u3]

            e01 = (u0 == u1); e12 = (u1 == u2); e23 = (u2 == u3)
            mult = np.full(L, 24.0, dtype=np.float64)
            if e01:
                mult[:] = 12.0; mult[e12] = 4.0; mult[e23] = 6.0; mult[e12 & e23] = 1.0
            else:
                mult[e12] = 12.0; mult[e23] = 12.0; mult[e12 & e23] = 4.0

            ok1 = (u1 >= s1_0)
            if np.any(ok1):
                g1 = g_0[ok1]
                f01_s = f0_s[ok1] * psi_bg[g1, u1 - s1_0[ok1]]
                y2 = u2[None, :] - s2_0[ok1, None]
                y3 = u3[None, :] - s3_0[ok1, None]
                y2_c = np.where(y2 >= 0, y2, neg_sentinel)
                y3_c = np.where(y3 >= 0, y3, neg_sentinel)
                g1_col = g1[:, None]
                mu = f01_s @ (psi_bg[g1_col, y2_c] * psi_bg[g1_col, y3_c])
            else:
                mu = np.zeros(L, dtype=np.float64)

            sum_h += float(np.dot(mult, hu))
            sum_mu += float(np.dot(mult, mu))
            diff = hu - mu
            pos = diff > 0.0
            if np.any(pos):
                tv_tot += float(np.dot(mult[pos], diff[pos]))

    return tv_tot, sum_h, sum_mu


def build_product_basis_independent(rsum, N, n_basis=10, sig_ref=0.0):
    rmax = max(float(np.max(rsum)), 1e-30)
    rn = rsum / rmax
    idx = np.arange(N, dtype=np.float64)
    u_b = np.maximum(1e-6, 4.0 * (idx + 0.5) * (N - 0.5 - idx) / (N * N))
    if n_basis == 14:
        x = (2.0 * idx - (N - 1.0)) / (math.sqrt(2.0) * sig_ref)
        g = np.exp(-0.5 * x * x)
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
            (rn + 1e-5) ** 0.70,
            (rn + 1e-5) ** 0.30,
            u_b ** 0.35,
            np.ones(N, dtype=np.float64),
        ])
    elif n_basis == 10:
        B = np.vstack([
            (rn + 1e-5) ** 1.00,
            (rn + 1e-5) ** 0.72,
            (rn + 1e-5) ** 0.48,
            (rn + 1e-5) ** 0.28,
            (rn + 1e-5) ** 0.12,
            (rn + 1e-5) ** 0.03,
            (rn + 1e-3) ** 0.60,
            (rn + 1e-3) ** 0.20,
            u_b ** 0.35,
            np.ones(N, dtype=np.float64),
        ])
    else:
        raise ValueError(f"Unsupported product basis count: {n_basis}")
    B /= B.sum(axis=1, keepdims=True)
    return B


def audit_certificate(cert_path: Path):
    t_start = time.perf_counter()
    cert = json.loads(cert_path.read_text())
    method = cert["method"]
    assert method in (
        "simplex_gaussian_exact_tv",
        "simplex_gaussian_deconv_exact_tv",
        "simplex_gaussian_chevalley10_exact_tv",
        "simplex_gaussian_sym16_exact_tv",
        "simplex_gaussian_nonparam_exact_tv",
        "simplex_product_nonparam_exact_tv",
    ), f"Unsupported method: {method}"
    n = int(cert["n"])
    is_product = (method == "simplex_product_nonparam_exact_tv")
    sig = float(cert.get("sig", 0.0))
    f_prof = np.array(cert["f_profile"], dtype=np.float64) if is_product else None
    if is_product:
        assert len(f_prof) == n + 1 and np.all(np.isfinite(f_prof)) and np.all(f_prof >= 0.0) and float(f_prof.max()) > 0.0
    K_R = int(cert["K_R"])
    raw_active = cert["active"]
    t_vec = np.array(cert["t_vec"], dtype=np.float64)

    print("=" * 78, flush=True)
    print(f"INDEPENDENT ZERO-SHARED-CODE FULL-DENSE AUDIT (PURE NUMPY)", flush=True)
    print(f"  Certificate : {cert_path}", flush=True)
    print(f"  Method      : {method}", flush=True)
    info_str = f"profile={cert.get('kind','custom')}" if is_product else f"sig = {sig}"
    print(f"  Target      : HJ(4, 2) <= {n}  ({info_str}, K_R = {K_R}, active tuples = {len(raw_active)})", flush=True)
    print("=" * 78, flush=True)

    # --- CHECK 1: Tuple weights & kernel dominance ---
    assert len(t_vec) == K_R and np.all(t_vec >= 0.0), "Invalid t_vec"
    sum_c = 0.0
    Pc = np.zeros(K_R, dtype=np.float64)
    max_sa = 0
    for entry in raw_active:
        tup, wt = entry[0], float(entry[1])
        assert len(tup) == 4 and all(isinstance(x, int) and x >= 1 for x in tup), f"Bad tuple {tup}"
        assert wt > 0.0 and math.isfinite(wt), f"Bad wt: {wt}"
        sa_sum = sum(tup)
        assert sa_sum <= n, f"Tuple sum {sa_sum} > n={n}"
        max_sa = max(max_sa, sa_sum)
        sum_c += wt
        if method == "simplex_gaussian_chevalley10_exact_tv":
            assert len(entry) == 3 and len(entry[2]) == 10 and all(math.isfinite(float(v)) for v in entry[2])
        elif method == "simplex_gaussian_sym16_exact_tv":
            assert len(entry) == 3 and len(entry[2]) == 16 and all(math.isfinite(float(v)) for v in entry[2])
        elif method == "simplex_gaussian_deconv_exact_tv":
            assert len(entry) == 3 and float(entry[2]) > 0.0 and math.isfinite(float(entry[2]))
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            assert 1 <= k <= K_R, f"Subset sum k={k} outside [1, {K_R}]"
            Pc[k - 1] += wt / 15.0
    assert abs(sum_c - 1.0) < 1e-12, f"sum(c) = {sum_c} != 1"
    min_dom = float(np.min(t_vec - Pc))
    assert min_dom >= -1e-15, f"Kernel dominance violated: min(t - Pc) = {min_dom}"
    t_vec = np.maximum(t_vec, Pc)
    sum_R = float(np.sum(t_vec) - 1.0)
    print(f"[CHECK 1 PASS] sum(c) = {sum_c:.15f}, max(sum a) = {max_sa}, "
          f"min(t - Pc) = {min_dom:+.3e}, sum(R) = {sum_R:.8f}", flush=True)

    # --- CHECK 2: Exact partition functions Z(M) and S_all / S2 ---
    max_span = max(max_sa, K_R)
    Z_fin = {}
    if is_product:
        S2 = np.convolve(f_prof, f_prof)[:n + 1]
        for M in range(max(0, n - max_span), n + 1):
            Z_fin[M] = float(np.dot(S2[:M + 1], S2[M::-1]))
            assert Z_fin[M] > 0.0
        print(f"[CHECK 2 PASS] Exact product Z(M; f) computed on [{n - max_span}, {n}]: "
              f"Z[{n}]={Z_fin[n]:.6e}, Z[{n-max_span}]={Z_fin[n-max_span]:.6e}", flush=True)
    else:
        inv2s2 = 1.0 / (2.0 * sig * sig)
        inv4s2 = 1.0 / (4.0 * sig * sig)
        S_all = np.zeros(n + 1, dtype=np.float64)
        for L in range(n + 1):
            a = np.arange(L + 1, dtype=np.float64)
            S_all[L] = float(np.sum(np.exp(-((2.0 * a - L) ** 2) * inv4s2)))
        for M in range(max(0, n - max_span), n + 1):
            m_arr = np.arange(M + 1, dtype=np.float64)
            Z_fin[M] = float(np.sum(np.exp(-((m_arr - M / 2.0) ** 2) * inv2s2) * S_all[:M + 1] * S_all[M::-1]))
            assert Z_fin[M] > 0.0
        print(f"[CHECK 2 PASS] Exact Z(M; sig) computed on [{n - max_span}, {n}]: "
              f"Z[{n}]={Z_fin[n]:.6e}, Z[{n-max_span}]={Z_fin[n-max_span]:.6e}", flush=True)

    # --- CHECK 3: 100% EXACT POOLED-BY-k FINITE-SIMPLEX TV (PURE NUMPY!) ---
    t_tv0 = time.perf_counter()
    if method in ("simplex_gaussian_chevalley10_exact_tv", "simplex_gaussian_sym16_exact_tv"):
        n_feat = 16 if method == "simplex_gaussian_sym16_exact_tv" else 10
        E_tv, err_g, max_norm_err_h, max_norm_err_mu = exact_tv_sym_pure_numpy(n, sig, raw_active, n_feat=n_feat)
        extra_g = f"max |sum g_a - 1| = {err_g:.2e}, "
    elif method in ("simplex_gaussian_nonparam_exact_tv", "simplex_product_nonparam_exact_tv"):
        npz_path = cert_path.parent / cert["g_npz"]
        E_tv, err_g, max_norm_err_h, max_norm_err_mu = exact_tv_nonparam_pure_numpy(
            n, sig, raw_active, npz_path, f_profile=f_prof)
        extra_g = f"max |sum g_a - 1| = {err_g:.2e}, "
    else:
        extra_g = ""
        active = [(e[0], float(e[1]), float(e[2]) if len(e) == 3 else sig) for e in raw_active]
        siga_list = []; siga_to_idx = {}; Z_bg_cache = {}; by_k = {}; p_k_map = {}
        for tup, wt, sa in active:
            if sa not in siga_to_idx:
                siga_to_idx[sa] = len(siga_list)
                siga_list.append(sa)
            g_idx = siga_to_idx[sa]
            sa_sum = sum(tup); Mb = n - sa_sum
            if (Mb, sa) not in Z_bg_cache:
                Z_bg_cache[(Mb, sa)] = compute_Z_gauss_exact(Mb, sa)
            Zb = Z_bg_cache[(Mb, sa)]
            inv8g2 = 1.0 / (8.0 * sa * sa)
            for mask in range(1, 16):
                k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
                B = sa_sum - k
                p_k_map[k] = p_k_map.get(k, 0.0) + wt / 15.0
                b = [tup[r] for r in range(4) if not ((mask >> r) & 1)]
                b_pad = b + [0] * (4 - len(b))
                fac = (wt / 15.0) * math.exp((B * B) * inv8g2) / (24.0 * Zb)
                d_k = by_k.setdefault(k, {})
                for pi in PERMS4:
                    bp = (b_pad[pi[0]], b_pad[pi[1]], b_pad[pi[2]], b_pad[pi[3]])
                    key = (bp, g_idx)
                    d_k[key] = d_k.get(key, 0.0) + fac
        siga_arr = np.array(siga_list, dtype=np.float64)
        E_tv = 0.0; max_norm_err_h = 0.0; max_norm_err_mu = 0.0
        for k, d_k in sorted(by_k.items()):
            pk = p_k_map[k]
            shifts = np.array([key[0] for key in d_k.keys()], dtype=np.int64)
            shift_g = np.array([key[1] for key in d_k.keys()], dtype=np.int64)
            wts = np.array(list(d_k.values()), dtype=np.float64) / pk
            tv_k, sum_h, sum_mu = exact_tv_one_k_pure_numpy(n - k, sig, Z_fin[n - k], shifts, shift_g, wts, siga_arr)
            max_norm_err_h = max(max_norm_err_h, abs(sum_h - 1.0))
            max_norm_err_mu = max(max_norm_err_mu, abs(sum_mu - 1.0))
            E_tv += pk * tv_k
        assert max_norm_err_h < 1e-11 and max_norm_err_mu < 1e-11

    rhs_upper = 44.0 / 90.0 + E_tv / 6.0
    t_tv = time.perf_counter() - t_tv0
    print(f"[CHECK 3 PASS] Exact pure-NumPy pooled TV over ALL u in T_(n-k)^(4) [{t_tv:.2f}s]:", flush=True)
    print(f"               {extra_g}max |sum h_M - 1| = {max_norm_err_h:.2e}, max |sum mu_k - 1| = {max_norm_err_mu:.2e}", flush=True)
    print(f"               E_TV = {E_tv:.12f}  =>  E_TV / 6 = {E_tv / 6.0:.12f}", flush=True)
    print(f"               RHS_upper = 44/90 + E_TV/6 = {rhs_upper:.12f}", flush=True)

    # --- CHECK 4: 100% EXACT FULL-DENSE N x N CHOLESKY + GERSHGORIN OVER ALL m in [1, n]! ---
    t_ch0 = time.perf_counter()
    active_ks = [k for k in range(1, K_R + 1) if t_vec[k - 1] > 0.0]
    c_ms = np.array(cert["coarse_ms"], dtype=np.float64)
    c_ws = np.array(cert["coarse_ws"], dtype=np.float64)
    n_basis = c_ws.shape[1]

    tot_half = 0.0; tot_half_all_slices = 0.0; tot_lam_q = 0.0
    max_eps_scaled = 0.0; tot_eps_q = 0.0; slices_used = 0

    for m in range(1, n + 1):
        wm = np.array([float(np.interp(m, c_ms, c_ws[:, r])) for r in range(n_basis)])
        wm = np.maximum(0.0, wm); wm /= wm.sum()

        if is_product:
            s2_nm = S2[n - m]
            if s2_nm <= 0.0:
                continue
            M1 = m + 1
            rsum_full = np.zeros(M1, dtype=np.float64)
            half_in = 0.0
            k_ws = []
            for k in active_ks:
                if k > m:
                    continue
                fac = t_vec[k - 1] * (s2_nm / Z_fin[n - k])
                w = fac * f_prof[:m - k + 1] * f_prof[m - k::-1]
                s_w = float(np.sum(w))
                if s_w <= 0.0:
                    continue
                half_in += 0.5 * s_w
                rsum_full[:m - k + 1] += w
                rsum_full[k:] += w
                k_ws.append((k, w))
            tot_half_all_slices += half_in
            if half_in <= 1e-22:
                continue
            nz = np.nonzero(rsum_full > 0.0)[0]
            i_lo = int(nz[0]); i_hi = int(nz[-1])
            N = i_hi - i_lo + 1
            rsum = rsum_full[i_lo:i_hi + 1]
            d = wm @ build_product_basis_independent(rsum, N, n_basis=n_basis, sig_ref=sig)
            d /= d.sum()
            d_sum = float(d.sum())
            inv_sq = 1.0 / np.sqrt(d)
            scale = half_in
            K_loc = min(K_R, N - 1)
            ab = np.zeros((K_loc + 1, N), dtype=np.float64)
            for k, w in k_ws:
                if k > K_loc:
                    continue
                w_sub = w[i_lo:i_hi - k + 1]
                ab[k, :N - k] = (w_sub / scale) * inv_sq[:N - k] * inv_sq[k:]
        else:
            N = m + 1
            idx = np.arange(N, dtype=np.float64)
            d = wm @ build_halo_independent(idx, m, sig, n_basis=n_basis)
            d /= d.sum()
            d_sum = float(d.sum())
            inv_sq = 1.0 / np.sqrt(d)

            P0 = S_all[n - m] * math.exp(-((m - n / 2.0) ** 2) * inv2s2) * S_all[m] / Z_fin[n]
            scale = max(P0, 1e-16)
            K_loc = min(K_R, N - 1)
            ab = np.zeros((K_loc + 1, N), dtype=np.float64)
            half_in = 0.0
            for k in active_ks:
                if k > K_loc:
                    continue
                fac = t_vec[k - 1] * (S_all[n - m] / Z_fin[n - k]) * math.exp(-((m - n / 2.0 - k / 2.0) ** 2) * inv2s2)
                ii = idx[:-k]
                w = np.exp(-((2.0 * ii - (m - k)) ** 2) * inv4s2)
                half_in += 0.5 * fac * float(np.sum(w))
                ab[k, :-k] = (fac / scale) * w * inv_sq[:-k] * inv_sq[k:]
            tot_half_all_slices += half_in
            if half_in <= 1e-22:
                continue

        if _scipy_cholesky_banded is not None:
            lo_l, hi_l = 0.0, 0.04
            while True:
                ab[0, :] = hi_l
                try:
                    _scipy_cholesky_banded(ab, lower=True, overwrite_ab=False, check_finite=False); break
                except Exception:
                    lo_l = hi_l; hi_l *= 2.0
            for _ in range(26):
                mid = 0.5 * (lo_l + hi_l)
                ab[0, :] = mid
                try:
                    _scipy_cholesky_banded(ab, lower=True, overwrite_ab=False, check_finite=False); hi_l = mid
                except Exception:
                    lo_l = mid
            ab[0, :] = hi_l
            L_ab = _scipy_cholesky_banded(ab, lower=True, overwrite_ab=False, check_finite=True)

            L_d = np.zeros((N, N), dtype=np.float64)
            A_d = np.zeros((N, N), dtype=np.float64)
            ar = np.arange(N)
            L_d[ar, ar] = L_ab[0, :]
            A_d[ar, ar] = hi_l
            for k in range(1, K_loc + 1):
                L_d[ar[k:], ar[:-k]] = L_ab[k, :-k]
                if t_vec[k - 1] > 0.0:
                    A_d[ar[k:], ar[:-k]] = ab[k, :-k]
                    A_d[ar[:-k], ar[k:]] = ab[k, :-k]
        else:
            A_d = _banded_to_dense(ab, K_loc, N, t_vec)
            ar = np.arange(N)
            lo_l, hi_l = 0.0, 0.04
            while True:
                A_d[ar, ar] = hi_l
                try:
                    np.linalg.cholesky(A_d); break
                except np.linalg.LinAlgError:
                    lo_l = hi_l; hi_l *= 2.0
            for _ in range(26):
                mid = 0.5 * (lo_l + hi_l)
                A_d[ar, ar] = mid
                try:
                    np.linalg.cholesky(A_d); hi_l = mid
                except np.linalg.LinAlgError:
                    lo_l = mid
            A_d[ar, ar] = hi_l
            L_d = np.linalg.cholesky(A_d)

        eps = float(np.max(np.sum(np.abs(L_d @ L_d.T - A_d), axis=1)))
        lam_q = 0.25 * (hi_l + eps) * d_sum * scale
        if eps * scale > max_eps_scaled:
            max_eps_scaled = eps * scale
        if half_in - lam_q > 0.0:
            tot_half += half_in
            tot_lam_q += lam_q
            tot_eps_q += 0.25 * eps * d_sum * scale
            slices_used += 1

    expected_half = 0.5 * float(np.sum(t_vec))
    half_err = abs(tot_half_all_slices - expected_half)
    assert half_err < 1e-11, f"Total mass identity failed: err={half_err}"
    lhs_lower = tot_half - tot_lam_q - 0.5 * sum_R
    margin = lhs_lower - rhs_upper
    t_ch = time.perf_counter() - t_ch0

    print(f"[CHECK 4 PASS] Full-dense N x N Cholesky + Gershgorin across ALL m in [1, {n}] [{t_ch:.2f}s]:", flush=True)
    print(f"               Total mass check: |sum(half_all) - 0.5*sum(t)| = {half_err:.3e}", flush=True)
    print(f"               Active slices certified : {slices_used} / {n}", flush=True)
    print(f"               tot_half  = {tot_half:.12f}", flush=True)
    print(f"               tot_Lam/4 = {tot_lam_q:.12f}  (Gershgorin pad = {tot_eps_q:.3e}, max_eps = {max_eps_scaled:.3e})", flush=True)
    print(f"               LHS_lower = {lhs_lower:.12f}", flush=True)
    print("=" * 78, flush=True)
    print(f"  FINAL AUDITED LHS_lower = {lhs_lower:.12f}", flush=True)
    print(f"  FINAL AUDITED RHS_upper = {rhs_upper:.12f}", flush=True)
    print(f"  FINAL AUDITED MARGIN    = {margin:+.12f}  (total audit time: {time.perf_counter()-t_start:.2f}s)", flush=True)
    if margin > 1e-9:
        print(f"  STATUS: *** 100% INDEPENDENTLY CERTIFIED: HJ(4, 2) <= {n} ***", flush=True)
    else:
        print(f"  STATUS: FAILED (margin <= 1e-9)", flush=True)
        sys.exit(1)
    print("=" * 78, flush=True)


if __name__ == "__main__":
    if len(sys.argv) < 2:
        default_cert = Path(__file__).resolve().parent.parent / "certificates" / "hj42_upper" / "CERT_HJ42_CHEV10_n340.json"
        if default_cert.exists():
            audit_certificate(default_cert)
            sys.exit(0)
        print("Usage: python independent_audit_simplex_hj42.py <CERT_JSON>")
        sys.exit(2)
    audit_certificate(Path(sys.argv[1]))
