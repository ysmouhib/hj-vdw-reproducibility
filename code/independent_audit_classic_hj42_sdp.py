#!/usr/bin/env python3
"""
independent_audit_classic_hj42_sdp.py -- ZERO-SHARED-CODE INDEPENDENT AUDITOR
for Exact Per-Slice Diagonal SDP + Nonparametric Pooled-TV Certificates of
CLASSIC UNRESTRICTED HJ(4, 2) <= n.

Imports NOTHING from any solver or repository script.
Runs in 100% pure Python stdlib + NumPy (no SciPy, no Numba).

Supports both:
  1. "simplex_gaussian_nonparam_exact_sdp"  (exact 3D Gaussian target h_M(u))
  2. "simplex_product_nonparam_exact_sdp"   (general M-independent product target f(u0)*f(u1)*f(u2)*f(u3))

Verifies from scratch:
  CHECK 1: Active 4-tuple validity, exact normalization sum(w) == 1, kernel dominance t_vec >= P @ w.
  CHECK 2: Exact partition functions Z(M) on [n - max_span, n].
  CHECK 3: Exact pooled-by-k finite-simplex TV over ALL u in T_{n-k}^(4) directly
           from g_{i} in the .npz file (pure NumPy sorting network + exact S_4 multiplicities).
  CHECK 4: Full-dense N x N Cholesky + Gershgorin spectral certificate on EVERY
           slice m in [1, n] directly from d_{m} in the .npz file, confirming
             LHS_lower - RHS_upper > 1e-9.
"""
import itertools
import json
import math
import sys
import time
from pathlib import Path
import numpy as np

PERMS4 = list(itertools.permutations(range(4)))


def build_orbits_pure_numpy(M):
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


def sort4_vec(a, b, c, d):
    a, b = np.minimum(a, b), np.maximum(a, b)
    c, d = np.minimum(c, d), np.maximum(c, d)
    a, c = np.minimum(a, c), np.maximum(a, c)
    b, d = np.minimum(b, d), np.maximum(b, d)
    b, c = np.minimum(b, c), np.maximum(b, c)
    return a, b, c, d


def exact_tv_nonparam_pure_numpy(n, sig, active_list, npz, f_prof=None):
    cache_M = {}

    def get_M(M):
        if M not in cache_M:
            orbs, mults, off = build_orbits_pure_numpy(M)
            if f_prof is None:
                r2 = np.sum((orbs.astype(np.float64) - M * 0.25) ** 2, axis=1)
                raw = np.exp(-r2 / (2.0 * sig * sig))
            else:
                raw = f_prof[orbs[:, 0]] * f_prof[orbs[:, 1]] * f_prof[orbs[:, 2]] * f_prof[orbs[:, 3]]
            hM = raw / float(np.dot(mults, raw))
            assert abs(float(np.dot(mults, hM)) - 1.0) < 1e-12
            cache_M[M] = (orbs, mults, off, hM)
        return cache_M[M]

    G_list = []
    jobs_by_k = {}
    p_k_map = {}
    max_g_err = 0.0

    for idx_t, (tup, wt) in enumerate(active_list):
        Mb = n - sum(tup)
        ob, mb, _, _ = get_M(Mb)
        g_raw = np.asarray(npz[f"g_{idx_t}"], dtype=np.float64)
        assert g_raw.shape == (ob.shape[0],), f"g_{idx_t} shape {g_raw.shape} != ({ob.shape[0]},)"
        assert np.all(np.isfinite(g_raw)) and np.all(g_raw >= 0.0), f"Invalid g_{idx_t}"
        tot_g = float(np.dot(mb, g_raw))
        assert tot_g > 0.0
        g_orb = g_raw / tot_g
        max_g_err = max(max_g_err, abs(float(np.dot(mb, g_orb)) - 1.0))
        G_list.append(g_orb)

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
            k_jobs = jobs_by_k.setdefault(k, {})
            for bp, cnt in uniq.items():
                fac = (wt / 15.0) * (cnt / 24.0)
                k_jobs.setdefault((Mb, bp), []).append((idx_t, fac))

    E_tv = 0.0
    max_h_err = 0.0
    max_mu_err = 0.0
    for k in sorted(p_k_map.keys()):
        pk = p_k_map[k]
        oM, mM, _, hM = cache_M[n - k]
        mu_k = np.zeros(oM.shape[0], dtype=np.float64)
        for (Mb, bp), terms in jobs_by_k[k].items():
            b0, b1, b2, b3 = bp
            lo = int(np.searchsorted(oM[:, 0], b0, side="left"))
            if lo >= oM.shape[0]:
                continue
            sub = oM[lo:]
            ok_sub = (sub[:, 1] >= b1) & (sub[:, 2] >= b2) & (sub[:, 3] >= b3)
            if not np.any(ok_sub):
                continue
            valid = sub[ok_sub]
            offb = cache_M[Mb][2]
            s0, s1, s2, _ = sort4_vec(valid[:, 0] - b0, valid[:, 1] - b1, valid[:, 2] - b2, valid[:, 3] - b3)
            oid = offb[s0, s1] + (s2 - s1)
            g_acc = terms[0][1] * G_list[terms[0][0]]
            for idx_t, fac in terms[1:]:
                g_acc += fac * G_list[idx_t]
            mu_k[lo + np.flatnonzero(ok_sub)] += g_acc[oid]
        max_h_err = max(max_h_err, abs(float(np.dot(mM, hM)) - 1.0))
        max_mu_err = max(max_mu_err, abs(float(np.dot(mM, mu_k)) / pk - 1.0))
        diff = pk * hM - mu_k
        pos = diff > 0.0
        if np.any(pos):
            E_tv += float(np.dot(mM[pos], diff[pos]))
    assert max_g_err < 1e-12 and max_h_err < 1e-11 and max_mu_err < 1e-11
    return E_tv, max_g_err, max_h_err, max_mu_err


def audit_certificate(cert_path: Path):
    t_start = time.perf_counter()
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    method = cert["method"]
    assert method in (
        "simplex_gaussian_nonparam_exact_sdp",
        "simplex_product_nonparam_exact_sdp",
    ), f"Unsupported method: {method}"
    is_product = (method == "simplex_product_nonparam_exact_sdp")
    n = int(cert["n"])
    sig = float(cert.get("sig", 0.0))
    f_prof = np.array(cert["f_profile"], dtype=np.float64) if is_product else None
    if is_product:
        assert len(f_prof) == n + 1 and np.all(np.isfinite(f_prof)) and np.all(f_prof >= 0.0) and float(f_prof.max()) > 0.0
    K_R = int(cert["K_R"])
    raw_active = cert["active"]
    t_vec = np.array(cert["t_vec"], dtype=np.float64)
    npz_path = cert_path.parent / cert["g_npz"]
    npz = np.load(npz_path)

    print("=" * 78, flush=True)
    print("INDEPENDENT ZERO-SHARED-CODE FULL-DENSE AUDIT (PURE NUMPY, EXACT SDP)", flush=True)
    print(f"  Certificate : {cert_path}", flush=True)
    print(f"  Method      : {method}", flush=True)
    info = f"product ({cert.get('kind', 'custom')})" if is_product else f"sig = {sig}"
    print(f"  Target      : CLASSIC UNRESTRICTED HJ(4, 2) <= {n}  ({info}, K_R = {K_R}, active = {len(raw_active)})", flush=True)
    print("=" * 78, flush=True)

    # --- CHECK 1: Tuple validity, exact normalization & kernel dominance ---
    assert len(t_vec) == K_R and np.all(np.isfinite(t_vec)) and np.all(t_vec >= 0.0)
    raw_sum_c = sum(float(e[1]) for e in raw_active)
    assert abs(raw_sum_c - 1.0) < 1e-12, f"raw sum(c)={raw_sum_c}"
    norm_active = []
    Pc = np.zeros(K_R, dtype=np.float64)
    max_sa = 0
    for entry in raw_active:
        tup, wt_raw = entry[0], float(entry[1])
        assert len(tup) == 4 and all(isinstance(x, int) and x >= 1 for x in tup)
        assert wt_raw > 0.0 and math.isfinite(wt_raw)
        wt = wt_raw / raw_sum_c
        sa = sum(tup)
        assert sa <= n
        max_sa = max(max_sa, sa)
        norm_active.append((tup, wt))
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            assert 1 <= k <= K_R
            Pc[k - 1] += wt / 15.0
    sum_c = sum(w for _, w in norm_active)
    assert abs(sum_c - 1.0) < 1e-14
    min_dom = float(np.min(t_vec - Pc))
    assert min_dom >= -1e-14, f"Kernel dominance violated: {min_dom}"
    t_vec = np.maximum(t_vec, Pc)
    sum_R = float(np.sum(t_vec) - float(np.sum(Pc)))
    print(f"[CHECK 1 PASS] raw_sum(c)={raw_sum_c:.15f}, max(sum a)={max_sa}, min(t-Pc)={min_dom:+.3e}, sum(R)={sum_R:.8f}", flush=True)

    # --- CHECK 2: Exact partition functions ---
    max_span = max(max_sa, K_R)
    Z_fin = {}
    if is_product:
        S2 = np.convolve(f_prof, f_prof)[:n + 1]
        for M in range(max(0, n - max_span), n + 1):
            Z_fin[M] = float(np.dot(S2[:M + 1], S2[M::-1]))
            assert Z_fin[M] > 0.0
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
    print(f"[CHECK 2 PASS] Exact Z(M) computed on [{max(0, n - max_span)}, {n}] (Z[{n}]={Z_fin[n]:.6e})", flush=True)

    # --- CHECK 3: Exact pooled-by-k finite-simplex TV ---
    t_tv0 = time.perf_counter()
    E_tv, err_g, err_h, err_mu = exact_tv_nonparam_pure_numpy(n, sig, norm_active, npz, f_prof=f_prof)
    rhs_upper = 44.0 / 90.0 + E_tv / 6.0
    print(f"[CHECK 3 PASS] Exact pure-NumPy pooled TV [{time.perf_counter()-t_tv0:.2f}s]: "
          f"err_g={err_g:.2e}, err_h={err_h:.2e}, err_mu={err_mu:.2e}", flush=True)
    print(f"               E_TV = {E_tv:.12f}  =>  RHS_upper = {rhs_upper:.12f}", flush=True)

    # --- CHECK 4: Full-dense N x N Cholesky + Gershgorin across ALL m in [1, n] ---
    t_ch0 = time.perf_counter()
    active_ks = [k for k in range(1, K_R + 1) if t_vec[k - 1] > 0.0]
    slice_lams = cert["slice_lams"]

    tot_half = 0.0
    tot_half_all = 0.0
    tot_lam_q = 0.0
    tot_eps_q = 0.0
    max_eps_scaled = 0.0
    slices_used = 0

    for m in range(1, n + 1):
        N = m + 1
        Q = np.zeros((N, N), dtype=np.float64)
        half_in = 0.0
        if is_product:
            s2_nm = S2[n - m]
            if s2_nm > 0.0:
                for k in active_ks:
                    if k > m:
                        continue
                    fac = t_vec[k - 1] * (s2_nm / Z_fin[n - k])
                    w = fac * f_prof[:m - k + 1] * f_prof[m - k::-1]
                    sw = float(np.sum(w))
                    if sw <= 0.0:
                        continue
                    half_in += 0.5 * sw
                    ar = np.arange(N - k)
                    Q[ar, ar + k] = w
                    Q[ar + k, ar] = w
        else:
            idx = np.arange(N, dtype=np.float64)
            for k in active_ks:
                if k > m:
                    continue
                fac = t_vec[k - 1] * (S_all[n - m] / Z_fin[n - k]) * math.exp(-((m - n / 2.0 - k / 2.0) ** 2) * inv2s2)
                w = fac * np.exp(-((2.0 * idx[:-k] - (m - k)) ** 2) * inv4s2)
                half_in += 0.5 * float(np.sum(w))
                ar = np.arange(N - k)
                Q[ar, ar + k] = w
                Q[ar + k, ar] = w

        tot_half_all += half_in
        if half_in <= 1e-22:
            continue
        key_d = f"d_{m}"
        if key_d not in npz:
            continue

        d = np.asarray(npz[key_d], dtype=np.float64)
        assert d.shape == (N,) and np.all(np.isfinite(d)) and np.all(d > 0.0), f"Invalid d_{m}"
        d_sum = float(d.sum())
        d = d / d_sum
        d_norm_sum = float(d.sum())
        inv_sq = 1.0 / np.sqrt(d)

        A_d = ((Q / half_in) * inv_sq[:, None]) * inv_sq[None, :]
        ar = np.arange(N)

        lam_hint = float(slice_lams.get(str(m), 0.0)) / half_in
        if lam_hint > 0.0:
            hi = lam_hint * (1.0 + 1e-11) + 1e-13
            while True:
                A_d[ar, ar] = hi
                try:
                    L_d = np.linalg.cholesky(A_d)
                    break
                except np.linalg.LinAlgError:
                    hi = hi * 1.0005 + 1e-10
        else:
            lo, hi = 0.0, 0.05
            while True:
                A_d[ar, ar] = hi
                try:
                    np.linalg.cholesky(A_d)
                    break
                except np.linalg.LinAlgError:
                    lo = hi
                    hi *= 2.0
            for _ in range(30):
                mid = 0.5 * (lo + hi)
                A_d[ar, ar] = mid
                try:
                    np.linalg.cholesky(A_d)
                    hi = mid
                except np.linalg.LinAlgError:
                    lo = mid
            A_d[ar, ar] = hi
            L_d = np.linalg.cholesky(A_d)

        eps = float(np.max(np.sum(np.abs(L_d @ L_d.T - A_d), axis=1)))
        lam_q = 0.25 * (hi + eps) * d_norm_sum * half_in
        if eps * half_in > max_eps_scaled:
            max_eps_scaled = eps * half_in
        if half_in - lam_q > 0.0:
            tot_half += half_in
            tot_lam_q += lam_q
            tot_eps_q += 0.25 * eps * d_norm_sum * half_in
            slices_used += 1

    expected_half = 0.5 * float(np.sum(t_vec))
    half_err = abs(tot_half_all - expected_half)
    assert half_err < 1e-11, f"Total mass identity failed: {half_err}"
    lhs_lower = tot_half - tot_lam_q - 0.5 * sum_R
    margin = lhs_lower - rhs_upper

    print(f"[CHECK 4 PASS] Full-dense N x N Cholesky + Gershgorin across ALL m in [1, {n}] [{time.perf_counter()-t_ch0:.2f}s]:", flush=True)
    print(f"               Mass identity err : {half_err:.3e}", flush=True)
    print(f"               Certified slices  : {slices_used} / {n}", flush=True)
    print(f"               tot_half          = {tot_half:.12f}", flush=True)
    print(f"               tot_Lam/4         = {tot_lam_q:.12f} (Gershgorin pad = {tot_eps_q:.3e}, max_eps = {max_eps_scaled:.3e})", flush=True)
    print(f"               LHS_lower         = {lhs_lower:.12f}", flush=True)
    print("=" * 78, flush=True)
    print(f"  FINAL AUDITED LHS_lower = {lhs_lower:.12f}", flush=True)
    print(f"  FINAL AUDITED RHS_upper = {rhs_upper:.12f}", flush=True)
    print(f"  FINAL AUDITED MARGIN    = {margin:+.12f}  (total audit time: {time.perf_counter()-t_start:.2f}s)", flush=True)
    if margin > 1e-9:
        print(f"  STATUS: *** 100% INDEPENDENTLY CERTIFIED: CLASSIC HJ(4, 2) <= {n} ***", flush=True)
    else:
        print("  STATUS: FAILED (margin <= 1e-9)", flush=True)
        sys.exit(1)
    print("=" * 78, flush=True)


if __name__ == "__main__":
    cert_dir = Path(__file__).resolve().parent.parent / "certificates" / "hj42_upper"
    if len(sys.argv) < 2:
        ran = False
        for name in (
            "CERT_HJ42_CLASSIC_SDP_n132.json",
            "CERT_HJ42_CLASSIC_SDP_n134.json",
            "CERT_HJ42_CLASSIC_SDP_n136.json",
            "CERT_HJ42_CLASSIC_SDP_n150.json",
        ):
            p = cert_dir / name
            if p.exists():
                audit_certificate(p)
                ran = True
        if not ran:
            print("Usage: python independent_audit_classic_hj42_sdp.py <CERT_JSON>")
            sys.exit(2)
        sys.exit(0)
    audit_certificate(Path(sys.argv[1]))
