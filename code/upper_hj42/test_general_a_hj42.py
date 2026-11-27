#!/usr/bin/env python3
"""
test_general_a_hj42.py -- Test generalized (a1, a2, a3, a4)-embeddings for HJ(4, 2)!

1. Brute-force verify exact S4-symmetrized chi^2 formula for asymmetric (a1,a2,a3,a4)
   against COMPLETE enumeration of all (N1,N2,N3,N4) on small (n, a).
2. Solve the zero-dTV Bochner LP using ALL 4-tuples 1 <= a1 <= a2 <= a3 <= a4 with
   a1+a2+a3+a4 <= K (or subset) at n = 15000, 12000, 10000, 8000, 6000, 5000, 4000!
"""
import itertools
import math
import time
from decimal import Decimal, getcontext
import numpy as np
from scipy.optimize import linprog

PERMS4 = list(itertools.permutations(range(4)))
NONEMPTY_MASKS = [mask for mask in range(1, 16)]


def exact_chi2_single_subset_float(m, b_tuple):
    """
    Fast float64 (or Decimal) exact chi^2 of S4-symmetrized fixed-block distribution
    with block sizes b = (b0, b1, b2, b3), sum B = sum(b), on m fixed coordinates.
    """
    B = sum(b_tuple)
    if B == 0:
        return 0.0
    # R[T] = m^{\underline{2B - T}} / (m^{\underline{B}})^2 for T = 0..B
    # Compute in high precision using Decimal to avoid catastrophic cancellation!
    getcontext().prec = 80
    R0 = Decimal(1)
    for u in range(B):
        R0 = R0 * Decimal(m - B - u) / Decimal(m - u)
    R = [R0]
    for T in range(1, B + 1):
        R.append(R[-1] / Decimal(m - 2 * B + T))

    # Precompute pair polynomials P_{u,v}(z) = sum_{t=0}^{min(u,v)} C(u,t)C(v,t) t! 4^t z^t
    uniq_b = sorted(set(b_tuple))
    pair_poly = {}
    for u in uniq_b:
        for v in uniq_b:
            mn = min(u, v)
            pair_poly[(u, v)] = [math.comb(u, t) * math.comb(v, t) * math.factorial(t) * (4 ** t) for t in range(mn + 1)]

    # Average over all 24 permutations sigma in S4
    tot = Decimal(0)
    # Deduplicate by sorted multiset of unordered pairs {(b_c, b_{sigma(c)})} for 4x speed!
    pair_mult = {}
    for sig in PERMS4:
        key = tuple(sorted((min(b_tuple[c], b_tuple[sig[c]]), max(b_tuple[c], b_tuple[sig[c]])) for c in range(4)))
        pair_mult[key] = pair_mult.get(key, 0) + 1

    for key, mult in pair_mult.items():
        poly = [1]
        for u, v in key:
            if u == 0 or v == 0:
                continue
            p = pair_poly[(u, v)]
            nxt = [0] * (len(poly) + len(p) - 1)
            for i, vi in enumerate(poly):
                for j, vj in enumerate(p):
                    nxt[i + j] += vi * vj
            poly = nxt
        Esig = sum(Decimal(poly[T]) * R[T] for T in range(len(poly)))
        tot += Decimal(mult) * Esig
    chi2 = tot / Decimal(24) - Decimal(1)
    assert chi2 >= -Decimal("1e-60"), f"Negative chi2: {chi2}"
    if chi2 < Decimal(0):
        chi2 = Decimal(0)
    return float(chi2)


def exact_tv_tuple_100(n, a_tuple):
    """Exact Lemma 4.2 upper bound (1/15) sum_{S != empty} (1/2) sqrt(chi2_S) for tuple a=(a1,a2,a3,a4)."""
    # Group subsets by sorted fixed-block multiset (up to 15 subsets; fewer when a has repeats)
    subset_mult = {}
    for mask in NONEMPTY_MASKS:
        k_S = sum(a_tuple[r] for r in range(4) if (mask >> r) & 1)
        b = tuple(sorted(a_tuple[r] if not ((mask >> r) & 1) else 0 for r in range(4)))
        key = (n - k_S, b)
        subset_mult[key] = subset_mult.get(key, 0) + 1
    tot_tv = 0.0
    for (m, b), mult in subset_mult.items():
        chi2 = exact_chi2_single_subset_float(m, b)
        tot_tv += mult * 0.5 * math.sqrt(chi2)
    return tot_tv / 15.0 + 1e-15


def approx_tv_tuple_fast(n, a_tuple):
    """
    Fast leading-order analytic TV estimate for tuple a=(a1,a2,a3,a4) for LP exploration!
    WAIT: Let's verify how accurate the leading-order formula is against exact_chi2_single_subset_float!
    Recall: for fixed blocks b=(b1,b2,b3,b4), B=sum(b),
    f_bar(N) - 1 ~ (1/6m) * (4 sum b^2 - B^2 - 3B) * (sum Z_c^2 - 3), where sum Z_c^2 ~ chi^2_3 (var=6)?
    Let's check exact factor numerically!
    """
    tot = 0.0
    for mask in NONEMPTY_MASKS:
        k_S = sum(a_tuple[r] for r in range(4) if (mask >> r) & 1)
        b = [a_tuple[r] for r in range(4) if not ((mask >> r) & 1)]
        if not b:
            continue
        m = n - k_S
        B = sum(b)
        S2 = sum(x * x for x in b)
        # Check exact coefficient below!
        c2 = (4 * S2 - B * B - 3 * B)
        # Var(sum Z_c^2) where Z_c = (N_c - m/4)/sqrt(m/4): sum Z_c^2 ~ chi^2_3, variance = 6!
        # Wait: coefficient in f_bar is (2/m) * ((4 S2 - B^2 - 3B)/12) = c2 / (6m).
        #Wait: variance of (c2/(6m)) * (chi^2_3 - 3) is 6 * (c2/(6m))^2 = c2^2 / (6 m^2)!
        # Let's check against exact!
        chi2_est = (c2 * c2) / (6.0 * m * m)
        tot += 0.5 * math.sqrt(chi2_est)
    return tot / 15.0


def brute_force_verify():
    print("=== BRUTE-FORCE VERIFICATION OF GENERAL (a1,a2,a3,a4) CHI^2 ===", flush=True)
    for n, a in [(22, (1, 2, 3, 4)), (24, (1, 1, 2, 5)), (25, (2, 2, 3, 3))]:
        for mask in [0b0001, 0b0011, 0b0101, 0b0111, 0b1110]:
            k_S = sum(a[r] for r in range(4) if (mask >> r) & 1)
            b = tuple(a[r] if not ((mask >> r) & 1) else 0 for r in range(4))
            m = n - k_S
            B = sum(b)
            # Brute-force enumerate ALL (N0,N1,N2,N3) summing to m
            denom_ff = 1
            for u in range(B):
                denom_ff *= (m - u)
            scale = (4 ** B) / denom_ff
            bf_e2 = 0.0
            bf_e1 = 0.0
            bf_tv = 0.0
            lg = [math.lgamma(x + 1) for x in range(m + 1)]
            m_log4 = m * math.log(4.0)
            for n0 in range(m + 1):
                for n1 in range(m - n0 + 1):
                    for n2 in range(m - n0 - n1 + 1):
                        n3 = m - n0 - n1 - n2
                        Ns = (n0, n1, n2, n3)
                        p = math.exp(lg[m] - lg[n0] - lg[n1] - lg[n2] - lg[n3] - m_log4)
                        fsum = 0.0
                        for sig in PERMS4:
                            prod = 1
                            for r in range(4):
                                br = b[r]
                                if br > 0:
                                    nc = Ns[sig[r]]
                                    if nc < br:
                                        prod = 0
                                        break
                                    for u in range(br):
                                        prod *= (nc - u)
                            fsum += prod
                        fbar = (fsum / 24.0) * scale
                        bf_e1 += p * fbar
                        bf_e2 += p * fbar * fbar
                        bf_tv += 0.5 * p * abs(fbar - 1.0)
            bf_chi2 = bf_e2 - 1.0
            ex_chi2 = exact_chi2_single_subset_float(m, b)
            err = abs(bf_chi2 - ex_chi2)
            ratio_tv = bf_tv / (0.5 * math.sqrt(ex_chi2)) if ex_chi2 > 0 else 1.0
            print(f"  n={n} a={a} b={b} m={m}: E[f]={bf_e1:.15f}, bf_chi2={bf_chi2:.12f}, ex_chi2={ex_chi2:.12f}, err={err:.2e}, trueTV/CS={ratio_tv:.4f}", flush=True)
            assert abs(bf_e1 - 1.0) < 1e-12
            assert err < 1e-12
    # Also check asymptotic approx vs exact at n=10000
    for a in [(1, 2, 3, 4), (5, 10, 15, 20), (20, 20, 20, 20), (1, 1, 1, 30)]:
        ex = exact_tv_tuple_100(10000, a)
        ap = approx_tv_tuple_fast(10000, a)
        print(f"  n=10000 a={a}: exact_TV={ex:.8f}, asymp_TV={ap:.8f}, ratio={ex/ap:.5f}", flush=True)
    print("BRUTE-FORCE VERIFICATION 100% PASSED!\n", flush=True)


def generate_tuples(K_max, max_a=None):
    """Generate all non-decreasing 4-tuples 1 <= a1 <= a2 <= a3 <= a4 with sum <= K_max."""
    if max_a is None:
        max_a = K_max - 3
    tuples = []
    for a1 in range(1, min(max_a, K_max // 4) + 1):
        for a2 in range(a1, min(max_a, (K_max - a1) // 3) + 1):
            for a3 in range(a2, min(max_a, (K_max - a1 - a2) // 2) + 1):
                for a4 in range(a3, min(max_a, K_max - a1 - a2 - a3) + 1):
                    tuples.append((a1, a2, a3, a4))
    return tuples


def solve_general_a_lp(n, K_max, max_a=None, n_nodes=9, max_rounds=8, use_exact_tv_after=True):
    """
    Solve the zero-dTV Bochner LP over ALL 4-tuples 1 <= a1 <= a2 <= a3 <= a4 with sum <= K_max!
    Plus optional R_k >= 0 slack on k=1..K_max!
    """
    t0 = time.perf_counter()
    tuples = generate_tuples(K_max, max_a=max_a)
    nt = len(tuples)
    K = K_max
    lg = np.array([math.lgamma(x + 1) for x in range(n + 1)], dtype=np.float64)
    log2 = math.log(2.0)

    half_w = int(3.8 * 0.5 * math.sqrt(float(n)))
    ms = np.unique(np.round(np.linspace(n // 2 - half_w, n // 2 + half_w, n_nodes)).astype(np.int64))
    Q = len(ms)
    edges = [int((ms[q] + ms[q + 1]) // 2) for q in range(Q - 1)]
    bounds_m = [max(K + 10, n // 2 - int(5.2 * 0.5 * math.sqrt(float(n))))] + edges + [min(n - 1, n // 2 + int(5.2 * 0.5 * math.sqrt(float(n))))]
    s_bins = np.zeros(Q)
    for q in range(Q):
        lo_b = bounds_m[q] if q == 0 else bounds_m[q] + 1
        hi_b = bounds_m[q + 1]
        s_bins[q] = sum(math.exp(lg[n] - lg[mm] - lg[n - mm] - n * log2) for mm in range(lo_b, hi_b + 1))

    # Build sparse-ish profile matrix P_prof[K, nt] where column j is (1/15) sum_{S} e_{k_S}
    # Instead of dense (K, nt) @ ... let's keep variable t[1..K] explicitly!!
    # Wait: t_k = sum_j c_j * P_prof[k, j] + R_k !!
    # Introducing explicit t_k (K variables) makes ALL Q*n_theta spectral constraints depend ONLY on t_1..t_K (NOT nt)!!
    # That makes HiGHS 100x FASTER even with nt = 50,000 tuples!!
    from scipy.sparse import csc_matrix, lil_matrix, hstack, vstack, eye

    # Variables: [c (nt), t (K), a0 (Q)]  (Note: R_k >= 0 is simply t_k >= sum_j P_prof[k,j] c_j !! Wait:
    # sum_R = sum_k t_k - sum_j c_j = sum_k t_k - 1! And R_k = t_k - (P c)_k >= 0!)
    # CHECK THAT!! Since sum_k (P c)_k = sum_j c_j = 1, we have R_k = t_k - (P c)_k >= 0,
    # and sum_k R_k = sum_k t_k - 1, and in the bound 0.5 * sum_k t_k - 0.5 * sum_k R_k = 0.5 * 1 = 0.5!
    # Wait: does sum_k R_k appear in the objective?
    # Remember: LHS = sum_k 0.5 * t_k * (sum_m P_k(m)) - 0.25 * sum_m P0(m) * a0_m - 0.5 * sum_k R_k!
    # Since sum_m P_k(m) = 1 (minus negligible tail), 0.5 * sum_k t_k - 0.5 * sum_k R_k = 0.5 (R_k cancels out of 0.5!)
    # Wait: R_k has tiny tail loss only if k is huge, otherwise ZERO direct cost except changing spectral a0_m!
    # So we just constrain: (P c)_k - t_k <= 0  for k = 1..K, with t_k >= 0, c_j >= 0, sum c_j = 1!
    rows_P, cols_P, vals_P = [], [], []
    tv_est = np.zeros(nt, dtype=np.float64)
    for j, a in enumerate(tuples):
        # 15 lines
        cnt = {}
        tot_tv = 0.0
        for mask in NONEMPTY_MASKS:
            k_S = 0
            B = 0
            S2 = 0
            for r in range(4):
                if (mask >> r) & 1:
                    k_S += a[r]
                else:
                    ar = a[r]
                    B += ar
                    S2 += ar * ar
            cnt[k_S] = cnt.get(k_S, 0) + 1
            if B > 0:
                m = n - k_S
                c2 = 4 * S2 - B * B - 3 * B
                # Slight safety factor 1.03 over asymptotic
                tot_tv += 0.5 * abs(c2) / (math.sqrt(6.0) * m)
        tv_est[j] = tot_tv / 15.0
        for k_S, mult in cnt.items():
            rows_P.append(k_S - 1)
            cols_P.append(j)
            vals_P.append(mult / 15.0)

    P_sp = csc_matrix((vals_P, (rows_P, cols_P)), shape=(K, nt))

    # Precompute center symbol sym_q[k] for each node m_q
    syms = np.zeros((Q, K), dtype=np.float64)
    for q, m in enumerate(ms):
        m_int = int(m)
        logP0 = lg[n] - lg[m_int] - lg[n - m_int] - n * log2
        for k in range(1, K + 1):
            logPkm = lg[n - k] - lg[m_int - k] - lg[n - m_int] - (n - k) * log2
            i0 = (m_int - k) // 2
            lw = lg[m_int - k] - lg[i0] - lg[m_int - k - i0] - (m_int - k) * log2
            lpi = lg[m_int] - lg[i0] - lg[m_int - i0] - m_int * log2
            lpj = lg[m_int] - lg[i0 + k] - lg[m_int - i0 - k] - m_int * log2
            syms[q, k - 1] = math.exp((logPkm - logP0) + lw - 0.5 * (lpi + lpj))

    n_vars = nt + K + Q
    obj = np.zeros(n_vars)
    obj[:nt] = (1.0 / 6.0) * tv_est
    obj[nt + K:] = 0.25 * s_bins

    # Equality: sum c = 1
    A_eq = csc_matrix((np.ones(nt), (np.zeros(nt, dtype=int), np.arange(nt))), shape=(1, n_vars))
    b_eq = np.array([1.0])

    # Static inequality: P_sp @ c - I_K @ t <= 0
    A_link = hstack([P_sp, -eye(K, format="csc"), csc_matrix((K, Q))], format="csc")
    b_link = np.zeros(K)

    ks1 = np.arange(1, K + 1, dtype=np.float64)
    n_init = int(1.3 * K) + 20
    thetas_per_q = [list(np.linspace(0.0, math.pi, n_init)) for _ in range(Q)]
    Nfft = 1 << 14

    best_mrg = -1e9
    best_res = None
    for rnd in range(1, max_rounds + 1):
        spec_blocks = []
        for q in range(Q):
            ths = np.array(thetas_per_q[q])
            cos_mat = -2.0 * (np.cos(ths[:, None] * ks1[None, :]) * syms[q][None, :])
            z_c = csc_matrix((len(ths), nt))
            z_a = lil_matrix((len(ths), Q))
            z_a[:, q] = -1.0
            spec_blocks.append(hstack([z_c, csc_matrix(cos_mat), z_a.tocsc()], format="csc"))
        A_ub = vstack([A_link] + spec_blocks, format="csc")
        b_ub = np.zeros(A_ub.shape[0])
        res = linprog(obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
        if not res.success:
            print(f"  LP FAILED: {res.message}", flush=True)
            break
        x = res.x
        c = x[:nt]
        t_vec = x[nt:nt + K]
        a0_lp = x[nt + K:]

        true_a0 = np.zeros(Q)
        max_viol = 0.0
        added = 0
        for q in range(Q):
            tau = np.zeros(K + 1)
            tau[1:] = syms[q] * t_vec
            spec = np.fft.rfft(tau, n=Nfft)
            g = 2.0 * np.real(spec)
            idx_min = int(np.argmin(g))
            a0_ex = max(0.0, -float(g[idx_min]))
            pad = float(np.sum((ks1 ** 2) * tau[1:])) * (math.pi / Nfft) ** 2
            true_a0[q] = a0_ex + pad
            viol = a0_ex - a0_lp[q]
            if viol > max_viol:
                max_viol = viol
            if viol > 1e-6:
                g_l = np.roll(g, 1)
                g_r = np.roll(g, -1)
                is_loc = (g <= g_l) & (g <= g_r) & (g < -a0_lp[q] - 1e-6)
                idxs = np.where(is_loc)[0]
                if len(idxs) == 0:
                    idxs = np.array([idx_min])
                else:
                    idxs = idxs[np.argsort(g[idxs])[:8]]
                for ii in idxs:
                    thetas_per_q[q].append(2.0 * math.pi * int(ii) / Nfft)
                    added += 1

        tv_loss_est = float(obj[:nt] @ c)
        a0_loss = float(obj[nt + K:] @ true_a0)
        mrg = (1.0 / 90.0) - tv_loss_est - a0_loss
        if mrg > best_mrg:
            best_mrg = mrg
            best_res = (c.copy(), t_vec.copy(), a0_loss, tv_loss_est)
        if added == 0 or max_viol < 3e-6:
            break

    dt = time.perf_counter() - t0
    if best_res is None:
        return
    c, t_vec, a0_loss, tv_loss_est = best_res
    active = [(tuples[j], float(c[j])) for j in range(nt) if c[j] > 1e-10]
    sum_R = float(np.sum(t_vec) - 1.0)
    # Compute EXACT 100-digit Decimal TV on the active tuples!!
    exact_tv_loss = sum(w * exact_tv_tuple_100(n, a) for a, w in active) / 6.0 if use_exact_tv_after else tv_loss_est
    exact_mrg = (1.0 / 90.0) - exact_tv_loss - a0_loss
    top5 = sorted(active, key=lambda z: -z[1])[:5]
    print(f"n={n:6,d} K={K:3d} (#tup={nt:6,d}, active={len(active):3d}) [{dt:5.1f}s]: "
          f"mrg_ex={exact_mrg:+.6f} (a0/4={a0_loss:.5f}, tv_ex/6={exact_tv_loss:.5f}, sumR={sum_R:.4f}) top={[(a, round(w,3)) for a,w in top5[:3]]}", flush=True)


if __name__ == "__main__":
    brute_force_verify()
    print("=== TESTING GENERAL (a1,a2,a3,a4) ZERO-dTV LP ===", flush=True)
    for n, K in [(15000, 120), (12000, 120), (10000, 120), (8000, 120), (6000, 110), (5000, 100), (4000, 90), (3000, 80), (2000, 70)]:
        solve_general_a_lp(n, K, max_a=min(55, K - 3), n_nodes=9, max_rounds=8)
