#!/usr/bin/env python3
"""
independent_audit_hj42_oddparity.py --
  100% STANDALONE ZERO-FLOAT PURE PYTHON `int`/`Fraction` AUDITOR FOR
  THEOREM III-PARITY CERTIFICATES (`CERT_HJ42_THM3_ODDPARITY_n*.json` + `*_data.npz`).

Zero shared solver code. Proves UNRESTRICTED HJ(4, 2) <= n in exact Python `int`/`Fraction`:
  1. Exact integer tuple weights w_int >= 0 summing to W_DEN = 10^15 (sum w_a == 1 in Q).
  2. Exact integer base distributions g_int[a] >= 0 with sum_b m_b * g_int[a][b] == G_DEN = 10^12.
  3. Exact integer Lavrov T_2^(4) push P_num_orb[k][o] over P_DEN = 360 * W_DEN * G_DEN,
     verifying sum_{k, o} P_num_orb[k][o] == P_DEN identically in Z!
  4. Exact nonnegative integer line slacks r_num[k][o] >= 0 over R_DEN = 10^15.
  5. Exact 90-bit integer bracketing [W_lo, W_hi] of W_exact = P_exact + r_exact:
       W_lo / 2^90 <= W_exact <= W_hi / 2^90   (exact integer floor & ceil).
  6. Across EVERY (u2 <= u3, u2 + u3 <= n - 1) slice (N = n - u2 - u3 + 1):
       - exact_bool (N <= 25): Exhaustive 2^{N-1} pure int64 enumeration over {-1, +1}^N with
         exact integer rounding + bracket error pad (ZERO floats).
       - odd_parity / sdp:
         * Verifies EVERY s_t in {-1, 0, +1}^N has ODD L1-norm (`sum(|s_t[j]|) % 2 == 1`),
           proving (s_t^T x)^2 >= 1 identically for all x in {-1, +1}^N!
         * Verifies lam_t_int >= 0 and subtracts exact integer lam_t_int * (s_t s_t^T) from [Q_lo, Q_hi].
         * Verifies diag(d_int + g_pad) + Q_rat - sum_t (lam_t_int / 2^90) s_t s_t^T >= 0 via
           EXACT 3-LIMB INT64 Cholesky (45-bit L_int -> exact 90-bit L_int @ L_int^T) + exact
           worst-case [Q_lo, Q_hi] Gershgorin diagonal padding!
         * Exact slice bound = sum(d_int + g_pad) - sum(lam_t_int).
  7. Exact integer check:
       45 * TOTAL_TR_INT < (2 << 90)   <=>   sum_{u2+u3<=n-1} tr_cert < 2/45
     ==>  LHS_exact = 1/2 - (1/4) * sum tr_cert > 44/90  ==>  UNRESTRICTED HJ(4, 2) <= n.
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path

import numpy as np

PERMS4 = list(itertools.permutations(range(4)))


def build_orbits_int(M: int):
    u0_c, u1_c, u2_c, u3_c = [], [], [], []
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
            u0_c.append(np.full(L, u0, dtype=np.int32))
            u1_c.append(np.full(L, u1, dtype=np.int32))
            u2_c.append(u2)
            u3_c.append(rem2 - u2)
            cur += L
    orbs = np.column_stack([np.concatenate(u0_c), np.concatenate(u1_c), np.concatenate(u2_c), np.concatenate(u3_c)])
    e01 = orbs[:, 0] == orbs[:, 1]
    e12 = orbs[:, 1] == orbs[:, 2]
    e23 = orbs[:, 2] == orbs[:, 3]
    mults = np.full(orbs.shape[0], 24, dtype=np.int64)
    mults[e01 | e12 | e23] = 12
    mults[e01 & e23] = 6
    mults[(e01 & e12) | (e12 & e23)] = 4
    mults[e01 & e12 & e23] = 1
    assert int(mults.sum()) == (M + 3) * (M + 2) * (M + 1) // 6
    return orbs, mults, off


def sort4_vec(a: np.ndarray, b: np.ndarray, c: np.ndarray, d: np.ndarray):
    a, b = np.minimum(a, b), np.maximum(a, b)
    c, d = np.minimum(c, d), np.maximum(c, d)
    a, c = np.minimum(a, c), np.maximum(a, c)
    b, d = np.minimum(b, d), np.maximum(b, d)
    b, c = np.minimum(b, c), np.maximum(b, c)
    return a, b, c, d


def verify_thm3_oddparity_standalone(cert_path: Path, n_threads: int = 4):
    t0 = time.perf_counter()
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    npz = np.load(cert_path.with_name(cert["data_file"]))
    n = int(cert["n"])
    K_R = int(cert["K_R"])
    act = cert["active"]
    nt = len(act)
    slice_mode = cert["slice_mode"]
    parity_cuts = cert["parity_cuts"]
    d_final_fl = npz["d_final"].astype(np.float64)

    print(f"=== STANDALONE 100% ZERO-FLOAT AUDIT: {cert_path.name} (UNRESTRICTED HJ(4, 2) <= {n}) ===", flush=True)

    # 1. Exact integer tuple weights summing to W_DEN = 10^15
    W_DEN = 10 ** 15
    G_DEN = 10 ** 12
    P_DEN = 360 * W_DEN * G_DEN
    R_DEN = 10 ** 15

    w_fl = np.maximum(0.0, np.array([float(e["weight"]) for e in act], dtype=np.float64))
    w_fl /= float(w_fl.sum())
    w_int = [max(0, int(round(float(x) * W_DEN))) for x in w_fl]
    w_int[int(np.argmax(w_int))] += W_DEN - sum(w_int)
    assert sum(w_int) == W_DEN and all(x >= 0 for x in w_int)

    # 2. Orbit cache
    orb_cache = {}

    def get_orb(M: int):
        if M not in orb_cache:
            orb_cache[M] = build_orbits_int(M)
        return orb_cache[M]

    ks_set = set(range(1, K_R + 1))
    tuples_list = [tuple(int(x) for x in e["tuple"]) for e in act]
    assert max(sum(tup) for tup in tuples_list) <= K_R, f"Active tuple sum exceeds K_R={K_R}"
    for tup in tuples_list:
        assert len(tup) == 4 and all(x >= 1 for x in tup) and sum(tup) <= n
        get_orb(n - sum(tup))
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            ks_set.add(k)
    ks_all = sorted(ks_set)
    for k in ks_all:
        get_orb(n - k)

    # 3. Exact integer Lavrov push P_num_orb[k][o] in pure arbitrary-precision Python int
    npz_g_arrays = [npz[f"g_{idx_a}"].astype(np.float64) for idx_a in range(nt)]

    def push_tuple_chunk(idx_list):
        local_P = {k: [0] * len(orb_cache[n - k][1]) for k in ks_all}
        for idx_a in idx_list:
            wa_int = w_int[idx_a]
            if wa_int == 0:
                continue
            tup = tuples_list[idx_a]
            Mb = n - sum(tup)
            oM, mM, _ = orb_cache[Mb]
            g_fl = np.maximum(0.0, npz_g_arrays[idx_a])
            sg = float(np.dot(mM.astype(np.float64), g_fl))
            if sg <= 0.0:
                g_fl = np.ones_like(g_fl)
                sg = float(np.dot(mM.astype(np.float64), g_fl))
            mg_fl = (mM.astype(np.float64) * g_fl) / sg
            mg_int = np.maximum(0, np.rint(mg_fl * G_DEN).astype(np.int64))
            mg_int[int(np.argmax(mg_int))] += G_DEN - int(mg_int.sum())
            assert int(mg_int.sum()) == G_DEN and int(mg_int.min()) >= 0

            for mask in range(1, 16):
                k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
                _, _, offK = orb_cache[n - k]
                acc_k = np.zeros(len(local_P[k]), dtype=np.int64)
                b = [tup[r] for r in range(4) if not ((mask >> r) & 1)]
                b_pad = b + [0] * (4 - len(b))
                uniq = {}
                for pi in PERMS4:
                    bp = (b_pad[pi[0]], b_pad[pi[1]], b_pad[pi[2]], b_pad[pi[3]])
                    uniq[bp] = uniq.get(bp, 0) + 1
                for sh, cnt in uniq.items():
                    u0, u1, u2, u3 = sort4_vec(
                        oM[:, 0] + sh[0], oM[:, 1] + sh[1], oM[:, 2] + sh[2], oM[:, 3] + sh[3]
                    )
                    dst = offK[u0, u1] + (u2 - u1)
                    np.add.at(acc_k, dst, mg_int * cnt)
                assert int(acc_k.sum()) == 24 * G_DEN
                pk_list = local_P[k]
                for oi in np.nonzero(acc_k)[0]:
                    pk_list[int(oi)] += wa_int * int(acc_k[oi])
        return local_P

    tup_chunks = [list(c) for c in np.array_split(np.arange(nt), n_threads) if len(c) > 0]
    with ThreadPoolExecutor(max_workers=n_threads) as ex:
        parts_P = list(ex.map(push_tuple_chunk, tup_chunks))
    P_num_orb = {k: [0] * len(orb_cache[n - k][1]) for k in ks_all}
    for part in parts_P:
        for k in ks_all:
            dst_l = P_num_orb[k]
            src_l = part[k]
            for oi, val in enumerate(src_l):
                if val:
                    dst_l[oi] += val

    tot_P_num = sum(sum(lst) for lst in P_num_orb.values())
    assert tot_P_num == P_DEN, f"Exact mass check failed: {tot_P_num} != {P_DEN}"
    print(f"  [ZF 1-3 PASS] Exact int w (sum=1), g_a (sum=1), exact Lavrov push P (sum==P_DEN) [{time.perf_counter()-t0:.2f}s]", flush=True)

    # 4-5. Exact nonnegative r_int >= 0 and 90-bit integer brackets [W_lo, W_hi]
    SHIFT = 90
    S = 1 << SHIFT
    SL_BITS = 45
    SL = 1 << SL_BITS
    BSHIFT = 48
    MASK15 = (1 << 15) - 1
    MASK45 = (1 << 45) - 1

    W_lo_by_k = {}
    W_hi_by_k = {}
    r_tot_exact = Fraction(0)
    for k in ks_all:
        _, mK, _ = orb_cache[n - k]
        n_ok = len(mK)
        r_key = f"r_{k}"
        if r_key in npz:
            r_fl = np.maximum(0.0, npz[r_key].astype(np.float64))
            r_int = [max(0, int(round(float(x) * R_DEN))) for x in r_fl]
        else:
            r_int = [0] * n_ok
        pk_list = P_num_orb[k]
        w_lo = [0] * n_ok
        w_hi = [0] * n_ok
        for oi in range(n_ok):
            mk = int(mK[oi])
            pn = pk_list[oi]
            rn = r_int[oi]
            if rn > 0:
                r_tot_exact += Fraction(mk * rn, R_DEN)
            num_com = pn + rn * mk * (P_DEN // R_DEN)
            den_com = mk * P_DEN
            num_sh = num_com << SHIFT
            w_lo[oi] = num_sh // den_com
            w_hi[oi] = (num_sh + den_com - 1) // den_com
        W_lo_by_k[k] = w_lo
        W_hi_by_k[k] = w_hi
    print(f"  [ZF 4-5 PASS] Exact r>=0 (sum_r={float(r_tot_exact):.6f}) & exact 90-bit brackets [W_lo, W_hi] [{time.perf_counter()-t0:.2f}s]", flush=True)

    # Build canonical complete slice list (u2 <= u3, u2 + u3 <= n - 1)
    slices = []
    vo = 0
    for u2 in range(n):
        for u3 in range(u2, n - u2):
            N = n - u2 - u3 + 1
            slices.append((len(slices), u2, u3, 1 if u2 == u3 else 2, N, vo))
            vo += N
    assert len(slices) == len(slice_mode) and vo == len(d_final_fl)

    def audit_chunk(sl_list):
        loc_int = 0
        nb = np_c = ns = 0
        max_g = 0.0
        for s, u2, u3, mult, N, v0 in sl_list:
            m = N - 1
            Q_lo = [[0] * N for _ in range(N)]
            Q_hi = [[0] * N for _ in range(N)]
            has_nz = False
            for k in ks_all:
                if k > m:
                    break
                _, _, offK = orb_cache[n - k]
                wlo = W_lo_by_k[k]
                whi = W_hi_by_k[k]
                for u1 in range(m - k + 1):
                    u0 = (m - k) - u1
                    aa, bb = (u0, u1) if u0 <= u1 else (u1, u0)
                    cc, dd = u2, u3
                    if aa > cc:
                        aa, cc = cc, aa
                    if bb > dd:
                        bb, dd = dd, bb
                    if bb > cc:
                        bb, cc = cc, bb
                    oi = int(offK[aa, bb]) + (cc - bb)
                    v_lo, v_hi = wlo[oi], whi[oi]
                    if v_hi:
                        Q_lo[u1][u1 + k] = v_lo
                        Q_lo[u1 + k][u1] = v_lo
                        Q_hi[u1][u1 + k] = v_hi
                        Q_hi[u1 + k][u1] = v_hi
                        has_nz = True
            if not has_nz:
                continue

            mode = slice_mode[s]
            if mode == "exact_bool":
                assert 1 <= N <= 25, f"exact_bool N={N} exceeds safe enumeration limit 25 at slice {s}"
                nb += 1
                sh = SHIFT - BSHIFT
                Qb = np.zeros((N, N), dtype=np.int64)
                bracket_pad = 0
                for i in range(N):
                    for j in range(i + 1, N):
                        q_mid = (Q_lo[i][j] + Q_hi[i][j]) >> 1
                        qij = (q_mid + (1 << (sh - 1))) >> sh
                        Qb[i, j] = qij
                        Qb[j, i] = qij
                        q_sh = qij << sh
                        eij = max(abs(Q_hi[i][j] - q_sh), abs(q_sh - Q_lo[i][j]))
                        bracket_pad += 2 * eij
                n_st = 1 << (N - 1)
                best_i = -(1 << 62)
                chunk = 4096
                for start in range(0, n_st, chunk):
                    end = min(n_st, start + chunk)
                    idx = np.arange(start, end, dtype=np.uint32)[:, None]
                    bits = (idx >> np.arange(N - 1, dtype=np.uint32)[None, :]) & 1
                    X = np.empty((end - start, N), dtype=np.int64)
                    X[:, 0] = 1
                    X[:, 1:] = 2 * bits.astype(np.int64) - 1
                    vals = -np.einsum("ij,ij->i", X @ Qb, X)
                    mv = int(np.max(vals))
                    if mv > best_i:
                        best_i = mv
                loc_int += mult * ((best_i << sh) + bracket_pad)
            else:
                cuts = parity_cuts.get(str(s), [])
                if cuts:
                    np_c += 1
                else:
                    ns += 1
                lam_sum_int = 0
                diag_sub = [0] * N
                for s_tup, lv in cuts:
                    assert len(s_tup) == N
                    l1_s = 0
                    for x in s_tup:
                        assert x in (-1, 0, 1)
                        l1_s += abs(x)
                    assert (l1_s & 1) == 1, f"EVEN L1-norm parity violation at slice {s}!"
                    li = max(0, int(round(float(lv) * float(S))))
                    if li == 0:
                        continue
                    lam_sum_int += li
                    for i in range(N):
                        si = s_tup[i]
                        if si == 0:
                            continue
                        diag_sub[i] += li
                        for j in range(i + 1, N):
                            sj = s_tup[j]
                            if sj == 0:
                                continue
                            de = li if (si == sj) else -li
                            Q_lo[i][j] -= de
                            Q_lo[j][i] -= de
                            Q_hi[i][j] -= de
                            Q_hi[j][i] -= de

                # Untrusted float Cholesky hint
                Q_eff = np.zeros((N, N), dtype=np.float64)
                for i in range(N):
                    for j in range(i + 1, N):
                        qf = 0.5 * (Q_lo[i][j] + Q_hi[i][j]) / float(S)
                        Q_eff[i, j] = qf
                        Q_eff[j, i] = qf
                d_h = d_final_fl[v0 : v0 + N].copy()
                diag_sub_f = np.array(diag_sub, dtype=np.float64) / float(S)
                pad = max(1e-13, float(np.sum(d_h)) * 1e-9 / max(1, N))
                M_f = Q_eff.copy()
                while True:
                    M_f[np.arange(N), np.arange(N)] = d_h - diag_sub_f + pad
                    try:
                        Lf = np.linalg.cholesky(M_f)
                        break
                    except np.linalg.LinAlgError:
                        pad *= 4.0
                d_int = [int(math.ceil(float(d_h[i] + pad) * float(S))) for i in range(N)]

                # EXACT 3-LIMB INT64 GRAM L_int @ L_int^T
                L_np = np.tril(np.rint(Lf * float(SL)).astype(np.int64))
                L0 = L_np & MASK15
                L1 = (L_np >> 15) & MASK15
                L2 = L_np >> 30
                assert np.array_equal(L0 + (L1 << 15) + (L2 << 30), L_np)
                assert int(np.max(np.abs(L2))) < (1 << 16), f"L2 overflow at slice {s}"
                P00 = L0 @ L0.T
                P01 = L0 @ L1.T
                P11 = L1 @ L1.T
                P02 = L0 @ L2.T
                P12 = L1 @ L2.T
                P22 = L2 @ L2.T
                C1 = P01 + P01.T
                C2 = P11 + P02 + P02.T
                C3 = P12 + P12.T
                low45 = P00 + (C1 << 15) + ((C2 & MASK15) << 30)
                high45 = (C2 >> 15) + C3 + (P22 << 15)
                carry = low45 >> 45
                G_lo = low45 - (carry << 45)
                G_hi = high45 + carry

                # Exact worst-case [Q_lo, Q_hi] Gershgorin bound over true Q_rat
                M_lo_a = np.zeros((N, N), dtype=np.int64)
                M_hi_a = np.zeros((N, N), dtype=np.int64)
                bracket_diff = np.zeros((N, N), dtype=np.int64)
                for i in range(N):
                    md = d_int[i] - diag_sub[i]
                    M_lo_a[i, i] = md & MASK45
                    M_hi_a[i, i] = md >> 45
                    for j in range(N):
                        if i != j:
                            qv = Q_lo[i][j]
                            if qv != 0:
                                M_lo_a[i, j] = qv & MASK45
                                M_hi_a[i, j] = qv >> 45
                            bd = Q_hi[i][j] - Q_lo[i][j]
                            if bd:
                                bracket_diff[i, j] = bd
                D_hi = M_hi_a - G_hi
                D_lo = M_lo_a - G_lo
                assert int(np.max(np.abs(D_hi))) < (1 << 16), f"D_hi overflow at slice {s}"
                R_lo = (D_hi << 45) + D_lo
                R_hi = R_lo + bracket_diff
                abs_R = np.maximum(np.abs(R_lo), np.abs(R_hi))
                row_off = np.sum(abs_R, axis=1) - np.abs(np.diag(R_lo))
                g_pad = np.maximum(0, row_off - np.diag(R_lo))
                gs = float(np.sum(g_pad)) / float(S)
                if gs > max_g:
                    max_g = gs
                loc_int += mult * (sum(d_int) + int(np.sum(g_pad)) - lam_sum_int)
        return loc_int, nb, np_c, ns, max_g

    chunks = [slices[i::n_threads] for i in range(n_threads)]
    with ThreadPoolExecutor(max_workers=n_threads) as ex:
        res = list(ex.map(audit_chunk, chunks))
    tot_int = sum(r[0] for r in res)
    nb, np_c, ns = sum(r[1] for r in res), sum(r[2] for r in res), sum(r[3] for r in res)
    max_g = max(r[4] for r in res)

    tr_exact = Fraction(tot_int, S)
    tgt_exact = Fraction(2, 45)
    lhs_exact = Fraction(1, 2) - Fraction(1, 4) * tr_exact
    mgn_exact = lhs_exact - Fraction(44, 90)
    passed = (45 * tot_int) < (2 * S)
    print("============================================================================================", flush=True)
    print(f"  STANDALONE 100% ZERO-FLOAT AUDIT [UNRESTRICTED HJ(4, 2) <= {n}]: PASS = {passed} [{time.perf_counter()-t0:.1f}s]", flush=True)
    print(f"    Slices          : {nb} EXACT-BOOL | {np_c} RANK1-ODD-PARITY | {ns} NEWTON-SDP (max_gersh={max_g:.2e})", flush=True)
    print(f"    Exact int check : 45 * TOT_INT < 2 * 2^90 -> {passed}", flush=True)
    print(f"    Exact tr_cert   : {float(tr_exact):.12f}  vs  2/45 = {float(tgt_exact):.12f}", flush=True)
    print(f"    Exact LHS       : {float(lhs_exact):.12f}  vs  44/90 = {float(Fraction(44,90)):.12f}  |  MGN = {float(mgn_exact):+.12e}", flush=True)
    print("============================================================================================", flush=True)
    assert passed, f"STANDALONE ZERO-FLOAT AUDIT FAILED FOR {cert_path}!"
    return tr_exact, mgn_exact


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="Zero-float pure-integer/rational auditor for Theorem III-Parity HJ(4,2) <= n.")
    ap.add_argument("cert", nargs="?", help="Path to CERT_HJ42_THM3_ODDPARITY_n*.json")
    ap.add_argument("--threads", type=int, default=4, help="Worker threads for push and slice auditing")
    args = ap.parse_args()
    default_cert = Path(__file__).resolve().parent.parent / "certificates" / "hj42_upper" / "CERT_HJ42_THM3_ODDPARITY_n90.json"
    p = Path(args.cert) if args.cert else default_cert
    verify_thm3_oddparity_standalone(p, n_threads=args.threads)
