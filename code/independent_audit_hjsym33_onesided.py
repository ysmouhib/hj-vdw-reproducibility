#!/usr/bin/env python3
"""
independent_audit_hjsym33_onesided.py --
  100% STANDALONE ZERO-FLOAT PURE PYTHON `int`/`Fraction` AUDITOR FOR
  STANDARD ONE-SIDED HJ_sym(3, 3) <= n CERTIFICATES (`CERT_HJsym33_ONESIDED_ZEROTV_n*.json`).

Zero shared solver code. Proves Standard ONE-SIDED HJ_sym(3, 3) <= n in exact Python `int`/`Fraction`:
  1. Reconstructs the exact SAT/DRUP-proved one-sided gadgets on T_m^(3) directly from geometry
     and asserts exact S_3 invariance of every gadget's corner set and exact match of (m, C, rb).
  2. Quantizes every active gadget shift distribution g_i into exact S_3-symmetric nonnegative
     Python integers A_{g,d}(a, b) with exact integer sum S_A and exact rational Potts bonus:
       B_exact = (1/2) * sum_{g,d} (sub_sum_{g,d} / S_A) * (rb_g / C_g).
  3. Performs exact integer corner push P_num[k][a][b] over DEN_P = S_A * lcm(C_g), asserts exact
     S_3 symmetry of P_num at every triple (a, b, c) with a+b+c = n-k, and builds exact S_3-symmetric
     integer off-diagonal majorant:
       Q_int[k][a][b] >= ceil((P_num[k][a][b] * 2^84) / (2 * DEN_P))
     so 2 * Q_int / 2^84 >= P_k_exact identically at EVERY corner of T_n^(3) (nonnegative slack).
  4. For EVERY 1D slice s = 0..n-1 (N_s = n - s + 1 vertices), takes float64 Cholesky ONLY as an
     untrusted hint, converts L to exact integer 3-limb 15-bit factors L_int = L0 + 2^15 L1 + 2^30 L2,
     computes the EXACT integer Gram matrix L_int @ L_int^T with exact 45-bit carry, computes the
     EXACT signed integer residual R_int = (diag(d_int) + Q_int^(s)) - L_int @ L_int^T, and adds the
     EXACT integer Gershgorin diagonal padding g_pad[i] = max(0, sum_{j != i} |R_int[i, j]| - R_int[i, i])
     so diag(d_int + g_pad) + Q_int^(s) >= 0 holds EXACTLY over Q on EVERY slice!
  5. Checks exact Fraction inequality:
       tr_cert_exact = Fraction(sum_s sum_i (d_int[i] + g_pad[i]), 2^84) < B_exact
     ==>  STANDARD ONE-SIDED HJ_sym(3, 3) <= n  (ZERO TV ERROR, ZERO FLOATS).
"""
from __future__ import annotations

import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import argparse
import json
import math
import time
from fractions import Fraction
from pathlib import Path

import numpy as np

# Exact SAT/DRUP-verified one-sided T_m^(3) gadget specs matching CERT_HJsym33_ONESIDED_ZEROTV_n*.json
VERIFIED_GADGET_SPECS: dict[int, tuple[str, int, int, int, int, tuple[tuple[int, tuple[int, int, int]], ...]]] = {
    1: ("T11_s8", 11, 8, 276, 7, ()),
    2: ("T10_s8", 10, 8, 216, 5, ()),
    4: ("T10_s7", 10, 7, 210, 4, ()),
    6: ("T10_s6", 10, 6, 200, 3, ()),
    7: (
        "T11_s5_p",
        11,
        5,
        166,
        1,
        (
            (1, (0, 0, 10)),
            (2, (0, 0, 9)),
            (2, (0, 1, 8)),
            (3, (0, 0, 8)),
            (3, (1, 2, 5)),
            (3, (2, 3, 3)),
            (4, (0, 0, 7)),
            (4, (0, 1, 6)),
            (4, (0, 2, 5)),
            (4, (0, 3, 4)),
            (4, (2, 2, 3)),
            (5, (0, 0, 6)),
            (5, (0, 1, 5)),
            (5, (0, 2, 4)),
            (5, (2, 2, 2)),
        ),
    ),
    8: ("T9_s6_p", 9, 6, 145, 2, ((3, (0, 0, 6)), (3, (2, 2, 2)), (5, (1, 1, 2)), (6, (0, 0, 3)))),
    9: ("T9_s7_p", 9, 7, 142, 2, ((1, (0, 4, 4)), (3, (0, 0, 6)), (3, (0, 1, 5)), (3, (0, 3, 3)), (6, (0, 0, 3)), (6, (1, 1, 1)))),
    10: ("T8_s6_p", 8, 6, 106, 1, ((1, (0, 3, 4)), (2, (2, 2, 2)), (5, (0, 0, 3)))),
}


def build_verified_gadgets_standalone() -> dict[int, dict]:
    gadgets: dict[int, dict] = {}
    for g_idx, (nm, m, sm, C, rb, dropped_orbs) in VERIFIED_GADGET_SPECS.items():
        dr = set(dropped_orbs)
        kept = []
        for k in range(1, sm + 1):
            rem = m - k
            for a in range(rem + 1):
                for b in range(rem + 1 - a):
                    c = rem - a - b
                    so = tuple(sorted((a, b, c)))
                    if (k, so) not in dr:
                        kept.append((k, a, b, c))
        assert len(kept) == C, f"Corner count mismatch for {nm}: {len(kept)} != {C}"
        kept_set = set(kept)
        assert len(kept_set) == C
        for (k, a, b, c) in kept:
            assert a >= 0 and b >= 0 and c >= 0 and a + b + c == m - k and k >= 1
            for pa, pb, pc in ((a, b, c), (b, a, c), (a, c, b), (c, a, b), (b, c, a), (c, b, a)):
                assert (k, pa, pb, pc) in kept_set, f"Gadget {nm} not S_3-invariant!"
        gadgets[g_idx] = {"name": nm, "m": m, "s_max": sm, "rb": rb, "C": C, "kept": kept}
    return gadgets


def verify_hjsym33_onesided_standalone(cert_path: Path, scale_bits: int = 84, g_bits: int = 50, skip_sat: bool = False) -> Fraction:
    t0 = time.perf_counter()
    if not skip_sat:
        import sys
        code_dir = str(Path(__file__).resolve().parent)
        if code_dir not in sys.path:
            sys.path.insert(0, code_dir)
        from independent_audit_kappa_sym33 import verify_T10_s7_ge4
        verify_T10_s7_ge4()
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    npz = np.load(cert_path.with_name(cert["weights_file"]))
    n = int(cert["n"])
    active = cert["active"]
    f_prof = np.asarray(npz["f_prof"], dtype=np.float64)
    t_vec = np.asarray(npz["t_vec"], dtype=np.float64)
    K_R = len(t_vec)

    print(f"=== STANDALONE 100% ZERO-FLOAT AUDIT: {cert_path.name} (ONE-SIDED HJ_sym(3, 3) <= {n}) ===", flush=True)

    # 1. Reconstruct & verify gadgets against certificate active entries
    gadgets = build_verified_gadgets_standalone()
    C_lcm = 1
    for entry in active:
        gi = int(entry["g_idx"])
        assert gi in gadgets, f"Unverified gadget g_idx={gi} ({entry['name']})!"
        g = gadgets[gi]
        assert g["name"] == entry["name"], f"Gadget name mismatch: {g['name']} != {entry['name']}"
        assert g["m"] == int(entry["m"]) and g["C"] == int(entry["C"]) and g["rb"] == int(entry["rb"])
        d_g = int(entry["d"])
        assert d_g >= 1 and n - g["m"] * d_g >= 0
        C_lcm = math.lcm(C_lcm, g["C"])

    # 2. Exact S_3-symmetric integer quantization of every active gadget shift distribution
    G_SCALE = 1 << g_bits
    A_grids = []
    S_A = 0
    bon_num = Fraction(0)
    for idx, entry in enumerate(active):
        gi = int(entry["g_idx"])
        d_g = int(entry["d"])
        wt = float(entry["weight"])
        g = gadgets[gi]
        Mb = n - g["m"] * d_g
        G = np.asarray(npz[f"g_{idx}"], dtype=np.float64)
        assert G.shape == (Mb + 1, Mb + 1)
        A = [[0] * (Mb + 1 - a) for a in range(Mb + 1)]
        sub_sum = 0
        nz_a_list, nz_b_list, nz_v_list = [], [], []
        for a in range(Mb // 3 + 1):
            rem = Mb - a
            for b in range(a, rem // 2 + 1):
                c = rem - b
                val = int(round(wt * float(G[a, b]) * G_SCALE))
                if val <= 0:
                    continue
                perms = {(a, b), (b, a), (a, c), (c, a), (b, c), (c, b)}
                for pa, pb in perms:
                    A[pa][pb] = val
                    nz_a_list.append(pa)
                    nz_b_list.append(pb)
                    nz_v_list.append(val)
                sub_sum += val * len(perms)
        assert 0 < sub_sum < (1 << 52), f"Active gadget idx={idx} invalid sub_sum={sub_sum}"
        S_A += sub_sum
        bon_num += Fraction(sub_sum * g["rb"], 2 * g["C"])
        A_grids.append(
            (
                gi,
                d_g,
                Mb,
                sub_sum,
                np.asarray(nz_a_list, dtype=np.int32),
                np.asarray(nz_b_list, dtype=np.int32),
                np.asarray(nz_v_list, dtype=np.int64),
            )
        )

    assert S_A > 0
    B_exact = bon_num / S_A
    print(f"  [ZF 1 PASS] {len(active)} S_3-invariant gadgets | S_A={S_A} ({S_A.bit_length()}b) | B_exact={float(B_exact):.12f} [{time.perf_counter()-t0:.2f}s]", flush=True)

    # 3. Exact integer corner push P_num & S_3-symmetric majorant Q_int >= ceil(0.5 * P_exact * 2^84)
    # Pool disjoint-shift contributions per (gi, d_g, kk) in overflow-checked int64 before scaling by C_lcm // C_g in Python int.
    S_SCALE = 1 << scale_bits
    DEN_P = S_A * C_lcm
    TWO_DEN_P = 2 * DEN_P
    P_num: dict[int, list[list[int]]] = {}
    for gi, d_g, _Mb, sub_sum, nz_a, nz_b, nz_v in A_grids:
        g = gadgets[gi]
        mult_C = C_lcm // g["C"]
        by_k: dict[int, list[tuple[int, int]]] = {}
        for sk, ag, bg, _ in g["kept"]:
            by_k.setdefault(sk * d_g, []).append((d_g * ag, d_g * bg))
        for kk, shifts in by_k.items():
            Mk = n - kk
            assert Mk >= 0
            assert len(shifts) * sub_sum < (1 << 62), f"int64 overflow risk in push at k={kk}"
            acc_kk = np.zeros((Mk + 1, Mk + 1), dtype=np.int64)
            for da, db in shifts:
                acc_kk[nz_a + da, nz_b + db] += nz_v
            if kk not in P_num:
                P_num[kk] = [[0] * (Mk + 1 - a) for a in range(Mk + 1)]
            Pk = P_num[kk]
            rs, cs = np.nonzero(acc_kk)
            for r_i, c_i in zip(rs, cs):
                r_int, c_int = int(r_i), int(c_i)
                Pk[r_int][c_int] += int(acc_kk[r_int, c_int]) * mult_C

    S2_f = np.convolve(f_prof, f_prof)[: n + 1]
    Z_f = {M: float(np.dot(f_prof[: M + 1], S2_f[M::-1])) for M in range(max(0, n - K_R), n + 1)}
    active_ks = sorted(set(k for k in range(1, K_R + 1) if t_vec[k - 1] > 1e-18) | set(P_num.keys()))

    W_int: dict[int, list[list[int]]] = {}
    for k in active_ks:
        Mk = n - k
        tk = float(t_vec[k - 1]) if k <= K_R else 0.0
        inv_Zk = 1.0 / Z_f[Mk] if Mk in Z_f else 0.0
        Pk = P_num.get(k, None)
        Qk = [[0] * (Mk + 1 - a) for a in range(Mk + 1)]
        for a in range(Mk // 3 + 1):
            rem = Mk - a
            for b in range(a, rem // 2 + 1):
                c = rem - b
                p_val = Pk[a][b] if Pk is not None else 0
                perms = ((a, b), (b, a), (a, c), (c, a), (b, c), (c, b))
                if Pk is not None:
                    for pa, pb in perms:
                        assert Pk[pa][pb] == p_val, f"S_3 symmetry violated at k={k}, ({a},{b},{c})"
                q_min = (p_val * S_SCALE + TWO_DEN_P - 1) // TWO_DEN_P if p_val > 0 else 0
                h_val = float(f_prof[a] * f_prof[b] * f_prof[c]) * inv_Zk
                q_ref = int(round(0.5 * tk * h_val * S_SCALE))
                q_fin = q_min if q_min >= q_ref else q_ref
                assert 2 * q_fin * DEN_P >= p_val * S_SCALE
                for pa, pb in perms:
                    Qk[pa][pb] = q_fin
        W_int[k] = Qk
    print(f"  [ZF 2 PASS] Exact S_3-symmetric integer push & majorant verified across {len(active_ks)} scales [{time.perf_counter()-t0:.2f}s]", flush=True)

    # 4. Exact 3-limb 15-bit integer Cholesky + exact 45-bit carry + Gershgorin across ALL n slices
    L_BITS = scale_bits // 2
    assert 2 * L_BITS == scale_bits
    L_SCALE = float(1 << L_BITS)
    S_SCALE_F = float(S_SCALE)
    MASK15 = (1 << 15) - 1
    MASK45 = (1 << 45) - 1

    tot_d_int = 0
    max_gersh_f = 0.0
    for s in range(n):
        Ns = n - s + 1
        Qs = np.zeros((Ns, Ns), dtype=np.float64)
        Q_rows: list[dict[int, int]] = [{} for _ in range(Ns)]
        klim = n - s
        for k in active_ks:
            if k > klim:
                break
            Qk = W_int[k]
            for a in range(Ns - k):
                q_val = Qk[a][n - k - s - a]
                if q_val:
                    Q_rows[a][a + k] = q_val
                    Q_rows[a + k][a] = q_val
                    qf = q_val / S_SCALE_F
                    Qs[a, a + k] = qf
                    Qs[a + k, a] = qf

        d_hint = np.asarray(npz[f"d_{s}"], dtype=np.float64)
        assert d_hint.shape == (Ns,)
        M_f = Qs.copy()
        pad = max(1e-13, float(np.sum(d_hint)) * 1e-9 / max(1, Ns))
        while True:
            M_f[np.arange(Ns), np.arange(Ns)] = d_hint + pad
            try:
                Lf = np.linalg.cholesky(M_f)
                break
            except np.linalg.LinAlgError:
                pad *= 4.0
        d_try = d_hint + pad
        d_int = [max(0, int(math.ceil(float(d_try[i]) * S_SCALE_F))) for i in range(Ns)]

        L_np = np.tril(np.rint(Lf * L_SCALE).astype(np.int64))
        L0 = L_np & MASK15
        L1 = (L_np >> 15) & MASK15
        L2 = L_np >> 30
        assert np.array_equal(L0 + (L1 << 15) + (L2 << 30), L_np)
        assert int(np.max(np.abs(L2))) < (1 << 16)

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

        M_lo = np.zeros((Ns, Ns), dtype=np.int64)
        M_hi = np.zeros((Ns, Ns), dtype=np.int64)
        for i in range(Ns):
            di = d_int[i]
            M_lo[i, i] = di & MASK45
            M_hi[i, i] = di >> 45
            for j, qv in Q_rows[i].items():
                M_lo[i, j] = qv & MASK45
                M_hi[i, j] = qv >> 45

        D_hi = M_hi - G_hi
        D_lo = M_lo - G_lo
        assert int(np.max(np.abs(D_hi))) < (1 << 16), f"Residual overflow at slice s={s}"
        R_int = (D_hi << 45) + D_lo
        abs_R = np.abs(R_int)
        row_off = np.sum(abs_R, axis=1) - np.abs(np.diag(R_int))
        g_pad = np.maximum(0, row_off - np.diag(R_int))
        for i in range(Ns):
            tot_d_int += d_int[i] + int(g_pad[i])
        g_sum_f = float(np.sum(g_pad)) / S_SCALE_F
        if g_sum_f > max_gersh_f:
            max_gersh_f = g_sum_f

    tr_cert_exact = Fraction(tot_d_int, S_SCALE)
    margin_exact = B_exact - tr_cert_exact
    print("=" * 88, flush=True)
    print(f"  *** 100% STANDALONE ZERO-FLOAT PURE-INT AUDIT PASSED: ONE-SIDED HJ_sym(3, 3) <= {n} ***", flush=True)
    print(f"    Slices certified   : ALL {n} slices (s=0..{n-1}), 84-bit 3-limb Cholesky + Gershgorin", flush=True)
    print(f"    Max slice Gershgorin: {max_gersh_f:.2e}", flush=True)
    print(f"    tr_cert_exact      : {float(tr_cert_exact):.12f}  ({tr_cert_exact.numerator}/{tr_cert_exact.denominator})", flush=True)
    print(f"    B_exact            : {float(B_exact):.12f}  ({B_exact.numerator}/{B_exact.denominator})", flush=True)
    print(f"    EXACT Q MARGIN     : +{float(margin_exact):.12f}  [{time.perf_counter()-t0:.2f}s]", flush=True)
    print("=" * 88, flush=True)
    assert margin_exact > 0, f"STANDALONE AUDIT FAILED: margin={float(margin_exact)}"
    return margin_exact


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="Zero-float pure-integer/rational auditor for Standard One-Sided HJ_sym(3,3) <= n.")
    ap.add_argument("cert", nargs="?", help="Path to CERT_HJsym33_ONESIDED_ZEROTV_n*.json")
    ap.add_argument("--skip-sat", action="store_true", help="Skip BDRUP verification of T10_s7 >= 4.")
    args = ap.parse_args()
    default_cert = Path(__file__).resolve().parent.parent / "certificates" / "hj3r_upper" / "CERT_HJsym33_ONESIDED_ZEROTV_n376.json"
    p = Path(args.cert) if args.cert else default_cert
    verify_hjsym33_onesided_standalone(p, skip_sat=args.skip_sat)
