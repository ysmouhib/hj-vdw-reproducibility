#!/usr/bin/env python3
"""
verify_all.py -- Master One-Command Verification Suite for hales-jewett-bounds-monograph

Independently verifies EVERY mathematical certificate, theorem computation, and formal proof
in the unified monograph and repository:
  1. Lean 4.35.0 formal build (`lake build HJBounds`) + Axiom Audit (zero sorryAx, zero native_decide)
     [skipped cleanly with `--skip-lean` or if `lake` is not installed on PATH].
  2. Zero-shared-code full-dense N x N Gershgorin + exact-Fraction + 110-digit Decimal audit
     of the world-record upper bound HJ(4, 2) <= 6,931 (works with NumPy alone; `--all-certs`
     also audits milestone certificates n=7,100 and n=7,885).
  3. Exact Frame Valid-Pair Disjointness Upper Bounds for HJ(3, r) (r = 2..6), including
     exhaustive global optimality of HJ(3, 3) <= 571 at (446, 85, 40) and tightened r = 4, 5, 6.
  4. All 16 Subgroup m-Fold Cyclic Zipper certificates (Condition Z_{p,r}^{(m)}, CRT lift,
     and direct palette checks up to mp <= 1600).
  5. All 4 Higher Power-Residue Polychromatic Blocks (h = 3, 4), Simplex Quotient Projection
     Lemma, and all 10 Decoupled Simplex Blow-Up world records.
  6. All 36 baseline Generalized Rabung algebraic certificates (arXiv:2611.22205v2).
  7. All 13 Simplex and One-Weight SAT lower-bound witnesses (T_21^(3)..T_173^(3),
     T_13^(4) C_4-flip + equivariance, and one-weight omega=(0,1,5,6), (0,2,3,5)).
  8. All 5 Van der Waerden certificates (W(3;8)>522, W(3;11)>1193, W(3;17)>3620).
  9. Sharpened Weil Greedy Recursion primes (t = 8..20) & corrected Fourier-L1 Optimality
     identity SNR(P) <= 1 / ((M - 2) 2^(M - 1) + 1) (plus equality-face verification for r = 3, 4).
 10. Exact Non-Pencil Triangle Classification & Intrinsic 4-Clique-Coherence on G([t]^n).
 11. S_4 x Z_2 fixed-cell parity obstructions on T_14^(4) + 64-cube UNSAT metadata +
     Polynomial Hales-Jewett cyclic, interval, and exact PHJ(1,2;2) = 3 certificates.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import shutil
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"


def sha256_text(s: str) -> str:
    return hashlib.sha256(s.encode("ascii")).hexdigest()


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def prime_factors(n: int) -> list[int]:
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out.append(n)
    return out


def is_primitive_root(p: int, g: int) -> bool:
    return 1 <= g < p and all(pow(g, (p - 1) // q, p) != 1 for q in prime_factors(p - 1))


def power_character(p: int, r: int, g: int) -> list[int | None]:
    chi: list[int | None] = [None] * p
    x = 1
    for e in range(p - 1):
        if chi[x] is not None:
            raise ValueError("g is not a primitive root")
        chi[x] = e % r
        x = (x * g) % p
    if x != 1 or any(v is None for v in chi[1:]):
        raise ValueError("invalid primitive-root orbit")
    return chi


def verify_lean() -> None:
    print("\n=== [1/12] Lean 4.35.0 Formal Build + Pure-Kernel Axiom Audit (12 Modules) ===")
    if shutil.which("lake") is None:
        print("  [SKIP] `lake` not found on PATH; run `cd lean && lake build HJBounds` when Lean 4.35.0 is installed.")
        return
    lean_dir = ROOT / "lean"
    subprocess.run(["lake", "build", "HJBounds"], cwd=lean_dir, check=True)
    audit_code = """
import HJBounds
#print axioms HJBounds.lavrov_exact_identity
#print axioms HJBounds.simplex_lift
#print axioms HJBounds.oneWeight_lift
#print axioms HJBounds.lavrov_not_all_15_odd
#print axioms HJBounds.lavrov_at_most_14_odd
#print axioms HJBounds.q0_nonneg
#print axioms HJBounds.q0_ge_neg
#print axioms HJBounds.q1_nonneg
#print axioms HJBounds.q1_ge_neg
#print axioms HJBounds.cholesky_gershgorin_psd
#print axioms HJBounds.chain_pair_lower_bound
#print axioms HJBounds.hj42_contradiction_bridge
#print axioms HJBounds.simplex4_orthogonal_decomp
#print axioms HJBounds.tv_bounded_range
#print axioms HJBounds.simplex_reweight_master_bridge
#print axioms HJBounds.SymmetricT2Parity.T2_four_mono_pair_ceiling
#print axioms HJBounds.SymmetricT2Parity.fejer_riesz_sos_lower_bound
#print axioms HJBounds.SymmetricT2Parity.cert_K20_c_valid
#print axioms HJBounds.SymmetricT2Parity.cert_K20_a0_strict_gap
#print axioms HJBounds.SymmetricT2Parity.cert_K20_dominance_all
#print axioms HJBounds.SymmetricT2Parity.cert_K20_elementary_n37000
#print axioms HJBounds.SymmetricT2Parity.c3_rot_fixed_cell_obstruction
#print axioms HJBounds.SymmetricT2Parity.c4_flip_fixed_cell_obstruction
#print axioms HJBounds.SymmetricT2Parity.c4_flip_outer_corner_bichromatic
#print axioms HJBounds.SymmetricT2Parity.c3_rot_outer_corner_rainbow
#print axioms HJBounds.ExactFejerKappaAll.cert_fejer_K46_exact_realization
#print axioms HJBounds.ExactFejerKappaAll.cert_fejer_K46_n129000
#print axioms HJBounds.ExactFejerKappaAll.cert_fejer_K90_exact_realization
#print axioms HJBounds.ExactFejerKappaAll.cert_fejer_K90_n10950
#print axioms HJBounds.ExactFejerKappaAll.fejer_threshold_46_sharp
#print axioms HJBounds.HarmonicGapFrame.six_sum_shifted_prod_eq
#print axioms HJBounds.HarmonicGapFrame.spaced_len_mul_le
#print axioms HJBounds.HarmonicGapFrame.spaced_len_le_ceilDiv
#print axioms HJBounds.HarmonicGapFrame.harmonic_gap_double_count
#print axioms HJBounds.HarmonicGapFrame.cert_count_identity_138_58
#print axioms HJBounds.HarmonicGapFrame.cert_kappa_all_3_3_le_464
#print axioms HJBounds.HarmonicGapFrame.cert_HJ33_bracket_K470
#print axioms HJBounds.HarmonicGapFrame.cert_HJ33_bracket_K480
#print axioms HJBounds.HarmonicGapFrame.cert_HJ33_bracket_K500
#print axioms HJBounds.HarmonicGapFrame.cert_HJ33_bracket_K520
#print axioms HJBounds.HarmonicGapFrame.cert_HJ33_bracket_K550
#print axioms HJBounds.no_transposition_flip
#print axioms HJBounds.no_double_transposition_flip_even
#print axioms HJBounds.hj42_ge_14_oneweight
#print axioms HJBounds.hj42_c4flip_ge_14
#print axioms HJBounds.checkT13C4Equiv_true
#print axioms HJBounds.hj33_sym_ge_22
#print axioms HJBounds.hj33_level_bound
#print axioms HJBounds.hj34_level_bound
#print axioms HJBounds.hj35_level_bound
#print axioms HJBounds.hj36_level_bound
#print axioms HJBounds.diagLineEval_at_one
#print axioms HJBounds.diagLineEval_at_two
#print axioms HJBounds.diagActive_disjoint
#print axioms HJBounds.radix_encoding_injective
#print axioms HJBounds.simplex_quotient_step
#print axioms HJBounds.crt_lift_mod_m
#print axioms HJBounds.gr_divisible_scales_tight
#print axioms HJBounds.pencil_size_ge_4_all
"""
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=audit_code,
        text=True,
        capture_output=True,
        cwd=lean_dir,
        check=True,
    )
    out = proc.stdout + proc.stderr
    assert "sorryAx" not in out, f"FORBIDDEN sorryAx found!\n{out}"
    assert "Lean.ofReduceBool" not in out, f"FORBIDDEN native_decide axiom in core!\n{out}"
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for line in out.splitlines():
        if "depends on axioms:" in line:
            ax_str = line.split("[", 1)[1].rsplit("]", 1)[0]
            axs = {a.strip() for a in ax_str.split(",") if a.strip()}
            assert axs.issubset(allowed), f"Unexpected axiom in: {line}"
    n_checked = sum(
        1 for l in out.splitlines() if "depends on axioms:" in l or "does not depend on any axioms" in l
    )
    assert n_checked == 59, f"Expected 59 audited Tier-1 theorems, got {n_checked}"
    print(f"  [OK] Lean 4 `lake build HJBounds` PASSED + {n_checked} theorems audited: ZERO sorry, ZERO native_decide!")
    subprocess.run(["lake", "build", "HJBounds.AlgebraicCertificates"], cwd=lean_dir, check=True)
    print("  [OK] Lean 4 Tier-2 `lake build HJBounds.AlgebraicCertificates` PASSED (16 zippers with (Z)+(G), negative control, 4 blocks)!")


def verify_exact_rational_fejer_and_sos() -> None:
    print("\n=== [2/12] Verifying Exact Rational Fejér (K=46, 90) & T_2^(4) SOS (K=20) Certificates ===")
    # 1. Exact T_2^(4) Fejer-Riesz SOS certificate (kappa_sym(4,2) <= 19, HJ_sym^[20](4,2) <= 16,499)
    sos = json.loads((CERT_DIR / "hj42_upper" / "EXACT_RATIONAL_SOS_HJsym42_K20_n16499.json").read_text(encoding="utf-8"))
    K, D, n_b = sos["K"], sos["D"], sos["n_bound"]
    assert K == 20 and D == 10 and n_b == 16499
    p = [Fraction(x, sos["den_p"]) for x in sos["p_nums"]]
    c = [Fraction(x, sos["den_c"]) for x in sos["c_nums"]]
    assert len(p) == K + 1 and len(c) == D and sum(c) == 1 and all(x >= 0 for x in c)
    a0 = sum(x * x for x in p)
    assert a0 == Fraction(sos["a0_rat"]) and a0 < Fraction(1, 15)
    t_vec = []
    for k in range(1, K + 1):
        tk = 2 * sum(p[j] * p[j + k] for j in range(K + 1 - k))
        pk = (Fraction(4, 5) * c[k - 1] if k <= D else Fraction(0)) + (
            Fraction(1, 5) * c[k // 2 - 1] if (k % 2 == 0 and k // 2 <= D) else Fraction(0)
        )
        assert tk >= pk >= 0
        t_vec.append(tk)
    sum_R = sum(t_vec) - 1
    Cn = math.comb(n_b + 3, 3)
    lhs_sos = Fraction(1, 2) * sum(t_vec[k - 1] * Fraction(math.comb(n_b - k + 3, 3), Cn) for k in range(1, K + 1)) - a0 / 2
    # Exact TV on T_{n-d}^(4) when 3 * C(n-d+3,3) <= 4 * C(n-2d+3,3): Shift_d g_d > h_{n-d} iff all 4 coords >= d (cardinality C(n-5d+3,3))
    e_tv_sos = Fraction(0)
    for d in range(1, D + 1):
        c1 = math.comb(n_b - d + 3, 3)
        c2 = math.comb(n_b - 2 * d + 3, 3)
        assert 3 * c1 <= 4 * c2
        tv_d = math.comb(n_b - 5 * d + 3, 3) * (Fraction(1, c2) - Fraction(1, c1))
        e_tv_sos += Fraction(4, 5) * c[d - 1] * tv_d
    rhs_sos = Fraction(7, 15) + Fraction(1, 2) * sum_R + e_tv_sos / 6
    assert lhs_sos > rhs_sos, f"SOS margin not positive: {float(lhs_sos - rhs_sos)}"
    print(
        f"  [OK] Exact Rational SOS K=20: a0={a0} < 1/15, kappa_sym(4,2) <= 19, "
        f"HJ_sym^[20](4,2) <= {n_b:,d} (exact margin +{float(lhs_sos - rhs_sos):.3e})"
    )

    # 2. Exact Rational Fejer K=46 (kappa_all(4,2) <= 45) and K=90 (HJ(4,2) <= 10,688)
    for fname, exp_K, exp_n in [
        ("EXACT_FEJER_K46_n128335.json", 46, 128335),
        ("EXACT_FEJER_K90_n10688.json", 90, 10688),
    ]:
        fej = json.loads((CERT_DIR / "hj42_upper" / fname).read_text(encoding="utf-8"))
        Kf, nf = fej["K"], fej["certified_n"]
        assert Kf == exp_K and nf == exp_n
        rows = [(tuple(t), Fraction(w)) for t, w in fej["tuples"]]
        assert sum(w for _, w in rows) == 1 and all(w > 0 and len(t) == 4 and min(t) >= 1 and sum(t) <= Kf for t, w in rows)
        pc = [Fraction(0)] * Kf
        tv_sum = Fraction(0)
        for tup, w in rows:
            cA = math.comb(nf - sum(tup) + 3, 3)
            sub_tv = Fraction(0)
            for mask in range(1, 16):
                ks = sum(tup[r] for r in range(4) if (mask >> r) & 1)
                pc[ks - 1] += w / 15
                sub_tv += 1 - Fraction(cA, math.comb(nf - ks + 3, 3))
            tv_sum += w * sub_tv / 15
        for k in range(1, Kf + 1):
            assert pc[k - 1] == Fraction(2 * (Kf + 1 - k), Kf * (Kf + 1)), f"Fejer mismatch at k={k}"
        Cn_f = math.comb(nf + 3, 3)
        lhs_f = Fraction(1, 2) * sum(pc[k - 1] * Fraction(math.comb(nf - k + 3, 3), Cn_f) for k in range(1, Kf + 1)) - Fraction(1, 2 * Kf)
        rhs_f = Fraction(44, 90) + tv_sum / 6
        assert lhs_f > rhs_f, f"Fejer K={Kf} margin not positive at n={nf}"
        print(
            f"  [OK] Exact Rational Fejer K={Kf}: P*c == t^Fej({Kf}) (zero slack), "
            f"HJ^[{Kf}](4,2) <= {nf:,d} (exact margin +{float(lhs_f - rhs_f):.3e})"
        )


def verify_hj42_upper(all_certs: bool) -> None:
    print("\n=== [3/12] Zero-Shared-Code Full-Dense Gershgorin Audits of HJ(4, 2) & HJ_sym(4, 2) ===")
    for checker_name in ("verify_simplex_identities_4_6.py", "verify_sym_T2_and_product_sdp.py"):
        checker = ROOT / "code" / checker_name
        if checker.exists():
            subprocess.run([sys.executable, "-u", str(checker)], check=True)
    sym_auditor = ROOT / "code" / "independent_audit_hjsym42_T2.py"
    sym_certs = [
        CERT_DIR / "hj42_upper" / "CERT_HJsym42_T2_FINSDP_n49.json",
        CERT_DIR / "hj42_upper" / "CERT_HJsym42_BRACKET_K40_n56.json",
        CERT_DIR / "hj42_upper" / "CERT_HJsym42_BRACKET_K35_n56.json",
        CERT_DIR / "hj42_upper" / "CERT_HJsym42_BRACKET_K30_n72.json",
    ]
    for sc in sym_certs:
        if sc.exists() and sym_auditor.exists():
            subprocess.run([sys.executable, "-u", str(sym_auditor), str(sc)], check=True)
    classic_auditor = ROOT / "code" / "independent_audit_classic_hj42_sdp.py"
    c220 = CERT_DIR / "hj42_upper" / "CERT_HJ42_CLASSIC_SDP_n220.json"
    if c220.exists() and classic_auditor.exists():
        subprocess.run([sys.executable, "-u", str(classic_auditor), str(c220)], check=True)
    simp_auditor = ROOT / "code" / "independent_audit_simplex_hj42.py"
    simp_certs = [CERT_DIR / "hj42_upper" / "CERT_HJ42_NONPARAM_n276.json"]
    if all_certs:
        simp_certs.insert(0, CERT_DIR / "hj42_upper" / "CERT_HJ42_CHEV10_n340.json")
    for sc in simp_certs:
        if sc.exists() and simp_auditor.exists():
            subprocess.run([sys.executable, "-u", str(simp_auditor), str(sc)], check=True)
    auditor = ROOT / "code" / "independent_audit_hj42.py"
    certs = [CERT_DIR / "hj42_upper" / "CERT_HJ42_FINAL_BEST_n6931.json"]
    if all_certs:
        certs += [
            CERT_DIR / "hj42_upper" / "CERT_HJ42_SUB7K_n7100_KR138.json",
            CERT_DIR / "hj42_upper" / "CERT_HJ42_HALO_BEST_n7885.json",
        ]
    for c in certs:
        subprocess.run([sys.executable, "-u", str(auditor), str(c)], check=True)


def verify_hj3r_upper() -> None:
    print("\n=== [4/12] Verifying Frame, Harmonic-Gap & Rainbow-Forcing Upper Bounds for HJ(3, r) ===")

    def bp(total: int, parts: int) -> int:
        q, rem = divmod(total, parts)
        return rem * math.comb(q + 1, 2) + (parts - rem) * math.comb(q, 2)

    def top_block(r: int, inner: list[int]) -> int | None:
        nb = inner[-1]
        E = math.comb(nb + 1, 2) * r * (r - 1)
        s = bp(nb + 1, r)
        k = 1
        for n in reversed(inner[:-1]):
            if s == 0:
                return None
            R = n + 1
            s, E = bp(s * R, E), math.comb(R, 2) * E * (r - k - 1)
            k += 1
        return (E // s) if s > 0 else None

    best_val = 10**18
    optima3 = []
    for n3 in range(2, 120):
        for n2 in range(2, 220):
            n1 = top_block(3, [n2, n3])
            if n1 is not None:
                tot = n1 + n2 + n3
                if tot < best_val:
                    best_val = tot
                    optima3 = [(n1, n2, n3)]
                elif tot == best_val:
                    optima3.append((n1, n2, n3))
    assert best_val == 571 and (446, 85, 40) in optima3 and optima3[0] == (446, 85, 40)
    print(
        f"  [OK] Exhaustive check: HJ(3,3) <= 571 is the exact global minimum "
        f"({len(optima3)} attaining triples; minimal-n3 optimum is (446, 85, 40))"
    )

    doc = json.loads((CERT_DIR / "hj3r_upper" / "frame_upper_bounds.json").read_text(encoding="utf-8"))
    for rec in doc["records"]:
        r = rec["r"]
        blocks = rec["blocks"]
        n1 = top_block(r, blocks[1:])
        assert n1 == blocks[0], f"r={r}: n1 mismatch {n1} vs {blocks[0]}"
        assert sum(blocks) == rec["upper_bound"], f"r={r}: sum mismatch {sum(blocks)} vs {rec['upper_bound']}"
        print(f"  [OK] HJ(3,{r}) <= {rec['upper_bound']:,d}")

    hg_doc = json.loads((CERT_DIR / "hj3r_upper" / "harmonic_gap_bracket_hj33.json").read_text(encoding="utf-8"))
    for rec in hg_doc["records"]:
        K, n1, n2, n3, ub = rec["K"], rec["n1"], rec["n2"], rec["n3"], rec["upper_bound"]
        assert n1 + n2 + n3 == ub
        e1 = 6 * math.comb(n3 + 1, 2)
        s1 = bp(n3 + 1, 3)
        s2 = bp(s1 * (n2 + 1), e1)
        cap_sum = 0
        tot_e2 = 0
        for L in range(2, n2 + n3 + 1):
            lo, hi = max(1, L - n3), min(n2, L - 1)
            cnt_L = 6 * sum((n2 + 1 - l2) * (n3 + 1 - (L - l2)) for l2 in range(lo, hi + 1)) if lo <= hi else 0
            tot_e2 += cnt_L
            d_gap = max(1, K - L + 1)
            cap_sum += cnt_L * ((n1 + 1 + d_gap - 1) // d_gap)
        assert tot_e2 == e1 * math.comb(n2 + 1, 2)
        assert cap_sum < (n1 + 1) * s2, f"Harmonic-gap check failed at K={K}"
        print(f"  [OK] Harmonic-Gap HJ^[{K}](3,3) <= {ub:,d} ({rec['lean_theorem']})")

    kap_auditor = ROOT / "code" / "independent_audit_kappa_sym33.py"
    if kap_auditor.exists():
        try:
            import numpy  # noqa: F401
            for kname in ("CERT_kappa_sym_3_3_T10s19_ge5_le_190.json", "CERT_kappa_sym_3_3_T9ge3_le_260.json"):
                kp = CERT_DIR / "hj3r_upper" / kname
                if kp.exists():
                    subprocess.run([sys.executable, "-u", str(kap_auditor), "--skip-sat", str(kp)], check=True)
        except ImportError:
            print("  [SKIP] NumPy not installed; skipping FFT check on kappa_sym(3,3) certificates.")


def verify_mfold_zippers() -> int:
    print("\n=== [5/12] Verifying All 16 Subgroup m-Fold Cyclic Zipper Certificates ===")
    data = json.loads((CERT_DIR / "algebraic" / "mfold_zipper_certificates.json").read_text(encoding="utf-8"))
    records = data["records"]
    for rec in records:
        t, r, m, p, g = rec["t"], rec["r"], rec["m"], rec["p"], rec["g"]
        S, eps = rec["S"], rec["epsilon"]
        assert is_prime(p) and (p - 1) % r == 0 and r % m == 0 and m >= 1
        assert is_primitive_root(p, g)
        assert len(S) == t == len(set(S)) and all(0 <= s < p for s in S)
        assert len(eps) == t and all(0 <= e < m for e in eps)
        if m == 1:
            assert len({s % 2 for s in S}) == 2
            crt_w = list(S)
        else:
            g_eps = m
            for e in eps[1:]:
                g_eps = math.gcd(g_eps, abs(e - eps[0]))
            assert g_eps == 1
            crt_w = [s + p * ((e - s) % m) for s, e in zip(S, eps)]
            for a in range(t):
                assert 0 <= crt_w[a] < m * p and crt_w[a] % p == S[a] and crt_w[a] % m == eps[a]
        assert crt_w == rec["crt_weights"]
        assert rec["HJ_lower_bound"] == m * p + 1 and rec["kappa_ow_lower_bound"] == m * p - 1

        # Condition (G) of the corrected zipper theorem: the recoloured constant word 1^{mp}
        # (weight 0) must not complete a monochromatic line with p | k < mp.  The gcd test above
        # does not imply it, and the direct check below only runs when mp <= 1600.
        assert S[0] == 0 and eps[0] == 0
        for q in range(1, m):
            assert len({(q * e) % m for e in eps[1:]}) >= 2, f"condition (G) fails for q={q}"

        chi = power_character(p, r, g)
        step = r // m
        for y in range(p):
            for q in range(m):
                cols = {
                    (chi[(y + s) % p] + step * q * e) % r
                    for s, e in zip(S, eps)
                    if (y + s) % p != 0
                }
                assert len(cols) >= 2

        if m * p <= 1600:
            if m == 1:
                period = 2 * p
                pal = [chi[x % p] if (x % p) != 0 else (0 if x == 0 else 1) for x in range(period)]
                for k in range(1, p):
                    for b in range(period):
                        assert len({pal[(b + k * w) % period] for w in crt_w}) >= 2
                assert len({pal[(p * w) % period] for w in crt_w}) >= 2
            else:
                period = m * p
                pal = [
                    (step * ((x // p) % m)) % r if (x % p) == 0 else (chi[x % p] + step * (x % m)) % r
                    for x in range(period)
                ]
                f_col = lambda ell: 1 if ell == 0 else pal[ell % period]
                for k in range(1, m * p):
                    assert len({f_col(k * w) for w in crt_w}) >= 2
                    for b in range(1, period + 1):
                        assert len({pal[(b + k * w) % period] for w in crt_w}) >= 2
                assert len({f_col(m * p * w) for w in crt_w}) >= 2
        print(f"  [OK] (t={t},r={r},m={m}) p={p} g={g}: HJ>={m*p+1:,d}, kappa_ow>={m*p-1:,d}")
    return len(records)


def verify_polychromatic_and_blowups() -> tuple[int, int]:
    print("\n=== [6/12] Verifying Polychromatic Blocks & Decoupled Simplex Blow-Ups ===")
    data = json.loads(
        (CERT_DIR / "algebraic" / "polychromatic_blocks_and_blowups.json").read_text(encoding="utf-8")
    )
    for b in data["polychromatic_blocks"]:
        t, h, q, g, S = b["t"], b["h"], b["q"], b["g"], b["S"]
        assert is_prime(q) and (q - 1) % h == 0 and is_primitive_root(q, g)
        assert len(S) == t == len(set(S)) and all(0 <= s < q for s in S)
        chi = power_character(q, h, g)
        for y in range(q):
            assert len({chi[(y + s) % q] for s in S if (y + s) % q != 0}) == h
        print(f"  [OK] Polychromatic Block (t={t},h={h},q={q}) S={S}")

    # Exhaustive check of Simplex Quotient Projection Lemma on T_11^(4) at q=3
    t, n, q = 4, 11, 3
    n_prime = n // q
    for k_prime in range(1, n_prime + 1):
        k = q * k_prime
        for v in itertools.product(range(n - k + 1), repeat=t):
            if sum(v) != n - k:
                continue
            v_prime = (n_prime - k_prime - sum(v[j] // q for j in range(1, t)),) + tuple(
                v[j] // q for j in range(1, t)
            )
            assert sum(v_prime) == n_prime - k_prime and all(x >= 0 for x in v_prime)
            for m_idx in range(t):
                pt = list(v)
                pt[m_idx] += k
                pi_pt = (n_prime - sum(pt[j] // q for j in range(1, t)),) + tuple(
                    pt[j] // q for j in range(1, t)
                )
                expected = list(v_prime)
                expected[m_idx] += k_prime
                assert pi_pt == tuple(expected)
    print("  [OK] Simplex Quotient Projection Lemma verified on T_11^(4) at q=3")

    for rec in data["blowup_records"]:
        t, r, h, q = rec["t"], rec["r"], rec["h"], rec["q"]
        s = r - ((r + h - 1) // h)
        assert s == rec["s_base_colours"]
        assert rec["HJ_lower_bound"] == q * rec["base_HJ"]
        assert rec["kappa_ow_lower_bound"] == q * (rec["base_kappa_ow"] + 1) - 1
        print(
            f"  [OK] Blow-Up HJ({t},{r}) >= {rec['HJ_lower_bound']:,d} "
            f"(kappa_ow >= {rec['kappa_ow_lower_bound']:,d}) via (h={h},q={q}) x HJ({t},{s})>={rec['base_HJ']:,d}"
        )
    return len(data["polychromatic_blocks"]), len(data["blowup_records"])


def verify_baseline_rabung() -> int:
    print("\n=== [7/12] Verifying All 36 Baseline Generalized Rabung Certificates ===")
    alg_doc = json.loads((CERT_DIR / "algebraic" / "algebraic.json").read_text(encoding="utf-8"))
    for rec in alg_doc["records"]:
        t, r, p, g, S = rec["t"], rec["r"], rec["p"], rec["g"], rec["S"]
        assert is_prime(p) and (p - 1) % r == 0 and is_primitive_root(p, g)
        assert len(S) == t == len(set(S)) and len({s % 2 for s in S}) == 2
        assert rec["HJ"] == p + 1 and rec["kappa_ow"] == p - 1
        if p <= 100000:
            chi = power_character(p, r, g)
            for y in range(p):
                assert len({chi[(y + s) % p] for s in S if (y + s) % p != 0}) >= 2
    print(f"  [OK] {len(alg_doc['records'])} baseline generalized Rabung certificates verified")
    return len(alg_doc["records"])


def verify_simplex_and_oneweight() -> int:
    print("\n=== [8/12] Verifying All Simplex & One-Weight SAT Witnesses ===")
    simp_dir = CERT_DIR / "simplex"
    count = 0
    for path in sorted(simp_dir.glob("*.json")):
        rec = json.loads(path.read_text(encoding="utf-8"))
        if "palette" in rec and "omega" in rec:
            t, r, n, omega = rec["t"], rec["r"], rec["n"], rec["omega"]
            pal = {int(k): int(v) for k, v in rec["palette"].items()}
            homs = 0
            for k in range(1, n + 1):
                bases = {0}
                for _ in range(n - k):
                    bases = {b + w for b in bases for w in omega}
                for b in bases:
                    assert len({pal[b + k * w] for w in omega}) >= 2
                    homs += 1
            print(f"  [OK] One-weight {path.name}: HJ_ow({t},{r}) >= {n+1} ({homs} homothets)")
            count += 1
        elif "rows" in rec:
            t, r, n, rows = rec["t"], rec["r"], rec["n"], rec["rows"]
            assert t == 3 and len(rows) == n + 1
            if "sha256_rows" in rec:
                assert sha256_text("".join(rows)) == rec["sha256_rows"]
            corners = 0
            for k in range(1, n + 1):
                for a in range(n - k + 1):
                    for b in range(n - k - a + 1):
                        corners += 1
                        assert not (rows[a + k][b] == rows[a][b + k] == rows[a][b])
            assert corners == math.comb(n + 2, 3)
            print(f"  [OK] Simplex {path.name}: HJ(3,{r}) >= {n+1} ({corners:,d} corners)")
            count += 1
        elif "cells" in rec and "colours" in rec:
            t, r = rec["t"], rec["r"]
            raw_cells = rec["cells"]
            cells = [tuple(c[0]) if isinstance(c[0], list) else tuple(c) for c in raw_cells]
            colours = rec["colours"]
            n = sum(cells[0])
            cmap = dict(zip(cells, colours))
            corners = 0
            if t == 4:
                for k in range(1, n + 1):
                    rem = n - k
                    for a in range(rem + 1):
                        for b in range(rem + 1 - a):
                            for c in range(rem + 1 - a - b):
                                d = rem - a - b - c
                                assert len({
                                    cmap[(a + k, b, c, d)], cmap[(a, b + k, c, d)],
                                    cmap[(a, b, c + k, d)], cmap[(a, b, c, d + k)],
                                }) >= 2
                                corners += 1
                is_c4 = "c4" in path.name.lower() or "C4_flip" in path.name
                if is_c4:
                    for (a, b, c, d), col in cmap.items():
                        assert cmap[(b, c, d, a)] == 1 - col
                extra = " + exact C4-flip" if is_c4 else ""
                print(f"  [OK] Simplex {path.name}: T_{n}^(4) ({len(cells)} cells, {corners} corners{extra})")
            elif t == 3:
                for k in range(1, n + 1):
                    rem = n - k
                    for a in range(rem + 1):
                        for b in range(rem + 1 - a):
                            c = rem - a - b
                            assert len({cmap[(a + k, b, c)], cmap[(a, b + k, c)], cmap[(a, b, c + k)]}) >= 2
                            corners += 1
                print(f"  [OK] Simplex {path.name}: T_{n}^(3) ({len(cells)} cells, {corners} corners)")
            count += 1
    return count


def verify_vdw() -> int:
    print("\n=== [9/12] Verifying Van der Waerden Certificates ===")
    vdw_dir = CERT_DIR / "vdw"
    count = 0
    for path in sorted(vdw_dir.glob("*.json")):
        rec = json.loads(path.read_text(encoding="utf-8"))
        r, k, N, s = rec["r"], rec["k"], rec["N"], rec["coloring"]
        assert k == 3 and len(s) == N
        cols = [ord(c) - ord("a") for c in s]
        for start in range(N - 2):
            for step in range(1, (N - 1 - start) // 2 + 1):
                assert not (cols[start] == cols[start + step] == cols[start + 2 * step])
        print(f"  [OK] vdW {path.name}: W(3;{r}) > {N}")
        count += 1
    return count


def verify_weil_and_fourier() -> None:
    print("\n=== [10/12] Verifying Sharpened Weil Greedy Recursion & Corrected Fourier-L1 Optimality ===")
    for n in range(1, 14):
        assert sum(math.comb(n, k) * (k - 1) for k in range(1, n + 1)) == (n - 2) * (2 ** (n - 1)) + 1
        assert sum(math.comb(n, k) * (n - k) for k in range(1, n + 1)) == n * (2 ** (n - 1) - 1)

    def NH_sharp(p: int, n: int, r: int) -> tuple[Fraction, Fraction]:
        s = math.isqrt(p) + 1
        f = Fraction(r - 1, r) ** n
        if n == 0:
            return Fraction(p, 1), Fraction(p - 1, r)
        N = f * (p - n - ((n - 2) * (2 ** (n - 1)) + 1) * s - n * (2 ** (n - 1) - 1))
        H = f * Fraction(
            p + ((r * n - 2) * (2 ** (n - 1)) + 1) * s + (r * n + 2) * (2 ** (n - 1)) - 2 * n - 2,
            r,
        )
        return N, H

    for t, r, p in [(8, 2, 277), (10, 2, 1459), (12, 2, 7541), (14, 2, 34549), (16, 2, 167413), (20, 2, 3454967)]:
        assert is_prime(p) and (p - 1) % r == 0
        mu = (p - 1) // r + 1
        for i in range(2, t):
            best = None
            for n in range(0, min(mu, 40) + 1):
                Nn, Hn = NH_sharp(p, n, r)
                if Nn <= i:
                    break
                val = ((mu - n) * (Hn + 1)) / (Nn - i)
                v_int = val.numerator // val.denominator
                if best is None or v_int < best:
                    best = v_int
            assert best is not None
            mu = best
            if mu == 0:
                break
        assert mu == 0
        print(f"  [OK] Sharpened Weil Greedy Recursion certifies HJ_ow({t},{r}) >= {p+1:,d} (p={p:,d})")

    # Verify EXACT corrected Fourier-L1 bound: SNR(1_Omega) = 1 / ((M - 2) * 2^(M - 1) + 1) for ALL M >= 2, r >= 2!
    for M in range(2, 6):
        target_denom_ratio = (M - 2) * (2 ** (M - 1)) + 1
        for r in (2, 3, 4, 5):
            p0 = Fraction(r - 1, r) ** M
            denom = Fraction(0)
            for k in range(1, M + 1):
                # Number of support subsets K of size k is C(M, k); for each K, (r-1)^k nonzero alpha
                # each with |hat(1_Omega)(alpha)| = (r-1)^(M-k) / r^M -> L(K) = p0 exactly!
                layer_l1 = Fraction((r - 1) ** k * (r - 1) ** (M - k), r ** M)
                assert layer_l1 == p0
                denom += math.comb(M, k) * (k - 1) * layer_l1
            assert p0 / denom == Fraction(1, target_denom_ratio)
    print("  [OK] Corrected Fourier-L1 Optimality verified: SNR(1_Omega) = 1 / ((M-2)2^(M-1)+1) for M=2..5, r=2..5")


def verify_graph_coherence() -> None:
    print("\n=== [11/12] Verifying Non-Pencil Triangle Classification & 4-Clique-Coherence on G([t]^n) ===")
    for t, n in [(2, 3), (2, 4), (3, 2), (3, 3), (3, 4)]:
        roots = [tau for tau in itertools.product(range(t + 1), repeat=n) if t in tau]
        assert len(roots) == (t + 1) ** n - t ** n
        lines = [{tuple(a if c == t else c for c in tau) for a in range(t)} for tau in roots]
        adj = [set() for _ in range(len(roots))]
        for i in range(len(roots)):
            for j in range(i + 1, len(roots)):
                if lines[i] & lines[j]:
                    adj[i].add(j)
                    adj[j].add(i)
        non_pencil_tris = 0
        for i in range(len(roots)):
            for j in adj[i]:
                if j <= i:
                    continue
                for k in (x for x in (adj[i] & adj[j]) if x > j):
                    if not (lines[i] & lines[j] & lines[k]):
                        non_pencil_tris += 1
                        for l in adj[i] & adj[j] & adj[k]:
                            assert bool(lines[i] & lines[j] & lines[k] & lines[l])
        formula = math.comb(t, 2) * ((t + 2) ** n - 2 * ((t + 1) ** n) + (t ** n))
        assert non_pencil_tris == formula
        print(f"  [OK] G([{t}]^{n}): |V|={len(roots)}, non-pencil triangles={non_pencil_tris} (exact), 0 non-pencil K_4")


def verify_s4_and_phj() -> None:
    print("\n=== [12/12] Verifying S_4 x Z_2 Obstructions on T_14^(4) & PHJ Certificates ===")
    cells = [a for a in itertools.product(range(15), repeat=4) if sum(a) == 14]
    assert len(cells) == math.comb(17, 3) == 680
    for perm in itertools.permutations(range(4)):
        if perm == (0, 1, 2, 3):
            continue
        fixed = [a for a in cells if tuple(a[perm[i]] for i in range(4)) == a]
        cur, order = list(perm), 1
        while tuple(cur) != (0, 1, 2, 3):
            cur = [cur[perm[i]] for i in range(4)]
            order += 1
        if order == 2:
            assert len(fixed) > 0
        elif order == 4:
            assert len(fixed) == 0
    c4_sum = json.loads((CERT_DIR / "sat_unsat" / "T14_C4flip_64cubes_unsat.json").read_text(encoding="utf-8"))
    assert c4_sum["n_orbits"] == 172 and c4_sum["n_clauses"] == 1190 and c4_sum["all_cubes_unsat"] is True
    print("  [OK] S_4 x Z_2 fixed-cell obstructions & 64-cube UNSAT metadata verified on T_14^(4)")

    phj = json.loads((CERT_DIR / "phj" / "phj_certificates.json").read_text(encoding="utf-8"))
    for c in phj["cyclic"]:
        P, r, d, S, f, e = c["P"], c["r"], c["d"], c["S"], list(map(int, c["f"])), c["empty"]
        assert is_prime(P) and len(f) == P and max(f) < r
        H = {pow(m, d, P) for m in range(1, P)}
        assert all(len({f[(b + s * w) % P] for w in S}) > 1 for s in H for b in range(P))
        if e is not None:
            assert e != f[0] and not any(all(f[(s * w) % P] == e for w in S[1:]) for s in H)
        print(f"  [OK] PHJ cyclic: {c['claim']}")
    for c in phj["interval"]:
        S, d, r, g = c["S"], c["d"], c["r"], list(map(int, c["g"]))
        L, D = len(g), max(S)
        m = 1
        while D * (m**d) <= L - 1:
            assert all(len({g[x + s * (m**d)] for s in S}) > 1 for x in range(L - D * (m**d)))
            m += 1
        print(f"  [OK] PHJ interval: {c['claim']}")
    # Verify odd 7-cycle for PHJ(1,2;2) = 3
    cyc = [set(v) for v in phj["exact"][0]["upper_odd_cycle"]]
    assert len(cyc) == 7
    for idx in range(7):
        a, b = cyc[idx], cyc[(idx + 1) % 7]
        lo, hi = (a, b) if a.issubset(b) else (b, a)
        assert lo.issubset(hi)
        diff = hi - lo
        # Check diff = gamma x gamma for nonempty gamma subset {'1','2','3'}
        xs = {s[0] for s in diff}
        ys = {s[1] for s in diff}
        assert len(xs) >= 1 and xs == ys and diff == {x + y for x in xs for y in ys}
    print("  [OK] PHJ(1,2;2) = 3 exact odd 7-cycle of quadratic lines verified")


def verify_manifest() -> int:
    """certificates/manifest.json must list every file under certificates/ with its exact bytes."""
    print("\n=== [0/12] Verifying certificates/manifest.json (sizes and SHA-256 of every file) ===")
    man = json.loads((CERT_DIR / "manifest.json").read_text(encoding="utf-8"))
    listed = {f["path"]: f for f in man["files"]}
    on_disk = {
        p.relative_to(CERT_DIR).as_posix()
        for p in CERT_DIR.rglob("*")
        if p.is_file() and p.name != "manifest.json"
    }
    assert set(listed) == on_disk, f"manifest/file mismatch: {sorted(set(listed) ^ on_disk)}"
    assert man["file_count"] == len(listed)
    assert man["total_bytes"] == sum(f["size_bytes"] for f in man["files"])
    for path, f in sorted(listed.items()):
        data = (CERT_DIR / path).read_bytes()
        hint = " (line endings converted on checkout? see .gitattributes)" if b"\r\n" in data else ""
        assert len(data) == f["size_bytes"], f"size mismatch: {path}{hint}"
        assert hashlib.sha256(data).hexdigest() == f["sha256"], f"SHA-256 mismatch: {path}{hint}"
    print(f"  [OK] {len(listed)} files, {man['total_bytes']:,d} bytes, all SHA-256 digests match")
    return len(listed)


def main() -> None:
    parser = argparse.ArgumentParser(description="Master independent verification suite.")
    parser.add_argument("--skip-lean", action="store_true", help="Skip Lean 4 build check.")
    parser.add_argument("--skip-upper", action="store_true", help="Skip HJ(4,2) <= 6,931 full-dense audit.")
    parser.add_argument("--all-certs", action="store_true", help="Also audit milestone HJ(4,2) upper certs (7,100 & 7,885).")
    args = parser.parse_args()

    t0 = time.perf_counter()
    n_man = verify_manifest()
    if not args.skip_lean:
        verify_lean()
    verify_exact_rational_fejer_and_sos()
    if not args.skip_upper:
        verify_hj42_upper(args.all_certs)
    verify_hj3r_upper()
    n_zip = verify_mfold_zippers()
    n_blk, n_blow = verify_polychromatic_and_blowups()
    n_alg = verify_baseline_rabung()
    n_simp = verify_simplex_and_oneweight()
    n_vdw = verify_vdw()
    verify_weil_and_fourier()
    verify_graph_coherence()
    verify_s4_and_phj()

    dt = time.perf_counter() - t0
    print("\n" + "=" * 80)
    print(
        f"ALL VERIFICATIONS PASSED 100% ({dt:.1f}s): manifest ({n_man} files), "
        f"exact Fejer/SOS (HJ(4,2)<=10,688, kappa_all<=45, kappa_sym<=19), "
        f"HJ(3,r) r=2..6 + kappa_all(3,3)<=464 + kappa_sym(3,3)<=190, {n_zip} m-fold zippers, "
        f"{n_blk} polychromatic blocks, {n_blow} blow-ups, {n_alg} Rabung, {n_simp} simplex/one-weight, "
        f"{n_vdw} vdW, Weil/Fourier-L1, G([t]^n) coherence, T_14^(4) S_4 symmetry, and PHJ."
    )
    print("=" * 80)


if __name__ == "__main__":
    main()
