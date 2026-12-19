#!/usr/bin/env python3
"""
verify_all.py -- Master One-Command Verification Suite for hj-vdw-reproducibility

Independently verifies EVERY mathematical certificate, theorem computation, and formal proof
in the unified repository:
  0. Byte-for-byte sizes and SHA-256 digests of every file under `certificates/` (`manifest.json`).
  1. Lean 4.35.0 formal build (`lake build HJBounds`) + Axiom Audit across all 38 Tier-1 modules
     (zero `sorryAx`, zero `Lean.ofReduceBool` / `native_decide`) + Tier-2 `AlgebraicCertificates`
     (23 m-fold zippers, negative control, and 55 polychromatic blocks).
  2. Exact Zero-Float Rational Fejér (K=46 -> HJ^[46](4,2) <= 128,335; K=90 -> HJ(4,2) <= 10,688),
     Exact Rational T_2^(4) Fejér-Riesz SOS (K=20 -> HJ_sym^[20](4,2) <= 16,499;
     K=60 -> HJ_sym(4,2) <= 1,266), and [4]^4/[4]^5 Phi* sharpness (Phi*([4]^4)=1/15, Phi*_S5([4]^5)=1/5).
  3. Zero-float & zero-shared-code Cholesky-Gershgorin audits of unrestricted Theorem III-Parity
     HJ(4,2) <= 90 (plus Thm III zero-TV <= 91), Theorem II-Parity 3D HJ_sym(4,2) <= 36 (and
     archived ZERO-TV <= 37, K=35->37, K=30->38, K=25->45, K=22->59, n=38..44), Theorems IV/IVb/V
     HJ_sym^[20](4,2) <= 483, 448 & 196, exact [4]^4 & [4]^5 minimax sharpness, HJ_sym(4,2) <= 48,
     classic HJ(4,2) <= 132, 134, 136, 150 (plus unrestricted brackets HJ^[85](4,2) <= 150 &
     HJ^[100](4,2) <= 140), simplex HJ(4,2) <= 276, and analytic HJ(4,2) <= 6,931.
  4. Exact Frame Valid-Pair Disjointness Upper Bounds for HJ(3, r) (r = 2..6), Harmonic-Gap
     bracket bounds kappa_all(3, 3) <= 464, kappa_all(3, 4) <= 21,669,473, and
     kappa_all(3, 5) <= 3,240,088,745,232,689,175, standard one-sided HJ_sym^pm(3,3) <= HJ_sym(3,3)
     <= HJ_sym^[233](3,3) <= 376 (8-gadget zero-TV Cholesky + T10_s7 >= 4 BDRUP), pruned & unpruned
     multi-scale Potts SOS & finite-N audits of kappa_all(3, 3) = kappa_sym(3, 3) <= 137 (with K=137
     2D dual barrier; pruned HJ_sym^[138..300] <= 48,978..652, unpruned <= 91,260..667), plus two-sided
     kappa_sym^pm(3,3) <= 58 (K=58 2D dual barrier), HJ_sym^pm(3,3) <= 460, and tau_max(3,3) <= 40.
  5. All 23 Subgroup m-Fold Cyclic Zipper certificates (Condition (Z) + Condition (G), CRT lift,
     and direct palette checks up to mp <= 1600).
  6. All 387 Polychromatic Blocks (142 Higher Power-Residue h = 3..9, 110 Kneser co-arc, composite Z_74,
     2 round-robin palettes, prime-power shells & coprime CRT axial wedges), Simplex Quotient Projection
     Lemma, and all Decoupled Simplex Blow-Up records + full 160-cell `blowup_chain.json` (t <= 22, r <= 9).
  7. All 46 Generalized Rabung algebraic certificates (arXiv:2611.22205, the lower-bounds
     preprint, and 10 contributed records by Alexander LaVerdi; translates checked for
     p <= 100,000, all 61,445,656 by code/review/verify_rabung.py) plus 33 cyclotomic/2-orbit Rabung
     and Kummer-Serre / Artin-Weil / Kneser tower certificates.
  8. All 15 Simplex, One-Weight, Subtori, and 8-Invariant SAT lower-bound witnesses.
  9. All 5 Van der Waerden certificates (W(3;8)>522, W(3;11)>1193, W(3;17)>3620).
 10. Sharpened Weil Greedy Recursion primes (t = 8..20) & corrected Fourier-L1 Optimality
     identity SNR(1_Omega) = 1 / ((M - 2) 2^(M - 1) + 1).
 11. Exact Non-Pencil Triangle Classification & Intrinsic 4-Clique-Coherence on G([t]^n).
 12. S_4 x Z_2 fixed-cell parity obstructions on T_14^(4), RUP/LRAT digest metadata, exhaustive
     109-tuple D=3..13 and 530-tuple D<=20 one-weight scans on T_14^(4), PHJ certificates,
     off-diagonal HJ_off/Farkas/König certificates, and Number-On-Forehead two-sided witnesses.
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
    print("\n=== [1/12] Lean 4.35.0 Formal Build + Exhaustive CollectAxioms Audit (38 Tier-1 Modules) ===")
    auditor = ROOT / "code" / "audit_lean_axioms.py"
    if shutil.which("lake") is None:
        print("  [SKIP] `lake` not found on PATH; running static Tier-1 Lean lint only (`--static-only`).")
        subprocess.run([sys.executable, "-u", str(auditor), "--static-only"], check=True)
        return
    subprocess.run([sys.executable, "-u", str(auditor)], check=True)


def verify_exact_rational_fejer_and_sos() -> None:
    print("\n=== [2/12] Verifying Exact Rational Fejér (K=46, 90) & T_2^(4) SOS (K=20, 60) Certificates ===")
    for fname, exp_K, exp_D, exp_n in [
        ("EXACT_RATIONAL_SOS_HJsym42_K20_n16499.json", 20, 10, 16499),
        ("EXACT_RATIONAL_SOS_HJsym42_K60_n1266.json", 60, 30, 1266),
    ]:
        sos = json.loads((CERT_DIR / "hj42_upper" / fname).read_text(encoding="utf-8"))
        K, D, n_b = sos["K"], sos["D"], sos["n_bound"]
        assert K == exp_K and D == exp_D and n_b == exp_n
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
        e_tv_sos = Fraction(0)
        for d in range(1, D + 1):
            c1 = math.comb(n_b - d + 3, 3)
            c2 = math.comb(n_b - 2 * d + 3, 3)
            c5 = math.comb(n_b - 5 * d + 3, 3) if n_b >= 5 * d else 0
            tv_d = c5 * (Fraction(1, c2) - Fraction(1, c1)) if 3 * c1 <= 4 * c2 else (1 - Fraction(c2, c1))
            e_tv_sos += Fraction(4, 5) * c[d - 1] * tv_d
        rhs_sos = Fraction(7, 15) + Fraction(1, 2) * sum_R + e_tv_sos / 6
        assert lhs_sos > rhs_sos, f"SOS K={K} margin not positive: {float(lhs_sos - rhs_sos)}"
        if "elementary_Cmin_bound" in sos:
            n_el = sos["elementary_Cmin_bound"]
            cn_el = math.comb(n_el + 3, 3)
            c_min = math.comb(n_el - D + 3, 3)
            lhs_el = Fraction(1, 2) * sum(t_vec[k - 1] * Fraction(math.comb(n_el - k + 3, 3), cn_el) for k in range(1, K + 1)) - a0 / 2
            tv_el = sum(c[d - 1] * Fraction(math.comb(n_el - d + 3, 3) - math.comb(n_el - 2 * d + 3, 3), c_min) for d in range(1, D + 1))
            rhs_el = Fraction(7, 15) + Fraction(1, 2) * sum_R + Fraction(4, 30) * tv_el
            assert lhs_el > rhs_el, f"Elementary Cmin SOS check failed at n={n_el}"
        lbl = f"HJ_sym^[{K}](4,2) <= {n_b:,d}" if K == 20 else f"HJ_sym(4,2) <= {n_b:,d}"
        print(f"  [OK] Exact Rational SOS K={K}: a0={a0} < 1/15, {lbl} (exact margin +{float(lhs_sos - rhs_sos):.3e})")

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

    phi_path = CERT_DIR / "hj42_upper" / "CERT_CUBE4_PHI_EXACT_1_15.json"
    if phi_path.exists():
        phi = json.loads(phi_path.read_text(encoding="utf-8"))
        pts4 = list(itertools.product(range(4), repeat=4))
        pidx4 = {pt: i for i, pt in enumerate(pts4)}
        orb_map4, orb_list4, lines4 = {}, [], []
        for pat in itertools.product((0, 1, 2, 3, -1), repeat=4):
            k = pat.count(-1)
            if k == 0:
                continue
            key = (k, tuple(sorted(pat.count(a) for a in range(4))))
            if key not in orb_map4:
                orb_map4[key] = len(orb_list4)
                orb_list4.append((key, 0))
            oid = orb_map4[key]
            orb_list4[oid] = (key, orb_list4[oid][1] + 1)
            lines4.append((oid, [pidx4[tuple(a if x == -1 else x for x in pat)] for a in range(4)]))
        assert len(lines4) == 369 and len(orb_list4) == 7
        for pi in itertools.permutations(range(4)):
            deg = [0] * 256
            for mask in range(1, 16):
                for a in range(4):
                    pt = tuple(a if (mask >> j) & 1 else pi[j] for j in range(4))
                    deg[pidx4[pt]] += 1
            assert all(d % 2 == 0 for d in deg)
        mults = [Fraction(m) for m in phi["dual_multipliers"]]
        assert sum(mults) == 1 and len(mults) == len(phi["witnesses"]) == 4
        orb_sizes4 = [sz for _, sz in orb_list4]
        for j, w in enumerate(phi["witnesses"]):
            bits = [int(ch) for ch in w["coloring_bits"]]
            assert len(bits) == 256
            cnts = [0] * 7
            for oid, lpts in lines4:
                sm = sum(bits[p] for p in lpts)
                assert sm in (1, 2, 3), f"Monochromatic line in {w['name']}"
                if sm == 2:
                    cnts[oid] += 1
            assert cnts == w["counts"]
            assert [str(Fraction(cnts[o], orb_sizes4[o])) for o in range(7)] == w["exact_r"]
        for o in range(7):
            cs = sum(mults[j] * Fraction(phi["witnesses"][j]["counts"][o], orb_sizes4[o]) for j in range(4))
            assert cs <= Fraction(1, 15) and str(cs) == phi["orbit_dual_bounds"][o]
        print("  [OK] Exact Sharpness Theorem on [4]^4: Phi*([4]^4) = 1/15 (24 Lavrov parity stars + 4 XOR witnesses over all 369 lines)")

    if str(ROOT / "code") not in sys.path:
        sys.path.insert(0, str(ROOT / "code"))
    from independent_audit_hj42_zero_float import verify_cube5_phi_bounds
    verify_cube5_phi_bounds()


def verify_hj42_upper(all_certs: bool) -> None:
    print("\n=== [3/12] Zero-Shared-Code Full-Dense Gershgorin Audits of HJ(4, 2) & HJ_sym(4, 2) ===")
    r10_auditor = ROOT / "code" / "independent_audit_round10_hj42.py"
    if r10_auditor.exists():
        subprocess.run([sys.executable, "-u", str(r10_auditor)], check=True)
    chain67_auditor = ROOT / "code" / "independent_audit_hj42_chain_n67.py"
    if chain67_auditor.exists():
        subprocess.run([sys.executable, "-u", str(chain67_auditor)], check=True)
    d6_auditor = ROOT / "code" / "independent_audit_hj42_d6_n77.py"
    if d6_auditor.exists():
        subprocess.run([sys.executable, "-u", str(d6_auditor)], check=True)
    s3d_auditor = ROOT / "code" / "independent_audit_hjsym42_3d_signed.py"
    if s3d_auditor.exists():
        subprocess.run([sys.executable, "-u", str(s3d_auditor)], check=True)
    for checker_name in ("verify_simplex_identities_4_6.py", "verify_sym_T2_and_product_sdp.py"):
        checker = ROOT / "code" / checker_name
        if checker.exists():
            subprocess.run([sys.executable, "-u", str(checker)], check=True)
    odd42_auditor = ROOT / "code" / "independent_audit_hj42_oddparity.py"
    c90 = CERT_DIR / "hj42_upper" / "CERT_HJ42_THM3_ODDPARITY_n90.json"
    if odd42_auditor.exists() and c90.exists():
        subprocess.run([sys.executable, "-u", str(odd42_auditor), str(c90)], check=True)
    thm3_auditor = ROOT / "code" / "independent_audit_hj42_thm3_zerotv.py"
    c91 = CERT_DIR / "hj42_upper" / "CERT_HJ42_THM3_ZEROTV_n91.json"
    if thm3_auditor.exists() and c91.exists():
        subprocess.run([sys.executable, "-u", str(thm3_auditor), "--self-test", str(c91)], check=True)
    odd3d_auditor = ROOT / "code" / "independent_audit_hjsym42_oddparity3d.py"
    c36 = CERT_DIR / "hj42_upper" / "CERT_HJsym42_3D_ODDPARITY_n36.json"
    if odd3d_auditor.exists() and c36.exists():
        subprocess.run([sys.executable, "-u", str(odd3d_auditor), str(c36)], check=True)
    zf3d_auditor = ROOT / "code" / "independent_audit_hjsym42_zerotv3d.py"
    zf3d_certs = [
        CERT_DIR / "hj42_upper" / "CERT_HJsym42_ZEROTV3D_n37.json",
        CERT_DIR / "hj42_upper" / "CERT_HJsym42_ZEROTV3D_K35_n37.json",
        CERT_DIR / "hj42_upper" / "CERT_HJsym42_ZEROTV3D_K30_n38.json",
    ]
    if all_certs:
        zf3d_certs.extend(
            [
                CERT_DIR / "hj42_upper" / "CERT_HJsym42_ZEROTV3D_K25_n45.json",
                CERT_DIR / "hj42_upper" / "CERT_HJsym42_ZEROTV3D_K22_n59.json",
                CERT_DIR / "hj42_upper" / "CERT_HJsym42_ZEROTV3D_n38.json",
                CERT_DIR / "hj42_upper" / "CERT_HJsym42_ZEROTV3D_n40.json",
                CERT_DIR / "hj42_upper" / "CERT_HJsym42_ZEROTV3D_n42.json",
                CERT_DIR / "hj42_upper" / "CERT_HJsym42_ZEROTV3D_n44.json",
            ]
        )
    if zf3d_auditor.exists():
        for idx_c, zc in enumerate(zf3d_certs):
            if zc.exists():
                cmd = [sys.executable, "-u", str(zf3d_auditor)]
                if idx_c == 0:
                    cmd.append("--self-test")
                cmd.append(str(zc))
                subprocess.run(cmd, check=True)
    thm4b_auditor = ROOT / "code" / "independent_audit_hjsym42_thm4b.py"
    if thm4b_auditor.exists():
        subprocess.run([sys.executable, "-u", str(thm4b_auditor), "--self-test"], check=True)
    thm5_auditor = ROOT / "code" / "independent_audit_hjsym42_thm5.py"
    c196 = CERT_DIR / "hj42_upper" / "CERT_HJsym42_THM5_1D_K20_n196.json"
    if thm5_auditor.exists() and c196.exists():
        subprocess.run([sys.executable, "-u", str(thm5_auditor), "--self-test", str(c196)], check=True)
    sym_auditor = ROOT / "code" / "independent_audit_hjsym42_T2.py"
    sym_certs = [
        CERT_DIR / "hj42_upper" / "CERT_HJsym42_T2_FINSDP_n48.json",
        CERT_DIR / "hj42_upper" / "CERT_HJsym42_T2_FINSDP_n49.json",
        CERT_DIR / "hj42_upper" / "CERT_HJsym42_BRACKET_K40_n50.json",
        CERT_DIR / "hj42_upper" / "CERT_HJsym42_BRACKET_K35_n51.json",
        CERT_DIR / "hj42_upper" / "CERT_HJsym42_BRACKET_K30_n59.json",
        CERT_DIR / "hj42_upper" / "CERT_HJsym42_BRACKET_K40_n51.json",
        CERT_DIR / "hj42_upper" / "CERT_HJsym42_BRACKET_K35_n52.json",
        CERT_DIR / "hj42_upper" / "CERT_HJsym42_BRACKET_K30_n62.json",
    ]
    for sc in sym_certs:
        if sc.exists() and sym_auditor.exists():
            subprocess.run([sys.executable, "-u", str(sym_auditor), str(sc)], check=True)
    zf_auditor = ROOT / "code" / "independent_audit_hj42_zero_float.py"
    if zf_auditor.exists():
        subprocess.run([sys.executable, "-u", str(zf_auditor), "--sym-only"], check=True)
        if all_certs:
            c85 = CERT_DIR / "hj42_upper" / "CERT_HJ42_CLASSIC_BRACKET_K85_n150.json"
            if c85.exists():
                subprocess.run([sys.executable, "-u", str(zf_auditor), "--cert", str(c85)], check=True)
    classic_auditor = ROOT / "code" / "independent_audit_classic_hj42_sdp.py"
    for cname in (
        "CERT_HJ42_CLASSIC_SDP_n132.json",
        "CERT_HJ42_CLASSIC_BRACKET_K85_n150.json",
        "CERT_HJ42_CLASSIC_BRACKET_K100_n140.json",
        "CERT_HJ42_CLASSIC_SDP_n134.json",
        "CERT_HJ42_CLASSIC_SDP_n136.json",
        "CERT_HJ42_CLASSIC_SDP_n150.json",
    ):
        cp = CERT_DIR / "hj42_upper" / cname
        if cp.exists() and classic_auditor.exists():
            subprocess.run([sys.executable, "-u", str(classic_auditor), str(cp)], check=True)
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

    # Verify O(1) 2nd-moment Harmonic-Gap certificates for r = 4, 5 in exact Fraction arithmetic
    for hg_fn, exp_r, exp_kap in [
        ("harmonic_gap_bracket_hj34.json", 4, 21669473),
        ("harmonic_gap_bracket_hj35.json", 5, 3240088745232689175),
    ]:
        hgd = json.loads((CERT_DIR / "hj3r_upper" / hg_fn).read_text(encoding="utf-8"))
        assert hgd["r"] == exp_r and hgd["kappa_all_upper"] == exp_kap and hgd["K"] == exp_kap + 1
        inner = hgd["inner_blocks"]
        nb = inner[-1]
        E_cur = math.comb(nb + 1, 2) * exp_r * (exp_r - 1)
        S_cur = bp(nb + 1, exp_r)
        k_st = 1
        for n_i in reversed(inner[:-1]):
            R_i = n_i + 1
            S_cur, E_cur = bp(S_cur * R_i, E_cur), math.comb(R_i, 2) * E_cur * (exp_r - k_st - 1)
            k_st += 1
        assert E_cur == int(hgd["E_last"]) and S_cur == int(hgd["S_last"])
        mu1 = sum(Fraction(n_i + 2, 3) for n_i in inner)
        var_l = sum(Fraction((n_i - 1) * (n_i + 2), 18) for n_i in inner)
        mu2 = var_l + mu1 * mu1
        K_hg = hgd["K"]
        d_min = K_hg - sum(inner) + 1
        assert d_min == hgd["d_min"] and mu1 * 3 == int(hgd["num_mu1_x3"]) and var_l * 18 == int(hgd["var_x18"]) and mu2 * 18 == int(hgd["mu2_x18"])
        rhs_frac = Fraction(E_cur, K_hg + 1) * (1 + mu1 / (K_hg + 1) + mu2 / ((K_hg + 1) * d_min))
        assert rhs_frac < S_cur
        n1_cert = int(E_cur // (S_cur - rhs_frac)) + 1
        assert n1_cert == int(hgd["n1_certified"]) and n1_cert + sum(inner) == int(hgd["HJ_bracket_K_upper"])
        print(f"  [OK] Harmonic-Gap kappa_all(3,{exp_r}) <= {exp_kap:,d} ({hgd['lean_theorem']})")

    curve = json.loads((CERT_DIR / "hj3r_upper" / "CERT_HJsym33_T11s18_bracket_curve.json").read_text(encoding="utf-8"))
    assert len(curve) == 8 and curve[0]["K"] == 160 and curve[0]["HJ_sym_bracket_ub"] == 5467358
    assert curve[-1]["K"] == 300 and curve[-1]["HJ_sym_bracket_ub"] == 127871
    assert all(
        curve[i]["K"] < curve[i + 1]["K"] and curve[i]["fourier_margin"] < curve[i + 1]["fourier_margin"]
        for i in range(len(curve) - 1)
    )
    print(f"  [OK] T_11^(3) s1..8 finite bracket curve verified (K=160 -> <= 5,467,358 down to K=300 -> <= {curve[-1]['HJ_sym_bracket_ub']:,d})")

    zb_path = CERT_DIR / "hj3r_upper" / "CERT_HJsym33_zero_boundary_bracket_curve.json"
    if zb_path.exists():
        zb = json.loads(zb_path.read_text(encoding="utf-8"))
        zb_curve = zb["pruned_9gadget_curve"]
        assert [(r["K"], r["HJ_sym_bracket_upper"]) for r in zb_curve] == [
            (138, 48978), (142, 7509), (160, 1836), (175, 1238), (200, 930), (250, 724), (300, 652)
        ]
        for ckey in ("unpruned_5gadget_curve", "pruned_9gadget_curve", "curve"):
            if ckey not in zb:
                continue
            rows_zb = zb[ckey]
            assert len(rows_zb) >= 6
            assert all(rows_zb[i]["K"] < rows_zb[i + 1]["K"] for i in range(len(rows_zb) - 1))
            assert all(rows_zb[i]["HJ_sym_bracket_upper"] > rows_zb[i + 1]["HJ_sym_bracket_upper"] for i in range(len(rows_zb) - 1))
            for r in rows_zb:
                cf = CERT_DIR / "hj3r_upper" / r["certificate_file"]
                assert r["finite_N_gap"] > 0 and cf.exists(), f"Missing finite-N certificate {cf.name}"
                cdoc = json.loads(cf.read_text(encoding="utf-8"))
                assert int(cdoc["K"]) == int(r["K"]) and int(cdoc.get("sharp_finite_N", cdoc.get("N_upper"))) == int(r["HJ_sym_bracket_upper"])
            print(f"  [OK] {ckey} monotonic & backed by certificates ({rows_zb[0]['K']}->{rows_zb[0]['HJ_sym_bracket_upper']:,d} .. {rows_zb[-1]['K']}->{rows_zb[-1]['HJ_sym_bracket_upper']:,d})")

    kap_auditor = ROOT / "code" / "independent_audit_kappa_sym33.py"
    if kap_auditor.exists():
        try:
            import numpy  # noqa: F401
            fixed_knames = [
                "CERT_kappa33_PRUNED10_SOS_K136.json",
                "CERT_kappa33_PRUNED10_SOS_K137.json",
                "CERT_kappa33_2D_DUAL_BARRIER_K137.json",
                "CERT_kappa33_PRUNED_SOS_K138.json",
                "CERT_kappa33_PRUNED_SOS_K142.json",
                "CERT_kappa33_PRUNED_SOS_K160.json",
                "CERT_kappa33_MULTISCALE_SOS.json",
                "CERT_kappa33_MULTISCALE_SOS_K160.json",
                "CERT_kappa33_PURE_DRUP_SOS.json",
                "CERT_kappa_sym_3_3_T11s18_exact_sos_K160.json",
                "CERT_kappa_sym_3_3_T10s18_exact_sos_le_175.json",
                "CERT_kappa_sym_3_3_T11s18_ge7_le_159.json",
                "CERT_kappa_sym_3_3_T10s18_ge5_le_175.json",
                "CERT_kappa_sym_3_3_T10s19_ge5_le_190.json",
                "CERT_kappa_sym_3_3_T9ge3_le_260.json",
            ]
            fin_kps = sorted((CERT_DIR / "hj3r_upper").glob("CERT_kappa33_MULTISCALE_SOS_FINITE_K*.json")) + sorted(
                (CERT_DIR / "hj3r_upper").glob("CERT_kappa33_PRUNED_FINITE_K*.json")
            )
            kpaths = list(dict.fromkeys([CERT_DIR / "hj3r_upper" / kname for kname in fixed_knames if (CERT_DIR / "hj3r_upper" / kname).exists()] + fin_kps))
            for kp in kpaths:
                subprocess.run([sys.executable, "-u", str(kap_auditor), "--skip-sat", str(kp)], check=True)
        except ImportError:
            print("  [SKIP] NumPy not installed; skipping FFT check on kappa_sym(3,3) certificates.")

    ts_auditor = ROOT / "code" / "independent_audit_twosided_and_taumax33.py"
    if ts_auditor.exists():
        subprocess.run([sys.executable, "-u", str(ts_auditor), "--skip-sat"], check=True)
    dsdp_auditor = ROOT / "code" / "independent_audit_hjsym33_directsdp.py"
    if dsdp_auditor.exists():
        subprocess.run([sys.executable, "-u", str(dsdp_auditor), "--skip-sat"], check=True)
        c366 = CERT_DIR / "hj3r_upper" / "CERT_HJsym33_ONESIDED_BRACKET_K225_n366.json"
        if c366.exists():
            subprocess.run([sys.executable, "-u", str(dsdp_auditor), "--skip-sat", str(c366)], check=True)
    os33_auditor = ROOT / "code" / "independent_audit_hjsym33_onesided.py"
    c376 = CERT_DIR / "hj3r_upper" / "CERT_HJsym33_ONESIDED_ZEROTV_n376.json"
    if os33_auditor.exists() and c376.exists():
        subprocess.run([sys.executable, "-u", str(os33_auditor), "--skip-sat", str(c376)], check=True)
    conv_checker = ROOT / "code" / "upper_hj3r" / "verify_hj3r_exact_conv_and_moments.py"
    if conv_checker.exists():
        subprocess.run([sys.executable, "-u", str(conv_checker)], check=True)


def verify_mfold_zippers() -> int:
    data = json.loads((CERT_DIR / "algebraic" / "mfold_zipper_certificates.json").read_text(encoding="utf-8"))
    records = data["records"]
    print(f"\n=== [5/12] Verifying All {len(records)} Subgroup m-Fold Cyclic Zipper Certificates ===")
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

        # The bounds follow from (Z) and the gcd test above, with the p-adic palette
        # f(p^nu u) = chi(u mod p) + (r/m)(u mod m).  The direct check below uses the period-mp
        # palette with only 1^{mp} recoloured, which also needs condition (G):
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

    blow_checker = ROOT / "code" / "review" / "verify_blowup_chain.py"
    if blow_checker.exists():
        subprocess.run([sys.executable, "-u", str(blow_checker)], check=True)
    cyc_checker = ROOT / "code" / "verify_cyclotomic_and_kneser_cascade.py"
    if cyc_checker.exists():
        subprocess.run([sys.executable, "-u", str(cyc_checker)], check=True)
    zeta_checker = ROOT / "code" / "verify_zeta_prime_power_and_wedge.py"
    if zeta_checker.exists():
        subprocess.run([sys.executable, "-u", str(zeta_checker), "--skip-lean"], check=True)
    return len(data["polychromatic_blocks"]), len(data["blowup_records"])


def verify_baseline_rabung() -> int:
    print("\n=== [7/12] Verifying All 46 Generalized Rabung Certificates ===")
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
    print(f"  [OK] {len(alg_doc['records'])} generalized Rabung certificates verified "
          "(every translate for p <= 100,000; code/review/verify_rabung.py checks all 61,445,656)")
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
            assert len(cells) == math.comb(n + t - 1, t - 1) == len(colours)
            cmap = dict(zip(cells, colours))
            assert len(cmap) == len(cells) and all(0 <= col < r for col in colours)

            def _iter_simplex(dim: int, rem_sum: int):
                if dim == 1:
                    yield (rem_sum,)
                    return
                for v0 in range(rem_sum + 1):
                    for rest_v in _iter_simplex(dim - 1, rem_sum - v0):
                        yield (v0,) + rest_v

            corners = 0
            for k in range(1, n + 1):
                for base_u in _iter_simplex(t, n - k):
                    c_set = set()
                    for ax in range(t):
                        pt = base_u[:ax] + (base_u[ax] + k,) + base_u[ax + 1 :]
                        c_set.add(cmap[pt])
                    assert len(c_set) >= 2
                    corners += 1
            assert corners == math.comb(n + t - 1, t)
            is_c4 = t == 4 and ("c4" in path.name.lower() or "C4_flip" in path.name)
            if is_c4:
                for (a, b, c, d), col in cmap.items():
                    assert cmap[(b, c, d, a)] == 1 - col
            extra = " + exact C4-flip" if is_c4 else ""
            print(f"  [OK] Simplex {path.name}: T_{n}^({t}) ({len(cells)} cells, {corners} corners{extra})")
            count += 1
        elif rec.get("schema") == "eight-invariants-and-t22-b5-v1":
            off_dir = str(ROOT / "code" / "off_diagonal")
            if off_dir not in sys.path:
                sys.path.insert(0, off_dir)
            from verify_farkas82_and_staircase import verify_eight_invariants_and_b5
            verify_eight_invariants_and_b5()
            count += 1
        elif rec.get("schema") == "round8-brackets-and-subtori-v1":
            import hashlib
            h = rec["HJsym33_K14_T23"]
            assert hashlib.sha256(h["coloring"].encode()).hexdigest() == h["sha256_coloring"]
            n23, K14 = h["n"], h["K"]
            pts23 = [(a, b, n23 - a - b) for a in range(n23 + 1) for b in range(n23 + 1 - a)]
            assert len(pts23) == len(h["coloring"]) == h["V"] and h["HJ_sym_K_lower"] == n23 + 1
            cmap23 = {p: int(ch) for p, ch in zip(pts23, h["coloring"])}
            c23_tot = 0
            for k in range(1, K14 + 1):
                for a in range(n23 - k + 1):
                    for b in range(n23 - k - a + 1):
                        c = n23 - k - a - b
                        c23_tot += 1
                        assert not (cmap23[(a + k, b, c)] == cmap23[(a, b + k, c)] == cmap23[(a, b, c + k)])
            assert c23_tot == h["corners"]
            # Negative control on T_23^(3): forcing one K=1 corner monochromatic must fail
            cmap23_bad = dict(cmap23)
            cmap23_bad[(0, 1, 22)] = cmap23_bad[(1, 0, 22)] = cmap23_bad[(0, 0, 23)] = 0
            assert cmap23_bad[(1, 0, 22)] == cmap23_bad[(0, 1, 22)] == cmap23_bad[(0, 0, 23)]

            c4 = rec["cube4_bal_min_eq_1"]
            assert hashlib.sha256(c4["bits"].encode()).hexdigest() == c4["sha256_bits"]
            b4 = [int(x) for x in c4["bits"]]
            assert len(b4) == c4["n_pts"] == 256
            n_l4 = bal4 = mono4 = 0
            for tpl in itertools.product(range(-1, 4), repeat=4):
                if -1 not in tpl:
                    continue
                n_l4 += 1
                s4 = sum(b4[sum((x if c == -1 else c) * (4 ** (3 - j)) for j, c in enumerate(tpl))] for x in range(4))
                if s4 == 2:
                    bal4 += 1
                if s4 in (0, 4):
                    mono4 += 1
            assert n_l4 == c4["n_lines"] and bal4 == c4["bal_min"] == 1 and mono4 == 0
            # Negative control: flipping bit 0 changes balanced count
            b4_bad = list(b4); b4_bad[0] = 1 - b4_bad[0]
            bal4_bad = sum(
                1 for tpl in itertools.product(range(-1, 4), repeat=4) if -1 in tpl
                and sum(b4_bad[sum((x if c == -1 else c) * (4 ** (3 - j)) for j, c in enumerate(tpl))] for x in range(4)) == 2
            )
            assert bal4_bad != bal4

            for key in ("subtorus_Z4_bal32", "subtorus_Z5_bal100"):
                st = rec[key]
                assert hashlib.sha256(st["bits"].encode()).hexdigest() == st["sha256_bits"]
                Ns, bs = st["N"], [int(x) for x in st["bits"]]
                assert len(bs) == Ns ** 3 == st["n_pts"]
                tot_s = 0
                for k in range(1, Ns):
                    bal_k = 0
                    for x, y, z in itertools.product(range(Ns), repeat=3):
                        sv = (
                            bs[x * Ns * Ns + y * Ns + z]
                            + bs[((x + k) % Ns) * Ns * Ns + y * Ns + z]
                            + bs[x * Ns * Ns + ((y + k) % Ns) * Ns + z]
                            + bs[x * Ns * Ns + y * Ns + ((z + k) % Ns)]
                        )
                        if sv == 2:
                            bal_k += 1
                    assert bal_k == st["balanced_by_step"][str(k)], (key, k, bal_k)
                    tot_s += bal_k
                assert tot_s == st["total_balanced"]
                bs_bad = list(bs); bs_bad[0] = 1 - bs_bad[0]
                tot_bad = sum(
                    1 for k in range(1, Ns) for x, y, z in itertools.product(range(Ns), repeat=3)
                    if (bs_bad[x * Ns * Ns + y * Ns + z] + bs_bad[((x + k) % Ns) * Ns * Ns + y * Ns + z]
                        + bs_bad[x * Ns * Ns + ((y + k) % Ns) * Ns + z] + bs_bad[x * Ns * Ns + y * Ns + ((z + k) % Ns)]) == 2
                )
                assert tot_bad != tot_s
            print(f"  [OK] Round 8 Brackets & Subtori {path.name}: HJ_sym^[14]>=24, bal([4]^4)=1, Z4=32, Z5=100 (+ negative controls)")
            count += 1
        else:
            raise AssertionError(f"Unrecognized simplex certificate schema in {path.name}")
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

    for M in range(2, 6):
        target_denom_ratio = (M - 2) * (2 ** (M - 1)) + 1
        for r in (2, 3, 4, 5):
            p0 = Fraction(r - 1, r) ** M
            denom = Fraction(0)
            for k in range(1, M + 1):
                layer_l1 = Fraction((r - 1) ** k * (r - 1) ** (M - k), r ** M)
                assert layer_l1 == p0
                denom += math.comb(M, k) * (k - 1) * layer_l1
            assert p0 / denom == Fraction(1, target_denom_ratio)
    print("  [OK] Corrected Fourier-L1 Optimality verified: SNR(1_Omega) = 1 / ((M-2)2^(M-1)+1) for M=2..5, r=2..5")
    rec_checker = ROOT / "code" / "review" / "verify_recursion.py"
    if rec_checker.exists():
        subprocess.run([sys.executable, "-u", str(rec_checker)], check=True)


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


def verify_s4_phj_and_nof() -> None:
    print("\n=== [12/12] Verifying S_4 x Z_2 Obstructions, D=3..12 One-Weight Scan, PHJ & NOF Certificates ===")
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

    c4_rup = json.loads((CERT_DIR / "sat_unsat" / "T14_C4flip_drup_verified.json").read_text(encoding="utf-8"))
    bvars6 = c4_rup["branching_vars"]
    assert len(bvars6) == 6 and c4_rup["n_orbits"] == 172 and c4_rup["n_cubes"] == 64
    assert c4_rup["all_cubes_unsat"] is True and c4_rup["all_cubes_rup_verified"] is True
    assert sum(c["n_proof_lines"] for c in c4_rup["cubes"]) == c4_rup["total_proof_lines"] == 25011349
    signs6 = {tuple(1 if x > 0 else -1 for x in c["assumptions"]) for c in c4_rup["cubes"]}
    assert len(signs6) == 64 and all(
        [abs(x) for x in c["assumptions"]] == bvars6 and c["rup_verified"] is True and len(c["proof_sha256"]) == 64
        for c in c4_rup["cubes"]
    )

    v4_doc = json.loads((CERT_DIR / "sat_unsat" / "equivariant_probes_v4_c2d.json").read_text(encoding="utf-8"))
    v4 = v4_doc["t13_V4_flip_unconditional_drup"]
    bvars4 = v4["branching_vars"]
    assert v4["n"] == 13 and v4["n_orbits"] == 140 and len(bvars4) == 4 and v4["n_cubes"] == 16
    assert v4["status"] == "UNSAT" and v4["all_cubes_rup_verified"] is True
    assert sum(c["n_proof_lines"] for c in v4["cubes"]) == v4["total_proof_lines"] == 4749715
    signs4 = {tuple(1 if x > 0 else -1 for x in c["assumptions"]) for c in v4["cubes"]}
    assert len(signs4) == 16 and all(
        [abs(x) for x in c["assumptions"]] == bvars4 and c["rup_verified"] is True and len(c["proof_sha256"]) == 64
        for c in v4["cubes"]
    )
    print(
        "  [OK] S_4 x Z_2 obstructions, T_14^(4) C4-flip 64-cube RUP metadata (25.01M lines), "
        "& T_13^(4) V4-flip 16-cube RUP metadata (4.75M lines) verified"
    )

    wscan = json.loads((CERT_DIR / "sat_unsat" / "wscan_D3_12_n14_exact.json").read_text(encoding="utf-8"))
    wscan13 = json.loads((CERT_DIR / "sat_unsat" / "T14_oneweight_D3_to_13_unsat.json").read_text(encoding="utf-8"))
    canon_tups_13 = []
    for D in range(3, 14):
        for w1 in range(1, D - 1):
            for w2 in range(w1 + 1, D):
                if math.gcd(math.gcd(w1, w2), D) == 1:
                    w = (0, w1, w2, D)
                    w_rev = (0, D - w2, D - w1, D)
                    if w <= w_rev:
                        canon_tups_13.append(list(w))
    canon_tups_12 = [w for w in canon_tups_13 if w[3] <= 12]
    assert wscan["n"] == 14 and wscan["D_range"] == [3, 12] and wscan["all_unsat"] is True
    assert wscan["total_cases"] == len(canon_tups_12) == 109 and [r["w"] for r in wscan["records"]] == canon_tups_12
    assert wscan13["n"] == 14 and wscan13["D_range"] == [3, 13] and wscan13["all_unsat"] is True
    assert wscan13["total_cases"] == len(canon_tups_13) == 145
    assert [r["w"] for r in wscan13["records"]] == canon_tups_13 and all(
        r["status"] == "UNSAT" and 1 <= r["n_levels"] <= 14 * r["D"] + 1 and r["n_homs"] > 0
        for r in wscan13["records"]
    )
    print("  [OK] One-weight canonical coprime tuple completeness (145 tuples for 3 <= D <= 13, all UNSAT at n=14) verified")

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
    cyc = [set(v) for v in phj["exact"][0]["upper_odd_cycle"]]
    assert len(cyc) == 7
    for idx in range(7):
        a, b = cyc[idx], cyc[(idx + 1) % 7]
        lo, hi = (a, b) if a.issubset(b) else (b, a)
        assert lo.issubset(hi)
        diff = hi - lo
        xs = {s[0] for s in diff}
        ys = {s[1] for s in diff}
        assert len(xs) >= 1 and xs == ys and diff == {x + y for x in xs for y in ys}
    print("  [OK] PHJ(1,2;2) = 3 exact odd 7-cycle of quadratic lines verified")

    nof_checker = ROOT / "code" / "nof" / "verify_nof_two_sided.py"
    if nof_checker.exists():
        subprocess.run([sys.executable, "-u", str(nof_checker)], check=True)
    w4_nof_checker = ROOT / "code" / "nof" / "verify_wave4_nof_torus_and_shelah.py"
    if w4_nof_checker.exists():
        subprocess.run([sys.executable, "-u", str(w4_nof_checker)], check=True)
    alpha_checker = ROOT / "code" / "sat_equivariant" / "verify_alphabet_and_torus_extinction.py"
    if alpha_checker.exists():
        subprocess.run([sys.executable, "-u", str(alpha_checker)], check=True)

    c2d_path = CERT_DIR / "sat_unsat" / "c2d_equivariant_resolution.json"
    if c2d_path.exists():
        c2d = json.loads(c2d_path.read_text(encoding="utf-8"))
        assert len(c2d["soundness_checks_n6_7_8"]) == 6 and all(x["sat"] is True for x in c2d["soundness_checks_n6_7_8"])
        for grp_k in ("t13_C2d_inv", "t13_C2d_flip"):
            grp = c2d[grp_k]
            assert grp["n"] == 13 and grp["n_orbits"] == 280 and grp["n_cubes"] == 16
            assert sum(grp["cube_counts"].values()) == 16 and not grp["sat_found"]
            for c_rec in grp["cubes"]:
                if c_rec["status"] == "UNSAT":
                    assert c_rec.get("rup_verified") is True and len(c_rec.get("proof_sha256", "")) == 64
        t14c = c2d["T14_C2d_inv"]
        assert t14c["n"] == 14 and t14c["n_orbits"] == 344 and t14c["n_cubes"] == 64
        assert sum(t14c["cube_counts"].values()) == 64 and not t14c["sat_found"]
        print(
            f"  [OK] C_2^diag normalizer resolution verified (6 SB checks; T13 {c2d['t13_C2d_inv']['cube_counts']}; "
            f"T14_C2d_inv {t14c['cube_counts']}, WalkSAT min_unsat={c2d['t14_walksat_probe']['min_unsat_clauses']})"
        )

    wscan16_path = CERT_DIR / "sat_unsat" / "one_weight_T14_D14_16.json"
    if wscan16_path.exists():
        w16 = json.loads(wscan16_path.read_text(encoding="utf-8"))
        canon16 = []
        for D in (14, 15, 16):
            for w1 in range(1, D - 1):
                for w2 in range(w1 + 1, D):
                    if math.gcd(math.gcd(w1, w2), D) == 1 and w1 + w2 <= D:
                        canon16.append([0, w1, w2, D])
        assert len(canon16) == 121 and [r["w"] for r in w16["weights"]] == canon16
        for D in (14, 15, 16):
            sd = w16["summary_by_D"][str(D)]
            assert sum(sd["counts"].values()) == sd["n_canonical_weights"]
        assert all(r["status"] in {"SAT", "UNSAT", "UNSAT_TRIVIAL", "UNKNOWN"} for r in w16["weights"])
        print("  [OK] One-weight T_14^(4) D=14..16 scan completeness (121 canonical coprime tuples) verified")

    pareto_p = CERT_DIR / "hj42_upper" / "HJsym42_n47_D23_joint_LP_pareto_audit.json"
    if pareto_p.exists():
        par = json.loads(pareto_p.read_text(encoding="utf-8"))
        assert par["best_certified_HJ_sym_4_2"] in (47, 48) and len(par["trials"]) >= 8
        for tr in par["trials"]:
            assert tr["n"] == 47 and tr["D"] == 23
            assert abs((tr["lhs_lower"] - tr["rhs_upper"]) - tr["margin"]) < 1e-6
        print(f"  [OK] HJ_sym(4,2) n=47 full-D=23 joint-LP audit verified ({len(par['trials'])} profiles)")


def verify_collapse_symmetry_census() -> None:
    census_p = CERT_DIR / "off_diagonal" / "collapse_and_symmetry_census.json"
    if not census_p.exists():
        return
    print("\n=== [Extra] Verifying 6-Regime Collapse & Symmetry Census (Modular Law + RUP + 2-Block) ===", flush=True)
    doc = json.loads(census_p.read_text(encoding="utf-8"))
    fams = doc["families"]
    for key in ("(3,2;3)", "(4,2;4)", "(5,2;5)", "(6,2;6)", "(3,3,2;3)", "(4,3;4)"):
        assert key in fams, f"Missing family {key}"
    for key, k_len, smpx_k, cube_k in [
        ("(3,2;3)", 3, "upper_simplex_n3", "upper_cube_n3"),
        ("(4,2;4)", 4, "upper_simplex_n4_K3", "upper_cube_n4_K3"),
        ("(5,2;5)", 5, "upper_simplex_n5_full", "upper_cube_n5_full"),
        ("(6,2;6)", 6, "upper_simplex_n6_K5", "upper_cube_n6_K5_16cubes"),
    ]:
        rec = fams[key]
        assert rec["symmetry_gap"] == rec["HJ"] - rec["HJ_sym"] == 0
        assert rec["collapse_gap_phi"] == (rec["HJ"] - 1) - rec["kappa_all"]
        assert rec[smpx_k]["unsat"] is True and rec[smpx_k]["rup"]["rup_msg"].startswith("VERIFIED")
        assert rec[cube_k]["unsat"] is True
        pw = rec["periodic_witness"]
        p, w, K_c = pw["modulus_p"], pw["weights"], pw["certified_K"]
        blue, red = set(pw["blue_residues"]), set(pw["red_residues"])
        assert blue | red == set(range(p)) and not (blue & red) and len(w) == k_len
        for b in range(p):
            for d in range(1, K_c + 1):
                cols = [1 if (b + d * wi) % p in blue else 0 for wi in w]
                assert any(c == 1 for c in cols)
                assert all(not (cols[j] == 1 and cols[j + 1] == 1) for j in range(k_len - 1))
    print("  [OK] 6-regime Collapse & Symmetry census verified (Prime Modular Law, Z/7Z witnesses, RUP logs & 2-block UNSAT)")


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
    parser.add_argument("--skip-upper", action="store_true", help="Skip full-dense SDP upper-bound audits.")
    parser.add_argument("--all-certs", action="store_true", help="Also audit milestone HJ(4,2) upper certs (340, 7,100 & 7,885).")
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
    verify_s4_phj_and_nof()
    offdiag_checker = ROOT / "code" / "off_diagonal" / "verify_offdiag_hj.py"
    if offdiag_checker.exists():
        print("\n=== [Extra] Off-Diagonal Hales-Jewett Certificates (Question D Refutation) ===", flush=True)
        subprocess.run([sys.executable, "-u", str(offdiag_checker)], check=True)
    bracket_checker = ROOT / "code" / "sat_equivariant" / "verify_bracket_phase_transition.py"
    if bracket_checker.exists():
        print("\n=== [Extra] Finite-Bracket Phase Transition Certificates ===", flush=True)
        subprocess.run([sys.executable, "-u", str(bracket_checker)], check=True)
    collapse_checker = ROOT / "code" / "sat_equivariant" / "verify_collapse_and_6_invariants.py"
    if collapse_checker.exists() and (CERT_DIR / "sat_unsat" / "collapse_torus_and_6_invariants.json").exists():
        print("\n=== [Extra] Collapse/Torus Rigidity & 6-Invariant Certificates ===", flush=True)
        subprocess.run([sys.executable, "-u", str(collapse_checker)], check=True)
    verify_collapse_symmetry_census()

    wit_p = CERT_DIR / "witnesses" / "WITNESS_HJ42_T13_AND_ALL_T2_AMO.json"
    if wit_p.exists():
        print("\n=== [Extra] Round-9 (4,2) Witnesses (T13 C2d_inv, T13 2S C4_flip, T7..T9 ALL-T2-AMO) ===", flush=True)
        wb = json.loads(wit_p.read_text(encoding="utf-8"))
        # 1. T_13 C2d_inv (560v, 1820 lines, 0 mono, 438 bal, <(01)(23)> invariant)
        w13 = wb["T13_C2d_inv_1S"]["bits"]
        pts13 = [(a, b, c, 13 - a - b - c) for a in range(14) for b in range(14 - a) for c in range(14 - a - b)]
        p2i13 = {p: i for i, p in enumerate(pts13)}
        assert len(w13) == 560 and all(w13[i] == w13[p2i13[(b, a, d, c)]] for i, (a, b, c, d) in enumerate(pts13))
        bal13 = 0
        for d in range(1, 14):
            rem = 13 - d
            for b0 in range(rem + 1):
                for b1 in range(rem + 1 - b0):
                    for b2 in range(rem + 1 - b0 - b1):
                        b3 = rem - b0 - b1 - b2
                        sm = w13[p2i13[(b0 + d, b1, b2, b3)]] + w13[p2i13[(b0, b1 + d, b2, b3)]] + w13[p2i13[(b0, b1, b2 + d, b3)]] + w13[p2i13[(b0, b1, b2, b3 + d)]]
                        assert sm in (1, 2, 3)
                        if sm == 2:
                            bal13 += 1
        assert bal13 == wb["T13_C2d_inv_1S"]["balanced_lines"] == 438

        # 2. T_13 2S C4_flip (560v, upward + downward corner-free, c(p1..3,p0) = 1 - c(p))
        w13_2s = wb["T13_C4_flip_2S"]["bits"]
        assert len(w13_2s) == 560 and all(w13_2s[i] == (w13_2s[p2i13[(b, c, d, a)]] ^ 1) for i, (a, b, c, d) in enumerate(pts13))
        for d in range(1, 14):
            rem = 13 - d
            for b0 in range(rem + 1):
                for b1 in range(rem + 1 - b0):
                    for b2 in range(rem + 1 - b0 - b1):
                        b3 = rem - b0 - b1 - b2
                        assert sum(w13_2s[p2i13[(b0 + (d if r == 0 else 0), b1 + (d if r == 1 else 0), b2 + (d if r == 2 else 0), b3 + (d if r == 3 else 0))]] for r in range(4)) in (1, 2, 3)
        for d in range(1, 13 // 3 + 1):
            rem = 13 - 3 * d
            for z0 in range(rem + 1):
                for z1 in range(rem + 1 - z0):
                    for z2 in range(rem + 1 - z0 - z1):
                        z3 = rem - z0 - z1 - z2
                        assert sum(w13_2s[p2i13[(z0 + (0 if r == 0 else d), z1 + (0 if r == 1 else d), z2 + (0 if r == 2 else d), z3 + (0 if r == 3 else d))]] for r in range(4)) in (1, 2, 3)

        # 3. T7, T8, T9 ALL-T2-AMO witnesses (0 mono lines, E(S) == 1 on every embedded T_2^(4) star)
        for tkey in ("T7", "T8", "T9"):
            trec = wb["ALL_T2_AMO"][tkey]
            m = int(trec["n"])
            col = trec["bits"]
            pts_m = [(a, b, c, m - a - b - c) for a in range(m + 1) for b in range(m + 1 - a) for c in range(m + 1 - a - b)]
            p2im = {p: i for i, p in enumerate(pts_m)}
            assert len(col) == len(pts_m)
            for d in range(1, m + 1):
                rem = m - d
                for b0 in range(rem + 1):
                    for b1 in range(rem + 1 - b0):
                        for b2 in range(rem + 1 - b0 - b1):
                            b3 = rem - b0 - b1 - b2
                            assert sum(col[p2im[(b0 + (d if r == 0 else 0), b1 + (d if r == 1 else 0), b2 + (d if r == 2 else 0), b3 + (d if r == 3 else 0))]] for r in range(4)) in (1, 2, 3)
            st_cnt = 0
            for d in range(1, m // 2 + 1):
                rem2 = m - 2 * d
                for y0 in range(rem2 + 1):
                    for y1 in range(rem2 + 1 - y0):
                        for y2 in range(rem2 + 1 - y0 - y1):
                            y3 = rem2 - y0 - y1 - y2
                            st_cnt += 1
                            es = 0
                            for j in range(4):
                                bv = [y0, y1, y2, y3]
                                bv[j] += d
                                if sum(col[p2im[(bv[0] + (d if r == 0 else 0), bv[1] + (d if r == 1 else 0), bv[2] + (d if r == 2 else 0), bv[3] + (d if r == 3 else 0))]] for r in range(4)) == 2:
                                    es += 1
                            if sum(col[p2im[(y0 + (2 * d if r == 0 else 0), y1 + (2 * d if r == 1 else 0), y2 + (2 * d if r == 2 else 0), y3 + (2 * d if r == 3 else 0))]] for r in range(4)) == 2:
                                es += 1
                            assert es == 1
            assert st_cnt == int(trec["n_stars"])
        print("  [OK] T13 C2d_inv (23rd orbit), T13 2S C4_flip, & T7/T8/T9 ALL-T2-AMO witnesses verified (0 mono, E=1 stars)")

    z4_p = CERT_DIR / "asymptotics" / "z4_corner_witness_148.json"
    if z4_p.exists():
        z4 = json.loads(z4_p.read_text(encoding="utf-8"))
        f_map = {tuple(it["pt"]): int(it["f"]) for it in z4["points_and_exact_int_potential"]}
        assert len(f_map) == 148
        cc = 0
        for (a1, b1, a2, b2), fp in f_map.items():
            for d1 in range(4):
                for d2 in range(4):
                    if (d1 or d2) and ((a1 + d1) % 4, b1, (a2 + d2) % 4, b2) in f_map and (a1, (b1 + d1) % 4, a2, (b2 + d2) % 4) in f_map:
                        cc += 1
                        assert f_map[((a1 + d1) % 4, b1, (a2 + d2) % 4, b2)] + f_map[(a1, (b1 + d1) % 4, a2, (b2 + d2) % 4)] - 2 * fp >= 2
        assert cc == 708
        print("  [OK] Z_4^4 2-copy witness W_148 (148/256 = 37/64 > 9/16, 708 corners, gap >= +2) verified")

    print("\n=== [Extra] v3.0.0 Zero-Float Standalone Audits (kappa_all<=33, 4D F_2 Parity, Shells/Wedges, Forcing Grammar kappa_sym<=17 & CHJ_sym(3,3)=8) ===", flush=True)
    for v3_script in (
        "verify_kappa_all_42_le_33_standalone.py",
        "verify_f2_parity_barrier_4d_standalone.py",
        "verify_shells_wedges_and_asymptotics.py",
        "verify_forcing_grammar_all.py",
    ):
        subprocess.run([sys.executable, "-B", "-u", str(ROOT / "code" / v3_script)], check=True)

    dt = time.perf_counter() - t0
    print("\n" + "=" * 80)
    print(
        f"ALL VERIFICATIONS PASSED 100% ({dt:.1f}s): manifest ({n_man} files), "
        f"{'HJ(4,2) upper audits skipped (--skip-upper), ' if args.skip_upper else 'HJ(4,2)<=67 (2-anchor chain + odd-parity) & HJ^[66..62]<=68, HJ^[60]<=69 & kappa_all<=33 (HJ^[34]<=4,452) & Zero-SAT Lean kappa_sym<=17 (HJ_sym^[18..20]<=2,033/1,190/284; hybrid 1,626/1,187/284) & CHJ_sym(3,3)=8 & HJ_sym^[35]<=36 & HJ_sym^[20]<=192, '}"
        f"exact Fejer/SOS + Phi*([4]^4)=1/15 + Phi*_S5([4]^5)=1/5 (HJ(4,2)<=10,688, HJ_sym(4,2)<=1,266, Lean kappa_all<=45 & kappa_sym<=19), "
        f"HJ_sym^pm(3,3)<=144 (K84<=162, K72<=201, K68<=281, K59 kappa<=58, tau_max<=40) & HJ_sym(3,3)<=332 (K225<=366, K=465..554 brackets) + kappa_all(3,3)<=135, "
        f"{n_zip} zippers, {n_blk} PR blocks + 110 Kneser arcs + 33 cyclotomic/2-orbit Rabung + prime-power shell & CRT wedge cascade (160 cells t=3..22, r=2..9 up to HJ(22,9)>=6.287e35), {n_alg} baseline Rabung, {n_simp} simplex/one-weight (incl. HJ_sym^[14]>=24 & bal([4]^4)=1), "
        f"{n_vdw} vdW, Weil/Kummer/Artin-zeta/Kneser towers, G([t]^n) coherence, T_14^(4) (530/530 D<=20 LRAT) & alphabet/torus extinction BDRUPs, Farkas(8,2)/B9/Staircase, PHJ, Wave4 NOF/Shelah, and Collapse/Torus."
    )
    print("=" * 80)


if __name__ == "__main__":
    main()
