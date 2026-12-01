# Research & Formalization Blueprint (`hj-vdw-reproducibility`)

Following the Lean/Blueprint methodology (Dependency Graph + Claim-to-Formalization Ledger), this document maps every major theorem and bound in the repository to its exact **Lean 4.35.0** declarations, **archived certificates**, **independent auditors**, and **trust boundary**.

---

## 1. Lean 4 Architecture & Module Dependency Graph

Tier 1 (`lean/HJBounds.lean`) comprises **17 pure-kernel modules** (`289` source theorems/lemmas: `223` public, `66` helper; `656` total kernel `.thmInfo` declarations audited dynamically via `Lean.collectAxioms` in [`code/audit_lean_axioms.py`](../code/audit_lean_axioms.py), with zero Mathlib dependencies, zero `sorry`, and zero `native_decide`). Tier 2 ([`HJBounds/AlgebraicCertificates.lean`](../lean/HJBounds/AlgebraicCertificates.lean), `57` declarations) is isolated in a separate build target using `native_decide` strictly for large-prime finite evaluations cross-checked in Python and C.

```mermaid
flowchart TD
    Basic["HJBounds.Basic (Lines, Lavrov 4-pt, Simplex & One-Weight Lifts)"] --> Lavrov["HJBounds.LavrovParity (S4 24-perm parity, <= 14 odd)"]
    Basic --> Spectral["HJBounds.SpectralBridge (Cholesky + Gershgorin PSD bridge)"]
    SOS["HJBounds.SOSQuartic (Homogenized integer Q0, Q1 SOS)"] --> SimplexRew["HJBounds.SimplexReweight (3D orthogonal identity & 1/6 TV bridge)"]
    Lavrov --> SimplexRew
    Spectral --> SimplexRew
    Basic --> SymT2["HJBounds.SymmetricT2Parity (T2^(4) 7/15 cap, Fejer-Riesz SOS, K20/K60)"]
    Basic --> ExactFejer["HJBounds.ExactFejerKappaAll (Fejer K46/K90 zero-float kernel proofs)"]
    Basic --> HarmGap["HJBounds.HarmonicGapFrame (Spaced-set ceil & 2nd moment kappa_all)"]
    Basic --> EqAlg["HJBounds.EquivariantAlgebra (Fixed-cell flip obstructions)"]
    Basic --> Wit["HJBounds.Witnesses (Decide checks T13^(4) & T21^(3))"]
    Basic --> Rec["HJBounds.HJ3rRecursion (Frame valid-pair arithmetic r = 2..6)"]
    Basic --> Radix["HJBounds.RadixAndBlowUp (Radix, pi_q blow-up, CRT zipper, r-adic torus, kappa_sym 3,2 = 3)"]
    Basic --> NOF["HJBounds.NOFCommunication (Exactly-N_3 cylinder bijection)"]
    Basic --> Potts["HJBounds.PottsAndNormalizer (120-deg Potts Gram & D4 normalizer)"]
    Basic --> OffDiag["HJBounds.OffDiagonalHJ (Contiguous k,l & 3,3,2,2;4 lifts)"]
    Spectral --> Collapse["HJBounds.CollapseAndBracketTheory (Boundary insertion, Collapse=>Sym, Multi-scale Potts SOS)"]
    Potts --> Collapse
    Radix --> Collapse
    NOF --> Collapse
    Basic --> Final["HJBounds.HypergraphRamseyAndSlicePotts (Finite Hypergraph Ramsey, Uncond. Thm 1, Slice Potts SDP)"]
    Spectral --> Final
    Potts --> Final
    HarmGap --> Final
    Collapse --> Final
    Radix -.-> Tier2["HJBounds.AlgebraicCertificates (Tier 2 native_decide: 16 zippers + 40 blocks)"]
```

---

## 2. Claim-by-Claim Verification Ledger

| Result / Bound | Lean 4 Module & Declaration(s) | Archived Certificate(s) | Independent Verifier(s) | Highest Verification Level |
| :--- | :--- | :--- | :--- | :--- |
| **`HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 38`** *(and `≤ 40, 42, 44`)* | `T2_four_mono_pair_ceiling` (`SymmetricT2Parity.lean`), `radix_encoding_injective` (`RadixAndBlowUp.lean`) | [`CERT_HJsym42_ZEROTV3D_n38.json`](../certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_n38.json), [`n40`](../certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_n40.json), [`n42`](../certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_n42.json), [`n44`](../certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_n44.json) (+ `_weights.npz`) | [`code/independent_audit_hjsym42_zerotv3d.py`](../code/independent_audit_hjsym42_zerotv3d.py) | **Lean kernel (`T₂⁽⁴⁾` cap & radix) + Exact (`Q` / 100-bit int Gershgorin, zero float)** |
| `HJ_sym(4, 2) ≤ 48` *(and bracket `K = 40, 35, 30 → 50, 51, 59`)* | `T2_four_mono_pair_ceiling`, `SpectralBridge.lean` | [`CERT_HJsym42_T2_FINSDP_n48.json`](../certificates/hj42_upper/CERT_HJsym42_T2_FINSDP_n48.json), `CERT_HJsym42_BRACKET_*.json` | [`code/independent_audit_hj42_zero_float.py`](../code/independent_audit_hj42_zero_float.py), [`code/independent_audit_hjsym42_T2.py`](../code/independent_audit_hjsym42_T2.py), [`code/review/audit_hj42_independent.py`](../code/review/audit_hj42_independent.py) | **Lean kernel (parity/Cholesky) + Exact (`Fraction`) + Numerical** |
| `HJ_sym(4, 2) ≤ 1,266`, `κ_sym(4, 2) ≤ 19` (`HJ_sym^[20] ≤ 16,499`) | `cert_K60_exact_n1266`, `cert_K20_exact_n16499` (`SymmetricT2Parity.lean`) | [`EXACT_RATIONAL_SOS_HJsym42_K60_n1266.json`](../certificates/hj42_upper/EXACT_RATIONAL_SOS_HJsym42_K60_n1266.json), [`K20_n16499.json`](../certificates/hj42_upper/EXACT_RATIONAL_SOS_HJsym42_K20_n16499.json) | [`code/verify_all.py`](../code/verify_all.py) | **100% Lean 4 Kernel (`decide`)** |
| `τ_max(4, 2) ≤ 16` | `T2_four_mono_pair_ceiling` (`SymmetricT2Parity.lean`) | [`CERT_tau_max_42_le_16_ZERO_FLOAT.json`](../certificates/hj42_upper/CERT_tau_max_42_le_16_ZERO_FLOAT.json) | [`code/independent_audit_hj42_zero_float.py`](../code/independent_audit_hj42_zero_float.py) (Machin-`π`) | **Exact (`Fraction`, Machin-`π` zero-float)** |
| **`HJ(4, 2) ≤ HJ^[118](4, 2) ≤ 134`** *(and `≤ 136, 150, 276, 340`)* | `lavrov_at_most_14_odd` (`LavrovParity.lean`), `simplex4_orthogonal_decomp`, `simplex_reweight_master_bridge` (`SimplexReweight.lean`) | [`CERT_HJ42_CLASSIC_SDP_n134.json`](../certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n134.json), `n136`, `n150`, [`NONPARAM_n276`](../certificates/hj42_upper/CERT_HJ42_NONPARAM_n276.json) | [`code/independent_audit_hj42_zero_float.py`](../code/independent_audit_hj42_zero_float.py), [`code/independent_audit_classic_hj42_sdp.py`](../code/independent_audit_classic_hj42_sdp.py), [`code/review/audit_hj42_independent.py`](../code/review/audit_hj42_independent.py) | **Lean kernel (structural bridges) + Exact (`Fraction` for `134, 136, 150`) + Numerical** |
| `HJ(4, 2) ≤ 10,688`, `κ_all(4, 2) ≤ 45` (`HJ^[46] ≤ 128,335`) | `cert_fejer_K90_n10688`, `cert_fejer_K46_n128335`, `fejer_threshold_46_sharp` (`ExactFejerKappaAll.lean`) | [`EXACT_FEJER_K90_n10688.json`](../certificates/hj42_upper/EXACT_FEJER_K90_n10688.json), [`EXACT_FEJER_K46_n128335.json`](../certificates/hj42_upper/EXACT_FEJER_K46_n128335.json) | [`code/verify_all.py`](../code/verify_all.py) | **100% Lean 4 Kernel (`decide`)** |
| **`κ_all(3, r) = κ_sym(3, r)`** (Theorem 1, unconditional for all `r ≥ 1`) & **`κ_all(3, 2) = κ_sym(3, 2) = 3`** | `hypergraph_ramsey`, `extract_order_indiscernibles_t3`, `kappa_all_eq_kappa_sym_t3_iff`, `unconditional_HJ_bracket4_3_2_finite` (`HypergraphRamseyAndSlicePotts.lean`), `hj_sym_bracket4_3_2_unsat`, `radic_torus_bracket_hj_infinite` (`RadixAndBlowUp.lean`) | [`bracket_phase_transition.json`](../certificates/sat_unsat/bracket_phase_transition.json) | [`code/audit_lean_axioms.py`](../code/audit_lean_axioms.py), [`code/sat_equivariant/verify_bracket_phase_transition.py`](../code/sat_equivariant/verify_bracket_phase_transition.py) | **100% Lean 4 Kernel** |
| **`κ_all(3, 3) = κ_sym(3, 3) ≤ 141`**, `HJ_sym^[142](3,3) ≤ 162,789`, `HJ_sym^[160](3,3) ≤ 4,395` | `cert_kappa_sym_3_3_le_141`, `cert_HJsym33_K142_le_162789`, `cert_HJsym33_K160_le_4395` (`CollapseAndBracketTheory.lean`), `kappa_all_eq_kappa_sym_t3_iff` | [`CERT_kappa33_MULTISCALE_SOS.json`](../certificates/hj3r_upper/CERT_kappa33_MULTISCALE_SOS.json), [`T11_s5_ge1.drup.gz`](../certificates/sat_unsat/T11_s5_ge1.drup.gz), [`new_rainbow_gadgets_drup_verified.json`](../certificates/sat_unsat/new_rainbow_gadgets_drup_verified.json) | [`code/independent_audit_kappa_sym33.py`](../code/independent_audit_kappa_sym33.py) | **Lean kernel (`SOS` + Theorem 1) + 2WL RUP (4 gadgets) + SAT (`T₉..T₁₁`)** |
| `HJ(3, 3) ≤ 571`, `HJ(3, 4) ≤ 21,985,372`, `HJ(3, 5) ≤ 3.24×10¹⁸`, `HJ(3, 6) < 6⁶⁴`, `κ_all(3, 4..5)` | `hj33_level_bound`..`hj36_level_bound` (`HJ3rRecursion.lean`), `cert_kappa_all_3_4_le_21669473`, `cert_kappa_all_3_5_le_3240088745232689175` (`HarmonicGapFrame.lean`) | [`frame_upper_bounds.json`](../certificates/hj3r_upper/frame_upper_bounds.json), [`harmonic_gap_bracket_hj34.json`](../certificates/hj3r_upper/harmonic_gap_bracket_hj34.json), [`hj35.json`](../certificates/hj3r_upper/harmonic_gap_bracket_hj35.json) | [`code/verify_all.py`](../code/verify_all.py), [`code/review/verify_hj3_asymptotic.py`](../code/review/verify_hj3_asymptotic.py) | **Paper frame-forcing + Lean kernel arithmetic + Exact** |
| **Theorem 2:** `Collapse ⇒ HJ_sym = HJ_sym^± = τ_max = HJ` | `collapse_implies_symmetric_hj_lower`, `torus_quotient_two_sided_3` (`CollapseAndBracketTheory.lean`) | [`collapse_torus_and_6_invariants.json`](../certificates/sat_unsat/collapse_torus_and_6_invariants.json) | [`code/sat_equivariant/verify_collapse_and_6_invariants.py`](../code/sat_equivariant/verify_collapse_and_6_invariants.py) | **100% Lean 4 Kernel (Theorem 2) + CaDiCaL (`(ℤ/14ℤ)²`)** |
| **Universal `r`-Adic Torus:** `HJ^[r^(t-1)-1](t, r) = ∞` (all `t, r ≥ 2`) | `radic_torus_bracket_hj_infinite`, `modular_ap_to_bracket_hj_infinite` (`RadixAndBlowUp.lean`) | [`bracket_phase_transition.json`](../certificates/sat_unsat/bracket_phase_transition.json) | [`code/sat_equivariant/verify_bracket_phase_transition.py`](../code/sat_equivariant/verify_bracket_phase_transition.py) | **100% Lean 4 Kernel** |
| **Off-Diagonal:** `HJ(10, 2) ≥ 8 > G(10, 2)`, `HJ(3,3,2,2;4) ≥ 12`, `HJ_sym(4, 3) = 8`, `HJ(6, 3) ≥ 13` | `offdiag_simplex_lift`, `offdiag_oneWeight_lift`, `HJ4_3322_Lower`, `offdiag_3322_simplex_lift`, `offdiag_k3_simplex_lift` (`OffDiagonalHJ.lean`) | [`offdiag_hj_k2_certificates.json`](../certificates/off_diagonal/offdiag_hj_k2_certificates.json), [`offdiag_hj_extensions.json`](../certificates/off_diagonal/offdiag_hj_extensions.json) | [`code/off_diagonal/verify_offdiag_hj.py`](../code/off_diagonal/verify_offdiag_hj.py) | **Lean kernel (lifts) + Exact witness replay + CaDiCaL (UNSAT)** |
| `16` Cyclic Zippers (`HJ(4,5) ≥ 1,556`, `HJ(4,6) ≥ 3,838`), `40` Polychromatic Blocks (`h=3..7`), `46` Blow-Ups (`HJ(18,8) ≥ 1.9187×10²¹`) | `crt_lift_mod_m`, `simplex_quotient_step` (`RadixAndBlowUp.lean`), Tier-2 `AlgebraicCertificates.lean` | [`mfold_zipper_certificates.json`](../certificates/algebraic/mfold_zipper_certificates.json), [`polychromatic_blocks_and_blowups.json`](../certificates/algebraic/polychromatic_blocks_and_blowups.json), [`blowup_chain.json`](../certificates/algebraic/blowup_chain.json), [`algebraic.json`](../certificates/algebraic.json) | [`code/verify_all.py`](../code/verify_all.py), [`code/review/verify_zipper_theorem.py`](../code/review/verify_zipper_theorem.py), [`code/review/verify_blowup_chain.py`](../code/review/verify_blowup_chain.py), [`code/review/verify_rabung.py`](../code/review/verify_rabung.py) | **Exact integer/C checks + Tier-2 `native_decide`** |
| **NOF `Exactly-N_t` Bijection** & `HJ_sym^±(3, 3) ≥ 18` | `nof_cylinder_bijection_3` (`NOFCommunication.lean`) | [`nof_two_sided_certificates.json`](../certificates/nof/nof_two_sided_certificates.json) | [`code/nof/verify_nof_two_sided.py`](../code/nof/verify_nof_two_sided.py) | **100% Lean 4 Kernel + Exact witness check** |

---

## 3. Explicit Scope & Trust Boundaries

1. **Inside the Lean 4 Kernel (`HJBounds` Tier 1):** Every combinatorics/algebra theorem listed above—including finite hypergraph Ramsey (`hypergraph_ramsey`), Theorem 1 (`kappa_all_eq_kappa_sym_t3_iff`), Theorem 2 (`collapse_implies_symmetric_hj_lower`), the universal `r`-adic torus (`radic_torus_bracket_hj_infinite`), `κ_all(3, 2) = 3`, Lavrov & `T₂⁽⁴⁾` parities, orthogonal 3D simplex / Cholesky-Gershgorin / slice-Potts bridges, exact Fejér/SOS realizations (`HJ(4,2) ≤ 10,688`, `HJ_sym(4,2) ≤ 1,266`, `κ_sym(3,3) ≤ 141`), off-diagonal lifts, and NOF bijection—compiles with ZERO `sorry` and ZERO `native_decide` and is verified across all `656` `.thmInfo` constants by `code/audit_lean_axioms.py`.
2. **Exact Arithmetic Certificates (`Fraction` / `int`):** Large-scale finite LP/SDP bounds (`HJ_sym(4,2) ≤ 38, 40, 42, 44, 48`, `HJ(4,2) ≤ 134, 136, 150`, `τ_max(4,2) ≤ 16`) are verified outside Lean using independent zero-float `Fraction` and 100-bit integer Gershgorin auditors (`independent_audit_hjsym42_zerotv3d.py`, `independent_audit_hj42_zero_float.py`), avoiding all floating-point rounding uncertainty.
3. **2WL RUP & SAT Certificates:** Where UNSAT claims rely on SAT solving (rainbow subcases `T₉..T₁₁`, `(ℤ/14ℤ)²`, `C₄-flip` on `T₁₄⁽⁴⁾`, `V₄-flip` on `T₁₃⁽⁴⁾`, off-diagonal `T₄⁽⁴⁾`, `T₆⁽⁶⁾`, `T₈⁽⁴⁾`, and `56,846`-palette 1D `ℤ_M`), standalone DRUP/RUP traces are archived/verified where noted (`T₈, T₉, T₁₀, T₁₁` rainbow gadgets and `T₁₄` `C₄`/`T₁₃` `V₄`), while solver-only UNSAT runs without stored DRUP traces are tagged strictly as `SAT solver`.
