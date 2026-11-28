# `HJBounds` — Lean 4.35.0 Formalization

This directory contains the Lean 4.35.0 formal verification package for the repository (`lean/lean-toolchain`: `leanprover/lean4:v4.35.0`, zero Mathlib dependencies).

## Two-Tier Axiom Policy

The formalization separates pure-kernel theorems from larger computational certificate checks:

1. **Tier 1 (`lean/HJBounds.lean` — 12 modules):** Compiles with `zero sorry`, `zero Mathlib`, and `zero native_decide`. All propositional reasoning and finite `decide` checks rely strictly on the Lean 4 kernel (`[]`, `[propext]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]`).
2. **Tier 2 (`lean/HJBounds/AlgebraicCertificates.lean`):** Uses `native_decide` (`Lean.ofReduceBool`, `Lean.trustCompiler`) to evaluate all 16 subgroup `m`-fold cyclic zipper certificates and all 4 power-residue polychromatic blocks. `verifyMfoldZipper` checks both Condition (Z) and Condition (G) (`s₁ = ε₁ = 0`, and for every `1 ≤ q < m` the residues `qε₂, …, qεₜ mod m` are not all equal) together with the CRT lift congruences, plus a negative control (`thm_zipper_missing_G_rejected`) confirming that `(Z)` + `gcd = 1` without `(G)` is rejected. These computational checks are also independently verified in Python and C/NumPy ([`code/verify_all.py`](../code/verify_all.py), [`code/review/verify_zipper_theorem.py`](../code/review/verify_zipper_theorem.py)).

## Module Overview

| Module | Selected Key Declarations | Role |
| :--- | :--- | :--- |
| [`HJBounds/Basic.lean`](HJBounds/Basic.lean) | `lavrov_exact_identity`, `line_free_pair_identity`, `simplex_lift`, `oneWeight_lift` | Combinatorial lines on `[t]ⁿ`, Lavrov 4-point identity, simplex & one-weight lifts |
| [`HJBounds/LavrovParity.lean`](HJBounds/LavrovParity.lean) | `card_perm4`, `lavrovDegree_even`, `lavrov_not_all_15_odd`, `lavrov_at_most_14_odd` | Parity theorem across all 24 permutations in `S₄` |
| [`HJBounds/SOSQuartic.lean`](HJBounds/SOSQuartic.lean) | `q0_nonneg`, `q0_ge_neg`, `q1_nonneg`, `q1_ge_neg` | Homogenized integer SOS positivity proofs for `Q₀` and `Q₁` |
| [`HJBounds/SpectralBridge.lean`](HJBounds/SpectralBridge.lean) | `gershgorin_quad_bound`, `cholesky_gershgorin_psd`, `chain_pair_lower_bound`, `hj42_contradiction_bridge` | Cholesky + Gershgorin matrix residual PSD lower bound & spectral contradiction bridge |
| [`HJBounds/SimplexReweight.lean`](HJBounds/SimplexReweight.lean) | `simplex4_orthogonal_decomp`, `tv_bounded_range`, `chain_spin_pair_eq`, `simplex_reweight_master_bridge` | 3D orthogonal simplex identity, finite-sum `1/6` TV bound, maximal-chain spin decomposition, master bridge |
| [`HJBounds/SymmetricT2Parity.lean`](HJBounds/SymmetricT2Parity.lean) | `T2_four_mono_pair_ceiling`, `fejer_riesz_sos_lower_bound`, `cert_K20_dominance_all`, `cert_K20_elementary_n37000`, `c3_rot_fixed_cell_obstruction`, `c4_flip_outer_corner_bichromatic` | `T₂⁽⁴⁾` 5-corner parity (`7/15` cap), exact finite Fejér–Riesz SOS identity, `κ_sym(4,2) ≤ 19` (`HJ_sym^[20] ≤ 37,000`), and `C₃`-rot / `C₄`-flip obstructions |
| [`HJBounds/ExactFejerKappaAll.lean`](HJBounds/ExactFejerKappaAll.lean) | `cert_fejer_K46_exact_realization`, `cert_fejer_K46_n129000`, `cert_fejer_K90_exact_realization`, `cert_fejer_K90_n10950`, `fejer_threshold_46_sharp` | Zero-float exact rational Fejér realizations on uniform `Tₙ⁽⁴⁾` proving `κ_all(4,2) ≤ 45` and `HJ(4,2) ≤ 10,950` (`10,688` in Python `Fraction`) |
| [`HJBounds/HarmonicGapFrame.lean`](HJBounds/HarmonicGapFrame.lean) | `six_sum_shifted_prod_eq`, `spaced_len_le_ceilDiv`, `harmonic_gap_double_count`, `cert_kappa_all_3_3_le_464`, `cert_HJ33_bracket_K470`..`K550` | Spaced-set ceiling bound, `O(1)` length-distribution identity, and `κ_all(3,3) ≤ 464` (`HJ^[465](3,3) ≤ 1,169,998`) |
| [`HJBounds/EquivariantAlgebra.lean`](HJBounds/EquivariantAlgebra.lean) | `no_transposition_flip`, `no_double_transposition_flip_even`, `t14_no_C2d_flip` | Fixed-cell parity obstructions for transposition flips and even-`n` `C2d_flip` / `V4_flip` on `Tₙ⁽⁴⁾` |
| [`HJBounds/Witnesses.lean`](HJBounds/Witnesses.lean) | `hj42_ge_14_oneweight`, `hj42_c4flip_ge_14`, `checkT13C4Equiv_true`, `hj33_sym_ge_22` | Pure-kernel `decide` verification of `T₁₃⁽⁴⁾` (`C₄`-flip & one-weight) and `T₂₁⁽³⁾` |
| [`HJBounds/HJ3rRecursion.lean`](HJBounds/HJ3rRecursion.lean) | `top_block_pigeonhole`, `hj32_level_bound`..`hj36_level_bound`, `diagActive_disjoint` | Balanced-pair frame upper-bound recursion (`r = 2..6`) & diagonal interval disjointness |
| [`HJBounds/RadixAndBlowUp.lean`](HJBounds/RadixAndBlowUp.lean) | `radix_encoding_injective`, `simplex_quotient_step`, `crt_lift_mod_m`, `gr_divisible_scales_tight`, `pencil_size_ge_4_all` | Base-`(n+1)` radix injectivity, `π_q` quotient step, CRT `m`-fold zipper congruences, GR scales, `\|P(x)\| ≥ 4` |
| [`HJBounds/AlgebraicCertificates.lean`](HJBounds/AlgebraicCertificates.lean) | `thm_HJ_4_5_ge_1556` .. `thm_poly_block_8_4_13` | Tier 2 (`native_decide`): 16 `m`-fold zippers & 4 polychromatic blocks |

## Build and Axiom Verification

```bash
cd lean
lake build HJBounds
lake build HJBounds.AlgebraicCertificates
```

To audit axioms directly against the Lean 4 kernel:

```bash
lake env lean --stdin <<'EOF'
import HJBounds
#print axioms HJBounds.lavrov_at_most_14_odd
#print axioms HJBounds.simplex4_orthogonal_decomp
#print axioms HJBounds.tv_bounded_range
#print axioms HJBounds.simplex_reweight_master_bridge
#print axioms HJBounds.SymmetricT2Parity.T2_four_mono_pair_ceiling
#print axioms HJBounds.SymmetricT2Parity.fejer_riesz_sos_lower_bound
#print axioms HJBounds.SymmetricT2Parity.cert_K20_elementary_n37000
#print axioms HJBounds.ExactFejerKappaAll.cert_fejer_K46_n129000
#print axioms HJBounds.ExactFejerKappaAll.cert_fejer_K90_n10950
#print axioms HJBounds.HarmonicGapFrame.cert_kappa_all_3_3_le_464
#print axioms HJBounds.hj33_level_bound
#print axioms HJBounds.hj42_c4flip_ge_14
#print axioms HJBounds.no_double_transposition_flip_even
#print axioms HJBounds.simplex_quotient_step
EOF
```

Every Tier-1 constant prints only standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) or empty `[]`, with no `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.

## Scope Boundary

- **Covered by Lean Tier 1:** Exact combinatorics (`lavrov_exact_identity`, `lavrov_at_most_14_odd`, `T2_four_mono_pair_ceiling`, `fejer_riesz_sos_lower_bound`), pure-integer zero-float realizations (`cert_K20_elementary_n37000` for `κ_sym(4,2) ≤ 19`, `cert_fejer_K46_n129000` for `κ_all(4,2) ≤ 45`, `cert_fejer_K90_n10950` for `HJ(4,2) ≤ 10,950`), SOS quartic inequalities `Q₀` and `Q₁`, the orthogonal simplex identity, `tv_bounded_range`, the Cholesky–Gershgorin PSD bridge, `simplex_reweight_master_bridge` *given* its hypotheses, the integer arithmetic of the frame recursion (`hj32_level_bound`..`hj36_level_bound`) and harmonic-gap ceiling double-count (`spaced_len_le_ceilDiv`, `six_sum_shifted_prod_eq`, `cert_kappa_all_3_3_le_464` for `κ_all(3,3) ≤ 464`), CRT congruences and quotient step `π_q`, equivariant fixed-cell/outer-corner lemmas (`c3_rot_fixed_cell_obstruction`, `c4_flip_outer_corner_bichromatic`), and finite `T₁₃⁽⁴⁾` / `T₂₁⁽³⁾` witness checking.
- **Covered outside Lean:** The paper-proof reductions from a line-free colouring to the finite-sum inequalities (checked numerically by [`code/verify_simplex_identities_4_6.py`](../code/verify_simplex_identities_4_6.py) and [`code/verify_sym_T2_and_product_sdp.py`](../code/verify_sym_T2_and_product_sdp.py)) and the combinatorial frame-forcing criterion for `HJ(3, r)`; dense floating-point Cholesky–Gershgorin and TV audits for `HJ(4, 2) ≤ 220, 276, 340, 6931` and `HJ_sym(4, 2) ≤ 49` (`code/independent_audit_classic_hj42_sdp.py`, `code/independent_audit_hjsym42_T2.py`, `code/independent_audit_simplex_hj42.py`, `code/independent_audit_hj42.py`); and CaDiCaL 1.9.5 SAT case splits without archived DRUP proof files (`T₁₄⁽⁴⁾` `C₄`-flip and `κ_sym(3, 3) ≤ 190, 260`).
