# `HJBounds` — Lean 4.35.0 Formalization

This directory contains the Lean 4.35.0 formal verification package for the repository (`lean/lean-toolchain`: `leanprover/lean4:v4.35.0`, zero Mathlib dependencies).

## Two-Tier Axiom Policy

The formalization separates pure-kernel theorems from larger computational certificate checks:

1. **Tier 1 (`lean/HJBounds.lean` — 38 modules, 986 source theorems: 638 public, 348 helper):** Compiles with `zero sorry`, `zero Mathlib`, and `zero native_decide`. All propositional reasoning and finite `decide` checks rely strictly on the Lean 4 kernel (`[]`, `[propext]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]`). Dynamic `audit_lean_axioms.py` verification covers all `2,413` compiled `.thmInfo` declarations in `v3.0.0` (`688` constructive `[]`, `1,725` within `[propext, Classical.choice, Quot.sound]`, `0` forbidden; up from `1,440` in `v2.18.0`).
2. **Tier 2 (`lean/HJBounds/AlgebraicCertificates.lean` — 79 theorems):** Uses `native_decide` (`Lean.ofReduceBool`, `Lean.trustCompiler`) to evaluate all 23 subgroup `m`-fold cyclic zipper certificates (plus negative control) and 55 power-residue polychromatic blocks (`h = 3..9`, including septimic `h = 7`, octic `h = 8`, nonic `h = 9`, and extended `t = 19, 20` blocks). `verifyMfoldZipper` checks condition (Z) and `gcd(ε₂ - ε₁, …, εₜ - ε₁, m) = 1`, the hypotheses of the zipper theorem with the `p`-adic palette `f(p^ν u) = χ(u mod p) + (r/m)(u mod m)`, and also condition (G) of the period-`mp` variant (`s₁ = ε₁ = 0`, and for every `1 ≤ q < m` the residues `qε₂, …, qεₜ mod m` are not all equal), together with the CRT lift congruences. A negative control (`thm_zipper_missing_G_rejected`) confirms that a tuple with (Z) and `gcd = 1` but without (G) is rejected; since (G) is sufficient but not necessary, this rejection is conservative. The implication from these conditions to the bounds is a paper proof. These computational checks are also independently verified in Python and C ([`code/verify_all.py`](../code/verify_all.py), [`code/review/verify_zipper_theorem.py`](../code/review/verify_zipper_theorem.py), [`code/review/verify_blowup_chain.py`](../code/review/verify_blowup_chain.py)).

## Module Overview

| Module | Selected Key Declarations | Role |
| :--- | :--- | :--- |
| [`HJBounds/Basic.lean`](HJBounds/Basic.lean) | `lavrov_exact_identity`, `line_free_pair_identity`, `simplex_lift`, `oneWeight_lift` | Combinatorial lines on `[t]ⁿ`, Lavrov 4-point identity, simplex & one-weight lifts |
| [`HJBounds/LavrovParity.lean`](HJBounds/LavrovParity.lean) | `card_perm4`, `lavrovDegree_even`, `lavrov_not_all_15_odd`, `lavrov_at_most_14_odd` | Parity theorem across all 24 permutations in `S₄` |
| [`HJBounds/SOSQuartic.lean`](HJBounds/SOSQuartic.lean) | `q0_nonneg`, `q0_ge_neg`, `q1_nonneg`, `q1_ge_neg` | Homogenized integer SOS positivity proofs for `Q₀` and `Q₁` |
| [`HJBounds/SpectralBridge.lean`](HJBounds/SpectralBridge.lean) | `gershgorin_quad_bound`, `cholesky_gershgorin_psd`, `chain_pair_lower_bound`, `hj42_contradiction_bridge` | Cholesky + Gershgorin matrix residual PSD lower bound & spectral contradiction bridge |
| [`HJBounds/SimplexReweight.lean`](HJBounds/SimplexReweight.lean) | `simplex4_orthogonal_decomp`, `tv_bounded_range`, `chain_spin_pair_eq`, `simplex_reweight_master_bridge` | 3D orthogonal simplex identity, finite-sum `1/6` TV bound, maximal-chain spin decomposition, master bridge |
| [`HJBounds/SymmetricT2Parity.lean`](HJBounds/SymmetricT2Parity.lean) | `T2_four_mono_pair_ceiling`, `fejer_riesz_sos_lower_bound`, `cert_K20_exact_n16499`, `cert_K60_exact_n1266`, `cert_K60_elementary_n1297`, `c3_rot_fixed_cell_obstruction`, `c4_flip_outer_corner_bichromatic` | `T₂⁽⁴⁾` 5-corner parity (`7/15` cap), exact finite Fejér–Riesz SOS identity, `κ_sym(4,2) ≤ 19` (`HJ_sym^[20] ≤ 16,499`), zero-float `HJ_sym(4,2) ≤ 1,266`, and `C₃`-rot / `C₄`-flip obstructions |
| [`HJBounds/ExactFejerKappaAll.lean`](HJBounds/ExactFejerKappaAll.lean) | `cert_fejer_K46_exact_realization`, `cert_fejer_K46_n128335`, `cert_fejer_K90_exact_realization`, `cert_fejer_K90_n10688`, `fejer_threshold_46_sharp` | Zero-float exact rational Fejér realizations on uniform `Tₙ⁽⁴⁾` proving `κ_all(4,2) ≤ 45` (`HJ^[46] ≤ 128,335`) and `HJ(4,2) ≤ 10,688` |
| [`HJBounds/HarmonicGapFrame.lean`](HJBounds/HarmonicGapFrame.lean) | `six_sum_shifted_prod_eq`, `spaced_len_le_ceilDiv`, `harmonic_second_moment_bound`, `cert_kappa_all_3_3_le_464`, `cert_HJ33_bracket_K465_le_92988` .. `cert_HJ33_bracket_K554_eq_571`, `cert_kappa_all_3_4_le_21669473`, `cert_kappa_all_3_5_le_3240088745232689175` | Spaced-set ceiling bound, `O(1)` length-distribution and 2nd-moment harmonic envelope proving `κ_all(3, 3) ≤ 464`, Wave 5 Part 5C `HJ^[K](3, 3)` bracket curve `K = 465..554` (`92,988..571`), `κ_all(3, 4) ≤ 21,669,473`, and `κ_all(3, 5) ≤ 3,240,088,745,232,689,175` |
| [`HJBounds/EquivariantAlgebra.lean`](HJBounds/EquivariantAlgebra.lean) | `no_transposition_flip`, `no_double_transposition_flip_even`, `t14_no_C2d_flip` | Fixed-cell parity obstructions for transposition flips and even-`n` `C2d_flip` / `V4_flip` on `Tₙ⁽⁴⁾` |
| [`HJBounds/Witnesses.lean`](HJBounds/Witnesses.lean) | `hj42_ge_14_oneweight`, `hj42_c4flip_ge_14`, `checkT13C4Equiv_true`, `hj33_sym_ge_22` | Pure-kernel `decide` verification of `T₁₃⁽⁴⁾` (`C₄`-flip & one-weight) and `T₂₁⁽³⁾` |
| [`HJBounds/HJ3rRecursion.lean`](HJBounds/HJ3rRecursion.lean) | `top_block_pigeonhole`, `hj32_level_bound`..`hj36_level_bound`, `diagActive_disjoint` | Balanced-pair frame upper-bound recursion (`r = 2..6`) & diagonal interval disjointness |
| [`HJBounds/RadixAndBlowUp.lean`](HJBounds/RadixAndBlowUp.lean) | `radix_encoding_injective`, `simplex_quotient_step`, `crt_lift_mod_m`, `gr_divisible_scales_tight`, `pencil_size_ge_4_all`, `modular_ap_to_bracket_hj_infinite`, `radic_torus_bracket_hj_infinite`, `hj_sym_bracket4_3_2_unsat` | Base-`(n+1)` radix injectivity, `π_q` step, CRT `m`-fold zipper congruences, GR scales, `\|P(x)\| ≥ 4`, modular & universal `r`-adic torus `K`-bracket infinity (`t, r ≥ 2`), and exact 12-leaf `κ_sym(3, 2) = 3` proof |
| [`HJBounds/NOFCommunication.lean`](HJBounds/NOFCommunication.lean) | `yes_point_in_cylinder3`, `cylinder_no_lt_N_iff_up_free`, `cylinder_no_gt_N_iff_down_free`, `nof_cylinder_bijection_3` | Exact equivalence between `0`-monochromatic `Exactly-N_3` cylinder intersections and two-sided corner-free subsets of `T_N⁽³⁾` |
| [`HJBounds/PottsAndNormalizer.lean`](HJBounds/PottsAndNormalizer.lean) | `pottsCornerSum_dichotomy`, `potts_2d_psd_gram`, `finSum_le`, `d4_conjugacy`, `tau02_preserves_c4flip`, `tau02_preserves_upCornerFree4`, `normalizer_preserves_c2d_inv` | Rationalized `120°` Potts corner dichotomy (`0` vs `-6`), 2D Gram PSD bridge, `finSum_le`, and `D₄` normalizer symmetry breaking |
| [`HJBounds/TwoSidedBlowUp.lean`](HJBounds/TwoSidedBlowUp.lean) | `pi3_maps_upCorner`, `pi3_maps_downCorner`, `lagrangian_dual_tv_bound` | Two-sided asymmetric simplex quotient projection and integer/rational Lagrangian dual pooled-TV weak duality |
| [`HJBounds/CyclicArcBlowUp.lean`](HJBounds/CyclicArcBlowUp.lean) | `arc_shift_injective`, `arc_scale_multiple_nonmono`, `cyclicArc_iff_not_coArc`, `universal_zero_coarc_lemma` | Generalized cyclic-arc (Kneser) palette lifting, co-arc duality, and universal zero-slot / dilation-shift transfer |
| [`HJBounds/OffDiagonalHJ.lean`](HJBounds/OffDiagonalHJ.lean) | `hasBlueAdj2_iff_partial2`, `offdiag_simplex_lift`, `offdiag_oneWeight_lift`, `offdiag_ell_simplex_lift`, `offdiag_k3_simplex_lift`, `HJ4_3322_Lower`, `offdiag_3322_simplex_lift`, `offdiag_42_periodic3_bracket2`, `offdiag_42_sym_bracket3_unsat` | Contiguous 2-line / `ℓ`-line / 3-line & 4-colour `(3,3,2,2;4)` simplex & one-weight off-diagonal lifts (CFR Open Question D) + pure-kernel `(4,2;4)` Bracket Collapse refutation (`κ = 2 < 3 = HJ - 1`) |
| [`HJBounds/CollapseAndBracketTheory.lean`](HJBounds/CollapseAndBracketTheory.lean) | `simplex_bracket_lift`, `indiscernible_boundary_insertion_t3`, `collapse_implies_symmetric_hj_lower`, `torus_quotient_two_sided_3`, `bulk_boundary_shell_lift`, `antipodal_product_two_sided`, `cert_kappa_sym_3_3_le_141`, `cert_HJsym33_K142_le_162789`, `cert_HJsym33_K160_le_4395` | 3-letter indiscernible boundary insertion (`κ_all(3,r) = κ_sym(3,r)`), critical-bracket cube symmetrization (`Collapse ⇒ HJ_sym = HJ`), torus two-sided NOF lift, bulk–shell lift, antipodal product, and baseline pure-kernel multi-scale Potts SOS (`κ_sym(3,3) ≤ 141`, `HJ_sym^[160](3,3) ≤ 4,395`) |
| [`HJBounds/HypergraphRamseyAndSlicePotts.lean`](HJBounds/HypergraphRamseyAndSlicePotts.lean) | `hypergraph_ramsey`, `simultaneous_hypergraph_ramsey`, `extract_order_indiscernibles_t3`, `unconditional_theorem1_bracket_transfer_t3`, `kappa_all_eq_kappa_sym_t3_iff`, `unconditional_ordered_triple_transfer_t3`, `slice_sdp_potts_master_bridge`, `two_sided_simplex_monotone`, `unconditional_HJ_bracket4_3_2_finite`, `gallai_bracket4_3_3_infinite`, `offdiag_332_bracket6_infinite`, `offdiag_322_bracket3_infinite`, `unconditional_offdiag_322_bracket4_finite`, `cert_kappa_sym_3_3_le_137`, `cert_HJsym33_K138_le_48978`, `cert_HJsym33_K142_le_7509`, `cert_HJsym33_K160_le_1836`, `cert_HJsym33_K300_le_652` (plus `51626/7578/1839`) | Pure-kernel finite hypergraph Ramsey & simultaneous order-indiscernibles extraction closing Theorem 1 (`κ_all(3,r) = κ_sym(3,r)` unconditionally), unconditional `κ_all(3,2) = 3` and both sides of `κ_all(3,2,2;3) = κ_sym(3,2,2;3) = 3` (plus `κ_all^Gal(3,3) ≥ 4`, `κ_all(3,3,2;3) ≥ 6`), per-row Cholesky/Gershgorin 2D slice Potts SOS bridge, two-sided simplex monotonicity, and `S₃`-orbit-pruned multi-scale SOS (`κ_all(3,3) = κ_sym(3,3) ≤ 137`, `HJ_sym^[138] ≤ 48,978`, `HJ_sym^[142] ≤ 7,509`, `HJ_sym^[160] ≤ 1,836`, `HJ_sym^[300] ≤ 652`) |
| [`HJBounds/BoundaryAndDichotomyTheorems.lean`](HJBounds/BoundaryAndDichotomyTheorems.lean) | `collapse_lonely_vertex_bound`, `hj_diagonal_fixed_point`, `pebble_quotient_pos`, `torus_corner_lifts_to_simplex`, `shiftUp_shiftDown_id`, `sumList_shiftDown`, `large_corner_escapes_bulk`, `antipode_involutive`, `antipode_preserves_slice` | Lonely-vertex counting bound for zero-offset collapse, diagonal fixed-point identity & sharp `M = t(N-1)+1` pebble-quotient dichotomy, bulk–boundary shell isomorphism & corner-escape lemma, and central-polytope antipodal involution `σ(u) = B·1 - u` |
| [`HJBounds/KummerAndParityTheorems.lean`](HJBounds/KummerAndParityTheorems.lean) | `odd_l1_ternary_quad_lower_bound`, `odd_parity_rank1_cut_sound`, `hasse_rabung_42_prime_le_13`, `hasse_rabung_33_prime_le_16`, `divisor_step_homothet_residue_bound`, `twosided_corner_free_imp_upward_corner_free` | Odd-`ℓ₁` ternary rank-1 SDP cut soundness (`HJ(4,2) ≤ 90`, `HJ_sym(4,2) ≤ 36`), Hasse–Weil Kummer prime ceilings (`p ≤ 13` at `(4,2)`, `p ≤ 16` at `(3,3)`), smallest-prime-factor residue bound, and `HJ_sym^±(t,r) ≤ HJ_sym(t,r)` |
| [`HJBounds/BreakthroughsFormal.lean`](HJBounds/BreakthroughsFormal.lean) | `twoOrbitQuotient_condR_iff`, `buildPackedModH`, `checkPowerResidueAllZ0`, `venn_s3_unique_interior_case`, `coord_dup_preserves_comb_line`, `shelah_base_t_minus_1_step` | Pure-kernel 2-orbit cyclotomic quotient Condition-(R) equivalence, O(1) 4-bit packed GMP power-residue verifier (`113, 181, 71`), `S₃` Venn unique-interior case, coordinate duplication, and Shelah base-`(t-1)` pigeonhole step |
| [`HJBounds/ChainParityTheorem.lean`](HJBounds/ChainParityTheorem.lean) | `chain_parity_master_Q_bound`, `odd_parity_1d_chain_bound`, `chain_total_2v2_ge_k_sq`, `vertex_packet_cancellation`, `edge_packet_cancellation` | Elementary 2-anchor square-parity chain theorem (`β*(2k+2) ≥ k/(11k+4) → 1/11`) & `HJ(4, 2) ≤ 67` quadratic cancellation core |
| [`HJBounds/ZetaAndPrimePowerShells.lean`](HJBounds/ZetaAndPrimePowerShells.lean) | `shell_lift_polychromatic`, `shell_lift_nonmono`, `shell_lift_punctured`, `periodic_oneWeight_lower`, `shell_lift_HJLower`, `crt_wedge_arm_polychromatic`, `crt_wedge_arm_nonmono`, `punctured_origin_lower` | Prime-power shell lifting (`Z_{M^k}`), coprime CRT axial wedges, periodic one-weight bounds, and origin-punctured recolouring |
| [`HJBounds/HJ42ExactAttack.lean`](HJBounds/HJ42ExactAttack.lean) | `exists_satisfied_leaf`, `cube_tree_unsat_sound`, `c2d_zero_aux_symmetry_breaking`, `t2_balanced_corners_odd_parity`, `b1p_eight_corner_even_parity`, `odd_star_amo_unsat_k_plus_2_surplus`, `c2d_full4x3_zero_aux_symmetry_breaking` | `CubeTree` UNSAT soundness, zero-aux `S₄ × ℤ₂` symmetry breaking, `B₁'` 8-corner even parity & AMO surplus `k + 2` |
| [`HJBounds/Round10Breakthroughs.lean`](HJBounds/Round10Breakthroughs.lean) | `line_pair_spin_excess`, `active_line_pair_eq`, `tail_line_pair_lower`, `bracket_tail_total_ineq`, `tail_ordered_tuples_count_identity`, `t2_star_excess_identity`, `weighted_star_excess_decomp`, `colour_flip_preserves_ev`, `line_free_ev_parity`, `ker_f2_syzygy_ev_parity` | Spin excess, Wave-7 chain-tail bracket inequality, ordered-tuple count, `T₂⁽⁴⁾` weighted star excess decomposition & `F₂` syzygy `ev` parities |
| [`HJBounds/AsymptoticDHJFocusing.lean`](HJBounds/AsymptoticDHJFocusing.lean) | `cover_pigeonhole`, `markov_block_avg`, `extract_fixed_line`, `focus_induction`, `dhj_implies_hj_upper` | Explicit finite DHJ focusing implication `DHJ ⇒ HJ` upper bound |
| [`HJBounds/AsymptoticSubspaceFocusing.lean`](HJBounds/AsymptoticSubspaceFocusing.lean) | `compSubActive_nonDeg`, `focusFromSubActive_matches`, `liftInnerLineThroughSub_active`, `subspace_dhj_implies_hj_upper` | Subspace-focusing extraction `Subspace-DHJ ⇒ HJ` upper bound |
| [`HJBounds/AsymptoticHalfSpaceCylinder.lean`](HJBounds/AsymptoticHalfSpaceCylinder.lean) | `no_wrap_mod_3N`, `positive_corner_symmetrization`, `halfspace_cylinder_step`, `halfspace_cylinder_ramsey` | Positive-corner symmetrization `[0, N]² → ℤ_{3N}²`, BKLM/JLLOS `600^r` cylinder step & Ramsey |
| [`HJBounds/AsymptoticTorusLift.lean`](HJBounds/AsymptoticTorusLift.lean) | `torus_to_bracket_free` (with `mixed_radix_torus_lift`, `color_product_torus_lift`, `oneD_ap_to_torus`) | Non-coprime mixed-radix & color-product torus lifts to bracket-free colourings |
| [`HJBounds/AsymptoticExplicitRankin.lean`](HJBounds/AsymptoticExplicitRankin.lean) | `base_q_reconstruct`, `signed_base_q_unique`, `rankin_stage_preserves_pp`, `rankin_cascade_pp_free`, `rankin_coloring_ap_free` | Signed base-`q` reconstruction, higher-order forward differences & explicit Rankin AP-freeness |
| [`HJBounds/AsymptoticSharpnessAndModular.lean`](HJBounds/AsymptoticSharpnessAndModular.lean) | `mod_ap_second_diff_dvd`, `stage1_mod_ap_digitwise_exact`, `evalPoly_mulXSub1Pow`, `rankin_radix_sharpness`, `one_copy_halfshift_obstruction`, `W11_strict_potential`, `z2_2copy_corner_free_level_sets` | Zero-loss modular wrap `ℤ_{N_1}`, radix `2^{m+1}` optimality sharpness, 1-copy barrier & `W₁₁` 2-copy level sets |
| [`HJBounds/HJ42ForcingRules.lean`](HJBounds/HJ42ForcingRules.lean) | `line_free_iff_degree4_ideal`, `f2LineEven_eq_bal_add_mono`, `odd_f2_cohomology_rule_f2Sound`, `T2_five_star_rule_sound`, `atomic_K5_catalyst_strictly_non_parity` | 3-layer forcing-rule algebra (`F2Sound ⇒ Sound`), odd `F₂` cohomology rules, `T₂` 5-star & `K₅` catalyst |
| [`HJBounds/HJ42StructureAndRankTheorems.lean`](HJBounds/HJ42StructureAndRankTheorems.lean) | `mirsky_poset_rank_collapse`, `universal_2spin_irreflexive_ceiling_1_9`, `syzygyP_annihilates_every_combinatorial_line`, `t10_simplex_f2_all_t2_amo_witness` | Poset height collapse (`1/9` ceiling), polynomial line syzygies, constructive `286`-bit `T₁₀⁽⁴⁾` Layer-3 `F₂` witness |
| [`HJBounds/HJ42ZeroSatKappaSym17.lean`](HJBounds/HJ42ZeroSatKappaSym17.lean) | `fejer_riesz_odd_window_1d`, `odd_window_simplex_upper_bound`, `cycle_dilation_simplex_lower_bound`, `kappa_sym_42_le_17_zero_sat`, `hj_sym_bracket_18_le_2033_zero_sat`, `hj_sym_bracket_19_le_1190_zero_sat`, `hj_sym_bracket_20_le_284_zero_sat` | Pure-kernel Zero-SAT `F₂`-cohomology + odd-window Fejér–Riesz proof of `κ_sym(4, 2) ≤ 17` and `HJ_sym^[18..20](4, 2) ≤ 2,033 / 1,190 / 284` |
| [`HJBounds/HJGeneralForcingAndAnalogues.lean`](HJBounds/HJGeneralForcingAndAnalogues.lean) | `general_k_lineFree_iff_evenSym_zero`, `frobenius_cayley_hamilton_4_all_s_sound`, `fano_AG32_f2Sound_and_sound_bound_3`, `simplex4_f2_kernel_characterization_all_N`, `pure_odd_scale_dyadic_catalyst_T8_strictly_non_parity`, `chj_sym_33_gt_7_witness` | Arbitrary-`k` symmetric ideal, `T_N⁽⁴⁾` `3N` matching kernel, `AG(3,2)` gap, dyadic `T₈` catalyst & `CHJ_sym(3, 3) > 7` |
| [`HJBounds/HJDeepForcingFronts.lean`](HJBounds/HJDeepForcingFronts.lean) | `cube4_f2_kernel_characterization_all_d`, `pointwise_realizable_collapses_layer3_to_layer2B`, `t6_mod5_catalyst_strictly_non_parity`, `t9_simplex_lineFree_all_t2_amo_witness`, `frobenius_cayley_hamilton_6_all_s_f2Sound`, `potts3_simplex_rainbow_upper_bound`, `mod5_potts3_saturates_window_zero_slack` | `[4]^d` `3·2^d-d-2` matching basis, `T₂` collapse, mod-5 `T₆`/`[4]⁶` catalyst, `T₉` `220`-bit witness, `FC_{6,s}` & mod-3 Potts Fejér–Riesz |
| [`HJBounds/ForcingGrammarTheorems.lean`](HJBounds/ForcingGrammarTheorems.lean) | `line_free_iff_degree4_ideal`, `line_free_balance_duality`, `f2_syzygy_annihilator_line_sum_zero`, `zero_weight_catalyst_forcing`, `odd_f2_cycle_forces_balanced_line` | Summary forcing-grammar theorems (degree-4 Boolean ideal, `F₂` syzygy annihilator & zero-weight catalyst) |
| [`HJBounds/AlgebraicCertificates.lean`](HJBounds/AlgebraicCertificates.lean) | `thm_HJ_4_5_ge_1556` .. `thm_poly_block_18_9_19` | Tier 2 (`native_decide`): 23 `m`-fold zippers, negative control & 55 polychromatic blocks (`h = 3..9`) |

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
#print axioms HJBounds.SymmetricT2Parity.cert_K20_exact_n16499
#print axioms HJBounds.SymmetricT2Parity.cert_K60_exact_n1266
#print axioms HJBounds.ExactFejerKappaAll.cert_fejer_K46_n128335
#print axioms HJBounds.ExactFejerKappaAll.cert_fejer_K90_n10688
#print axioms HJBounds.HarmonicGapFrame.cert_kappa_all_3_3_le_464
#print axioms HJBounds.HarmonicGapFrame.cert_kappa_all_3_4_le_21669473
#print axioms HJBounds.HarmonicGapFrame.cert_kappa_all_3_5_le_3240088745232689175
#print axioms HJBounds.NOFCommunication.nof_cylinder_bijection_3
#print axioms HJBounds.PottsAndNormalizer.pottsCornerSum_dichotomy
#print axioms HJBounds.PottsAndNormalizer.d4_conjugacy
#print axioms HJBounds.hj33_level_bound
#print axioms HJBounds.hj42_c4flip_ge_14
#print axioms HJBounds.simplex_quotient_step
#print axioms HJBounds.modular_ap_to_bracket_hj_infinite
#print axioms HJBounds.radic_torus_bracket_hj_infinite
#print axioms HJBounds.hj_sym_bracket4_3_2_unsat
#print axioms HJBounds.hasBlueAdj2_iff_partial2
#print axioms HJBounds.offdiag_simplex_lift
#print axioms HJBounds.offdiag_oneWeight_lift
#print axioms HJBounds.offdiag_ell_simplex_lift
#print axioms HJBounds.offdiag_k3_simplex_lift
#print axioms HJBounds.HJ4_3322_Lower
#print axioms HJBounds.offdiag_3322_simplex_lift
#print axioms HJBounds.indiscernible_boundary_insertion_t3
#print axioms HJBounds.collapse_implies_symmetric_hj_lower
#print axioms HJBounds.torus_quotient_two_sided_3
#print axioms HJBounds.cert_kappa_sym_3_3_le_137
#print axioms HJBounds.cert_HJsym33_K138_le_48978
#print axioms HJBounds.cert_HJsym33_K142_le_7509
#print axioms HJBounds.cert_HJsym33_K160_le_1836
#print axioms HJBounds.cert_HJsym33_K300_le_652
#print axioms HJBounds.cert_HJsym33_K138_le_51626
#print axioms HJBounds.cert_HJsym33_K142_le_7578
#print axioms HJBounds.cert_HJsym33_K160_le_1839
#print axioms HJBounds.cert_kappa_sym_3_3_le_141
#print axioms HJBounds.cert_HJsym33_K160_le_4395
#print axioms HJBounds.collapse_lonely_vertex_bound
#print axioms HJBounds.hj_diagonal_fixed_point
#print axioms HJBounds.pebble_quotient_pos
#print axioms HJBounds.large_corner_escapes_bulk
#print axioms HJBounds.antipode_preserves_slice
#print axioms HJBounds.odd_l1_ternary_quad_lower_bound
#print axioms HJBounds.odd_parity_rank1_cut_sound
#print axioms HJBounds.hasse_rabung_42_prime_le_13
#print axioms HJBounds.hasse_rabung_33_prime_le_16
#print axioms HJBounds.divisor_step_homothet_residue_bound
#print axioms HJBounds.twosided_corner_free_imp_upward_corner_free
#print axioms HJBounds.ChainParity.chain_parity_master_Q_bound
#print axioms HJBounds.ChainParity.chain_total_2v2_ge_k_sq
#print axioms HJBounds.PrimePowerShells.shell_lift_polychromatic
#print axioms HJBounds.PrimePowerShells.crt_wedge_arm_nonmono
#print axioms HJBounds.PrimePowerShells.punctured_origin_lower
#print axioms HJBounds.c2d_zero_aux_symmetry_breaking
#print axioms HJBounds.t2_balanced_corners_odd_parity
#print axioms HJBounds.odd_star_amo_unsat_k_plus_2_surplus
#print axioms HJBounds.Asymptotic.dhj_implies_hj_upper
#print axioms HJBounds.Asymptotic.subspace_dhj_implies_hj_upper
#print axioms HJBounds.Asymptotic.halfspace_cylinder_ramsey
#print axioms HJBounds.Asymptotic.torus_to_bracket_free
#print axioms HJBounds.Asymptotic.rankin_coloring_ap_free
#print axioms HJBounds.Asymptotic.rankin_radix_sharpness
#print axioms HJBounds.Asymptotic.z2_2copy_corner_free_level_sets
#print axioms HJBounds.TwoSidedBlowUp.lagrangian_dual_tv_bound
#print axioms HJBounds.CyclicArcBlowUp.universal_zero_coarc_lemma
#print axioms HJ42.ZeroSatKappaSym17.kappa_sym_42_le_17_zero_sat
#print axioms HJ42.ZeroSatKappaSym17.hj_sym_bracket_18_le_2033_zero_sat
#print axioms HJ42.GeneralAndAnalogues.simplex4_f2_kernel_characterization_all_N
#print axioms HJ42.DeepForcingFronts.cube4_f2_kernel_characterization_all_d
EOF
```

Every Tier-1 constant prints only standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) or empty `[]`, with no `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.

## Scope Boundary

- **Complete unconditional bounds proved in Lean Tier 1 (`Init`-only, 0 `sorry`, 0 `native_decide`):**
  - Zero-SAT `F₂`-cohomology + odd-window Fejér–Riesz upper bounds: **`κ_sym(4, 2) ≤ 17`**, `HJ_sym^[18](4, 2) ≤ 2,033`, `HJ_sym^[19](4, 2) ≤ 1,190`, and `HJ_sym^[20](4, 2) ≤ 284` in `HJ42ZeroSatKappaSym17.lean` (alongside 3-layer forcing grammar, `[4]^d` & `T_N⁽⁴⁾` `F₂` matching kernels, `T₉` `220`-bit & `T₁₀` `286`-bit witnesses, `CHJ_sym(3, 3) > 7`, and two-sided / cyclic-arc blow-up transfers in `TwoSidedBlowUp.lean`, `CyclicArcBlowUp.lean`, and `HJ42*.lean`); plus baseline Fejér & `T₂⁽⁴⁾` SOS bounds `HJ(4, 2) ≤ 10,688` & `κ_all(4, 2) ≤ 45` (`ExactFejerKappaAll.lean`) and `HJ_sym(4, 2) ≤ 1,266` & `κ_sym(4, 2) ≤ 19` (`SymmetricT2Parity.lean`).
  - Unconditional Theorem 1 equality `κ_all(3, r) = κ_sym(3, r)` (`kappa_all_eq_kappa_sym_t3_iff`), Ordered-Triple Transfer (`unconditional_ordered_triple_transfer_t3`), `κ_all(3, 2) = 3`, `κ_{all,off}(3, 2, 2) = κ_{sym,off}(3, 2, 2) = 3`, off-diagonal `(4, 2)` collapse refutation (`offdiag_42_sym_bracket3_unsat`), and pruned multi-scale Potts SOS (`κ_all(3, 3) ≤ 137`, `HJ_sym^[138..300] ≤ 48,978..652`) in `HypergraphRamseyAndSlicePotts.lean` (plus baseline `≤ 141` / `4,395` in `CollapseAndBracketTheory.lean`).
  - Critical-bracket symmetrization `Collapse ⇒ HJ_sym = HJ` (`collapse_implies_symmetric_hj_lower`), universal `r`-adic torus `HJ^[r^(t-1)-1](t, r) = ∞` (`radic_torus_bracket_hj_infinite`), NOF cylinder bijection (`nof_cylinder_bijection_3`), finite lower witnesses (`T₁₃⁽⁴⁾` and `T₂₁⁽³⁾` in `Witnesses.lean`), off-diagonal simplex/one-weight lifts (`OffDiagonalHJ.lean`), `120°` Potts dichotomy & `D₄` normalizers, and the 6 asymptotic modules (`dhj_implies_hj_upper`, `subspace_dhj_implies_hj_upper`, `halfspace_cylinder_ramsey`, `torus_to_bracket_free`, `rankin_coloring_ap_free`, `rankin_radix_sharpness`, `z2_2copy_corner_free_level_sets`).
- **Structural, parity & arithmetic bridges proved in Lean Tier 1 (paired with external exact Python checks or paper reductions):**
  - `ChainParityTheorem.lean`: 2-anchor square-parity chain (`chain_parity_master_Q_bound`, `odd_parity_1d_chain_bound`), paired with Python exact `int`/`Fraction` completion for `HJ(4, 2) ≤ 67`.
  - `Round10Breakthroughs.lean`: spin excess (`line_pair_spin_excess`), Wave-7 chain-tail bracket inequality (`bracket_tail_total_ineq`), `T₂⁽⁴⁾` star-excess decomposition (`weighted_star_excess_decomp`), and `F₂` syzygy `ev` parities (`ker_f2_syzygy_ev_parity`) supporting the external Wave-7/Round-10 audits (`HJ^[64..60]`, `κ_sym(4, 2) ≤ 18`, `T₁₄`). Note that the Lean baseline `κ_sym(4, 2) ≤ 19` lives in `SymmetricT2Parity.lean` and the `530/530` `T₁₄` `D ≤ 20` campaign ledger lives in `certificates/sat_unsat/` outside Lean.
  - `HJ3rRecursion.lean` & `HarmonicGapFrame.lean`: valid-pair & `K=465..554` recurrence arithmetic (`hj32_level_bound`..`hj36_level_bound`, `cert_HJ33_bracket_K465_le_92988`..`K554`, `cert_kappa_all_3_3..5`), paired with the paper frame-forcing reduction for `HJ(3, 3) ≤ 571` and `HJ(3, r) < r^{2^r}`.
  - Core analytic/parity lemmas (`LavrovParity`, `SOSQuartic`, `SpectralBridge`, `SimplexReweight`, `KummerAndParityTheorems`, `BoundaryAndDichotomyTheorems`, `BreakthroughsFormal`, `ZetaAndPrimePowerShells`, `HJ42ExactAttack`) whose hypotheses match the external exact Python certificates (`HJ(4, 2) ≤ 90`, `HJ_sym(4, 2) ≤ 36`, `HJ_sym^±(3, 3) ≤ 144`, `160`-cell blow-up cascade).
- **Covered outside Lean Tier 1:**
  - **Tier 2 (`AlgebraicCertificates.lean`):** `79` `native_decide` declarations for `23` cyclic zippers, negative control, and `55` PR blocks (cross-checked in Python and C).
  - **Tier 3 (Exact `Fraction`/`int` + Archived DRUP/BDRUP):** Large SDP/SOS/DP/chain-parity rational/multi-limb audits (`independent_audit_hj42_chain_n67.py`, `kappa_all_42_le_34.py`, `hjsym42_oddparity3d.py`, `round10_hj42.py`, `hjsym33_directsdp.py`, `twosided_and_taumax33.py`, `kappa_sym33.py`, `verify_asymptotics_exact.py`, `verify_cyclotomic_and_kneser_cascade.py`) plus deterministic 2WL DRUP/BDRUP replays (`T10_s7_ge4`, `T10_s6_p_ge3`, `T6_k19`, `6` 2S shards, `37` extinction BDRUPs, off-diagonal DRUPs; noting `2/5` archived vs `3/5` digest-only large sub-gadgets in `pruned_rainbow_gadgets_v28_drup.json`).
  - **Tier 4 (Solver-Trusted SAT Splits) & Tier 5 (Offline Proof Ledgers):** `CaDiCaL` leaf splits (`T₁₀_allamo` `8,516` cubes for `κ_sym ≤ 18`, `PUSH8_ALL_PROVED_GADGETS.json` `389/389` leaves for `HJ_sym ≤ 229` & `κ ≤ 132`, `[4]^14` `50/50` DP, `Wreath_C4_0001`) and offline multi-GB proof campaign summary ledgers (`530/530` `T₁₄` `D ≤ 20`, `T₁₄ C₄-flip`, `T₁₃ V₄-flip`).
