# Lean 4.35.0 Formal Proof Library (`lean/`)

Pure Lean 4.35.0 standard-library formalization (**zero Mathlib dependency**, **zero `sorry`**) accompanying the monograph *Upper and Lower Bounds for Hales–Jewett Numbers: Spectral-SOS Certification, Frame Disjointness, One-Weight Algebraic Constructions, and Formal Verification*.

## Architecture & Axiom Hygiene

The library is intentionally split into two tiers so that every core theorem and finite witness is verified strictly inside the Lean 4 kernel without trusting the compiled evaluator (`native_decide`):

### Tier 1: Pure Kernel Core (`HJBounds.lean` — ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms)

| Module | Key Formalized Theorems | Role in Monograph |
| :--- | :--- | :--- |
| `HJBounds/Basic.lean` | `lavrov_exact_identity`, `line_free_pair_identity`, `simplex_lift`, `oneWeight_lift` | Combinatorial lines, exact 4-point identity ($6q = 2 + \mathbf{1}_{\mathrm{odd}} + 4\mathbf{1}_{\mathrm{mono}}$), simplex and one-weight lifts |
| `HJBounds/LavrovParity.lean` | `card_perm4`, `lavrovDegree_even`, `lavrov_total_true_even`, `lavrov_not_all_15_odd`, `lavrov_at_most_14_odd` | Complete kernel proof of Lavrov's 15-line parity lemma across ALL 24 permutations $\pi \in S_4$ |
| `HJBounds/SOSQuartic.lean` | `expand_sos_quartic`, `q0_nonneg`, `q0_ge_neg`, `q1_nonneg`, `q1_ge_neg` | Exact integer homogenized Sum-of-Squares proofs of BOTH rational quartic TV bounds $Q_0, Q_1$ |
| `HJBounds/SpectralBridge.lean` | `gershgorin_quad_bound`, `gram_quad_nonneg`, `cholesky_gershgorin_psd`, `chain_pair_lower_bound`, `hj42_contradiction_bridge` | Complete formal bridge from approximate Cholesky factor $L$ + Gershgorin residual $\varepsilon_m$ to PSD quadratic lower bound and $\mathrm{HJ}(4,2) \le n$ contradiction |
| `HJBounds/SimplexReweight.lean` | `simplex4_orthogonal_decomp`, `tv_bounded_range`, `chain_spin_pair_eq`, `simplex_reweight_master_bridge` | Formal verification of the Simplex-Reweighted 3D Gaussian orthogonal collapse and finite-simplex pooled TV bridge ($\mathrm{HJ}(4,2) \le 276$) |
| `HJBounds/EquivariantAlgebra.lean` | `no_transposition_flip`, `no_double_transposition_flip_even`, `t14_no_C2d_flip` | Formal algebraic fixed-cell obstructions for `C2s_flip`, `V4p_flip`, `C2d_flip`, `V4_flip` on $T_n^{(4)}$ |
| `HJBounds/Witnesses.lean` | `hj42_ge_14_oneweight`, `hj42_c4flip_ge_14`, `checkT13C4Equiv_true`, `hj33_sym_ge_22` | GMP-bitpacked pure kernel `decide` verification of $\mathrm{HJ}(4,2) \ge 14$ (one-weight), $\mathrm{HJ}_{C_4\mathrm{-flip}}(4,2) \ge 14$ (560 cells, 1,820 corners + equivariance), and $\mathrm{HJ}(3,3) \ge 22$ (253 cells, 1,771 corners) |
| `HJBounds/HJ3rRecursion.lean` | `top_block_pigeonhole`, `hj32_level_bound`, `hj33_level_bound`, `hj34_level_bound`, `hj35_level_bound`, `hj36_level_bound`, `diagLineEval_at_one`, `diagLineEval_at_two`, `diagActive_disjoint` | Pure kernel verification of all tightened frame upper bounds for $\mathrm{HJ}(3, r)$ ($r = 2, 3, 4, 5, 6$) and Part II Diagonal Chain Witness endpoints & active-interval disjointness |
| `HJBounds/RadixAndBlowUp.lean` | `radix_encoding_injective`, `simplex_quotient_step`, `blowup_scale_multiple_level_invariant`, `crt_lift_mod_p`, `crt_lift_mod_m`, `crt_lift_lt_mp`, `gr_divisible_scales_tight`, `pencil_size_ge_4_all` | Radix injectivity, Simplex Quotient Projection Lemma, CRT lift congruences for $m$-fold zippers, Graham–Rothschild linear-in-$m$ scale tightness, and unconditional $\lambda_{\min}(t,n) \ge 4 > 3$ for all $t \ge 2, n \ge 4$ on $G([t]^n)$ |

### Tier 2: Optional Fast Executable Algebraic Checks (`HJBounds/AlgebraicCertificates.lean`)

Uses `native_decide` to verify all 16 Subgroup $m$-Fold Cyclic Zipper certificates (up to $p = 19{,}507$) and all 4 Higher Power-Residue Polychromatic Blocks ($h = 3, 4$). Every one of these certificates is also independently re-checked by `code/verify_all.py` using pure Python integer arithmetic.

## Building & Auditing

```bash
cd lean
lake build HJBounds
lake build HJBounds.AlgebraicCertificates
```

To confirm zero `sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms on the entire Tier 1 core:

```bash
lake env lean --stdin <<'EOF'
import HJBounds
#print axioms HJBounds.lavrov_at_most_14_odd
#print axioms HJBounds.q0_nonneg
#print axioms HJBounds.q0_ge_neg
#print axioms HJBounds.q1_nonneg
#print axioms HJBounds.q1_ge_neg
#print axioms HJBounds.cholesky_gershgorin_psd
#print axioms HJBounds.chain_pair_lower_bound
#print axioms HJBounds.hj42_contradiction_bridge
#print axioms HJBounds.no_double_transposition_flip_even
#print axioms HJBounds.hj42_ge_14_oneweight
#print axioms HJBounds.hj42_c4flip_ge_14
#print axioms HJBounds.hj33_sym_ge_22
#print axioms HJBounds.hj33_level_bound
#print axioms HJBounds.hj34_level_bound
#print axioms HJBounds.hj35_level_bound
#print axioms HJBounds.hj36_level_bound
#print axioms HJBounds.crt_lift_mod_m
#print axioms HJBounds.gr_divisible_scales_tight
#print axioms HJBounds.pencil_size_ge_4_all
EOF
```
