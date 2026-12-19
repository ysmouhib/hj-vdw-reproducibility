# Hales–Jewett Numbers: Certificates, Verifiers & Lean 4 Proofs

[![CI](https://github.com/ysmouhib/hj-vdw-reproducibility/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/ysmouhib/hj-vdw-reproducibility/actions/workflows/verify.yml)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20%28Zero%20sorry%29-blue.svg)](lean/lean-toolchain)
[![Python 3.10+](https://img.shields.io/badge/Python-3.10%2B%20%28Stdlib%20%2B%20NumPy%29-3776ab.svg)](requirements.txt)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.24297573-007ec6.svg)](https://doi.org/10.5281/zenodo.24297573)
[![arXiv](https://img.shields.io/badge/arXiv-2612.00469-b31b1b.svg)](https://arxiv.org/abs/2612.00469)
[![arXiv](https://img.shields.io/badge/arXiv-2611.22205-b31b1b.svg)](https://arxiv.org/abs/2611.22205)
[![Live Explorer](https://img.shields.io/badge/Interactive%20Explorer-ysmouhib.github.io-1f6feb)](https://ysmouhib.github.io/hales-jewett-explorer/)

**Author:** Younes Mouhib (Independent Researcher · `ysmouhib@gmail.com`)

Reproducible certificate archive (**274** SHA-256-indexed files, `770.9 MB`), standalone zero-float Python `int`/`Fraction` auditors, 2WL DRUP/BDRUP UNSAT replays, and a **38-module pure-kernel Lean 4.35.0 library** (`HJBounds`) for upper bounds, lower bounds, bracket ceilings, off-diagonal separations, and asymptotics on Hales–Jewett and related Ramsey numbers.

See the [Interactive Hales–Jewett Explorer](https://ysmouhib.github.io/hales-jewett-explorer/) and the cross-repository [Datasets & Certificates Directory](https://ysmouhib.github.io/hales-jewett-explorer/datasets.html). For intermediate certificates superseded between `arXiv:2612.00469v1` and `v3.0.0`, see [`docs/MILESTONES.md`](docs/MILESTONES.md); for complete tables and dependency graphs, see [`docs/RESULTS_AND_TABLES.md`](docs/RESULTS_AND_TABLES.md) and [`docs/BLUEPRINT.md`](docs/BLUEPRINT.md).

<p align="center">
  <img src="illustrations/00_overview.svg" width="900" alt="Repository architecture overview">
</p>

> [!NOTE]
> **Notation:** `HJ(t, r)` is the diagonal Hales–Jewett number on `[t]^n` with `r` colours, `HJ_sym(t, r) = HJ_ow(t, r)` its coordinate-symmetric / per-dimension one-weight quotient on `T_n^(t)`, `HJ_sym^±(t, r)` the two-sided corner-free threshold, and superscript `[K]` restricts active-coordinate multiplicity (`1 ≤ |γ| ≤ K`). Among bracket ceilings, `κ_all(t, r) = sup{K : HJ^[K](t, r) = ∞}`, `κ_sym(t, r) = sup{K : HJ_sym^[K](t, r) = ∞}`, and `κ_ow(t, r)` (`κ_{ow}^{\mathrm{fix}}(t, r)`) is the **fixed-weight** one-weight ceiling (`κ_ow ≤ κ_sym ≤ κ_all`). Off-diagonal contiguous-line numbers on `[max_i t_i]^n` with `r` colours are denoted `HJ_off(t_1, …, t_r)` and `HJ_{sym,off}(t_1, …, t_r)` (kept distinct from diagonal `HJ(t, r)`). Van der Waerden numbers use colours-first `W(r, k)`.

---

## Quickstart

Use a shallow clone to download only the current `v3.0.0` tree without historical packfiles:

```bash
git clone --depth 1 https://github.com/ysmouhib/hj-vdw-reproducibility.git
cd hj-vdw-reproducibility

# 1. Backward-compatible stdlib verifier (~2s) & SHA-256 manifest audit (274 files)
python src/verify_all.py
python code/verify_all.py --skip-lean --skip-upper

# 2. Pure Lean 4.35.0 build + exhaustive Lean.collectAxioms audit (~40s)
python code/audit_lean_axioms.py

# 3. Flagship v3.0.0 zero-float exact auditors (Chain HJ(4,2)<=67, kappa_all<=33, Zero-SAT kappa_sym<=17, HJ_sym<=36, asym)
python code/independent_audit_hj42_chain_n67.py
python code/verify_kappa_all_42_le_33_standalone.py
python code/verify_forcing_grammar_all.py
python code/independent_audit_hjsym42_oddparity3d.py
python code/verify_asymptotics_exact.py
```

The complete per-certificate command suite and CI matrix are documented in [`docs/VERIFICATION_AND_AUDIT_PROTOCOL.md`](docs/VERIFICATION_AND_AUDIT_PROTOCOL.md) and [`.github/workflows/verify.yml`](.github/workflows/verify.yml).

---

## Verification Tiers & Trust Boundary

Every claim in this repository is tagged by the highest mechanism that closes its proof end-to-end:

1. **Tier 1 — Pure Lean 4.35.0 Kernel (`38` `Init`-only modules, `986` source theorems [`638` public, `348` helper] / `2,413` `.thmInfo` decls [`688` constructive `[]`, `1,725` standard], `0 sorry`, `0 native_decide`):** Audited dynamically via `Lean.collectAxioms` in [`code/audit_lean_axioms.py`](code/audit_lean_axioms.py). We distinguish:
   - *Complete unconditional Lean bounds:* **Zero-SAT `F_2`-cohomology `κ_sym(4, 2) ≤ 17`** (`HJ_sym^[18] ≤ 2,033`, `HJ_sym^[19] ≤ 1,190`, `HJ_sym^[20] ≤ 284` in `HJ42ZeroSatKappaSym17.lean`; baseline `κ_sym ≤ 19`, `HJ_sym(4, 2) ≤ 1,266` in `SymmetricT2Parity.lean`), `HJ(4, 2) ≤ 10,688` & `κ_all(4, 2) ≤ 45` (`ExactFejerKappaAll.lean`), `CHJ_sym(3, 3) > 7` & `3`-layer forcing grammar / `(2m-1)!!` matching nullity (`HJ42ForcingRules.lean`, `HJ42StructureAndRankTheorems.lean`, `HJGeneralForcingAndAnalogues.lean`, `HJDeepForcingFronts.lean`, `ForcingGrammarTheorems.lean`), two-sided & cyclic-arc Kneser quotient transfers (`TwoSidedBlowUp.lean`, `CyclicArcBlowUp.lean`), `κ_all(3, r) = κ_sym(3, r)` & `κ_all(3, 3) ≤ 137` (`HypergraphRamseyAndSlicePotts.lean`), `HJ_sym^[138..300](3, 3) ≤ 48,978..652`, `κ_all(3, 2) = 3`, `κ_{all,off}(3, 2, 2) = 3`, `HJ^[r^(t-1)-1](t, r) = ∞`, `HJ(4, 2) ≥ 14`, `HJ(3, 3) ≥ 22`, `HJ_off(10, 2) ≥ 8`, `HJ_off(3, 3, 2, 2) ≥ 12`, `Collapse ⇒ HJ_sym = HJ_sym^± = τ_max = HJ`, `W_11` strict-potential sets, and the `6` asymptotic formalizations (DHJ/Subspace focusing, JLLOS `600^r`, non-coprime torus lifts, explicit Rankin, radix `2^{m+1}` sharpness).
   - *Lean structural/arithmetic bridges paired with exact external scripts or paper reductions:* `ChainParityTheorem.lean` (2-anchor chain `1/11`, paired with Python rational completion for `HJ(4, 2) ≤ 67`), `Round10Breakthroughs.lean` (spin-excess, Wave-7 chain-tail bracket inequality `bracket_tail_total_ineq`, and `T_2^(4)` star-excess / `F_2` syzygy parities), `HJ3rRecursion.lean` & `HarmonicGapFrame.lean` (frame & `K=465..554` recurrence arithmetic paired with paper frame-forcing reduction for `HJ(3, 3) ≤ 571` and `HJ(3, r) < r^{2^r}`), and `ZetaAndPrimePowerShells.lean` (shell & CRT wedge theorems).
2. **Tier 2 — Lean 4 `native_decide` (`AlgebraicCertificates.lean`, `79` decls):** Isolated target verifying finite algebraic data (`23` `m`-fold cyclic zippers + negative control + `55` power-residue blocks `h = 3..9`), independently re-checked in Python and C.
3. **Tier 3 — Zero-Float Exact Arithmetic & Archived 2WL DRUP/BDRUP Replays:**
   - *Pure `int`/`Fraction`/multi-limb integer checks (zero SAT):* `HJ(4, 2) ≤ 67`, `HJ^[64..62] ≤ 68`, `HJ^[60] ≤ 69`, **`κ_all(4, 2) ≤ 33`** (`HJ^[34] ≤ 4,452`, `HJ^[35] ≤ 3,997`, `HJ^[36] ≤ 1,380`, `HJ^[38] ≤ 839`, `HJ^[40] ≤ 619`; superseding `κ_all ≤ 34`), Zero-SAT Layer-2/3 `HJ_sym^[19] ≤ 1,187` & `CHJ_sym(3, 3) = 8`, `HJ_sym(4, 2) ≤ 36` (`K=35→36, 30→37, 25→44, 22→58`), `HJ_sym^[20](4, 2) ≤ 192` (`BW-20 DP`), `rk_{F_2}([4]^d) = 4^d - 3·2^d + d + 2` (`Φ*([4]^3) = 0`, `Φ*([4]^4) = Φ*_{F_2}([4]^4) = 1/15`, `min b̄([4]^4) = 1/369`), `Φ*_S5([4]^5) = 1/5`, `κ_all(3, 4) ≤ 21,667,260`, `κ_all(3, 5) ≤ 3.2400887 × 10^18`, `HJ(3, 5) ≤ 3.2401537 × 10^18`, `W_148 ⊆ ℤ_4^4` (`|W_148| = 148`, density `37/64 > 9/16`, corner-free product level sets), and the `160`-cell algebraic cascade (`3 ≤ t ≤ 22, 2 ≤ r ≤ 9`, `387` blocks up to `HJ(22, 9) ≥ 6.2874 × 10^35`).
   - *Exact duals + 100% archived DRUP/BDRUP traces replayed in git:* `HJ_sym^±(3, 3) ≤ 144` (`K84 ≤ 162`, `K72 ≤ 201`, `K68 ≤ 281`), `κ_sym^±(3, 3) ≤ 58`, `τ_max(3, 3) ≤ 40` (`6` `.bdrup.xz` shards, `6,397,758` RUP steps), `18`+`4` off-diagonal DRUPs (including `HJ_{sym,off}(4, 3) = 8`, `HJ_{1-comp,off}(3, 3, 2) = 9`, `HJ_{sym,off}(3, 2^6) = 12 < 13`, `T_7^(8)` rev DRUP for `HJ_off(8, 2) ≤ 8`), `37` extinction BDRUPs (`769,012` steps), `T6_k19` (`617,997` adds), `T10_s6_p_ge3_shard0.bdrup.xz` (`990,167` steps; replayed without `--skip-sat`), and `T10_s7_ge4_drup.json` (`9` shards, `15,910,298` steps).
   - *Partial sub-gadget DRUP archive:* `HJ_sym(3, 3) ≤ 332` (`^[225] ≤ 366`) and BDRUP-backed `κ_all(3, 3) ≤ 135` (`^[136] ≤ 494,286`, `^[137] ≤ 32,813`) rely on `T10_s7_ge4` + `T10_s6_p_ge3` + `2/5` archived sub-gadgets in [`pruned_rainbow_gadgets_v28_drup.json`](certificates/sat_unsat/pruned_rainbow_gadgets_v28_drup.json) (`T8_s6_p`, `T11_s5_p`); the three multi-hundred-MB sub-gadgets `T9_s6_p`, `T9_s7_p`, and `T11_s6_p` (`96.8%` of `v28` steps) exceed GitHub file limits and store `drup_sha256` digests only.
4. **Tier 4 — Exact Arithmetic + Unarchived Solver-Trusted SAT Splits (`CaDiCaL`):** Hybrid `T_6` (`K=18`) `HJ_sym^[18](4, 2) ≤ 1,626` (tightening Tier-1 Zero-SAT `2,033`; supersedes archived `κ_sym(4, 2) ≤ 18` `8,516`-cube SAT split), `HJ_sym(3, 3) ≤ 229` (`n = 229, 241`), and `κ_all(3, 3) ≤ 132` (`HJ_sym^[133..135]`) — both `229` and `132` combine exact `Fraction` duals with [`PUSH8_ALL_PROVED_GADGETS.json`](certificates/hj3r_upper/PUSH8_ALL_PROVED_GADGETS.json) (`389/389` `CaDiCaL 1.9.5` 7-Venn UNSAT leaves, no archived DRUP/LRAT) — alongside `[4]^14` `50/50` direct-product and `689`-cube `Wreath_C4_0001` UNSATs.
5. **Tier 5 — Offline Proof-Campaign Ledgers (Digest Metadata Only in Git):** Raw multi-GB proof files are omitted from git; JSON ledgers record verified digest summaries and tuple enumerations for `530/530` `T_14^(4)` one-weight `3 ≤ D ≤ 20` (`385/385` `D = 14..20`, `16.84B` C++17 LRAT steps), `T_14^(4)` `C_4`-flip (`64` cubes, `25.01M` RUP lines), and `T_13^(4)` `V_4`-flip (`16` cubes, `4.75M` RUP lines).

---

## Frontier Bounds Summary

Every row shows the sharpest active bound in `v3.0.0`, its literature or published-preprint baseline (`arXiv:2612.00469v1` / `arXiv:2611.22205` / `arXiv:2607.18111`), and its exact verification tier (`1`–`5`). Superseded intermediate certificates (`77, 90, 91, 132..6931`, `37, 48`, `194..483`, `376`, `150`) are indexed in [`docs/MILESTONES.md`](docs/MILESTONES.md).

### (a) Upper Bounds & Bracket Ceilings

| Target | Active Frontier | Literature / `v1` Baseline | Tier | Primary Certificate(s) & Checker | Lean 4 Coverage |
| :--- | :---: | :--- | :---: | :--- | :--- |
| **`HJ(4, 2)`** & Wave-7 brackets | **`≤ 67`** (`^[64..62] ≤ 68`, `^[60] ≤ 69`) | `< 10¹¹` (Lavrov); `≤ 134` (`v1`) | **Tier 1 + 3** | [`CERT_HJ42_CHAIN_1OVER11_n67.json`](certificates/hj42_upper/CERT_HJ42_CHAIN_1OVER11_n67.json) (`independent_audit_hj42_chain_n67.py`, `round10`) | [`ChainParityTheorem.lean`](lean/HJBounds/ChainParityTheorem.lean), [`Round10Breakthroughs.lean`](lean/HJBounds/Round10Breakthroughs.lean); unconditional Lean `≤ 10,688` ([`ExactFejerKappaAll.lean`](lean/HJBounds/ExactFejerKappaAll.lean)) |
| **`κ_all(4, 2)`** | **`≤ 33`** (`^[34] ≤ 4,452`, `^[35] ≤ 3,997`, `^[36..52] ≤ 1,380..303`) | `≤ 45` (`v1` Lean); `≤ 34` (`v2.18`) | **Tier 1 + 3** | [`CERT_KAPPA_ALL_42_LE_33_CHAIN_ODDFEJER.json`](certificates/hj42_upper/CERT_KAPPA_ALL_42_LE_33_CHAIN_ODDFEJER.json) (`verify_kappa_all_42_le_33_standalone.py`) | [`ChainParityTheorem.lean`](lean/HJBounds/ChainParityTheorem.lean); unconditional Lean `≤ 45` (`EXACT_FEJER_K46_n128335`) |
| **`HJ_sym(4, 2)`** & brackets | **`≤ 36`** (`^[35] ≤ 36`, `^[30] ≤ 37`, `^[25] ≤ 44`, `^[22] ≤ 58`, `^[20] ≤ 192`) | `≤ 48` (`v1`) | **Tier 1 + 3** | [`CERT_HJsym42_3D_ODDPARITY_n36.json`](certificates/hj42_upper/CERT_HJsym42_3D_ODDPARITY_n36.json), [`BW20_DP_K20_n192.json`](certificates/hj42_upper/CERT_HJsym42_BW20_DP_K20_n192.json) | `odd_parity_rank1_cut_sound`, `T2_four_mono_pair_ceiling`; unconditional Lean `≤ 1,266` ([`SymmetricT2Parity.lean`](lean/HJBounds/SymmetricT2Parity.lean)) |
| **`κ_sym(4, 2)`** & **`CHJ_sym(3, 3)`** | **`≤ 17`** (Zero-SAT Lean: `^[18..20] ≤ 2,033/1,190/284`; hybrid `^[18] ≤ 1,626`, `^[19] ≤ 1,187`) · **`CHJ_sym(3,3) = 8`** | `≤ 19` (`v1` Lean); `≤ 18` (`v2.18` SAT) | **Tier 1** (`≤ 17` Zero-SAT) / **Tier 3** (`CHJ=8`, `1,187`) / **Tier 4** (`1,626`) | [`CERT_ZERO_SAT_F2_COHOMOLOGY_KAPPA_SYM_42_LE_17.json`](certificates/forcing_grammar/CERT_ZERO_SAT_F2_COHOMOLOGY_KAPPA_SYM_42_LE_17.json), [`CERT_CHJ_SYM_33_EQ_8_AND_DYADIC_T8.json`](certificates/forcing_grammar/CERT_CHJ_SYM_33_EQ_8_AND_DYADIC_T8.json) (`verify_forcing_grammar_all.py`) | `kappa_sym_42_le_17_zero_sat`, `hj_sym_bracket_{18..20}` ([`HJ42ZeroSatKappaSym17.lean`](lean/HJBounds/HJ42ZeroSatKappaSym17.lean)); `chj_sym_33_gt_7_witness` ([`HJGeneralForcingAndAnalogues.lean`](lean/HJBounds/HJGeneralForcingAndAnalogues.lean)) |
| **`Φ*([4]³..[4]⁵)` & `F₂` Rank** | `Φ*([4]³)=0`, **`Φ*([4]⁴) = Φ*_{F₂}([4]⁴) = 1/15`** (`min b̄ = 1/369`), **`Φ*_S5([4]⁵) = 1/5`**, `rk_{F₂}([4]^d) = 4^d-3·2^d+d+2` | `≥ 1/15` lower bound | **Tier 1 + 3** | [`CERT_F2_PARITY_BARRIER_4D_EXACT.json`](certificates/hj42_upper/CERT_F2_PARITY_BARRIER_4D_EXACT.json), [`CERT_CUBE4_PHI_EXACT_1_15.json`](certificates/hj42_upper/CERT_CUBE4_PHI_EXACT_1_15.json), [`CERT_CUBE5_PHI_BOUNDS.json`](certificates/hj42_upper/CERT_CUBE5_PHI_BOUNDS.json) | `cube4_f2_kernel_characterization_all_d` ([`HJDeepForcingFronts.lean`](lean/HJBounds/HJDeepForcingFronts.lean)), [`LavrovParity.lean`](lean/HJBounds/LavrovParity.lean) |
| **`τ_max(4, 2)`**, **`τ_max(3, 3)`** | **`∈ [13, 16]`**, **`∈ [13, 40]`** | `—` | **Tier 3** | [`CERT_tau_max_42_le_16_ZERO_FLOAT.json`](certificates/hj42_upper/CERT_tau_max_42_le_16_ZERO_FLOAT.json), [`tau_max_33_le_40`](certificates/hj3r_upper/CERT_tau_max_33_PUSH6_le_40_ZERO_FLOAT.json) + `6` BDRUP shards | `torus_quotient_two_sided_3`, `(ℤ/14ℤ)²` & extinction BDRUPs |
| **`HJ_sym^±(3, 3)`**, **`κ_sym^±(3, 3)`** | **`≤ 144`** (`^[84] ≤ 162`, `^[72] ≤ 201`, `^[68] ≤ 281`), **`≤ 58`** | `≤ 460`, `≤ 150` | **Tier 1 + 3** | [`TWOSIDED_ZEROTV_n144.json`](certificates/hj3r_upper/CERT_HJsym33_TWOSIDED_ZEROTV_n144.json), [`kappa_sym_pm_33_K59.json`](certificates/hj3r_upper/CERT_kappa_sym_pm_33_PUSH6_1D_SOS_K59.json) (`6` BDRUP shards) | `twosided_corner_free_imp_upward_corner_free`, `slice_sdp_potts_master_bridge` |
| **`HJ_sym(3, 3)`** | **`≤ 229`** (SAT split) · **`≤ 332`** (Direct SDP) | `≤ 376`, `≤ 571` | **Tier 4** (`229`) / **Tier 3** (`332`) | [`PUSH7_NESTED_n229.json`](certificates/hj3r_upper/CERT_HJsym33_PUSH7_NESTED_n229.json), [`PUSH8`](certificates/hj3r_upper/PUSH8_ALL_PROVED_GADGETS.json), [`DIRECTSDP_n332.json`](certificates/hj3r_upper/CERT_HJsym33_ONESIDED_DIRECTSDP_n332.json) | `slice_sdp_potts_master_bridge`; note `2/5` `v28` archive split |
| **`κ_all(3, 3) = κ_sym(3, 3)`** | **`≤ 132`** (SAT) · **`≤ 135`** (BDRUP) · **`≤ 137`** (Lean) | `≤ 159` (`v1`); `κ_all` equality new | **Tier 4 / 3 / 1** | [`KAPPA33_LE_132`](certificates/hj3r_upper/CERT_KAPPA33_LE_132_PUSH8_1D_SOS.json), [`PRUNED10_SOS_K136`](certificates/hj3r_upper/CERT_kappa33_PRUNED10_SOS_K136.json), [`T10_s6_p_ge3`](certificates/sat_unsat/T10_s6_p_ge3_drup.json) | Unconditional equality & `≤ 137`, `^[138..300]` in [`HypergraphRamseyAndSlicePotts.lean`](lean/HJBounds/HypergraphRamseyAndSlicePotts.lean) |
| **`HJ(3, 3..6)`**, **`HJ(3, r)`** | **`571`**, **`21.99M`**, **`3.240 × 10¹⁸`**, **`2.579 × 10⁴³`**, **`< r^(2^r)`** (`r ≥ 4`) | `3³⁶ + 732` (`r=3`, Conlon) | **Tier 1 + 3** | [`frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json), [`harmonic_gap_bracket_hj33.json`](certificates/hj3r_upper/harmonic_gap_bracket_hj33.json) | Paper frame-forcing + Lean recurrence arithmetic ([`HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean), [`HarmonicGapFrame.lean`](lean/HJBounds/HarmonicGapFrame.lean)) |
| **`κ_all(3, 4)`**, **`κ_all(3, 5..6)`** | **`≤ 21,667,260`**, **`≤ 3,240,088,744,615,021,819`** | `21,669,473`, `3.240088745e18` (`v1`) | **Tier 1 + 3** | [`CERT_HJ3r_exact_conv_and_moments.json`](certificates/hj3r_upper/CERT_HJ3r_exact_conv_and_moments.json) (`verify_hj3r_exact_conv_and_moments.py`) | [`HarmonicGapFrame.lean`](lean/HJBounds/HarmonicGapFrame.lean) + exact `N_4(L)` / `M=12` Faulhaber |
| **`T_14^(4)` `D ≤ 20`** & **`C_4/V_4`-flip** | `530/530` one-weight UNSAT · `C_4`-flip (`T₁₃` SAT, `T₁₄` UNSAT) | `T_14` open; `D ≤ 13` | **Tier 5** | [`CERT_T14_ONEWEIGHT_D14_TO_20_LRAT.json`](certificates/sat_unsat/CERT_T14_ONEWEIGHT_D14_TO_20_LRAT.json), [`T14_C4flip_64cubes_unsat.json`](certificates/sat_unsat/T14_C4flip_64cubes_unsat.json) | `T₁₃` `C₄`-flip in `Witnesses.lean`; `T₁₄` RUP/LRAT offline campaign ledgers |

### (b) Constructive, Algebraic & Off-Diagonal Bounds

| Family / Bound | Active Frontier | Literature Baseline | Tier | Primary Certificate(s) & Checker | Lean 4 Coverage |
| :--- | :--- | :--- | :---: | :--- | :--- |
| **`23` Subgroup `m`-Fold Zippers (`m ∣ r`)** | `(4,5) ≥ 1,556`, `(4,6) ≥ 3,838`, `(4,8) ≥ 14,373`, `(4,9) ≥ 22,468`, `(5,7) ≥ 16,374`, `(5,8) ≥ 14,217` | `16` zippers (`arXiv:2611.22205`) | **Tier 1 + 2 + 3** | [`mfold_zipper_certificates.json`](certificates/algebraic/mfold_zipper_certificates.json) (`verify_zipper_theorem.py`) | `crt_lift_mod_m` ([`RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean)), Tier 2 [`AlgebraicCertificates.lean`](lean/HJBounds/AlgebraicCertificates.lean) |
| **`160`-Cell Shell/Wedge Cascade (`3 ≤ t ≤ 22, 2 ≤ r ≤ 9`)** | `HJ(10,2) ≥ 41,750`, `HJ(11,2) ≥ 253,010`, `HJ(16,2) ≥ 127.26M`, **`HJ(22,2) ≥ 173.21B`**, `HJ(6,7) ≥ 8,872,920`, `HJ(18,9) ≥ 1.9815 × 10²⁸`, **`HJ(22,9) ≥ 6.2874 × 10³⁵`** (`387` blocks, `106/160` upgraded, `72/160` CRT `κ_ow`) | Kim ([arXiv:2610.32000](https://arxiv.org/abs/2610.32000)), LaVerdi `(18,2) ≥ 23.65M` | **Tier 1 + 2 + 3** | [`zeta_prime_power_and_wedge_certificates.json`](certificates/algebraic/zeta_prime_power_and_wedge_certificates.json), [`blowup_chain.json`](certificates/algebraic/blowup_chain.json), [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | [`ZetaAndPrimePowerShells.lean`](lean/HJBounds/ZetaAndPrimePowerShells.lean), [`BreakthroughsFormal.lean`](lean/HJBounds/BreakthroughsFormal.lean), Tier 2 `55` PR blocks |
| **Strict-Potential 2-Copy `W_148 ⊆ ℤ_4^4`** | `|W_148| = 148`, density `148/256 = 37/64 > 9/16` (corner-free product level sets) | One-copy barrier `1/2` | **Tier 1 + 3** | [`z4_corner_witness_148.json`](certificates/asymptotics/z4_corner_witness_148.json) (`verify_asymptotics_exact.py`) | `z2_2copy_corner_free_level_sets` ([`AsymptoticSharpnessAndModular.lean`](lean/HJBounds/AsymptoticSharpnessAndModular.lean)) |
| **Off-Diagonal `HJ_off` & `HJ_{sym,off}`** | **`HJ_off(10, 2) ≥ 8 > 7 = G(10, 2)`**, Farkas `HJ_off(8, 2) ≤ 8`, `κ_{sum,off}(k,2) = p(k)-1` (`k ≤ 1,360` + `31,468`), **`HJ_{sym,off}(4, 3) = 8`**, `HJ_off(7, 3) ≥ 15`, `HJ_off(3, 3, 2, 2) ≥ 12`, `HJ_{1-comp,off}(3,3,2) = 9`, König `HJ_{sym,off}(3, 2^6) = 12 < 13`, `κ_{all,off}(3, 2^s) = 2..9` | CFR Open Question D (`arXiv:2607.18111`) | **Tier 1 + 3** | [`offdiag_hj_k2_certificates.json`](certificates/off_diagonal/offdiag_hj_k2_certificates.json), [`cfr_8_2_farkas_and_b9_1comp.json`](certificates/off_diagonal/cfr_8_2_farkas_and_b9_1comp.json), [`prime_staircase_kappa_sum_off.json`](certificates/off_diagonal/prime_staircase_kappa_sum_off.json), [`konig_unsat_drup.json.gz`](certificates/off_diagonal/konig_unsat_drup.json.gz), [`unrestricted_cubes_and_b9_drup.json.gz`](certificates/off_diagonal/unrestricted_cubes_and_b9_drup.json.gz) | [`OffDiagonalHJ.lean`](lean/HJBounds/OffDiagonalHJ.lean), [`HypergraphRamseyAndSlicePotts.lean`](lean/HJBounds/HypergraphRamseyAndSlicePotts.lean) |
| **Simplex, Wave-4 NOF & Torus Lower Bounds** | `HJ(3, 4) ≥ 54`, `HJ(3, 5) ≥ 86`, `HJ(3, 6) ≥ 162`, `HJ(3, 7) ≥ 174`, `HJ_sym^[14](3,3) ≥ 24`, `HJ_sym^±(3,4) ≥ 38`, `HJ_sym^±(4,3) ≥ 164`, `τ_max(3,5) ≥ 41`, `κ_all(3, 2) = 3`, `HJ^[r^(t-1)-1](t, r) = ∞` | `51, 85, 117, 172` | **Tier 1 + 3** | [`HJ34_T53_rot.json`](certificates/simplex/HJ34_T53_rot.json)..[`HJ37_T173_rot.json`](certificates/simplex/HJ37_T173_rot.json), [`wave4_nof_torus_and_shelah.json`](certificates/nof/wave4_nof_torus_and_shelah.json), [`bracket_phase_transition.json`](certificates/sat_unsat/bracket_phase_transition.json) | `simplex_lift`, `radic_torus_bracket_hj_infinite`, `unconditional_HJ_bracket4_3_2_finite`, `nof_cylinder_bijection_3` |

---

## Methods

1. **Type Simplex & Radix Equivalence:** Under $S_n$ permutation symmetry, words $x \in [t]^n$ compress to counts $a \in T_n^{(t)}$, injective under base-$(n+1)$ radix weights $\omega^{\mathrm{rad}}$ (`HJ_ow = HJ_sym`).
   <p align="center"><img src="illustrations/01_type_simplex_and_radix.svg" width="840" alt="Type simplex and radix equivalence"></p>
2. **Zero-TV, Odd-Parity, 2-Anchor Chain, `F_2` Cohomology & 3D $S_4$-Block Collapse (`HJ(4, 2) ≤ 67`, `κ_all(4, 2) ≤ 33`, Zero-SAT `κ_sym(4, 2) ≤ 17`, `HJ_sym(4, 2) ≤ 36`):** Eliminating boundary TV error on `(u_2, u_3)` slices / 10-SYT Jucys–Murphy blocks, combining the 2-anchor square-parity chain (`β*(2k+2) ≥ k/(11k+4) → 1/11`) with general integer odd-sum Fejér windows (`κ_all(4, 2) ≤ 33`), and pairing `8` odd `F_2`-cohomology cycles (`W_c = 13..51`) with odd-sum windows inside Lean 4 (`κ_sym(4, 2) ≤ 17`, zero SAT) closes `HJ(4, 2) ≤ 67`, `κ_all(4, 2) ≤ 33`, `κ_sym(4, 2) ≤ 17`, `HJ_sym(4, 2) ≤ 36`, and Wave-7 `HJ_sym^[20] ≤ 192`.
   <p align="center"><img src="illustrations/02_simplex_reweighted_hj42_276.svg" width="840" alt="Simplex-reweighted 3D collapse"></p>
3. **Frame Valid-Pair Disjointness & Slice Potts SDPs (`HJ(3, 3) ≤ 571`, `HJ(3, r) < r^{2^r}`, `HJ_sym^±(3, 3) ≤ 144`):** Balanced-pair frame counting gives `HJ(3, 3) ≤ 571` and `(1 + r⁻²) Π_r < r^{2^r}`, while 2WL BDRUP rainbow gadgets + zero-TV slice Potts SDPs tighten `HJ_sym^±(3, 3) ≤ 144` and `κ_sym^±(3, 3) ≤ 58` (plus `CaDiCaL`-assisted `HJ_sym ≤ 229`, `κ ≤ 132`).
   <p align="center"><img src="illustrations/03_frame_and_sunflower_hj33_571.svg" width="840" alt="Frame valid-pair disjointness for HJ(3, r)"></p>
4. **Subgroup `m`-Fold Cyclic Zippers (`m ∣ r`):** CRT lifts on $\mathbb{F}_p \times \mathbb{Z}_m$ satisfying Conditions `(Z)` and `(G)` with $p$-adic valuation palettes yield `23` record zippers (`HJ(4, 9) ≥ 22,468`).
   <p align="center"><img src="illustrations/04_subgroup_mfold_cyclic_zipper.svg" width="840" alt="Subgroup m-fold cyclic zippers"></p>
5. **Decoupled Simplex Blow-Ups, Prime-Power Shells & CRT Axial Wedges:** Coordinatewise floor maps $\pi_q : T_n^{(t)} \to T_{\lfloor n/q \rfloor}^{(t)}$ paired with `387` PR, Kneser, RRPal, shell, and CRT-wedge blocks upgrade `106/160` matrix entries up to `HJ(22, 9) ≥ 6.2874 × 10³⁵`.
   <p align="center"><img src="illustrations/05_decoupled_simplex_blowup.svg" width="840" alt="Decoupled simplex blow-ups"></p>

Full derivations are detailed in [`docs/METHODS_AND_ALGORITHMS.md`](docs/METHODS_AND_ALGORITHMS.md).

---

## Repository Layout & Index

```text
hj-vdw-reproducibility/
├── README.md, AGENTS.md, CONTRIBUTING.md, LICENSE, CITATION.cff, .zenodo.json, .gitattributes
├── .github/workflows/verify.yml          # CI: Lean build + CollectAxioms + stdlib + zero-float auditors
├── lean/                                 # Lean 4.35.0 formalization (38 Tier-1 modules + 1 Tier-2 module)
├── certificates/                         # 274 SHA-256-indexed files (manifest.json, 770.9 MB)
├── code/                                 # Master verifiers, zero-float auditors, C99 2WL BDRUP & search code
├── src/                                  # Backward-compatible arXiv:2611.22205 entrypoints (src/verify_all.py)
├── docs/                                 # BLUEPRINT.md, RESULTS_AND_TABLES.md, MILESTONES.md, PROTOCOL, METHODS
└── illustrations/                        # 6 standalone vector SVG architecture figures
```

<details>
<summary>Lean 4.35.0 module index (38 Tier-1 pure-kernel modules + 1 Tier-2 module)</summary>

| Module | Selected Theorems | Role & Scope Boundary |
| :--- | :--- | :--- |
| [`HJBounds/Basic.lean`](lean/HJBounds/Basic.lean) | `lavrov_exact_identity`, `simplex_lift`, `oneWeight_lift` | Combinatorial lines, 4-point identity, simplex & one-weight lifts |
| [`HJBounds/LavrovParity.lean`](lean/HJBounds/LavrovParity.lean) | `card_perm4`, `lavrovDegree_even`, `lavrov_at_most_14_odd` | Parity theorem across all 24 permutations in `S₄` (`[4]⁴`) |
| [`HJBounds/SOSQuartic.lean`](lean/HJBounds/SOSQuartic.lean) | `q0_nonneg`, `q0_ge_neg`, `q1_nonneg`, `q1_ge_neg` | Homogenized integer SOS proofs for `Q₀` and `Q₁` |
| [`HJBounds/SpectralBridge.lean`](lean/HJBounds/SpectralBridge.lean) | `gershgorin_quad_bound`, `cholesky_gershgorin_psd`, `hj42_contradiction_bridge` | Cholesky + Gershgorin residual PSD lower bound & contradiction bridge |
| [`HJBounds/SimplexReweight.lean`](lean/HJBounds/SimplexReweight.lean) | `simplex4_orthogonal_decomp`, `tv_bounded_range`, `simplex_reweight_master_bridge` | 3D orthogonal decomposition, `1/6` TV bound, master bridge |
| [`HJBounds/SymmetricT2Parity.lean`](lean/HJBounds/SymmetricT2Parity.lean) | `T2_four_mono_pair_ceiling`, `cert_K20_exact_n16499`, `cert_K60_exact_n1266` | `T₂⁽⁴⁾` parity (`7/15`), **unconditional Lean `κ_sym(4,2) ≤ 19` & `HJ_sym(4,2) ≤ 1,266`** |
| [`HJBounds/ExactFejerKappaAll.lean`](lean/HJBounds/ExactFejerKappaAll.lean) | `cert_fejer_K46_n128335`, `cert_fejer_K90_n10688` | **Unconditional Lean `κ_all(4,2) ≤ 45` & `HJ(4,2) ≤ 10,688`** |
| [`HJBounds/HarmonicGapFrame.lean`](lean/HJBounds/HarmonicGapFrame.lean) | `harmonic_second_moment_bound`, `cert_HJ33_bracket_K465_le_92988`..`K554`, `cert_kappa_all_3_4..5` | Spaced-set ceiling, 2nd-moment envelope, Part 5C `K=465..554`, `κ_all(3, 3..5)` arithmetic |
| [`HJBounds/EquivariantAlgebra.lean`](lean/HJBounds/EquivariantAlgebra.lean) | `no_transposition_flip`, `no_double_transposition_flip_even`, `t14_no_C2d_flip` | Fixed-cell parity obstructions on `Tₙ⁽⁴⁾` |
| [`HJBounds/Witnesses.lean`](lean/HJBounds/Witnesses.lean) | `hj42_ge_14_oneweight`, `hj42_c4flip_ge_14`, `hj33_sym_ge_22` | Pure-kernel `decide` checks for `T₁₃⁽⁴⁾` (`C₄`-flip + one-weight) & `T₂₁⁽³⁾` |
| [`HJBounds/HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean) | `top_block_pigeonhole`, `hj32_level_bound`..`hj36_level_bound` | Balanced-pair frame recurrence arithmetic (`r = 2..6`) |
| [`HJBounds/RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean) | `radix_encoding_injective`, `simplex_quotient_step`, `radic_torus_bracket_hj_infinite`, `hj_sym_bracket4_3_2_unsat` | Radix injectivity, `π_q`, CRT zipper congruences, `HJ^[r^(t-1)-1](t,r) = ∞`, `κ_sym(3,2) = 3` |
| [`HJBounds/NOFCommunication.lean`](lean/HJBounds/NOFCommunication.lean) | `nof_cylinder_bijection_3`, `cylinder_no_lt_N_iff_up_free` | Cylinder intersection / two-sided corner bijection for NOF `Exactly-N_3` |
| [`HJBounds/PottsAndNormalizer.lean`](lean/HJBounds/PottsAndNormalizer.lean) | `pottsCornerSum_dichotomy`, `potts_2d_psd_gram`, `finSum_le`, `d4_conjugacy` | Rationalized `120°` Potts corner dichotomy, 2D Gram PSD, `D₄` normalizer |
| [`HJBounds/TwoSidedBlowUp.lean`](lean/HJBounds/TwoSidedBlowUp.lean) | `pi3_maps_upCorner`, `pi3_maps_downCorner`, `lagrangian_dual_tv_bound` | Two-sided asymmetric simplex quotient projection & Lagrangian dual TV weak duality |
| [`HJBounds/CyclicArcBlowUp.lean`](lean/HJBounds/CyclicArcBlowUp.lean) | `arc_shift_injective`, `cyclicArc_iff_not_coArc`, `universal_zero_coarc_lemma` | Cyclic-arc Kneser co-arc duality & universal zero-slot / multiplier blow-up transfer |
| [`HJBounds/OffDiagonalHJ.lean`](lean/HJBounds/OffDiagonalHJ.lean) | `offdiag_simplex_lift`, `HJ4_3322_Lower`, `offdiag_42_sym_bracket3_unsat` | Contiguous/ordered off-diagonal lifts (`HJ_off(10,2)≥8`, `(3,3,2,2)≥12`, `(4,2)` collapse refutation) |
| [`HJBounds/CollapseAndBracketTheory.lean`](lean/HJBounds/CollapseAndBracketTheory.lean) | `collapse_implies_symmetric_hj_lower`, `torus_quotient_two_sided_3`, `cert_kappa_sym_3_3_le_141` | Collapse symmetrization (`Theorem 2`), NOF torus lift, baseline multi-scale Potts SOS |
| [`HJBounds/HypergraphRamseyAndSlicePotts.lean`](lean/HJBounds/HypergraphRamseyAndSlicePotts.lean) | `hypergraph_ramsey`, `kappa_all_eq_kappa_sym_t3_iff`, `cert_kappa_sym_3_3_le_137`, `cert_HJsym33_K138..300` | Unconditional `κ_all(3,r) = κ_sym(3,r)`, `κ_all(3,2) = 3`, `κ_all(3,3) ≤ 137`, `^[138..300]` |
| [`HJBounds/BoundaryAndDichotomyTheorems.lean`](lean/HJBounds/BoundaryAndDichotomyTheorems.lean) | `collapse_lonely_vertex_bound`, `pebble_quotient_pos`, `antipode_preserves_slice` | Lonely-vertex collapse bound, pebble quotient, shell escape & antipode |
| [`HJBounds/KummerAndParityTheorems.lean`](lean/HJBounds/KummerAndParityTheorems.lean) | `odd_parity_rank1_cut_sound`, `hasse_rabung_42_prime_le_13`, `twosided_corner_free_imp_upward_corner_free` | Odd-`ℓ₁` cut soundness, Hasse–Weil Kummer prime ceilings, `HJ_sym^± ≤ HJ_sym` |
| [`HJBounds/BreakthroughsFormal.lean`](lean/HJBounds/BreakthroughsFormal.lean) | `twoOrbitQuotient_condR_iff`, `checkPowerResidueAllZ0`, `shelah_base_t_minus_1_step` | 2-orbit quotient equivalence, bit-packed PR check, `S₃` Venn case, Shelah step |
| [`HJBounds/ChainParityTheorem.lean`](lean/HJBounds/ChainParityTheorem.lean) | `chain_parity_master_Q_bound`, `odd_parity_1d_chain_bound` | Elementary 2-anchor square-parity chain (`β*(2k+2) ≥ k/(11k+4) → 1/11`) |
| [`HJBounds/ZetaAndPrimePowerShells.lean`](lean/HJBounds/ZetaAndPrimePowerShells.lean) | `shell_lift_polychromatic`, `crt_wedge_arm_nonmono`, `punctured_origin_lower` | Prime-power shells (`Z_{M^k}`), CRT axial wedges, origin-punctured bounds |
| [`HJBounds/HJ42ExactAttack.lean`](lean/HJBounds/HJ42ExactAttack.lean) | `cube_tree_unsat_sound`, `c2d_zero_aux_symmetry_breaking`, `t2_balanced_corners_odd_parity` | `CubeTree` UNSAT soundness, zero-aux `S₄ × ℤ₂` symmetry breaking, `B₁'` parity |
| [`HJBounds/Round10Breakthroughs.lean`](lean/HJBounds/Round10Breakthroughs.lean) | `line_pair_spin_excess`, `bracket_tail_total_ineq`, `t2_star_excess_identity`, `ker_f2_syzygy_ev_parity` | Structural & parity bridges supporting Wave-7 tail brackets (`K=64..60`) and `T_2^(4)` star-excess / `F_2` syzygy parities |
| `Asymptotic{DHJFocusing, SubspaceFocusing, HalfSpaceCylinder, TorusLift, ExplicitRankin, SharpnessAndModular}.lean` | `dhj_implies_hj_upper`, `subspace_dhj_implies_hj_upper`, `halfspace_cylinder_ramsey`, `torus_to_bracket_free`, `rankin_coloring_ap_free`, `rankin_radix_sharpness`, `z2_2copy_corner_free_level_sets` | Six pure-kernel asymptotic modules: finite DHJ/subspace focusing, JLLOS `600^r`, non-coprime torus lifts, explicit Rankin, radix sharpness & `W₁₁` level sets |
| [`HJBounds/HJ42ForcingRules.lean`](lean/HJBounds/HJ42ForcingRules.lean) | `line_free_iff_degree4_ideal`, `odd_f2_cohomology_rule_f2Sound`, `atomic_K5_catalyst_strictly_non_parity` | 3-layer forcing-rule algebra (`F2Sound ⇒ Sound`), odd `F₂` cohomology & `K₅` catalyst |
| [`HJBounds/HJ42StructureAndRankTheorems.lean`](lean/HJBounds/HJ42StructureAndRankTheorems.lean) | `mirsky_poset_rank_collapse`, `universal_2spin_irreflexive_ceiling_1_9`, `t10_simplex_f2_all_t2_amo_witness` | Poset height collapse (`1/9` ceiling), polynomial syzygies, `286`-bit `T₁₀⁽⁴⁾` Layer-3 `F₂` witness |
| [`HJBounds/HJ42ZeroSatKappaSym17.lean`](lean/HJBounds/HJ42ZeroSatKappaSym17.lean) | `kappa_sym_42_le_17_zero_sat`, `hj_sym_bracket_18_le_2033_zero_sat`..`20_le_284` | **Unconditional Zero-SAT Lean `κ_sym(4, 2) ≤ 17` & `HJ_sym^[18..20](4, 2) ≤ 2,033 / 1,190 / 284`** |
| [`HJBounds/HJGeneralForcingAndAnalogues.lean`](lean/HJBounds/HJGeneralForcingAndAnalogues.lean) | `simplex4_f2_kernel_characterization_all_N`, `pure_odd_scale_dyadic_catalyst_T8_strictly_non_parity`, `chj_sym_33_gt_7_witness` | `T_N⁽⁴⁾` `3N` matching kernel, `AG(3,2)` gap, dyadic `T₈` catalyst, `CHJ_sym(3, 3) > 7` |
| [`HJBounds/HJDeepForcingFronts.lean`](lean/HJBounds/HJDeepForcingFronts.lean) | `cube4_f2_kernel_characterization_all_d`, `t6_mod5_catalyst_strictly_non_parity`, `frobenius_cayley_hamilton_6_all_s_f2Sound`, `potts3_simplex_rainbow_upper_bound` | `[4]^d` `3·2^d-d-2` matching basis, `T₂` collapse, mod-5 `T₆`/`[4]⁶` catalyst, `FC_{6,s}`, mod-3 Potts SOS |
| [`HJBounds/ForcingGrammarTheorems.lean`](lean/HJBounds/ForcingGrammarTheorems.lean) | `line_free_balance_duality`, `f2_syzygy_annihilator_line_sum_zero`, `zero_weight_catalyst_forcing` | Core degree-4 Boolean ideal, `F₂` syzygy annihilator & zero-weight catalyst theorems |
| [`HJBounds/AlgebraicCertificates.lean`](lean/HJBounds/AlgebraicCertificates.lean) | `thm_HJ_4_5_ge_1556` .. `thm_poly_block_18_9_19` (`79` decls) | **Tier 2 (`native_decide`):** `23` `m`-fold zippers, negative control, `55` PR blocks |

</details>

---

## Publications, Companion Repositories & Citation

- **Upper bounds (`arXiv:2612.00469`):** Y. Mouhib, *Upper bounds and bracket ceilings for Hales–Jewett numbers* ([arXiv:2612.00469](https://arxiv.org/abs/2612.00469), `v1` certificates + `v2.7–v3.0` tightenings archived here).
- **Lower bounds (`arXiv:2611.22205`, `arXiv:2606.22155v2`, & forthcoming blow-up/zipper preprint):** [arXiv:2611.22205](https://arxiv.org/abs/2611.22205) (`src/verify_all.py`, `certificates/algebraic.json`), [arXiv:2606.22155](https://arxiv.org/abs/2606.22155) ([`ysmouhib/hj-certificates`](https://github.com/ysmouhib/hj-certificates), Zenodo [`10.5281/zenodo.21537624`](https://doi.org/10.5281/zenodo.21537624)). We also thank **A. LaVerdi** ([`alexanderlvdi/new-records-2026-11`](https://github.com/alexanderlvdi/new-records-2026-11)) for 10 contributed Rabung certificates up to `HJ(18, 2) ≥ 23,646,674`.
- **Companion archives:** [`hales-jewett-explorer`](https://github.com/ysmouhib/hales-jewett-explorer) ([live site](https://ysmouhib.github.io/hales-jewett-explorer/), [`datasets.html`](https://ysmouhib.github.io/hales-jewett-explorer/datasets.html)), [`ramsey-vdw-upper-bounds`](https://github.com/ysmouhib/ramsey-vdw-upper-bounds), [`vdw-exact-research`](https://github.com/ysmouhib/vdw-exact-research), [`ramsey-bounds-repo`](https://github.com/ysmouhib/ramsey-bounds-repo), [`poly-vdw-upper-bounds`](https://github.com/ysmouhib/poly-vdw-upper-bounds), [`graham-rothschild-ramsey-bridge`](https://github.com/ysmouhib/graham-rothschild-ramsey-bridge).

Released under the [MIT License](LICENSE). Zenodo Concept DOI: [`10.5281/zenodo.24297573`](https://doi.org/10.5281/zenodo.24297573).

```bibtex
@misc{Mouhib2026Reproducibility,
  author       = {Younes Mouhib},
  title        = {Hales--Jewett numbers: certificates, verifiers and Lean~4 proofs (v3.0.0)},
  year         = {2026},
  publisher    = {GitHub / Zenodo},
  doi          = {10.5281/zenodo.24297573},
  howpublished = {\url{https://github.com/ysmouhib/hj-vdw-reproducibility}},
  note         = {Companion to arXiv:2612.00469, arXiv:2611.22205, arXiv:2606.22155, and forthcoming lower-bounds preprint}
}
@misc{Mouhib2026UpperBounds,
  author       = {Younes Mouhib},
  title        = {Upper bounds and bracket ceilings for {H}ales--{J}ewett numbers: $\mathrm{HJ}(4,2)\le 134$, $\mathrm{HJ}_{\mathrm{sym}}(4,2)\le 48$, and $\mathrm{HJ}(3,r)<r^{2^r}$},
  year         = {2026},
  eprint       = {2612.00469},
  archivePrefix= {arXiv},
  primaryClass = {math.CO},
  doi          = {10.48550/arXiv.2612.00469}
}
```
