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

Flagship verification archive (**274** SHA-256-pinned files, `770.9 MB`), standalone zero-float Python `int`/`Fraction` auditors, 2-Watched-Literal DRUP/BDRUP proof replays, and a **38-module pure-kernel Lean 4.35.0 formalization** (`HJBounds`, `986` source theorems / `2,413` `.thmInfo` declarations) for upper bounds, lower bounds, bracket ceilings, forcing grammars, off-diagonal separations, and asymptotics on Hales–Jewett and related Ramsey numbers.

Explore interactive 3D visualizations in the [Hales–Jewett Explorer](https://ysmouhib.github.io/hales-jewett-explorer/) or browse all seven linked repositories in the [Datasets & Certificates Directory](https://ysmouhib.github.io/hales-jewett-explorer/datasets.html). Detailed theorem-to-certificate dependency maps, full numerical matrices, and superseded intermediate milestones live in [`docs/BLUEPRINT.md`](docs/BLUEPRINT.md), [`docs/RESULTS_AND_TABLES.md`](docs/RESULTS_AND_TABLES.md), and [`docs/MILESTONES.md`](docs/MILESTONES.md).

<p align="center">
  <img src="illustrations/00_overview.svg" width="960" alt="Hales-Jewett v3.0.0 repository architecture and 5-tier verification overview">
</p>

---

## 1. At a Glance: `v3.0.0` Headline Bounds

| Quantity / Regime | Literature or `arXiv v1` Baseline | **`v3.0.0` Active Frontier** | Core Mechanism | Trust Tier |
| :--- | :--- | :--- | :--- | :---: |
| **`HJ(4, 2)`** (4-letter, 2-colour) | `< 10¹¹` (Lavrov); `≤ 134` (`2612.00469v1`) | **`14 ≤ HJ(4, 2) ≤ 67`** (`^[60] ≤ 69`) | 2-anchor square-parity chain (`1/11`) + odd-parity push | **Tier 1 + 3** |
| **`κ_all(4, 2)`** (unrestricted ceiling) | `≤ 45` (`v1` Lean); `≤ 34` (`v2.18`) | **`κ_all(4, 2) ≤ 33`** (`^[34] ≤ 4,452`) | Integer odd-sum Fejér windows + variable-step chain SOS | **Tier 1 + 3** |
| **`HJ_sym(4, 2)`** (symmetric / 1-weight) | `≤ 48` (`2612.00469v1`) | **`14 ≤ HJ_sym(4, 2) ≤ 36`** (`^[20] ≤ 192`) | 3D `S₄`-block 10-SYT Jucys–Murphy odd-parity Cholesky | **Tier 1 + 3** |
| **`κ_sym(4, 2)`** & **`CHJ_sym(3, 3)`** | `≤ 19` (`v1` Lean); `≤ 18` (`v2.18` SAT) | **`κ_sym(4, 2) ≤ 17`** · **`CHJ_sym(3, 3) = 8`** | 15 odd `𝔽₂`-cohomology cycles (zero SAT) & BDT exhaustion | **Tier 1 / 3** |
| **`HJ(3, 3)`** & **`HJ(3, r)`** (`r ≥ 4`) | `3³⁶ + 732` (`r = 3`, Conlon scheme) | **`22 ≤ HJ(3, 3) ≤ 571`** · **`< r^(2^r)`** | Balanced-pair frame disjointness (`446 + 85 + 40 = 571`) | **Tier 1 + 3** |
| **`HJ_sym^±(3, 3)`** & **`κ_sym^±(3, 3)`** | `≤ 460` (`v2.13`) | **`18 ≤ HJ_sym^±(3, 3) ≤ 144`** · **`≤ 58`** | Two-sided 84-bit zero-TV slice Potts SDP + 6 BDRUP shards | **Tier 1 + 3** |
| **`HJ_sym(3, 3)`** & **`κ_all(3, 3)`** | `≤ 159` (`v1`); `κ_all = κ_sym` new | **`≤ 332` / `135`** (T3) · **`≤ 229` / `132`** (T4) | Hypergraph Ramsey + multi-scale Potts SOS (`≤ 137` in T1 Lean) | **Tier 1 / 3 / 4** |
| **Algebraic Lower-Bound Cascade** | `HJ(18, 2) ≥ 23.65M` (LaVerdi / Kim) | **`HJ(22, 2) ≥ 173.21B`** · **`(22, 9) ≥ 6.29×10³⁵`** | `387`-block prime-power shell, blow-up & CRT wedge (`160` cells) | **Tier 1 + 2 + 3** |
| **Off-Diagonal & Modular Bounds** | CFR Open Question D (`2607.18111`) | **`HJ_off(10, 2) ≥ 8 > 7 = G(10, 2)`** | `T_7^(10)` lift, Farkas `HJ_off(8,2) ≤ 8`, König `12 < 13`, `W_148` | **Tier 1 + 3** |

> [!NOTE]
> **Notation Conventions:** `HJ(t, r)` is the diagonal Hales–Jewett number on `[t]^n` with `r` colours, `HJ_sym(t, r) = HJ_ow(t, r)` its coordinate-symmetric / per-dimension one-weight quotient on `T_n^(t)`, `HJ_sym^±(t, r)` the two-sided corner-free threshold, and superscript `[K]` restricts active-coordinate multiplicity (`1 ≤ |γ| ≤ K`). Among bracket ceilings, `κ_all(t, r) = sup{K : HJ^[K](t, r) = ∞}`, `κ_sym(t, r) = sup{K : HJ_sym^[K](t, r) = ∞}`, and `κ_ow(t, r)` (`κ_{ow}^{\mathrm{fix}}(t, r)`) is the **fixed-weight** one-weight ceiling (`κ_ow ≤ κ_sym ≤ κ_all`). Off-diagonal contiguous-line numbers on `[max_i t_i]^n` are written `HJ_off(t_1, …, t_r)` and `HJ_{sym,off}(t_1, …, t_r)`. Van der Waerden numbers use colours-first `W(r, k)`.

---

## 2. Quickstart

Use a shallow clone to fetch only the active `v3.0.0` tree without historical git packfiles:

```bash
git clone --depth 1 https://github.com/ysmouhib/hj-vdw-reproducibility.git
cd hj-vdw-reproducibility

# 1. SHA-256 manifest check (274 files) & backward-compatible stdlib/lower-bound verifiers
python src/verify_all.py
python code/verify_all.py --skip-lean --skip-upper

# 2. Pure-kernel Lean 4.35.0 build (38 Tier-1 modules) + dynamic Lean.collectAxioms audit
python code/audit_lean_axioms.py

# 3. Standalone v3.0.0 zero-float exact auditors
python code/independent_audit_hj42_chain_n67.py
python code/verify_kappa_all_42_le_33_standalone.py
python code/verify_forcing_grammar_all.py
python code/independent_audit_hjsym42_oddparity3d.py
python code/verify_shells_wedges_and_asymptotics.py
python code/verify_asymptotics_exact.py
```

The complete per-certificate command list and CI pipeline are documented in [`docs/VERIFICATION_AND_AUDIT_PROTOCOL.md`](docs/VERIFICATION_AND_AUDIT_PROTOCOL.md) and [`.github/workflows/verify.yml`](.github/workflows/verify.yml).

---

## 3. Verification Tiers & Trust Architecture

Every bound in the archive is tagged by the exact verification mechanism closing its proof end-to-end:

| Tier | Trust Mechanism | Scope & Key Verified Results | Primary Auditor |
| :---: | :--- | :--- | :--- |
| **Tier 1** | **Pure Lean 4.35.0 Kernel** (`38` `Init`-only modules, `986` source thms / `2,413` `.thmInfo` decls, `0 sorry`, `0 native_decide`) | **End-to-end in Lean:** Zero-SAT `κ_sym(4,2) ≤ 17` (`HJ_sym^[18..20] ≤ 2,033/1,190/284`), `HJ(4,2) ≤ 10,688`, `κ_all(4,2) ≤ 45`, `HJ_sym(4,2) ≤ 1,266`, `κ_all(3,r) = κ_sym(3,r)`, `κ_all(3,3) ≤ 137`, `HJ^[r^(t-1)-1](t,r) = ∞`, `κ_all(3,2) = 3`, `CHJ_sym(3,3) > 7`, 3-layer forcing grammar, two-sided/cyclic-arc/shell/CRT lifts, `HJ(4,2) ≥ 14`, `HJ(3,3) ≥ 22`, `HJ_off(10,2) ≥ 8`, `6` asymptotic modules | [`code/audit_lean_axioms.py`](code/audit_lean_axioms.py) (`Lean.collectAxioms`) |
| **Tier 2** | **Isolated Lean `native_decide`** (`AlgebraicCertificates.lean`, `79` decls) | `23` `m`-fold cyclic zippers (`m ∣ r`), negative control, and `55` power-residue polychromatic blocks (`h = 3..9`), independently cross-checked in Python and C | `lake build HJBounds.AlgebraicCertificates` |
| **Tier 3** | **Zero-Float `int` / `Fraction` Auditors & Archived 2WL DRUP/BDRUP** | `HJ(4,2) ≤ 67` (`^[64..62] ≤ 68`, `^[60] ≤ 69`), `κ_all(4,2) ≤ 33`, `HJ_sym(4,2) ≤ 36` (`^[20] ≤ 192`), `CHJ_sym(3,3) = 8`, `Φ*([4]⁴) = 1/15`, `Φ*_S5([4]⁵) = 1/5`, `HJ_sym^±(3,3) ≤ 144`, `κ_sym^±(3,3) ≤ 58`, `τ_max(4,2) ≤ 16`, `τ_max(3,3) ≤ 40`, `κ_all(3,4..5)`, `W_148 ⊆ ℤ_4^4`, `160`-cell cascade (`387` blocks), `22` off-diagonal & `37` extinction DRUP/BDRUPs | [`code/verify_all.py`](code/verify_all.py) & standalone `code/*.py` |
| **Tier 4** | **Exact `Fraction` Duals + Unarchived `CaDiCaL` SAT Case Splits** | `HJ_sym(3,3) ≤ 229` (`n = 229, 241`) and `κ_all(3,3) ≤ 132` (`^[133..135]`) via [`PUSH8_ALL_PROVED_GADGETS.json`](certificates/hj3r_upper/PUSH8_ALL_PROVED_GADGETS.json) (`389/389` `CaDiCaL 1.9.5` 7-Venn leaves); hybrid `T_6` `HJ_sym^[18](4,2) ≤ 1,626`; `[4]^14` `50/50` DP & `689`-cube `Wreath_C4_0001` UNSATs | `independent_audit_hjsym33_nested_and_kappa132.py` |
| **Tier 5** | **Offline Proof-Campaign Digest Ledgers** | Multi-GB raw proof logs omitted from git; SHA-256 ledgers and canonical tuple checks archived for `530/530` `T_14^(4)` one-weight `3 ≤ D ≤ 20` (`16.84B` C++17 LRAT steps) and `T_14^(4)` `C_4`-flip (`64` cubes) / `T_13^(4)` `V_4`-flip (`16` cubes) | `independent_audit_round10_hj42.py` |

**Scope & Archive Notes:**
- *Lean structural bridges paired with exact external completions:* [`ChainParityTheorem.lean`](lean/HJBounds/ChainParityTheorem.lean) formalizes the 2-anchor chain `β*(2k+2) ≥ k/(11k+4) → 1/11` (paired with exact Python rational completion for `HJ(4,2) ≤ 67`), while [`HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean) and [`HarmonicGapFrame.lean`](lean/HJBounds/HarmonicGapFrame.lean) verify frame and `K = 465..554` recurrence arithmetic (paired with the paper's frame-forcing reduction for `HJ(3,3) ≤ 571` and `HJ(3,r) < r^{2^r}`).
- *Partial sub-gadget DRUP archive (`v28`):* One-sided `HJ_sym(3,3) ≤ 332` (`^[225] ≤ 366`) and BDRUP-backed `κ_all(3,3) ≤ 135` (`^[136] ≤ 494,286`, `^[137] ≤ 32,813`) replay `T10_s7_ge4`, `T10_s6_p_ge3`, and `2/5` archived sub-gadgets in [`pruned_rainbow_gadgets_v28_drup.json`](certificates/sat_unsat/pruned_rainbow_gadgets_v28_drup.json); the three multi-hundred-MB traces (`T9_s6_p`, `T9_s7_p`, `T11_s6_p`) exceed GitHub file-size limits and store `drup_sha256` digests only.

---

## 4. Detailed Results by Mathematical Domain

### 4.1 Four-Letter Binary Hierarchy (`t = 4, r = 2`) & Boolean Forcing Grammar

| Target | Active `v3.0.0` Bound | Tier | Primary Certificate & Verifier | Lean 4 Formalization |
| :--- | :--- | :---: | :--- | :--- |
| **`HJ(4, 2)`** & Wave-7 tails | **`≤ 67`** (`^[64..62] ≤ 68`, `^[60] ≤ 69`) | **1 + 3** | [`CERT_HJ42_CHAIN_1OVER11_n67.json`](certificates/hj42_upper/CERT_HJ42_CHAIN_1OVER11_n67.json) (`independent_audit_hj42_chain_n67.py`) | [`ChainParityTheorem.lean`](lean/HJBounds/ChainParityTheorem.lean), [`Round10Breakthroughs.lean`](lean/HJBounds/Round10Breakthroughs.lean) |
| **`κ_all(4, 2)`** & finite curve | **`≤ 33`** (`^[34] ≤ 4,452`, `^[35] ≤ 1,984`, `^[52] ≤ 298`) | **1 + 3** | [`CERT_KAPPA_ALL_42_LE_33_CHAIN_ODDFEJER.json`](certificates/hj42_upper/CERT_KAPPA_ALL_42_LE_33_CHAIN_ODDFEJER.json) (`verify_kappa_all_42_le_33_standalone.py`) | [`ChainParityTheorem.lean`](lean/HJBounds/ChainParityTheorem.lean); unconditional Lean `≤ 45` ([`ExactFejerKappaAll.lean`](lean/HJBounds/ExactFejerKappaAll.lean)) |
| **`HJ_sym(4, 2)`** & brackets | **`≤ 36`** (`^[35] ≤ 36`, `^[30] ≤ 37`, `^[25] ≤ 44`, `^[22] ≤ 58`, `^[20] ≤ 192`) | **1 + 3** | [`CERT_HJsym42_3D_ODDPARITY_n36.json`](certificates/hj42_upper/CERT_HJsym42_3D_ODDPARITY_n36.json), [`BW20_DP_K20_n192.json`](certificates/hj42_upper/CERT_HJsym42_BW20_DP_K20_n192.json) | `odd_parity_rank1_cut_sound`; unconditional Lean `≤ 1,266` ([`SymmetricT2Parity.lean`](lean/HJBounds/SymmetricT2Parity.lean)) |
| **`κ_sym(4, 2)`** (Zero-SAT & Hybrid) | **`≤ 17`** (Zero-SAT `^[18..20] ≤ 2,033/1,190/284`; hybrid `1,626/1,187/284`) | **1** (`Zero-SAT`) / **3–4** | [`CERT_ZERO_SAT_F2_COHOMOLOGY_KAPPA_SYM_42_LE_17.json`](certificates/forcing_grammar/CERT_ZERO_SAT_F2_COHOMOLOGY_KAPPA_SYM_42_LE_17.json) (`verify_forcing_grammar_all.py`) | `kappa_sym_42_le_17_zero_sat` ([`HJ42ZeroSatKappaSym17.lean`](lean/HJBounds/HJ42ZeroSatKappaSym17.lean)) |
| **`[4]^d` `𝔽₂` Rank & Cube `Φ*`** | `rk_{F₂}([4]^d) = 4^d−3·2^d+d+2`, **`Φ*([4]⁴) = 1/15`**, **`Φ*_S5([4]⁵) = 1/5`** | **1 + 3** | [`CERT_F2_PARITY_BARRIER_4D_EXACT.json`](certificates/hj42_upper/CERT_F2_PARITY_BARRIER_4D_EXACT.json), [`CERT_DEEP_FORCING_FRONTS.json`](certificates/forcing_grammar/CERT_DEEP_FORCING_FRONTS.json) | [`HJDeepForcingFronts.lean`](lean/HJBounds/HJDeepForcingFronts.lean), [`LavrovParity.lean`](lean/HJBounds/LavrovParity.lean) |
| **3-Layer Catalysts & `τ_max(4, 2)`** | `K₅` / dyadic `T₈` (`18`-corner) / mod-5 `T₆` / `FC_{6,s}` · **`τ_max(4, 2) ∈ [13, 16]`** | **1 + 3** | [`CERT_CHJ_SYM_33_EQ_8_AND_DYADIC_T8.json`](certificates/forcing_grammar/CERT_CHJ_SYM_33_EQ_8_AND_DYADIC_T8.json), [`tau_max_42_le_16`](certificates/hj42_upper/CERT_tau_max_42_le_16_ZERO_FLOAT.json) | [`HJ42ForcingRules.lean`](lean/HJBounds/HJ42ForcingRules.lean), [`ForcingGrammarTheorems.lean`](lean/HJBounds/ForcingGrammarTheorems.lean) |
| **`T_13^(4)` SAT & `T_14^(4)` Ledgers** | **`HJ(4, 2) ≥ 14`** (`C₄`-flip & 1-weight) · `530/530` `T_14` `D ≤ 20` UNSAT | **1** (`≥ 14`) / **5** | [`CERT_T14_ONEWEIGHT_D14_TO_20_LRAT.json`](certificates/sat_unsat/CERT_T14_ONEWEIGHT_D14_TO_20_LRAT.json), [`T14_C4flip_64cubes_unsat.json`](certificates/sat_unsat/T14_C4flip_64cubes_unsat.json) | `hj42_ge_14_oneweight`, `hj42_c4flip_ge_14` ([`Witnesses.lean`](lean/HJBounds/Witnesses.lean)) |

### 4.2 Three-Letter Multicolor Hierarchy (`t = 3, r ≥ 3`)

| Target | Active `v3.0.0` Bound | Tier | Primary Certificate & Verifier | Lean 4 Formalization |
| :--- | :--- | :---: | :--- | :--- |
| **`HJ(3, 3..6)` & `HJ(3, r)`** | **`571`**, **`21,985,372`**, **`3.240 × 10¹⁸`**, **`2.579 × 10⁴³`**, **`< r^(2^r)`** (`r ≥ 4`) | **1 + 3** | [`frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json), [`harmonic_gap_bracket_hj33.json`](certificates/hj3r_upper/harmonic_gap_bracket_hj33.json) | [`HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean), [`HarmonicGapFrame.lean`](lean/HJBounds/HarmonicGapFrame.lean) (`K=554`) |
| **`κ_all(3, 4)` & `κ_all(3, 5)`** | **`≤ 21,667,260`** · **`≤ 3,240,088,744,615,021,819`** (`M = 12` Faulhaber) | **1 + 3** | [`CERT_HJ3r_exact_conv_and_moments.json`](certificates/hj3r_upper/CERT_HJ3r_exact_conv_and_moments.json) (`verify_hj3r_exact_conv_and_moments.py`) | [`HarmonicGapFrame.lean`](lean/HJBounds/HarmonicGapFrame.lean) |
| **`HJ_sym^±(3, 3)` & `κ_sym^±(3, 3)`** | **`18 ≤ HJ_sym^±(3, 3) ≤ 144`** (`^[84] ≤ 162`, `^[72] ≤ 201`) · **`κ_sym^± ≤ 58`** | **1 + 3** | [`CERT_HJsym33_TWOSIDED_ZEROTV_n144.json`](certificates/hj3r_upper/CERT_HJsym33_TWOSIDED_ZEROTV_n144.json), `6` `.bdrup.xz` shards (`6.40M` steps) | `twosided_corner_free_imp_upward_corner_free`, `slice_sdp_potts_master_bridge` |
| **`HJ_sym(3, 3)`** (one-sided) | **`≤ 332`** (Direct SDP, `^[225] ≤ 366`) · **`≤ 229`** (`CaDiCaL` 7-Venn split) | **3 / 4** | [`ONESIDED_DIRECTSDP_n332.json`](certificates/hj3r_upper/CERT_HJsym33_ONESIDED_DIRECTSDP_n332.json), [`PUSH7_NESTED_n229.json`](certificates/hj3r_upper/CERT_HJsym33_PUSH7_NESTED_n229.json) | `slice_sdp_potts_master_bridge` (`2/5` `v28` sub-gadget archive note) |
| **`κ_all(3, 3) = κ_sym(3, 3)`** | **`≤ 137`** (Lean) · **`≤ 135`** (57-orbit BDRUP) · **`≤ 132`** (`CaDiCaL` 7-Venn) | **1 / 3 / 4** | [`PRUNED10_SOS_K136.json`](certificates/hj3r_upper/CERT_kappa33_PRUNED10_SOS_K136.json), [`KAPPA33_LE_132_PUSH8_1D_SOS.json`](certificates/hj3r_upper/CERT_KAPPA33_LE_132_PUSH8_1D_SOS.json) | `hypergraph_ramsey`, `kappa_all_eq_kappa_sym_t3_iff` ([`HypergraphRamseyAndSlicePotts.lean`](lean/HJBounds/HypergraphRamseyAndSlicePotts.lean)) |
| **`CHJ_sym(3, 3)` & `τ_max(3, 3)`** | **`CHJ_sym(3, 3) = 8`** (mono + rainbow) · **`τ_max(3, 3) ∈ [13, 40]`** | **1 + 3** | [`CERT_CHJ_SYM_33_EQ_8_AND_DYADIC_T8.json`](certificates/forcing_grammar/CERT_CHJ_SYM_33_EQ_8_AND_DYADIC_T8.json), [`tau_max_33_le_40`](certificates/hj3r_upper/CERT_tau_max_33_PUSH6_le_40_ZERO_FLOAT.json) | `chj_sym_33_gt_7_witness` ([`HJGeneralForcingAndAnalogues.lean`](lean/HJBounds/HJGeneralForcingAndAnalogues.lean)) |

### 4.3 Constructive Algebraic Cascade (`3 ≤ t ≤ 22, 2 ≤ r ≤ 9`) & Asymptotic Sets

| Construction Family | Representative `v3.0.0` Records | Tier | Certificate & Verifier | Lean 4 Formalization |
| :--- | :--- | :---: | :--- | :--- |
| **`23` Subgroup `m`-Fold Zippers (`m ∣ r`)** | `(4,5) ≥ 1,556`, `(4,6) ≥ 3,838`, `(4,7) ≥ 4,908`, `(4,8) ≥ 14,373`, **`(4,9) ≥ 22,468`**, `(5,7) ≥ 16,374` | **1 + 2 + 3** | [`mfold_zipper_certificates.json`](certificates/algebraic/mfold_zipper_certificates.json) (`verify_zipper_theorem.py`) | `crt_lift_mod_m` ([`RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean)), Tier-2 [`AlgebraicCertificates.lean`](lean/HJBounds/AlgebraicCertificates.lean) |
| **`33` 2-Orbit / Cyc Rabung & Kummer** | `(18,2) ≥ 23,646,674` (LaVerdi), `(20,2) ≥ 81,347,822`, `(22,2) ≥ 127,034,712` base; `P_Rab(4,2) ≤ 13` | **1 + 3** | [`algebraic.json`](certificates/algebraic.json), [`zeta_prime_power_and_wedge_certificates.json`](certificates/algebraic/zeta_prime_power_and_wedge_certificates.json) | [`BreakthroughsFormal.lean`](lean/HJBounds/BreakthroughsFormal.lean), [`KummerAndParityTheorems.lean`](lean/HJBounds/KummerAndParityTheorems.lean) |
| **`160`-Cell Shell & CRT Wedge Cascade** | `(6,7) ≥ 8,872,920`, `(10,2) ≥ 41,750`, `(11,2) ≥ 253,010`, **`(22,2) ≥ 173.21B`**, **`(22,9) ≥ 6.2874 × 10³⁵`** (`387` blocks) | **1 + 2 + 3** | [`zeta_prime_power_and_wedge_certificates.json`](certificates/algebraic/zeta_prime_power_and_wedge_certificates.json) (`verify_shells_wedges_and_asymptotics.py`) | [`ZetaAndPrimePowerShells.lean`](lean/HJBounds/ZetaAndPrimePowerShells.lean), [`TwoSidedBlowUp.lean`](lean/HJBounds/TwoSidedBlowUp.lean), [`CyclicArcBlowUp.lean`](lean/HJBounds/CyclicArcBlowUp.lean) |
| **Strict-Potential `W_148` & Asymptotics** | `|W_148| = 148` in `ℤ_4^4` (`37/64 > 9/16`, corner-free product fibers); DHJ/Subspace focusing, JLLOS `600^r`, Rankin | **1 + 3** | [`z4_corner_witness_148.json`](certificates/asymptotics/z4_corner_witness_148.json) (`verify_asymptotics_exact.py`) | `6` `Asymptotic*.lean` modules (`z2_2copy_corner_free_level_sets`) |
| **Simplex, Wave-4 NOF & Torus Witnesses** | `HJ(3, 4..7) ≥ 54, 86, 162, 174`, `HJ_sym^[14](3,3) ≥ 24`, `HJ_sym^±(3,4) ≥ 38`, `HJ_sym^±(4,3) ≥ 164`, `τ_max(3,5) ≥ 41` | **1 + 3** | [`HJ34_T53_rot.json`](certificates/simplex/HJ34_T53_rot.json)..[`HJ37_T173_rot.json`](certificates/simplex/HJ37_T173_rot.json), [`wave4_nof_torus_and_shelah.json`](certificates/nof/wave4_nof_torus_and_shelah.json) | `simplex_lift`, `nof_cylinder_bijection_3`, `radic_torus_bracket_hj_infinite` |

### 4.4 Off-Diagonal Separations (`HJ_off` & `HJ_{sym,off}`)

| Result / Law | Certified Threshold | Tier | Certificate & Verifier | Lean 4 Formalization |
| :--- | :--- | :---: | :--- | :--- |
| **CFR Open Question D Refutation** | **`HJ_off(10, 2) ≥ 8 > 7 = G(10, 2)`** (`(11,2) ≥ 9`, `(3,3,2,2) ≥ 12`, `(7,3) ≥ 15`) | **1 + 3** | [`offdiag_hj_k2_certificates.json`](certificates/off_diagonal/offdiag_hj_k2_certificates.json) (`verify_offdiag_hj.py`) | [`OffDiagonalHJ.lean`](lean/HJBounds/OffDiagonalHJ.lean) (`offdiag_simplex_lift`, `HJ4_3322_Lower`) |
| **Farkas `(8, 2)` & Exact `(4, 3)` / `(3, 3, 2)`** | **`HJ_off(8, 2) ≤ 8`** (`+4,440` excess + `T_7^(8)` DRUP), **`HJ_{sym,off}(4, 3) = 8`**, **`HJ_{1-comp,off}(3, 3, 2) = 9`** | **1 + 3** | [`cfr_8_2_farkas_and_b9_1comp.json`](certificates/off_diagonal/cfr_8_2_farkas_and_b9_1comp.json), [`unrestricted_cubes_and_b9_drup.json.gz`](certificates/off_diagonal/unrestricted_cubes_and_b9_drup.json.gz) | [`OffDiagonalHJ.lean`](lean/HJBounds/OffDiagonalHJ.lean) |
| **König Refutation & Prime-Staircase** | **`HJ_{sym,off}(3, 2⁶) = 12 < 13`** (`18` 2WL DRUPs) · **`κ_{sum,off}(k, 2) = p(k) − 1`** (`k ≤ 1,360` + `31,468`) | **3** | [`konig_unsat_drup.json.gz`](certificates/off_diagonal/konig_unsat_drup.json.gz), [`prime_staircase_kappa_sum_off.json`](certificates/off_diagonal/prime_staircase_kappa_sum_off.json) | `κ_{all,off}(3, 2, 2) = 3` in [`HypergraphRamseyAndSlicePotts.lean`](lean/HJBounds/HypergraphRamseyAndSlicePotts.lean) |

---

## 5. Visual Methods Gallery

### 5.1 Type-Simplex Symmetry Compression & Base-`(n+1)` Radix Equivalence
Under $`S_n`$ coordinate symmetry, words $`x \in [t]^n`$ project onto multiplicity counts $`a \in T_n^{(t)}`$, injective under carry-free base-$`(n+1)`$ radix weights $`\omega^{\mathrm{rad}}`$ (`HJ_ow(t, r) = HJ_sym(t, r)`).
<p align="center"><img src="illustrations/01_type_simplex_and_radix.svg" width="940" alt="Type simplex compression, two-sided corners, and radix equivalence"></p>

### 5.2 Four-Letter Binary Collapse (`HJ(4, 2) ≤ 67`, `κ_all ≤ 33`, Zero-SAT `κ_sym ≤ 17`, `HJ_sym ≤ 36`)
Combining macroscopic $\sigma = \Theta(n)$ simplex slice decoupling with the 2-anchor square-parity chain (`β*(2k+2) ≥ k/(11k+4) → 1/11`), integer odd-sum Fejér windows, and 3D $S_4$-block Jucys–Murphy Cholesky collapses `HJ(4, 2)` from `< 10¹¹` down to `67` with zero floating-point trust.
<p align="center"><img src="illustrations/02_simplex_reweighted_hj42_276.svg" width="940" alt="Four-letter binary Hales-Jewett collapse down to 67 and ceiling 33"></p>

### 5.3 Three-Letter Balanced-Pair Frames (`HJ(3, 3) ≤ 571`, `< r^{2^r}`) & Slice Potts SDPs
Balanced-pair frame disjointness across $r$ blocks establishes `HJ(3, 3) ≤ 571` and `HJ(3, r) ≤ (1 + r⁻²) Π_r < r^{2^r}` ($r \ge 4$), while two-sided zero-TV slice Potts SDPs and BDRUP rainbow gadgets certify `HJ_sym^±(3, 3) ≤ 144` and `κ_sym^±(3, 3) ≤ 58`.
<p align="center"><img src="illustrations/03_frame_and_sunflower_hj33_571.svg" width="940" alt="Balanced-pair frame recursion and 3-color slice Potts SDPs"></p>

### 5.4 Subgroup `m`-Fold Cyclic Zippers (`23` Records), 2-Orbit Rabung & Kummer Ceilings
Chinese Remainder lifts on $`\mathbb{F}_p \times \mathbb{Z}_m`$ (`m ∣ r`) paired with central-symmetry folding ($`O(p^3) \to O(p)`$) yield `23` `m`-fold zipper records (`HJ(4, 9) ≥ 22,468`) alongside `33` 2-orbit Rabung certificates and Serre/Hasse–Weil Kummer prime ceilings.
<p align="center"><img src="illustrations/04_subgroup_mfold_cyclic_zipper.svg" width="940" alt="Subgroup m-fold cyclic zippers and Kummer prime ceilings"></p>

### 5.5 Decoupled Blow-Ups, Prime-Power Shells & Coprime CRT Axial Wedges (`160`-Cell Cascade)
Decoupled simplex quotient maps $\pi_q : T_n^{(t)} \to T_{\lfloor n/q \rfloor}^{(t)}$ (including two-sided and cyclic-arc Kneser co-arc transfers), prime-power valuation shells $\mathbb{Z}_{M^k}$, and coprime CRT axial wedges combine `387` blocks across `160` cells up to `HJ(22, 2) ≥ 173,205,660,248` and `HJ(22, 9) ≥ 6.2874 × 10³⁵`.
<p align="center"><img src="illustrations/05_decoupled_simplex_blowup.svg" width="940" alt="Decoupled blow-up, prime-power shell, and CRT axial wedge cascade"></p>

### 5.6 Three-Layer Boolean Forcing Grammar, Zero-SAT `𝔽₂` Cohomology & Structural Separations
Six new `v3.0.0` Lean 4.35.0 modules stratify line-forcing ideals into Layer 1 (`𝔽₂` parity & `(2m−1)!!` matching kernel), Layer 2 (`15` odd `𝔽₂`-cohomology cycles proving `κ_sym(4, 2) ≤ 17` with zero SAT), and Layer 3 (non-parity catalysts & `CHJ_sym(3, 3) = 8`), alongside the CFR Open Question D refutation `HJ_off(10, 2) ≥ 8 > 7 = G(10, 2)` and 2-copy `W_148 ⊆ ℤ_4^4`.
<p align="center"><img src="illustrations/06_forcing_grammar_and_separations.svg" width="940" alt="Three-layer forcing grammar, zero-SAT F2 cohomology, and off-diagonal separations"></p>

Full mathematical derivations are given in [`docs/METHODS_AND_ALGORITHMS.md`](docs/METHODS_AND_ALGORITHMS.md).

---

## 6. Repository Layout & Lean 4.35.0 Module Index

```text
hj-vdw-reproducibility/
├── README.md, AGENTS.md, CONTRIBUTING.md, LICENSE, CITATION.cff, .zenodo.json, .gitattributes
├── .github/workflows/verify.yml          # CI: Lean build + CollectAxioms + stdlib + zero-float auditors
├── lean/                                 # Lean 4.35.0 formalization (38 Tier-1 modules + 1 Tier-2 module)
├── certificates/                         # 274 SHA-256-indexed files (manifest.json, 770.9 MB)
├── code/                                 # Master verifiers, zero-float auditors, C99 2WL BDRUP & search code
├── src/                                  # Backward-compatible arXiv:2611.22205 entrypoints (src/verify_all.py)
├── docs/                                 # BLUEPRINT.md, RESULTS_AND_TABLES.md, MILESTONES.md, PROTOCOL, METHODS
└── illustrations/                        # 7 standalone vector SVG architecture & method figures (00..06)
```

<details>
<summary><strong>Expand Lean 4.35.0 Formalization Index (38 Tier-1 Pure-Kernel Modules + 1 Tier-2 Module)</strong></summary>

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

## 7. Publications, Companion Archives & Citation

- **Upper bounds (`arXiv:2612.00469`):** Y. Mouhib, *Upper bounds and bracket ceilings for Hales–Jewett numbers* ([arXiv:2612.00469](https://arxiv.org/abs/2612.00469), `v1` certificates + `v2.7–v3.0` tightenings archived here).
- **Lower bounds (`arXiv:2611.22205`, `arXiv:2606.22155v2`, & forthcoming blow-up/zipper preprint):** [arXiv:2611.22205](https://arxiv.org/abs/2611.22205) (`src/verify_all.py`, `certificates/algebraic.json`), [arXiv:2606.22155](https://arxiv.org/abs/2606.22155) ([`ysmouhib/hj-certificates`](https://github.com/ysmouhib/hj-certificates), Zenodo [`10.5281/zenodo.21537624`](https://doi.org/10.5281/zenodo.21537624)). We thank **A. LaVerdi** ([`alexanderlvdi/new-records-2026-11`](https://github.com/alexanderlvdi/new-records-2026-11)) for 10 contributed Rabung certificates up to `HJ(18, 2) ≥ 23,646,674`.

| Companion Repository | Release | Scope & Formalization | Permanent Zenodo DOI |
| :--- | :---: | :--- | :--- |
| [**`hales-jewett-explorer`**](https://github.com/ysmouhib/hales-jewett-explorer) ([live studio](https://ysmouhib.github.io/hales-jewett-explorer/)) | `v3.0.0` | Interactive 3D hypercube/simplex studio, animated proofs & [`datasets.html`](https://ysmouhib.github.io/hales-jewett-explorer/datasets.html) | [`10.5281/zenodo.24861932`](https://doi.org/10.5281/zenodo.24861932) |
| [**`poly-vdw-upper-bounds`**](https://github.com/ysmouhib/poly-vdw-upper-bounds) | `v1.0.0` | `(k−2)(r−1) ≤ 2` polynomial Ramsey hyperbola, 2D tensor SOS, `18` DRUPs, 10-module Lean `PolyVdw` | [`10.5281/zenodo.25449355`](https://doi.org/10.5281/zenodo.25449355) |
| [**`graham-rothschild-ramsey-bridge`**](https://github.com/ysmouhib/graham-rothschild-ramsey-bridge) | `v1.0.0` | Graham–Rothschild words, Golomb collapse, `19` DRUPs, `R_3(4,4) ≤ 19`, 12-module Lean `GRRamseyUnified` | [`10.5281/zenodo.25449358`](https://doi.org/10.5281/zenodo.25449358) |
| [**`ramsey-vdw-upper-bounds`**](https://github.com/ysmouhib/ramsey-vdw-upper-bounds) | `v1.7.0` | Zero-float Farkas LPs, Flag/Zero-TV SDPs, distinct Gallai/Rado pullbacks, Lean `UpperBoundsFormal` | [`10.5281/zenodo.24862350`](https://doi.org/10.5281/zenodo.24862350) |
| [**`vdw-exact-research`**](https://github.com/ysmouhib/vdw-exact-research) | `v1.4.0` | Exact vdW, Rado (`4k+3`) & Gallai (`41 < 53`) thresholds (`47` certs), 2WL DRUPs & Lean `VdwCerts` | [`10.5281/zenodo.24861906`](https://doi.org/10.5281/zenodo.24861906) |
| [**`ramsey-bounds-repo`**](https://github.com/ysmouhib/ramsey-bounds-repo) | `v1.1.0` | Book, diagonal & `K_4-e` Ramsey numbers, Seidel switching, 11-module Lean `RamseyProofs` | [`10.5281/zenodo.24861908`](https://doi.org/10.5281/zenodo.24861908) |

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
