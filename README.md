# Hales–Jewett numbers: certificates, verifiers and Lean 4 proofs

[![CI](https://github.com/ysmouhib/hj-vdw-reproducibility/actions/workflows/verify.yml/badge.svg)](https://github.com/ysmouhib/hj-vdw-reproducibility/actions/workflows/verify.yml)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20%28Zero%20sorry%29-blue.svg)](lean/lean-toolchain)
[![Python 3.10+](https://img.shields.io/badge/Python-3.10%2B%20%28Stdlib%20%2B%20NumPy%29-3776ab.svg)](requirements.txt)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24297573.svg)](https://doi.org/10.5281/zenodo.24297573)
[![arXiv](https://img.shields.io/badge/arXiv-2612.00469-b31b1b.svg)](https://arxiv.org/abs/2612.00469)
[![arXiv](https://img.shields.io/badge/arXiv-2611.22205-b31b1b.svg)](https://arxiv.org/abs/2611.22205)
[![Live Explorer](https://img.shields.io/badge/Interactive%20Explorer-ysmouhib.github.io-1f6feb)](https://ysmouhib.github.io/hales-jewett-explorer/)

**Author:** Younes Mouhib (Independent Researcher · `ysmouhib@gmail.com`)

This repository archives certificates, independent Python verification scripts, search code, and an 18-module, 332-theorem (253 public, 79 helper; 781 total `.thmInfo` kernel declarations audited dynamically via `Lean.collectAxioms`, with `162` constructive `[]`) pure-kernel Lean 4.35.0 formal core (`HJBounds`, plus 61 Tier-2 `AlgebraicCertificates` theorems) for upper and lower bounds on the Hales–Jewett numbers `HJ(t, r)` and related Ramsey quantities (see [`docs/BLUEPRINT.md`](docs/BLUEPRINT.md) for the full dependency graph and claim-to-proof mapping). Together, the certificates and formal proofs establish **`14 ≤ HJ(4, 2) ≤ HJ^[88](4, 2) ≤ 91`** (Theorem III profile-free zero-TV 1D slice-mixing Cholesky, 90-bit integer Gershgorin margin `+8.199 × 10⁻⁶`, active sub-88 bracket **`HJ^[85](4, 2) ≤ 150`**, superseding `92, 94` and archived milestones `132, 134, 136, 150, K=100→140, 276, 340, 6,931, 10,688`, plus exact minimax sharpness **`Φ*([4]⁴) = 1/15`** over `369` lines and **`Φ*_S5([4]⁵) = 1/5`** / **`Φ*([4]⁵) ≤ 148/1575`** over `2,101` lines), coordinate-symmetric / one-weight threshold **`14 ≤ HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 37`** (Theorem III-3D zero-TV 3D `S₄`-block 10-SYT Jucys–Murphy Cholesky, plus `HJ_sym^[35] ≤ 37`, `HJ_sym^[30] ≤ 38`, `HJ_sym^[25] ≤ 45`, `HJ_sym^[22] ≤ 59`, archived `38, 40, 42, 44, 48`, and Theorems IV/IVb/V cutting **`HJ_sym^[20](4, 2)` from `16,499` down to `483`, `448`, and `196`** via 88-bit 2-limb `int64` Cholesky across `9,702` slices; 3D torus ceiling `τ_max(4, 2) ∈ [13, 16]`, exhaustive `105/105` rank-2 `(ℤ/14ℤ)²` UNSAT at `K = 13`, and pure Lean kernel zero-float rational bounds `HJ(4, 2) ≤ 10,688` and `HJ_sym(4, 2) ≤ 1,266`), `22 ≤ HJ(3, 3) ≤ HJ^[554](3, 3) ≤ 571`, two-sided & periodic `(3, 3)` ceilings **`κ_sym^±(3, 3) ≤ 58`** (optimal over the 7-gadget 2S pool via `K = 58` 2D dual barrier; C99 2WL `6,397,758`-step BDRUP across 6 `.bdrup.xz` shards), **`18 ≤ HJ_sym^±(3, 3) ≤ 460`** (`HJ_rot^±(3, 3) = 18`), and **`τ_max(3, 3) ∈ [13, 40]`**, off-diagonal `HJ(10, 2) ≥ 8 > 7 = G(10, 2)` (unconditionally refuting Open Question D of Conlon–Farnsworth–Robertson, `arXiv:2607.18111`) along with `HJ(4, 2; 4)_off = 4`, `HJ(5, 2; 5)_off ≤ 5`, `HJ(6, 2; 6)_off = 6`, `HJ(4, 2, 2; 4) ≤ 7`, `HJ(9, 2) ≥ 8`, `HJ(11, 2) ≥ 9`, `HJ(12, 2) ≥ 9`, `HJ(3, 3, 2, 2; 4) ≥ 12`, `HJ_sym(4, 3) = 8`, `HJ(5, 3) ≥ 11`, `HJ(6, 3) ≥ 13`, **`HJ(7, 3) ≥ 15`**, exact `κ_{all,off}(3, 2^s) = 2, 3, 4, 6, 8, 9` (`s = 1..6`), König refutation `HJ_{sym,off}(3, 2^6) = 12 < 13`, coset Salem–Spencer `5q - 1`, 511-word `B₈` + `B₉` UNSAT giving `HJ_{1-comp,off}(3, 3, 2) = 9`, `18` deterministic C99 DRUP proofs (`950,734` RUP steps), and ordered-triple collapse thresholds, bracket-line ceilings `κ_sym(3, 2) = κ_all(3, 2) = 3` (pure Lean kernel), **`κ_all(3, r) = κ_sym(3, r)` for all `r ≥ 1`** (proved unconditionally via `hypergraph_ramsey` + `indiscernible_boundary_insertion_t3` in `kappa_all_eq_kappa_sym_t3_iff`), **`κ_all(3, 3) = κ_sym(3, 3) ∈ [12, 137]`** (proved minimax-optimal over the 9-gadget 1S pool by a zero-float `K = 137` 2D dual LP barrier, with sharp zero-boundary finite-`N` curve **`HJ_sym^[138..300](3, 3) ≤ 48,978, 7,509, 1,836, 1,238, 930, 724, 652`** [pure-kernel Lean at `K = 138, 142, 160, 300`, unpruned `91,260..667`], `7,207,728`-step C99/Python 2WL RUP proofs, and `HJ_sym^[17](3, 3) ≥ 23`), `κ_sym(4, 2) ∈ [12, 19]`, `κ_all(4, 2) ∈ [12, 45]`, `κ_all(3, 4) ≤ 21,669,473`, and `κ_all(3, 5) ≤ 3,240,088,745,232,689,175`, **Critical-Bracket Cube Symmetrization** (`collapse_implies_symmetric_hj_lower`: `Collapse ⇒ HJ_sym(t, r) = HJ_sym^±(t, r) = τ_max(t, r) = HJ(t, r)`), the Universal Carry-Free `r`-Adic Torus Theorem (`HJ^[r^(t-1)-1](t, r) = ∞` for all `t, r ≥ 2`) plus `K_inf(4, 2) ≥ 10`, tightened upper bounds for `HJ(3, 4..6)`, `16` subgroup `m`-fold cyclic zippers, **`44` power-residue polychromatic blocks** (`t = 6..18`, `h = 3..9`, incl. octic `h = 8` & nonic `h = 9` blocks) and **`50` decoupled simplex blow-ups** (`90` chain cells) up to **`HJ(18, 9) ≥ 1,119,937,991,563,780,784,925,802` (`1.12 × 10²⁴`)**, plus cross-field equivalences for Number-On-Forehead (`Exactly-N_t`) communication complexity and 120° Potts Gram / normalizer symmetry breaking. It serves as the companion repository to [arXiv:2612.00469](https://arxiv.org/abs/2612.00469) (*Upper bounds and bracket ceilings for Hales–Jewett numbers*), [arXiv:2611.22205](https://arxiv.org/abs/2611.22205) (*More lower bounds for Hales–Jewett and van der Waerden numbers*), and the forthcoming lower-bounds preprint (*Polychromatic blow-ups on the type simplex, cyclic zippers, and character-sum lower bounds for Hales–Jewett numbers*); earlier lower-bound work (`HJ(3, 3) ≥ 22`, `HJ(4, 2) ≥ 14`) appears in [arXiv:2606.22155](https://arxiv.org/abs/2606.22155) ([arXiv:2607.02226](https://arxiv.org/abs/2607.02226)) and [`ysmouhib/hj-certificates`](https://github.com/ysmouhib/hj-certificates).

> [!NOTE]
> **Companion Preprints & Verification:** Section (d) (`src/verify_all.py`, `certificates/algebraic.json`, `certificates/vdw/`) accompanies the published preprint [arXiv:2611.22205](https://arxiv.org/abs/2611.22205) (building on [arXiv:2606.22155](https://arxiv.org/abs/2606.22155) and [arXiv:2607.02226](https://arxiv.org/abs/2607.02226)). Sections (a) and (c) accompany the published preprint [arXiv:2612.00469](https://arxiv.org/abs/2612.00469) (*Upper bounds and bracket ceilings for Hales–Jewett numbers: HJ(4, 2) ≤ 134, HJ_sym(4, 2) ≤ 48, and HJ(3, r) < r^(2^r)*) together with the subsequent verified `v2.7–v2.13` tightenings archived here (`HJ(4, 2) ≤ 91`, `HJ^[85](4, 2) ≤ 150`, `Φ*([4]⁴) = 1/15`, `Φ*_S5([4]⁵) = 1/5`, `HJ_sym(4, 2) ≤ 37` with `K=35..22 → 37, 38, 45, 59`, `HJ_sym^[20](4, 2) ≤ 196`, `κ_all(3, 3) = κ_sym(3, 3) ≤ 137` [`K=137` 2D dual barrier; `HJ_sym^[138..300] ≤ 48,978..652`], `κ_sym^±(3, 3) ≤ 58`, `HJ_sym^±(3, 3) ≤ 460`, `τ_max(3, 3) ≤ 40`, `HJ^[554](3, 3) ≤ 571`), and Section (b) accompanies *Polychromatic blow-ups on the type simplex, cyclic zippers, and character-sum lower bounds for Hales–Jewett numbers* (in preparation); all Lean 4.35.0 and zero-float Python verification suites run in CI.

<p align="center">
  <img src="illustrations/00_overview.svg" width="940" alt="Repository architecture overview">
</p>

---

## Main results

Each result below separates the bound, its prior baseline in the literature or in [arXiv:2611.22205](https://arxiv.org/abs/2611.22205), and its verification level. See [How each result is verified](#how-each-result-is-verified) for the exact scope of each check.

### (a) Upper bounds

| Bound | Previous | Verification | Certificate | Checker | Lean |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`HJ(4, 2) ≤ HJ^[88](4, 2) ≤ 91`** *(Thm III)* | `≤ 92`, `≤ 94`, `≤ 134` (`< 10¹¹`, [Lavrov 2016](https://arxiv.org/abs/1504.02753)) | Exact (`Fraction` / 90-bit int Gershgorin, zero TV, zero float) | [`CERT_HJ42_THM3_ZEROTV_n91.json`](certificates/hj42_upper/CERT_HJ42_THM3_ZEROTV_n91.json) + [`_data.npz`](certificates/hj42_upper/CERT_HJ42_THM3_ZEROTV_n91_data.npz) | [`code/independent_audit_hj42_thm3_zerotv.py`](code/independent_audit_hj42_thm3_zerotv.py) | [`SimplexReweight.lean`](lean/HJBounds/SimplexReweight.lean), [`SpectralBridge.lean`](lean/HJBounds/SpectralBridge.lean), [`LavrovParity.lean`](lean/HJBounds/LavrovParity.lean) |
| **`Φ*([4]⁴) = 1/15`** & **`Φ*_S5([4]⁵) = 1/5`** (`Φ*([4]⁵) ≤ 148/1575`) | `≥ 1/15` parity lower bound | Exact (`Fraction` LP + C99 2WL `620`-step DRUP over `[4]⁴` / `[4]⁵`) | [`CERT_CUBE4_PHI_EXACT_1_15.json`](certificates/hj42_upper/CERT_CUBE4_PHI_EXACT_1_15.json), [`CERT_CUBE5_PHI_BOUNDS.json`](certificates/hj42_upper/CERT_CUBE5_PHI_BOUNDS.json) | [`code/verify_all.py`](code/verify_all.py), [`code/independent_audit_hj42_zero_float.py`](code/independent_audit_hj42_zero_float.py) | `lavrov_at_most_14_odd` ([`LavrovParity.lean`](lean/HJBounds/LavrovParity.lean)) |
| `HJ(4, 2) ≤ HJ^[125](4, 2) ≤ 132` *(sharpest DSIR product-SDP; plus **`HJ^[85](4, 2) ≤ 150`** & `HJ^[100] ≤ 140`)* | `≤ 134, 136, 150` ([Lavrov 2016](https://arxiv.org/abs/1504.02753)) | Exact (`Fraction` / int) + Dense `float64` (`+1.397 × 10⁻⁴` at `132`) | [`CERT_HJ42_CLASSIC_SDP_n132.json`](certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n132.json) + [`.npz`](certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n132_g.npz) (`K85_n150`, `K100_n140`, `n134..n150`) | [`code/independent_audit_hj42_zero_float.py`](code/independent_audit_hj42_zero_float.py), [`code/independent_audit_classic_hj42_sdp.py`](code/independent_audit_classic_hj42_sdp.py), [`code/review/audit_hj42_independent.py`](code/review/audit_hj42_independent.py) | [`SimplexReweight.lean`](lean/HJBounds/SimplexReweight.lean), [`SpectralBridge.lean`](lean/HJBounds/SpectralBridge.lean), [`LavrovParity.lean`](lean/HJBounds/LavrovParity.lean) |
| `HJ(4, 2) ≤ 10,688` | `< 10¹¹` ([Lavrov 2016](https://arxiv.org/abs/1504.02753)) | Lean kernel + Exact (`Fraction`) | [`EXACT_FEJER_K90_n10688.json`](certificates/hj42_upper/EXACT_FEJER_K90_n10688.json) | [`code/verify_all.py`](code/verify_all.py) | `cert_fejer_K90_n10688` ([`ExactFejerKappaAll.lean`](lean/HJBounds/ExactFejerKappaAll.lean)) |
| **`HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 37`** *(Thm III-3D; brackets `K=35..22 → 37, 38, 45, 59`; archived `38..44`)* | `≤ 48` (`T₂` 1D slice SDP), `≤ 1,266` (zero-float SOS) | Lean kernel (`T₂` parity) + Exact (`Q` / 100-bit & 84-bit int Gershgorin, zero TV, zero float) | [`CERT_HJsym42_ZEROTV3D_n37.json`](certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_n37.json) + [`.npz`](certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_n37_weights.npz) (`K35_n37`, `K30_n38`, `K25_n45`, `K22_n59`, `n38..n44`) | [`code/independent_audit_hjsym42_zerotv3d.py`](code/independent_audit_hjsym42_zerotv3d.py) | `T2_four_mono_pair_ceiling` ([`SymmetricT2Parity.lean`](lean/HJBounds/SymmetricT2Parity.lean)), `radix_encoding_injective` |
| **`HJ_sym^[20](4, 2) ≤ 483 / 448 / 196`** *(Thms IV/IVb/V)* | `≤ 16,499` (Lean kernel Fejér–Riesz) | Exact (`Fraction` + 88/90-bit 2-limb `int64` Gershgorin, zero TV, zero float) | [`SZEGO_K20_n483.json`](certificates/hj42_upper/CERT_HJsym42_SZEGO_SOS_K20_n483.json), [`THM4B_n448.json`](certificates/hj42_upper/CERT_HJsym42_THM4B_FINITE_TOEP_K20_n448.json), [`THM5_n196.json`](certificates/hj42_upper/CERT_HJsym42_THM5_1D_K20_n196.json) + [`_data.npz`](certificates/hj42_upper/CERT_HJsym42_THM5_1D_K20_n196_data.npz) | [`code/independent_audit_hjsym42_thm4b.py`](code/independent_audit_hjsym42_thm4b.py), [`code/independent_audit_hjsym42_thm5.py`](code/independent_audit_hjsym42_thm5.py) | `T2_four_mono_pair_ceiling` ([`SymmetricT2Parity.lean`](lean/HJBounds/SymmetricT2Parity.lean)) |
| `HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 48` *(archived)* | `≤ 150` (unrestricted classic) | Exact (`Fraction` / int) + Numerical | [`CERT_HJsym42_T2_FINSDP_n48.json`](certificates/hj42_upper/CERT_HJsym42_T2_FINSDP_n48.json) + [`.npz`](certificates/hj42_upper/CERT_HJsym42_T2_FINSDP_n48_g.npz) | [`code/independent_audit_hj42_zero_float.py`](code/independent_audit_hj42_zero_float.py), [`code/independent_audit_hjsym42_T2.py`](code/independent_audit_hjsym42_T2.py), [`code/review/audit_hj42_independent.py`](code/review/audit_hj42_independent.py) | `T2_four_mono_pair_ceiling` ([`SymmetricT2Parity.lean`](lean/HJBounds/SymmetricT2Parity.lean)), [`SpectralBridge.lean`](lean/HJBounds/SpectralBridge.lean) |
| `HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 1,266` | `≤ 10,688` (zero-float classic) | Lean kernel + Exact (`Fraction`) | [`EXACT_RATIONAL_SOS_HJsym42_K60_n1266.json`](certificates/hj42_upper/EXACT_RATIONAL_SOS_HJsym42_K60_n1266.json) | [`code/verify_all.py`](code/verify_all.py) | `cert_K60_exact_n1266`, `cert_K60_elementary_n1297` ([`SymmetricT2Parity.lean`](lean/HJBounds/SymmetricT2Parity.lean)) |
| `HJ(3, 3) ≤ HJ^[554](3, 3) ≤ 571` | `3³⁶ + 732` (Conlon scheme, [arXiv:1810.09767](https://arxiv.org/abs/1810.09767)) | Paper proof + Lean (recursion arithmetic) + Exact | [`frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json), [`harmonic_gap_bracket_hj33.json`](certificates/hj3r_upper/harmonic_gap_bracket_hj33.json) | [`code/verify_all.py`](code/verify_all.py) | `hj33_level_bound` ([`HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean)), `cert_HJ33_bracket_K554_eq_571` ([`HarmonicGapFrame.lean`](lean/HJBounds/HarmonicGapFrame.lean)) |
| `HJ(3, 4) ≤ 21,985,372` | `≈ 1.1 × 10¹³⁰` (Conlon scheme) | Paper proof + Lean (recursion arithmetic) + Exact | [`frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json) | [`code/verify_all.py`](code/verify_all.py) | `hj34_level_bound` ([`HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean)) |
| `HJ(3, 5) ≤ 3,240,153,710,264,187,520` | `≈ 7.3 × 10⁹⁰⁵` (Conlon scheme) | Paper proof + Lean (recursion arithmetic) + Exact | [`frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json) | [`code/verify_all.py`](code/verify_all.py) | `hj35_level_bound` ([`HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean)) |
| `HJ(3, 6) ≤ 2.578606... × 10⁴³` | `≈ 8.0 × 10⁶⁰⁵⁰` (Conlon scheme) | Paper proof + Lean (recursion arithmetic) + Exact | [`frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json) | [`code/verify_all.py`](code/verify_all.py) | `hj36_level_bound` ([`HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean)) |

> [!NOTE]
> The exact integer for `r = 6` in [`frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json) is `25,786,061,996,950,059,084,152,353,272,059,494,870,024,756`. Earlier milestone `HJ(4, 2)` and `HJ_sym(4, 2)` certificates are also archived and audited: Simplex Nonparametric `S₄`-orbit ([`CERT_HJ42_NONPARAM_n276.json`](certificates/hj42_upper/CERT_HJ42_NONPARAM_n276.json), `HJ(4, 2) ≤ 276`), a compact 17.6 KB pure-JSON Chevalley-10 certificate ([`CERT_HJ42_CHEV10_n340.json`](certificates/hj42_upper/CERT_HJ42_CHEV10_n340.json), `HJ(4, 2) ≤ 340`, audited by [`code/independent_audit_simplex_hj42.py`](code/independent_audit_simplex_hj42.py)), a Multinomial SOS-quartic certificate ([`CERT_HJ42_FINAL_BEST_n6931.json`](certificates/hj42_upper/CERT_HJ42_FINAL_BEST_n6931.json), `HJ(4, 2) ≤ 6,931`, audited by [`code/independent_audit_hj42.py`](code/independent_audit_hj42.py)), `CERT_HJsym42_T2_FINSDP_n49.json` (`HJ_sym(4,2) ≤ 49`), and zero-float-audited symmetric bracket certificates **`HJ_sym^[40](4,2) ≤ 50`**, **`HJ_sym^[35](4,2) ≤ 51`**, and **`HJ_sym^[30](4,2) ≤ 59`** (alongside archived `51, 52, 62`) plus the zero-float Machin-`π` 3D torus certificate **`τ_max(4, 2) ≤ 16`** ([`CERT_tau_max_42_le_16_ZERO_FLOAT.json`](certificates/hj42_upper/CERT_tau_max_42_le_16_ZERO_FLOAT.json)). Asymptotically, let `Π_r = r^(2^(r-1)) · ∏_{i<r} (r-i)^(2^(r-1-i))`, the limit of the frame recursion for large blocks. Choosing `λ = r²·2ʳ` gives `HJ(3, r) ≤ (1 + r⁻²) Π_r < r^(2ʳ)` for `r ≥ 4`, hence `(HJ(3, r))^(2⁻ʳ) ≤ r - 1 - 1/r - 3/r² - 14/r³ + O(r⁻⁴)`; [`code/review/verify_hj3_asymptotic.py`](code/review/verify_hj3_asymptotic.py) runs that choice in exact integers for `r ≤ 14`.

### (b) New lower bounds (zippers, `44` polychromatic blocks `h = 3..9`, `50` blow-ups up to `1.12 × 10²⁴`, `C₃`-rotation, and off-diagonal extensions)

| Bound | Previous | Verification | Certificate | Checker | Lean |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `HJ(4, 5) ≥ 1,556` (`κ_ow ≥ 1,554`; `m=5, p=311`) | `1,302` (`arXiv:2611.22205`) | Exact + `native_decide` | [`mfold_zipper_certificates.json`](certificates/algebraic/mfold_zipper_certificates.json) | [`code/verify_all.py`](code/verify_all.py) | `crt_lift_mod_m` ([`RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean)), Tier 2 [`AlgebraicCertificates.lean`](lean/HJBounds/AlgebraicCertificates.lean) |
| `HJ(4, 6) ≥ 3,838` (`κ_ow ≥ 3,836`; `m=3, p=1,279`) | `3,548` (`arXiv:2611.22205`) | Exact + `native_decide` | [`mfold_zipper_certificates.json`](certificates/algebraic/mfold_zipper_certificates.json) | [`code/verify_all.py`](code/verify_all.py) | `crt_lift_mod_m`, Tier 2 [`AlgebraicCertificates.lean`](lean/HJBounds/AlgebraicCertificates.lean) |
| `HJ_ow(5, 5) ≥ 15,512` (`m=1`) & `11,906` (`m=5`) | `24,686` (transfer of `W(5, 5) > 98,741`): not a record, see `37,090` below | Exact + `native_decide` | [`mfold_zipper_certificates.json`](certificates/algebraic/mfold_zipper_certificates.json) | [`code/verify_all.py`](code/verify_all.py) | `crt_lift_mod_m`, Tier 2 [`AlgebraicCertificates.lean`](lean/HJBounds/AlgebraicCertificates.lean) |
| `HJ_ow(5, 6) ≥ 39,015` (`κ_ow ≥ 39,013`; `m=2, p=19,507`) | `34,034` (`arXiv:2611.22205`); superseded by `107,236` below | Exact + `native_decide` | [`mfold_zipper_certificates.json`](certificates/algebraic/mfold_zipper_certificates.json) | [`code/verify_all.py`](code/verify_all.py) | `crt_lift_mod_m`, Tier 2 [`AlgebraicCertificates.lean`](lean/HJBounds/AlgebraicCertificates.lean) |
| `HJ(5, 5) ≥ 37,090` (`κ_ow ≥ 37,084`) | `24,686` (transfer of `W(5, 5) > 98,741`) | Exact | [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | [`code/verify_all.py`](code/verify_all.py) | `simplex_quotient_step` ([`RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean)) |
| `HJ(5, 6) ≥ 107,236` (`κ_ow ≥ 107,152`) | `34,034` (`arXiv:2611.22205`) | Exact | [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | [`code/verify_all.py`](code/verify_all.py) | `simplex_quotient_step` ([`RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean)) |
| `HJ(6, 4) ≥ 253,512` (`κ_ow ≥ 253,008`) | `31,470` (`arXiv:2611.22205`; `51,122` from `W(4, 6) > 255,606` checked by [`verify_kim_w46.py`](code/review/verify_kim_w46.py)) | Exact | [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | [`code/verify_all.py`](code/verify_all.py) | `simplex_quotient_step` ([`RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean)) |
| `HJ(6, 5) ≥ 1,267,560` & `HJ(6, 6) ≥ 4,030,036` | `157,348` & `311,110` (vdW transfers; `3,295,656` before LaVerdi's `(6, 3)` base) | Exact + `native_decide` | [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | [`code/verify_all.py`](code/verify_all.py) | `simplex_quotient_step`, Tier 2 block `(6,3,13)` |
| `HJ(7, 4) ≥ 1,853,682`, `HJ(7, 5) ≥ 12,975,774`, `HJ(7, 6) ≥ 90,830,418` | `380,792`, `2,665,543`, `18,658,800` (vdW transfers) | Exact + `native_decide` | [`blowup_chain.json`](certificates/algebraic/blowup_chain.json), [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | [`code/review/verify_blowup_chain.py`](code/review/verify_blowup_chain.py), [`code/verify_all.py`](code/verify_all.py) | `simplex_quotient_step`, Tier 2 block `(7,3,37)` |
| `HJ(8, 4) ≥ 16,012,002`, `HJ(8, 5) ≥ 112,084,014`, `HJ(8, 6) ≥ 1,745,308,218` | `1,755,451`, `12,288,155`, `86,017,085` (vdW transfers) | Exact + `native_decide` | [`blowup_chain.json`](certificates/algebraic/blowup_chain.json), [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | [`code/review/verify_blowup_chain.py`](code/review/verify_blowup_chain.py), [`code/verify_all.py`](code/verify_all.py) | `simplex_quotient_step`, Tier 2 block `(8,3,109)` |
| `HJ(6, 3) ≥ 8,012` (LaVerdi; `6,552` via `(6,3,13)`), `HJ(7, 3) ≥ 50,394`, `HJ(8, 3) ≥ 436,218`, `HJ(9, 3) ≥ 2,195,510`, `HJ(10, 3) ≥ 14,626,688` | `6,200`, `19,844`, `62,402`, `992,990`, `2,008,822` | Exact + `native_decide` | [`algebraic.json`](certificates/algebraic.json), [`blowup_chain.json`](certificates/algebraic/blowup_chain.json), [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | [`code/review/verify_blowup_chain.py`](code/review/verify_blowup_chain.py) | `simplex_quotient_step`, Tier 2 blocks `(9,3,241)`, `(10,3,499)` |
| `9 ≤ t ≤ 18`, `3 ≤ r ≤ 9` (`44` `h = 3..9` blocks incl. septimic `h = 7`, octic `h = 8` [`q = 17`], nonic `h = 9` [`q = 19`], + LaVerdi `r = 2` bases, e.g. `HJ(18, 6) ≥ 4.462 × 10¹⁹`, `HJ(18, 7) ≥ 1.9187 × 10²¹`, `HJ(18, 8) ≥ 5.8944 × 10²²`, **`HJ(18, 9) ≥ 1,119,937,991,563,780,784,925,802`**) | Kim ([arXiv:2610.32000](https://arxiv.org/abs/2610.32000)) and previous `h = 3..7` chain | Exact + `native_decide` | [`blowup_chain.json`](certificates/algebraic/blowup_chain.json), [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | [`code/review/verify_blowup_chain.py`](code/review/verify_blowup_chain.py), [`code/verify_all.py`](code/verify_all.py) | `simplex_quotient_step`, Tier 2 `thm_poly_block_*` (`44` blocks) |
| `HJ(3, 4) ≥ 54` (`T₅₃⁽³⁾`), `HJ(3, 5) ≥ 86` (`T₈₅⁽³⁾`), `HJ(3, 6) ≥ 162` (`3 · HJ(3, 4)`), `HJ(3, 7) ≥ 174` (`T₁₇₃⁽³⁾`) | `51`, `85`, `117`, `172` | Exact | [`HJ34_T53_rot.json`](certificates/simplex/HJ34_T53_rot.json)..[`HJ37_T173_rot.json`](certificates/simplex/HJ37_T173_rot.json), [`blowup_chain.json`](certificates/algebraic/blowup_chain.json) | [`code/verify_all.py`](code/verify_all.py) | `simplex_lift` ([`Basic.lean`](lean/HJBounds/Basic.lean)) |
| Off-diagonal **`HJ(10, 2) ≥ 8 > 7 = G(10, 2)`** (refutes CFR Open Question D), `HJ(4, 2; 4)_off = 4`, `HJ(5, 2; 5)_off ≤ 5`, `HJ(6, 2; 6)_off = 6`, `HJ(4, 2, 2; 4) ≤ 7`, `HJ(8, 2) ≥ 7`, `HJ(9, 2) ≥ 8`, `HJ(11..12, 2) ≥ 9`, **`HJ(3, 3, 2, 2; 4) ≥ 12`**, `HJ_sym(4, 3) = 8`, **`HJ(7, 3) ≥ 15`**, **`κ_{all,off}(3, 2^s) = 2..9`** (`s=1..6`, `B_8`+`B_9` UNSAT `HJ_{1-comp,off}(3,3,2)=9`), & **König refutation `HJ_{sym,off}(3, 2^6) = 12 < 13`** | `G(10, 2) = 7` & `HJ(3,3,2,2;4) ≥ 11` ([arXiv:2607.18111](https://arxiv.org/abs/2607.18111)) | SAT (`118 SAT, 24 UNSAT`, incl. `18` C99 2WL DRUPs = `950,734` RUP steps) + C99 brute force + Lean kernel | [`offdiag_hj_k2_certificates.json`](certificates/off_diagonal/offdiag_hj_k2_certificates.json), [`offdiag_hj_extensions.json`](certificates/off_diagonal/offdiag_hj_extensions.json), [`collapse_and_symmetry_census.json`](certificates/off_diagonal/collapse_and_symmetry_census.json), [`konig_and_coset_palettes.json`](certificates/off_diagonal/konig_and_coset_palettes.json), [`konig_unsat_drup.json.gz`](certificates/off_diagonal/konig_unsat_drup.json.gz), [`unrestricted_cubes_and_b9_drup.json.gz`](certificates/off_diagonal/unrestricted_cubes_and_b9_drup.json.gz) | [`code/off_diagonal/verify_offdiag_hj.py`](code/off_diagonal/verify_offdiag_hj.py) | `hasBlueAdj2_iff_partial2`, `offdiag_simplex_lift`, `offdiag_oneWeight_lift`, `offdiag_ell_simplex_lift`, `offdiag_k3_simplex_lift`, `HJ4_3322_Lower`, `offdiag_3322_simplex_lift`, `offdiag_42_sym_bracket3_unsat` |

### (c) Restricted colouring classes, bracket-line ceilings (`κ_sym`, `κ_all`), and cross-field structures

| Bound / Structure | Previous | Verification | Certificate | Checker | Lean |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `κ_sym(4, 2) ≤ 19` (`HJ_sym^[20](4,2) ≤ 196` [Thm V]; `≤ 16,499` in Lean) | `< 10¹¹ - 1` (`≤ 47` from `HJ_sym ≤ 48`) | Lean kernel + Exact (`Fraction` / 88-bit int) | [`CERT_HJsym42_THM5_1D_K20_n196.json`](certificates/hj42_upper/CERT_HJsym42_THM5_1D_K20_n196.json) + [`_data.npz`](certificates/hj42_upper/CERT_HJsym42_THM5_1D_K20_n196_data.npz), [`EXACT_RATIONAL_SOS_HJsym42_K20_n16499.json`](certificates/hj42_upper/EXACT_RATIONAL_SOS_HJsym42_K20_n16499.json) | [`code/independent_audit_hjsym42_thm5.py`](code/independent_audit_hjsym42_thm5.py), [`code/verify_all.py`](code/verify_all.py) | `cert_K20_exact_n16499`, `cert_K20_dominance_all` ([`SymmetricT2Parity.lean`](lean/HJBounds/SymmetricT2Parity.lean)) |
| `κ_all(4, 2) ≤ 45` (`HJ^[46](4,2) ≤ 128,335`) | `< 10¹¹ - 1` (`≤ 149` from `HJ ≤ 150`) | Lean kernel + Exact (`Fraction`) | [`EXACT_FEJER_K46_n128335.json`](certificates/hj42_upper/EXACT_FEJER_K46_n128335.json) | [`code/verify_all.py`](code/verify_all.py) | `cert_fejer_K46_n128335`, `cert_fejer_K46_exact_realization` ([`ExactFejerKappaAll.lean`](lean/HJBounds/ExactFejerKappaAll.lean)) |
| **`κ_all(3, 3) = κ_sym(3, 3) ≤ 137`** (*optimal over 9-gadget 1S pool via `K=137` 2D dual barrier*; pruned curve **`HJ_sym^[138..300] ≤ 48,978..652`**; unpruned `91,260..667`; Harmonic-Gap `≤ 464`) | `≤ 141` / `≤ 159` (`κ_sym`) / `≤ 464` (`κ_all`) | Lean kernel (`hypergraph_ramsey` + `indiscernible_boundary_insertion_t3` + `cert_kappa_sym_3_3_le_137` + `cert_HJsym33_K{138,142,160,300}`) + Exact `Fraction` SOS & `K=137` 2D Dual LP + 2WL RUP (`7,207,728` steps) + SAT | [`CERT_kappa33_PRUNED_FINITE_K138_N48978.json`](certificates/hj3r_upper/CERT_kappa33_PRUNED_FINITE_K138_N48978.json)..[`K300_N652`](certificates/hj3r_upper/CERT_kappa33_PRUNED_FINITE_K300_N652.json), [`2D_DUAL_BARRIER_K137.json`](certificates/hj3r_upper/CERT_kappa33_2D_DUAL_BARRIER_K137.json), [`CERT_HJsym33_zero_boundary_bracket_curve.json`](certificates/hj3r_upper/CERT_HJsym33_zero_boundary_bracket_curve.json), [`T8_s6_p106_ge1.drup.gz`](certificates/sat_unsat/T8_s6_p106_ge1.drup.gz), [`T11_s5_p166_ge1.drup.gz`](certificates/sat_unsat/T11_s5_p166_ge1.drup.gz), [`pruned_rainbow_gadgets_v28_drup.json`](certificates/sat_unsat/pruned_rainbow_gadgets_v28_drup.json) | [`code/independent_audit_kappa_sym33.py`](code/independent_audit_kappa_sym33.py) | [`HypergraphRamseyAndSlicePotts.lean`](lean/HJBounds/HypergraphRamseyAndSlicePotts.lean), [`CollapseAndBracketTheory.lean`](lean/HJBounds/CollapseAndBracketTheory.lean), [`PottsAndNormalizer.lean`](lean/HJBounds/PottsAndNormalizer.lean), [`HarmonicGapFrame.lean`](lean/HJBounds/HarmonicGapFrame.lean) |
| **Two-sided & torus `(3, 3)`:** **`κ_sym^±(3, 3) ≤ 58`** (`K=58` 2D dual barrier), **`HJ_sym^±(3, 3) ∈ [18, 460]`**, **`τ_max(3, 3) ∈ [13, 40]`**, **`τ_max(4, 2) ∈ [13, 16]`** (`(ℤ/13ℤ)³`, `105/105` `(ℤ/14ℤ)²` UNSAT), **`HJ_sym^[17](3, 3) ≥ 23`**, & **Collapse ⇒ `HJ_sym = HJ`** | `—` | Lean kernel (`collapse_implies_symmetric_hj_lower`, `torus_quotient_two_sided_3`, `BoundaryAndDichotomyTheorems`) + Exact Machin-`π` `Fraction` + C99 2WL BDRUP (`6,397,758` steps across `6 .bdrup.xz` shards) + CaDiCaL | [`CERT_kappa_sym_pm_33_PUSH6_1D_SOS_K59.json`](certificates/hj3r_upper/CERT_kappa_sym_pm_33_PUSH6_1D_SOS_K59.json), [`TWOSIDED_SUB571_n460`](certificates/hj3r_upper/CERT_HJsym33_TWOSIDED_SUB571_n460_ZERO_FLOAT.json), [`tau_max_33_le_40`](certificates/hj3r_upper/CERT_tau_max_33_PUSH6_le_40_ZERO_FLOAT.json), [`twosided_rainbow_gadgets_drup.json`](certificates/sat_unsat/twosided_rainbow_gadgets_drup.json), [`CERT_tau_max_42_le_16_ZERO_FLOAT.json`](certificates/hj42_upper/CERT_tau_max_42_le_16_ZERO_FLOAT.json), [`collapse_torus_and_6_invariants.json`](certificates/sat_unsat/collapse_torus_and_6_invariants.json) | [`code/independent_audit_twosided_and_taumax33.py`](code/independent_audit_twosided_and_taumax33.py), [`code/independent_audit_hj42_zero_float.py`](code/independent_audit_hj42_zero_float.py), [`code/sat_equivariant/verify_collapse_and_6_invariants.py`](code/sat_equivariant/verify_collapse_and_6_invariants.py) | [`BoundaryAndDichotomyTheorems.lean`](lean/HJBounds/BoundaryAndDichotomyTheorems.lean), [`CollapseAndBracketTheory.lean`](lean/HJBounds/CollapseAndBracketTheory.lean) |
| `κ_all(3, 4) = κ_sym(3, 4) ≤ 21,669,473` & `κ_all(3, 5) = κ_sym(3, 5) ≤ 3,240,088,745,232,689,175` | `21,985,371` & `3.2401537 × 10¹⁸` (`HJ - 1`) | Paper proof + Lean kernel + Exact | [`harmonic_gap_bracket_hj34.json`](certificates/hj3r_upper/harmonic_gap_bracket_hj34.json), [`hj35.json`](certificates/hj3r_upper/harmonic_gap_bracket_hj35.json) | [`code/verify_all.py`](code/verify_all.py) | `cert_kappa_all_3_4_le_21669473`, `cert_kappa_all_3_5_le_3240088745232689175` ([`HarmonicGapFrame.lean`](lean/HJBounds/HarmonicGapFrame.lean)), `indiscernible_boundary_insertion_t3` |
| A `C₄`-flip-equivariant line-free 2-colouring of `[4]¹³` (`T₁₃⁽⁴⁾`; another proof of `HJ(4, 2) ≥ 14`) | `—` | Lean kernel + Exact | [`CERT_t13c4_cms.json`](certificates/simplex/CERT_t13c4_cms.json) | [`code/verify_all.py`](code/verify_all.py) | `hj42_c4flip_ge_14`, `checkT13C4Equiv_true` ([`Witnesses.lean`](lean/HJBounds/Witnesses.lean)) |
| No `C₄`-flip colouring of `T₁₄⁽⁴⁾` (`64` cubes, `25.01M` RUP lines) and no `V₄`-flip colouring of `T₁₃⁽⁴⁾` (`16` cubes, `4.75M` RUP lines). Both classes are non-monotone (`C₄`-flip is empty when `4 ∣ n`, `V₄`-flip when `2 ∣ n`), so no threshold `HJ_G` is claimed | `—` | SAT + 2WL RUP-verified metadata (`25.01M` / `4.75M` lines) | [`T14_C4flip_drup_verified.json`](certificates/sat_unsat/T14_C4flip_drup_verified.json), [`equivariant_probes_v4_c2d.json`](certificates/sat_unsat/equivariant_probes_v4_c2d.json) | [`prove_t14c4_drup.py`](code/sat_equivariant/prove_t14c4_drup.py), [`resolve_v4_flip.py`](code/sat_equivariant/resolve_v4_flip.py) | `d4_conjugacy`, `tau02_preserves_c4flip`, `no_double_transposition_flip_even` |
| All `145` canonical coprime one-weight tuples `w = (0, w₁, w₂, D)`, `3 ≤ D ≤ 13`, give no line-free colouring of `T₁₄⁽⁴⁾` (UNSAT) | `—` | SAT solver (no proof file) + Exact tuple audit | [`T14_oneweight_D3_to_13_unsat.json`](certificates/sat_unsat/T14_oneweight_D3_to_13_unsat.json) | [`code/verify_all.py`](code/verify_all.py), [`wscan_finish_D11_12.py`](code/sat_equivariant/wscan_finish_D11_12.py) | `—` |
| Fixed-cell, outer-corner & normalizer equivariant structure (`C₃-rot`, `C₄-flip`, `C2d_flip`, `C2d_inv`) | `—` | Lean kernel | `—` (pure theorems) | `—` | [`EquivariantAlgebra.lean`](lean/HJBounds/EquivariantAlgebra.lean), [`SymmetricT2Parity.lean`](lean/HJBounds/SymmetricT2Parity.lean), [`PottsAndNormalizer.lean`](lean/HJBounds/PottsAndNormalizer.lean) |
| Number-On-Forehead `Exactly-N_t` two-sided corner bijection + `24` SAT witnesses | 1-sided Behrend / Chandra–Furst–Lipton | Lean kernel + Exact | [`nof_two_sided_certificates.json`](certificates/nof/nof_two_sided_certificates.json) | [`code/nof/verify_nof_two_sided.py`](code/nof/verify_nof_two_sided.py) | `nof_cylinder_bijection_3` ([`NOFCommunication.lean`](lean/HJBounds/NOFCommunication.lean)) |
| Universal carry-free `r`-adic torus & finite-bracket phase transition: `HJ^[r^(t-1)-1](t, r) = ∞` (all `t, r ≥ 2`), exact `κ_sym(3, 2) = κ_all(3, 2) = 3` (`HJ^[3](3, 2) = ∞` → `HJ_sym^[4](3, 2) = 4`), `K_inf(4, 2) ≥ 10` (`ℤ_11`), `W(4, 2) = 35` standard ceiling `K_max = 10`, `HJ_sym^[12](4, 2) = ∞` (`p = 13`), & `56,846`-palette `K=13` census | Threshold window mapping | Lean kernel + Exact + SAT | [`bracket_phase_transition.json`](certificates/sat_unsat/bracket_phase_transition.json) | [`code/sat_equivariant/verify_bracket_phase_transition.py`](code/sat_equivariant/verify_bracket_phase_transition.py) | `modular_ap_to_bracket_hj_infinite`, `radic_torus_bracket_hj_infinite`, `hj_sym_bracket4_3_2_unsat` ([`RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean)) |

Baseline unrestricted witnesses from [arXiv:2606.22155](https://arxiv.org/abs/2606.22155) (`HJ(3, 3) ≥ 22` in [`HJ33_T21_calibration.json`](certificates/simplex/HJ33_T21_calibration.json) and `HJ(4, 2) ≥ 14` in [`WCERT_t4r2n13_0-1-5-6.json`](certificates/simplex/WCERT_t4r2n13_0-1-5-6.json)) are also checked by the Lean kernel in [`Witnesses.lean`](lean/HJBounds/Witnesses.lean) (`hj33_sym_ge_22`, `hj42_ge_14_oneweight`). The colour-preserving action `C2d_inv = ⟨(12)(34)⟩` on `T₁₄⁽⁴⁾` remains open.

### (d) Rabung certificates, the one-weight asymptotic bound, and the `arXiv:2611.22205` archive

[`certificates/algebraic.json`](certificates/algebraic.json) holds 46 generalised Rabung certificates. Nineteen of them form Table 1 of [arXiv:2611.22205](https://arxiv.org/abs/2611.22205) (v1, `t ≤ 11`), three more are mentioned there (`(5, 6)` with `p = 33,223`, `(9, 3)`, `(10, 3)`), 14 are from the lower-bounds preprint (`(6, 3)`, `(7, 3)`, `(8, 2)`, `(8, 3)`, `(9, 2)`, `(10, 2)`, `(11, 2)` and `12 ≤ t ≤ 18` with two colours), and **10 improved Proposition 3 certificates were contributed by Alexander LaVerdi** ([`alexanderlvdi/new-records-2026-11`](https://github.com/alexanderlvdi/new-records-2026-11)): `HJ(6, 3) ≥ 8,012` (`p = 8,011`), `HJ(10, 2) ≥ 29,312`, `HJ(11, 2) ≥ 63,612`, `HJ(12, 2) ≥ 99,992`, `HJ(13, 2) ≥ 340,688`, `HJ(14, 2) ≥ 448,170`, `HJ(15, 2) ≥ 1,560,540`, `HJ(16, 2) ≥ 5,652,650`, `HJ(17, 2) ≥ 11,766,218`, and `HJ(18, 2) ≥ 23,646,674` (which also feed the simplex blow-up towers above across `47` cells; LaVerdi subsequently extended `alexanderlvdi/new-records-2026-11` on Nov 30, 2026 with `HJ(19, 2) ≥ 23,699,972` at `p = 23,699,971`). All are verifiable through both [`src/verify_all.py`](src/verify_all.py) and [`code/verify_all.py`](code/verify_all.py) (which check translates for `p ≤ 100,000`), while [`code/review/verify_rabung.py`](code/review/verify_rabung.py) checks all `61,445,656` translates and `palette_sha256` digests in ~25s. Here `W(r, k)` denotes the van der Waerden number with `r` colours first and arithmetic progression length `k` second.

| Bound | Previous | Verification | Certificate | Checker | Lean |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 46 Generalized Rabung bounds (`4 ≤ t ≤ 18`, up to `HJ(18, 2) ≥ 23,646,674`, incl. 10 records by **A. LaVerdi**) | Table 1 of `arXiv:2611.22205` (19 certificates); 14 preprint + 10 LaVerdi records | Exact | [`certificates/algebraic.json`](certificates/algebraic.json) | [`src/verify_all.py`](src/verify_all.py), [`code/verify_all.py`](code/verify_all.py), [`code/review/verify_rabung.py`](code/review/verify_rabung.py) | `—` |
| `HJ_ow(t, r) ≥ (1 - o(1)) · (log₂ r / (2(r-1))) · (t-1) r^(t-1)` | `Ω(rᵗ / t)` (vdW transfer) | Analytic + Exact (explicit checks) | `—` (formula check in `[10/12]`) | [`code/verify_all.py`](code/verify_all.py) | `—` |
| `W(8, 3) > 522`, `W(11, 3) > 1,193`, `W(17, 3) > 3,620` | `> 515`, `> 1,187`, `> 3,561` | Exact | [`certificates/vdw/`](certificates/vdw/) | [`src/verify_all.py`](src/verify_all.py), [`code/verify_all.py`](code/verify_all.py) | `—` |

Additional archived checks in [`code/verify_all.py`](code/verify_all.py) cover Polynomial Hales–Jewett witnesses ([`phj_certificates.json`](certificates/phj/phj_certificates.json), checked exhaustively by [`code/phj_and_vdw/verify_phj.py`](code/phj_and_vdw/verify_phj.py)), Graham–Rothschild subspace pigeonhole arithmetic (`gr_divisible_scales_tight`), and line-graph triangle counts on `[2]³`, `[2]⁴`, `[3]²`, `[3]³`, `[3]⁴` plus `|P(x)| ≥ 4` for `t ≥ 2, n ≥ 4` (`pencil_size_ge_4_all`).

---

## How each result is verified

We tag every result above with one of four verification levels:

1. **Lean kernel:** Proved in pure core Lean 4.35.0 (`zero Mathlib`, `zero sorry`, `zero native_decide` in the Tier-1 library [`lean/HJBounds.lean`](lean/HJBounds.lean), 18 modules, 332 source theorems [253 public, 79 helper], and 781 total `.thmInfo` kernel declarations: 162 constructive `[]`, 619 within `[propext, Classical.choice, Quot.sound]`), checked via `lake build HJBounds` and dynamically across every constant by `Lean.collectAxioms` in [`code/audit_lean_axioms.py`](code/audit_lean_axioms.py). Finite instances in Tier 1 (`decide`) rely exclusively on the Lean kernel reducer; optional Tier-2 certificate checks in [`HJBounds/AlgebraicCertificates.lean`](lean/HJBounds/AlgebraicCertificates.lean) (`16` zippers + negative control + `44` polychromatic blocks `h = 3..9` = 61 declarations) use `native_decide` and are kept separate.
2. **Exact:** Checked deterministically in arbitrary-precision integer or rational Python arithmetic (`int`, `fractions.Fraction`, multi-limb integer matrix products `L_int @ L_intᵀ` with exact integer/rational Gershgorin radii): [`code/independent_audit_hj42_thm3_zerotv.py`](code/independent_audit_hj42_thm3_zerotv.py) (`HJ(4, 2) ≤ HJ^[88](4, 2) ≤ 91`, 90-bit margin `+8.199327 × 10⁻⁶`), [`code/independent_audit_hjsym42_zerotv3d.py`](code/independent_audit_hjsym42_zerotv3d.py) (`HJ_sym(4, 2) ≤ 37`, 100-bit margin `+1.004572 × 10⁻⁵`, plus `K=35→37` [84-bit `+3.244563 × 10⁻⁵`], `K=30/25/22 → 38/45/59` and archived `38..44`), [`code/independent_audit_hjsym42_thm4b.py`](code/independent_audit_hjsym42_thm4b.py) (`HJ_sym^[20](4, 2) ≤ 483` [`+2.884475 × 10⁻⁶`] & `≤ 448` [90-bit `+5.900913 × 10⁻⁶`]), [`code/independent_audit_hjsym42_thm5.py`](code/independent_audit_hjsym42_thm5.py) (`HJ_sym^[20](4, 2) ≤ 196`, 88-bit 2-limb `int64` across `9,702` slices, margin `+2.972505 × 10⁻⁶`), [`code/independent_audit_hj42_zero_float.py`](code/independent_audit_hj42_zero_float.py) (`HJ^[85](4, 2) ≤ 150`, `HJ^[100] ≤ 140`, archived `HJ(4, 2) ≤ 132, 134, 136, 150`, `HJ_sym(4, 2) ≤ 48`, `K=40/35/30`, `[4]⁵` `Φ*_S5([4]⁵)=1/5` / `Φ*([4]⁵)≤148/1575`, and Machin-`π` `τ_max(4, 2) ≤ 16`), exact `[4]⁴` minimax sharpness `Φ*([4]⁴) = 1/15` in [`code/verify_all.py`](code/verify_all.py) (`CERT_CUBE4_PHI_EXACT_1_15.json`), exact multi-scale rational SOS + `K=137` 2D dual LP barrier + pruned curve `HJ_sym^[138..300](3, 3) ≤ 48,978..652` & unpruned `91,260..667` in [`code/independent_audit_kappa_sym33.py`](code/independent_audit_kappa_sym33.py), two-sided `κ_sym^±(3, 3) ≤ 58`, `K=58` 2D dual LP barrier, `HJ_sym^±(3, 3) ≤ 460`, & `τ_max(3, 3) ≤ 40` in [`code/independent_audit_twosided_and_taumax33.py`](code/independent_audit_twosided_and_taumax33.py), `decimal.Decimal` at 110 digits for multinomial moments, and finite enumeration of corners/translates/APs.
3. **Numerical:** Evaluated in IEEE-754 `float64` arithmetic by standalone scripts sharing zero code with any optimizer ([`code/independent_audit_classic_hj42_sdp.py`](code/independent_audit_classic_hj42_sdp.py), [`code/independent_audit_hjsym42_T2.py`](code/independent_audit_hjsym42_T2.py), [`code/independent_audit_simplex_hj42.py`](code/independent_audit_simplex_hj42.py), [`code/independent_audit_hj42.py`](code/independent_audit_hj42.py)). For `HJ(4, 2) ≤ 91`, `HJ^[85](4, 2) ≤ 150`, `HJ^[100](4, 2) ≤ 140`, `HJ_sym(4, 2) ≤ 37` (`K=35→37`), `HJ_sym^[20](4, 2) ≤ 196 / 448 / 483`, and archived `132..150` / `48`, the standalone zero-float auditors certify every bound deterministically, while pure zero-float rational bounds `HJ(4, 2) ≤ 10,688`, `HJ_sym(4, 2) ≤ 1,266`, `HJ^[46](4, 2) ≤ 128,335` (`κ_all(4, 2) ≤ 45`), `HJ_sym^[20](4, 2) ≤ 16,499` (`κ_sym(4, 2) ≤ 19`), `κ_all(3, 3) = κ_sym(3, 3) ≤ 137`, `HJ_sym^[138] ≤ 48,978`, `HJ_sym^[142] ≤ 7,509`, `HJ_sym^[160] ≤ 1,836`, and `HJ_sym^[300] ≤ 652` (plus `51,626 / 7,578 / 1,839`) are proved inside the Lean 4 kernel itself.
4. **SAT solver / RUP proof:** Settled by `CaDiCaL 1.9.5` / `Glucose 4.2` / `CaDiCaL 3.0.0`. Specifically: (i) [`T8_s6_p106_ge1.drup.gz`](certificates/sat_unsat/T8_s6_p106_ge1.drup.gz) (`46,896` steps), [`T11_s5_p166_ge1.drup.gz`](certificates/sat_unsat/T11_s5_p166_ge1.drup.gz) (`182,013` steps), [`T8_s16_ge1.drup.gz`](certificates/sat_unsat/T8_s16_ge1.drup.gz) (`37,329` steps), and [`T11_s5_ge1.drup.gz`](certificates/sat_unsat/T11_s5_ge1.drup.gz) (`101,410` steps) are archived directly in Git and checked by a zero-dependency 2WL RUP checker inside [`code/independent_audit_kappa_sym33.py`](code/independent_audit_kappa_sym33.py) (with `7,207,728` pruned 1S RUP steps across `14,022,334` proof lines in [`pruned_rainbow_gadgets_v28_drup.json`](certificates/sat_unsat/pruned_rainbow_gadgets_v28_drup.json)), while the 7 two-sided rainbow gadgets (`6,397,758` RUP steps across `twosided_rainbow_gadgets_drup.json` + 6 `.bdrup.xz` shards) are verified by freestanding C99 2WL BDRUP replay in [`code/independent_audit_twosided_and_taumax33.py`](code/independent_audit_twosided_and_taumax33.py); (ii) the `64`-cube `C₄-flip` UNSAT proof on `T₁₄⁽⁴⁾` (`25,011,349` DRUP lines), `16`-cube `V₄-flip` UNSAT proof on `T₁₃⁽⁴⁾` (`4,749,715` DRUP lines), and `C2d_inv` normalizer probes passed independent 2WL RUP verification with per-cube SHA-256 digests archived in [`T14_C4flip_drup_verified.json`](certificates/sat_unsat/T14_C4flip_drup_verified.json), [`equivariant_probes_v4_c2d.json`](certificates/sat_unsat/equivariant_probes_v4_c2d.json), and [`c2d_equivariant_resolution.json`](certificates/sat_unsat/c2d_equivariant_resolution.json); and (iii) the `105/105` rank-2 `(ℤ/14ℤ)²` UNSAT pairs, `145` `D ≤ 13` + `98/121` `D = 14..16` one-weight UNSAT runs, inductive `T₉..T₁₁` rainbow subcases, off-diagonal simplex certificates + census (`118 SAT, 24 UNSAT` incl. `18` C99 2WL DRUP proofs = `950,734` RUP steps), and finite-bracket phase transition / `56,846`-palette census are verified deterministically.

**Exact Lean coverage:** Lean 4 (`HJBounds`) proves the exact structural theorems (including `hypergraph_ramsey`, `simultaneous_hypergraph_ramsey`, `kappa_all_eq_kappa_sym_t3_iff`, `unconditional_HJ_bracket4_3_2_finite`, `unconditional_offdiag_322_bracket4_finite`, `offdiag_42_sym_bracket3_unsat`, `lavrov_exact_identity`, `lavrov_at_most_14_odd`, `T2_four_mono_pair_ceiling`, `fejer_riesz_sos_lower_bound`, `simplex4_orthogonal_decomp`, `tv_bounded_range`, `cholesky_gershgorin_psd`, `simplex_reweight_master_bridge`, `spaced_len_le_ceilDiv`, `harmonic_second_moment_bound`, `nof_cylinder_bijection_3`, `pottsCornerSum_dichotomy`, `potts_2d_psd_gram`, `d4_conjugacy`, `tau02_preserves_c4flip`, `hasBlueAdj2_iff_partial2`, `offdiag_*_lift`, `radic_torus_bracket_hj_infinite`, `hj_sym_bracket4_3_2_unsat`, `indiscernible_boundary_insertion_t3`, `collapse_implies_symmetric_hj_lower`, `torus_quotient_two_sided_3`, `collapse_lonely_vertex_bound`, `hj_diagonal_fixed_point`, `pebble_quotient_pos`, `large_corner_escapes_bulk`, `antipode_preserves_slice`) AND the pure-integer zero-float realizations (`cert_K20_exact_n16499` for `κ_sym(4,2) ≤ 19`, `cert_K60_exact_n1266` for `HJ_sym(4,2) ≤ 1,266`, `cert_fejer_K46_n128335` for `κ_all(4,2) ≤ 45`, `cert_fejer_K90_n10688` for `HJ(4,2) ≤ 10,688`, **`cert_kappa_sym_3_3_le_137`** for `κ_sym(3,3) ≤ 137`, **`cert_HJsym33_K138_le_48978`**, **`cert_HJsym33_K142_le_7509`**, **`cert_HJsym33_K160_le_1836`**, **`cert_HJsym33_K300_le_652`** [plus `51626/7578/1839`], `cert_HJ33_bracket_K554_eq_571`, `cert_kappa_all_3_3_le_464`, `cert_kappa_all_3_4_le_21669473`, and `cert_kappa_all_3_5_le_3240088745232689175`). The reductions from a line-free colouring on `[4]ⁿ` or `Tₙ⁽⁴⁾` to the finite-sum hypotheses are paper proofs checked in exact rationals by [`code/independent_audit_hj42_thm3_zerotv.py`](code/independent_audit_hj42_thm3_zerotv.py), [`code/independent_audit_hjsym42_zerotv3d.py`](code/independent_audit_hjsym42_zerotv3d.py), [`code/independent_audit_hjsym42_thm4b.py`](code/independent_audit_hjsym42_thm4b.py), [`code/independent_audit_hjsym42_thm5.py`](code/independent_audit_hjsym42_thm5.py), and [`code/independent_audit_hj42_zero_float.py`](code/independent_audit_hj42_zero_float.py) (and numerically on `[4]⁶` by [`code/verify_simplex_identities_4_6.py`](code/verify_simplex_identities_4_6.py)).

---

## Quick start

```bash
# Prerequisites: Python 3.10+ and NumPy (for upper-bound auditors). Optionally Lean 4.35.0 via elan.
pip install numpy

# 1. Lean 4.35.0 Tier-1 pure-kernel build + exhaustive CollectAxioms audit (~40s):
python code/audit_lean_axioms.py

# 2. Fast certificate suite skipping the dense upper-bound Cholesky audits (~40s):
python code/verify_all.py --skip-lean --skip-upper
# Expected final line: ALL VERIFICATIONS PASSED 100% (...s): ...

# 3. 100% zero-float Zero-TV & integer Gershgorin audits of HJ(4, 2) <= 91, HJ_sym(4, 2) <= 37, & HJ_sym^[20] <= 196 / 448 / 483:
python code/independent_audit_hj42_thm3_zerotv.py --self-test certificates/hj42_upper/CERT_HJ42_THM3_ZEROTV_n91.json
python code/independent_audit_hjsym42_zerotv3d.py --self-test certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_n37.json certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_K35_n37.json
python code/independent_audit_hjsym42_thm4b.py --self-test
python code/independent_audit_hjsym42_thm5.py --self-test certificates/hj42_upper/CERT_HJsym42_THM5_1D_K20_n196.json
python code/independent_audit_hj42_zero_float.py          # archived product-SDP n=134/136/150, n=48, K=40/35/30 & tau_max<=16

# 4. Zero-float multi-scale SOS, 2D dual barriers & two-sided / tau_max(3,3) C99 2WL BDRUP audits:
python code/independent_audit_kappa_sym33.py --skip-sat certificates/hj3r_upper/CERT_kappa33_2D_DUAL_BARRIER_K137.json
python code/independent_audit_kappa_sym33.py --skip-sat certificates/hj3r_upper/CERT_kappa33_PRUNED_SOS_K138.json
python code/independent_audit_kappa_sym33.py --skip-sat certificates/hj3r_upper/CERT_kappa33_PRUNED_FINITE_K138_N48978.json
python code/independent_audit_twosided_and_taumax33.py   # full 6,397,758-step C99 BDRUP replay + K=58 dual barrier + n=460 + tau_max<=40

# 5. Standalone full-dense Gershgorin audits of milestone HJ(4, 2) <= 276 (~26s) and <= 6,931 (~110s):
python code/independent_audit_simplex_hj42.py certificates/hj42_upper/CERT_HJ42_NONPARAM_n276.json
python code/independent_audit_hj42.py certificates/hj42_upper/CERT_HJ42_FINAL_BEST_n6931.json
# Note: CERT_HJ42_CHEV10_n340.json needs > 8 GB RAM in independent_audit_simplex_hj42.py.

# 6. Brute-force verification of Simplex, Product-SDP & T_2^(4) Parity Identities on [4]^6, [4]^5 & T_7^(4) (~2s):
python code/verify_simplex_identities_4_6.py
python code/verify_sym_T2_and_product_sdp.py

# 7. Backward-compatible arXiv:2611.22205 pure-stdlib verifier (~2s):
python src/verify_all.py

# 8. Review & cross-field verifiers (stdlib; the HJ(4,2) re-audits also use NumPy):
python code/review/verify_blowup_chain.py      # every cell of the blow-up tables (46 blocks used across 81 cells), negative control
python code/review/verify_zipper_theorem.py    # conditions (Z), (E), (G); C programs evaluate f and Psi directly
python code/review/verify_hj3_asymptotic.py    # frame recursion: r = 3 global minimum, lambda = r^2 2^r for r <= 14
python code/review/verify_frames_family.py     # two tightness colourings of frame families ((5,2) and (35,3))
python code/nof/verify_nof_two_sided.py        # NOF cylinder bijection, 24 two-sided witnesses & protocol simulator
python code/review/identities_bruteforce_4_5.py
python code/review/identities_symmetric_T2.py  # T_2^(4) five-corner lemma (all 2^10 colourings) & identities on T_8, T_9
python code/review/verify_recursion.py         # greedy Weil character-sum recursion & Fourier-L^1 optimality
python code/review/verify_rabung.py            # all 61,445,656 translates of the 46 Rabung certificates (~25 s)
python code/review/verify_kim_w46.py           # W(4,6) > 255,606; kim_w46_check.c checks all 6.5e9 progressions
python code/review/audit_hj42_independent.py certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n134.json # 0.3 GB RAM
python code/review/audit_hj42_independent.py certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n136.json # 0.3 GB RAM
python code/review/audit_hj42_independent.py certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n150.json # 0.3 GB RAM
python code/review/audit_hj42_independent.py certificates/hj42_upper/CERT_HJsym42_T2_FINSDP_n48.json # ~6s
python code/review/audit_hj42_independent.py certificates/hj42_upper/CERT_HJ42_NONPARAM_n276.json   # ~1.5 min, 0.3 GB
python code/review/audit_hj42_independent.py certificates/hj42_upper/CERT_HJ42_CHEV10_n340.json     # ~2.5 min, 0.6 GB
python code/review/audit_hj42_independent.py certificates/hj42_upper/CERT_HJ42_SIMPLEX_n420.json    # ~4 min, 1.2 GB
python code/off_diagonal/verify_offdiag_hj.py            # Off-diagonal HJ(k,2), HJ(3,3,2,2;4), HJ(k,3), B8 & Konig/Coset (118 SAT, 24 UNSAT incl. 18 C99 DRUPs)
python code/sat_equivariant/verify_bracket_phase_transition.py # Finite-bracket phase transition & 56,846-palette K=13 census
python code/sat_equivariant/verify_collapse_and_6_invariants.py # Collapse/torus rigidity, (Z/13Z)^3, (Z/14Z)^2, (Z/13Z)^2, T_22^(3)|_{1..17} & 6-invariant lab
```

---

## Methods

### 1. Type simplex reduction and base-`(n+1)` radix equivalence

<p align="center">
  <img src="illustrations/01_type_simplex_and_radix.svg" width="900" alt="Type simplex and radix equivalence">
</p>

Under coordinate-permutation invariance (`Sₙ`), each word `x ∈ [t]ⁿ` projects to its letter-count vector `type(x) = (a₁, …, aₜ)` in the `(t-1)`-simplex `Tₙ⁽ᵗ⁾`, while every combinatorial line of scale `k` and passive count `v ∈ T_{n-k}⁽ᵗ⁾` projects to an upward corner `{v + k e₁, …, v + k eₜ}`. Choosing base `B = n + 1` and weights `ω^rad = (0, 1, B, …, B^(t-2))` makes `a ↦ ⟨ω^rad, a⟩` injective on `Tₙ⁽ᵗ⁾` without carries, so symmetric colourings on `[t]ⁿ` coincide with one-weight colourings (`HJ_ow(t, r) = HJ_sym(t, r)`).

### 2. Zero-TV slice & 3D `S₄`-block collapse (`HJ(4, 2) ≤ 91`, `HJ_sym(4, 2) ≤ 37`, `HJ_sym^[20](4, 2) ≤ 196`, `κ_all(4, 2) ≤ 45`, `Φ*([4]⁴) = 1/15`)

<p align="center">
  <img src="illustrations/02_simplex_reweighted_hj42_276.svg" width="900" alt="Simplex-reweighted 3D Gaussian collapse">
</p>

On `[4]⁴`, Lavrov's 15-line star forces at least one even line (`44/90` pair-agreement cap, matched sharply by exact primal–dual minimax value `Φ*([4]⁴) = 1/15` in `CERT_CUBE4_PHI_EXACT_1_15.json`), while on `Tₙ⁽⁴⁾` the `5`-corner simplex `T₂⁽⁴⁾` triples the parity gap from `1/90` to `1/30` (`7/15` cap in `SymmetricT2Parity.lean`). Fixing `(u₂, u₃)` slices or decomposing full 3D `S₄`-orbit quadratic forms across the 10-SYT Jucys–Murphy blocks eliminates auxiliary product densities `h_M` and boundary total-variation residuals completely (`ZERO TV ERROR`), certifying **`HJ(4, 2) ≤ HJ^[88](4, 2) ≤ 91`** (Theorem III, `2,116` slices / `4,362` tuples, 90-bit Gershgorin), **`HJ_sym(4, 2) ≤ 37`** (Theorem III-3D, 100-bit Gershgorin; plus `K=35 → 37` [84-bit] and `K=30/25/22 → 38/45/59`), and **`HJ_sym^[20](4, 2) ≤ 483, ≤ 448, ≤ 196`** (Theorems IV/IVb/V, `9,702` slices), improving on the archived Shifted-Dirichlet `n = 134, 136, 150`, Gaussian `276`, and pure Lean kernel zero-float Fejér/SOS bounds (`κ_all(4, 2) ≤ 45`, `HJ(4, 2) ≤ 10,688`, `κ_sym(4, 2) ≤ 19`, `HJ_sym(4, 2) ≤ 1,266`, `τ_max(4, 2) ∈ [13, 16]`).

```math
\sum_{j=0}^{3} \left(u_j - \frac{M}{4}\right)^2 = \frac{1}{2}(u_0 - u_1)^2 + \frac{1}{2}(u_2 - u_3)^2 + \frac{1}{4}\left(2(u_0 + u_1) - M\right)^2
```

```math
\mathrm{LHS}_{\mathrm{lower}}^{\mathrm{simp}} = \sum_{m=1}^{n} \max\left(0,\; \frac{1}{2}\sum_{i < j} W_{ij}^{(m)} - \frac{1}{4}(\Lambda_m + \varepsilon_m)\right) - \frac{1}{2}\sum_k (t_k - p_k) \;>\; \frac{44}{90} + \frac{1}{6}\sum_k \sum_{u \in T_{n-k}^{(4)}} \max\big(0,\; p_k h_{n-k}(u) - \bar{\mu}_k(u)\big)
```

### 3. Frame valid-pair disjointness, harmonic-gap moments & multi-scale rainbow superposition (`HJ(3, 3) ≤ 571`, `κ_all(3, 3) = κ_sym(3, 3) ≤ 137`, `κ_all(3, 4) ≤ 21,669,473`)

<p align="center">
  <img src="illustrations/03_frame_and_sunflower_hj33_571.svg" width="900" alt="Frame valid-pair disjointness for HJ(3, r)">
</p>

Partitioning `[N]` into `r` blocks of sizes `n₁, …, n_r`, each block `k` defines split words `σ_k(p) = 1^p 2^(n_k - p)` and middle words `τ_k(p, q) = 1^p 3^(q - p) 2^(n_k - q)`. Tracking the exact minimum count `s_k` of valid `k`-frames across `E_k` possible colour/interval types via balanced-pair convexity `bp(T, P)` yields monochromatic forcing whenever `(n₁ + 1) s_{r-1} > E_{r-1}`:

```math
E_1 = \binom{n_r + 1}{2} r(r-1), \quad s_1 = \mathrm{bp}(n_r + 1, r), \qquad s_{k+1} = \mathrm{bp}\big(s_k(n_{r-k}+1), E_k\big), \quad E_{k+1} = \binom{n_{r-k}+1}{2} E_k(r-k-1)
```

For `r = 3`, `[446, 85, 40]` gives `HJ(3, 3) ≤ 571`, while tracking inner active-length moments (`harmonic_second_moment_bound` in `HarmonicGapFrame.lean`) certifies `κ_all(3, 4) ≤ 21,669,473` and `κ_all(3, 5) ≤ 3,240,088,745,232,689,175` (plus `κ_all(3, 3) ≤ 464`). On `Tₙ⁽³⁾`, superposing `120°` Potts vectors (`PottsAndNormalizer.lean`, `HypergraphRamseyAndSlicePotts.lean`) across `S₃`-orbit-pruned RUP/SAT-certified rainbow gadgets (`T₈|_{1..6} ≥ 1`, `T₁₁|_{1..5} ≥ 1`, `T₉|_{1..6,7} ≥ 2`, `T₁₁|_{1..6}` interior `≥ 4`, `T₁₁|_{1..8} ≥ 7`, `7,207,728` RUP steps) together with 3-letter indiscernible boundary insertion (`indiscernible_boundary_insertion_t3` + formalized `hypergraph_ramsey`) proves **`κ_all(3, 3) = κ_sym(3, 3) ≤ 137`**, **`HJ_sym^[138](3, 3) ≤ 51,626`**, **`HJ_sym^[142](3, 3) ≤ 7,578`**, and **`HJ_sym^[160](3, 3) ≤ 1,839`**.

### 4. Subgroup `m`-fold cyclic zippers (`m ∣ r`) and central-symmetry folding

<p align="center">
  <img src="illustrations/04_subgroup_mfold_cyclic_zipper.svg" width="900" alt="Subgroup m-fold cyclic zippers">
</p>

For prime `p ≡ 1 (mod r)` and any divisor `m ∣ r`, lifting `S ⊆ 𝔽_p` and slope tuple `ε ∈ ℤ_m^t` via the Chinese Remainder Theorem (`w̃_a ≡ s_a mod p`, `w̃_a ≡ ε_a mod m`) couples power-residue characters with additive subgroup modes `((r/m) q ε_a) mod r` over `(y, q) ∈ 𝔽_p × ℤ_m`. The `p`-adic palette `f(x) = χ(u mod p) + (r/m)(u mod m)` for `x = p^ν u` with `p ∤ u` (and `f(0) = 0`) uses the `p`-adic valuation of the level and requires besides Condition `(Z)` only `gcd(ε₂ - ε₁, …, εₜ - ε₁, m) = 1`. (A period-`mp` palette `Ψ` recolouring only the constant word `1^{mp}` also works under the stronger Condition `(G)` that `qε₂, …, qεₜ` are not all equal mod `m` for `1 ≤ q < m`; all 16 certificates satisfy `(Z)`, `(E)`, and `(G)`.) Central symmetry `c - S = S` halves the shift checks and reduces `t = 4, 5` candidates to `O(p)` canonical forms.

### 5. Decoupled simplex polychromatic blow-up (`π_q`)

<p align="center">
  <img src="illustrations/05_decoupled_simplex_blowup.svg" width="900" alt="Decoupled simplex polychromatic blow-up">
</p>

* **Decoupled simplex polychromatic blow-up (`π_q`):** Pairing coordinatewise floor projection `π_q : Tₙ⁽ᵗ⁾ → T_{⌊n/q⌋}⁽ᵗ⁾` (which preserves corners whenever `q ∣ k`) with a fine modular `(S_ω, h)`-polychromatic block modulo `q` (handling scales `q ∤ k`) proves `HJ_ow(t, r) ≥ q · HJ_ow(t, r - ⌈r/h⌉)` directly on the simplex without paying a `1/(t-1)` van der Waerden projection factor. Our `44` verified blocks span `h = 3..9` across `t = 6..18`, including non-symmetric `t = 12` `h = 5, 6` blocks (`q = 31, 13`), `(10, 5, 11)`, septimic `h = 7` (`q = 29, 43`), octic `h = 8` (`q = 17`), and nonic `h = 9` (`q = 19`) blocks yielding `r = 7, 8, 9` blow-ups up to **`HJ(18, 9) ≥ 1,119,937,991,563,780,784,925,802`** (`1.12 × 10²⁴`).

Detailed specifications of all methods are documented in [`docs/METHODS_AND_ALGORITHMS.md`](docs/METHODS_AND_ALGORITHMS.md).

---

## Building on this work

1. **Search for new primes, `m`-fold zippers, and polychromatic blocks (`code/algebraic_search/`):**
   ```bash
   g++ -O3 -std=c++17 code/algebraic_search/rabsearch_exhaustive.cpp -o build_rab
   ./build_rab 34033 6 out_5_6.json
   python code/algebraic_search/exhaust_mfold_numpy.py
   ```
   Use [`t5_progressive_central.py`](code/algebraic_search/t5_progressive_central.py) and [`t5_sym4core_scanner.py`](code/algebraic_search/t5_sym4core_scanner.py) to search for higher power-residue polychromatic blocks feeding the blow-up recursion.

2. **Search for simplex, one-weight, and van der Waerden witnesses (`code/phj_and_vdw/`):**
   ```bash
   sh src/build.sh
   ./build/simplex_warm_weighted 50 60 1 new_T50.json certificates/simplex/HJ34_T49_warm_start.json 1
   ./build/vdw_tabu 523 8 60 1 new_W523.json certificates/vdw/W_8_3_N522.json
   ```
   See also [`code/phj_and_vdw/simplex3_rot.cpp`](code/phj_and_vdw/simplex3_rot.cpp) (`C₃`-equivariant tabu search) and [`code/algebraic_search/oneweight_cms.py`](code/algebraic_search/oneweight_cms.py).

3. **Optimize and audit `HJ(4, 2)`, `HJ_sym(4, 2)`, and `HJ(3, r)` upper bounds (`code/upper_hj42/`, `code/upper_hj3r/`):**
   Edit and run [`solve_classic_dirichlet_sdp.py`](code/upper_hj42/solve_classic_dirichlet_sdp.py), [`solve_hjsym42_global_3d_sdp.py`](code/upper_hj42/solve_hjsym42_global_3d_sdp.py), [`solve_hjsym42_T2_sdp.py`](code/upper_hj42/solve_hjsym42_T2_sdp.py), [`solve_simplex_nonparam_hj42.py`](code/upper_hj42/solve_simplex_nonparam_hj42.py), [`harmonic_gap_frame_hj34_35.py`](code/upper_hj3r/harmonic_gap_frame_hj34_35.py), or [`solve_kappa_sym33_rainbow.py`](code/upper_hj3r/solve_kappa_sym33_rainbow.py), then audit any candidate JSON independently:
   ```bash
   python code/independent_audit_hjsym42_zerotv3d.py --self-test path/to/zerotv3d_cert.json
   python code/independent_audit_classic_hj42_sdp.py path/to/new_classic_hj42_cert.json
   python code/independent_audit_hjsym42_T2.py path/to/new_hjsym42_cert.json
   ```

4. **Attack open SAT & communication-complexity instances (`code/sat_equivariant/`, `code/nof/`):**
   [`code/sat_equivariant/equivariant_atlas.py`](code/sat_equivariant/equivariant_atlas.py) encodes the open `C2d_inv = ⟨(12)(34)⟩` action on `T₁₄⁽⁴⁾` (344 orbits), [`wscan_D3_12_exact.py`](code/sat_equivariant/wscan_D3_12_exact.py) runs exhaustive coprime one-weight scans, [`benchmark_exporter.py`](code/sat_equivariant/benchmark_exporter.py) exports standalone DIMACS CNF benchmarks, and [`code/nof/verify_nof_two_sided.py`](code/nof/verify_nof_two_sided.py) verifies two-sided corner-free NOF witnesses (see [`docs/OPEN_PROBLEMS_AND_DIRECTIONS.md`](docs/OPEN_PROBLEMS_AND_DIRECTIONS.md)).

---

## Repository layout

```text
hj-vdw-reproducibility/
├── README.md                           # Overview, verified bounds, quickstart, and methods
├── AGENTS.md                           # Automated agent / verification workflow and hygiene standards
├── CONTRIBUTING.md                     # Contribution and reproducibility checklist
├── LICENSE                             # MIT License
├── CITATION.cff                        # Software citation metadata (v2.13.0)
├── .zenodo.json                        # Zenodo metadata (Concept DOI 10.5281/zenodo.24297573)
├── requirements.txt                    # Python dependency list (numpy)
├── REFERENCES.md                       # Mathematical and software references
├── .gitattributes                      # Normalized LF endings under certificates/ (manifest hashes)
├── .github/workflows/verify.yml        # Automated CI: Lean build + CollectAxioms + verify_all + zero-TV/zero-float auditors + C99 BDRUP
├── lean/                               # Pure-kernel Lean 4.35.0 formal proof package
│   ├── lean-toolchain                  # leanprover/lean4:v4.35.0
│   ├── lakefile.toml                   # Lake configuration
│   ├── README.md                       # Formal architecture & CollectAxioms audit instructions
│   ├── HJBounds.lean                   # Tier 1 pure-kernel root (18 modules, 332 source theorems, 781 .thmInfo decls, zero sorry/native_decide)
│   └── HJBounds/                       # Basic, LavrovParity, SimplexReweight, SymmetricT2Parity, ExactFejerKappaAll,
│                                       # HarmonicGapFrame, SOSQuartic, SpectralBridge, HJ3rRecursion,
│                                       # EquivariantAlgebra, Witnesses, RadixAndBlowUp, NOFCommunication,
│                                       # PottsAndNormalizer, OffDiagonalHJ, CollapseAndBracketTheory,
│                                       # HypergraphRamseyAndSlicePotts, BoundaryAndDichotomyTheorems, AlgebraicCertificates (Tier 2: 61 decls)
├── certificates/                       # 168 indexed certificate, NPZ, DRUP, BDRUP & CNF files (manifest.json, 383,819,825 bytes)
│   ├── manifest.json                   # SHA-256 checksums and byte sizes
│   ├── algebraic.json                  # Backward-compatible mirror of algebraic/algebraic.json
│   ├── hj42_upper/                     # Zero-TV Thm III (91), Phi*([4]^4)=1/15, Phi*_S5([4]^5)=1/5, 3D Sym (37, K=35..22->37..59), Thms IV/IVb/V, K=85->150, K=100->140, n=132..150/47 Pareto, tau_max<=16, Fejer/SOS
│   ├── hj3r_upper/                     # Frame r=2..6, harmonic-gap (HJ^[554]<=571), K=137 & K=58 2D dual barriers, HJ_sym^[138..300]<=48,978..652 (unpruned 91,260..667), kappa_sym^pm<=58, HJ_sym^pm<=460, tau_max<=40
│   ├── algebraic/                      # 46 Rabung (incl. 10 A. LaVerdi), 16 m-fold zippers, 44 polychromatic blocks (h=3..9), 50 blow-ups, 90-cell blowup_chain.json (3 <= t <= 18, 2 <= r <= 9)
│   ├── off_diagonal/                   # Symmetry-reduced off-diagonal HJ(k,2), cubes/B9 DRUPs, HJ(3,3,2,2;4), HJ(4..7,3), collapse census, konig_and_coset_palettes.json, konig_unsat_drup.json.gz
│   ├── simplex/                        # 13 SAT simplex & one-weight witnesses
│   ├── sat_unsat/                      # Two-sided 6 .bdrup.xz shards (6.40M RUP steps), T8/T11 DRUPs, T14 C4-flip, T13 V4-flip & C2d_inv RUP metadata, D<=16 wscan, (Z/14Z)^2 & 6-invariant lab, CNFs
│   ├── nof/                            # Two-sided corner-free witnesses & NOF cylinder checks
│   ├── phj/                            # Polynomial Hales–Jewett certificates
│   └── vdw/                            # Van der Waerden 3-AP colourings
├── code/                               # Verifiers, zero-shared-code auditors, and search algorithms
│   ├── verify_all.py                   # Master verification script
│   ├── audit_lean_axioms.py            # Static lint + exhaustive Lean.collectAxioms kernel auditor (all 781 .thmInfo decls)
│   ├── independent_audit_hj42_thm3_zerotv.py # Zero-float 90-bit int Gershgorin auditor for Thm III HJ(4,2) <= 91
│   ├── independent_audit_hjsym42_zerotv3d.py # 100% zero-float 10-SYT JM Cholesky auditor for HJ_sym(4,2) <= 37 & K=35->37..K=22->59
│   ├── independent_audit_hjsym42_thm4b.py    # Zero-float auditor for Thms IV/IVb HJ_sym^[20](4,2) <= 483, 448
│   ├── independent_audit_hjsym42_thm5.py     # Zero-float 88-bit 2-limb int64 Cholesky auditor for Thm V HJ_sym^[20](4,2) <= 196
│   ├── independent_audit_hj42_zero_float.py  # 100% zero-float exact rational auditor for [4]^5 Phi*, K=85->150, archived n=134/136/150, HJ_sym<=48 & tau_max<=16
│   ├── independent_audit_classic_hj42_sdp.py # Zero-shared-code dense float64 auditor for archived Classic HJ(4,2) <= 134, 136, 150
│   ├── independent_audit_hjsym42_T2.py # Zero-shared-code dense float64 auditor for archived HJ_sym(4,2) <= 48 & bracket curve
│   ├── independent_audit_kappa_sym33.py # Pruned & baseline multi-scale exact Fraction SOS, K=137 2D dual barrier, finite-N curve & 2WL RUP auditor
│   ├── independent_audit_twosided_and_taumax33.py # C99 2WL BDRUP (6 shards) + K=58 2D dual barrier + kappa_sym^pm<=58 + HJ_sym^pm<=460 + tau_max(3,3)<=40 auditor
│   ├── independent_audit_simplex_hj42.py # Pure-NumPy dense auditor for HJ(4,2) <= 276 & 340
│   ├── independent_audit_hj42.py       # Pure-NumPy + 110-digit Decimal auditor for HJ(4,2) <= 6,931
│   ├── verify_simplex_identities_4_6.py # Brute-force check on [4]^6 of Identities 1 & 2
│   ├── verify_sym_T2_and_product_sdp.py # Brute-force check on [4]^5 & T_7^(4) of Product-SDP & T_2^(4) identities
│   ├── off_diagonal/                   # Symmetry-reduced off-diagonal HJ(k,2) solver & cube verifier
│   ├── nof/                            # Two-sided corner bijection, witness audit & NOF protocol simulator
│   ├── review/                         # Independent review verifiers (blow-up chain, zipper theorem, HJ(3,r) asymptotics, etc.)
│   ├── upper_hj42/                     # Shifted-Dirichlet SDP, Global 3D S_4-Block SDP, Sym T2 SDP, Exact Fejer, Simplex & Multinomial solvers
│   ├── upper_hj3r/                     # Frame, Harmonic-Gap (r=3,4,5) & Rainbow-Forcing kappa_sym(3,3) solvers
│   ├── algebraic_search/               # Rabung, m-fold zipper, C99 -O3 block & Rabung breakout scanners
│   ├── sat_equivariant/                # Orbit-quotient encoders, D=3..12 wscan, bracket phase transition, CNF exporter, Cube-and-Conquer & DRUP
│   └── phj_and_vdw/                    # C++ tabu search, CryptoMiniSat encoders, PHJ verifier
├── src/                                # Backward-compatible arXiv:2611.22205 scripts
├── docs/                               # BLUEPRINT.md, RESULTS_AND_TABLES.md, METHODS_AND_ALGORITHMS.md, OPEN_PROBLEMS_AND_DIRECTIONS.md
├── methods/METHODS.md                  # Backward-compatible arXiv:2611.22205 method notes
└── illustrations/                      # 6 standalone SVG figures (00_overview .. 05)
```

<details>
<summary>Certificate file formats (JSON, NPZ, DRUP, BDRUP &amp; CNF schemas across 168 indexed files)</summary>

* **`certificates/hj42_upper/`:**
  * Theorem III zero-TV classic slice-mixing (`CERT_HJ42_THM3_ZEROTV_n91.json` + `_data.npz`): `n = 91, K_R = 88, 4,362` active tuples (`min_c = 1, max_sum = 89`), compact `.npz` slice/orbit/diagonal weights (`90`-bit integer Gershgorin audited).
  * Exact `[4]⁴` minimax sharpness (`CERT_CUBE4_PHI_EXACT_1_15.json`): `7` `S₄`-orbits (`369` lines), `dual_multipliers = ["4/15", "2/5", "4/15", "1/15"]`, `4` XOR line-free witnesses proving `Φ*([4]⁴) = 1/15`.
  * Symmetric `T₂⁽⁴⁾` 3D Block SDP (`CERT_HJsym42_ZEROTV3D_n37.json`, `K35_n37`, `K30_n38`, `K25_n45`, `K22_n59`, archived `n38, n40, n42, n44` + `_weights.npz`): stores `n`, `K`/`D`, `tr_D_cert`, `d_orb`, and `.npz` gadget/slack weights (`y`, `r`).
  * Theorems IV, IVb & V `HJ_sym^[20](4, 2)` (`CERT_HJsym42_SZEGO_SOS_K20_n483.json`, `THM4B_FINITE_TOEP_K20_n448.json`, `THM5_1D_K20_n196.json` + `_data.npz`): exact Szegő Fejér–Riesz, per-`m` Toeplitz, and `9,702`-slice `int64` Cholesky certificates.
  * Archived Classic product-SDP (`CERT_HJ42_CLASSIC_SDP_n134.json`, `n136.json`, `n150.json` + `.npz`), Symmetric `T₂⁽⁴⁾` 1D slice SDP (`CERT_HJsym42_T2_FINSDP_n48.json` + `.npz`, `n49`, `BRACKET_K*`), Exact rational Fejér & SOS (`1266, 10688, 16499, 128335`), Simplex (`NONPARAM_n276`, `CHEV10_n340`), and Multinomial (`n6931`).
* **`certificates/hj3r_upper/`:** `frame_upper_bounds.json` (`r = 2..6`), `frames_family_colourings.json` (two frame-family tightness colourings checked by `code/review/verify_frames_family.py`), `harmonic_gap_bracket_hj33.json` (`(441, 85, 45)` giving `HJ(3, 3) ≤ HJ^[554](3, 3) ≤ 571`), `hj34.json`, `hj35.json`, `CERT_kappa33_PRUNED_SOS_K138.json` (`κ_all(3,3) = κ_sym(3,3) ≤ 137`, `HJ_sym^[138] ≤ 51,626`), `K142` (`HJ_sym^[142] ≤ 7,578`), `K160` (`HJ_sym^[160] ≤ 1,839`), `SHARPNESS_WITNESSES_PRUNED_V28.json`, and prior unpruned/single-gadget `CERT_kappa*.json`.
* **`certificates/algebraic/`:** `mfold_zipper_certificates.json` (`t, r, m, p, g, S, epsilon, crt_weights, HJ_lower_bound, kappa_ow_lower_bound`), `polychromatic_blocks_and_blowups.json` (`44` blocks `h = 3..9`, `50` blow-ups), `blowup_chain.json` (`90` cells across `3 ≤ t ≤ 18, 2 ≤ r ≤ 9`), `algebraic.json` (46 Rabung records, incl. 10 contributed by A. LaVerdi), `recursion.txt` (Weil primes).
* **`certificates/off_diagonal/`:** `offdiag_hj_k2_certificates.json` (`15` symmetry-reduced `T_n^(k)` records covering `k = 4, 6, 8, 9, 10, 11, 12`), `offdiag_hj_extensions.json` (`HJ(3, 3, 2, 2; 4) ≥ 12`, `HJ(k, 3)` for `k = 4..7`, and ordered-triple collapse thresholds), `collapse_and_symmetry_census.json`, `konig_and_coset_palettes.json` (`κ_{all,off}(3, 2^s) = 2..9`, König `B_8` `511` words, & `HJ_{sym,off}(3, 2^6) = 12 < 13`), and `konig_unsat_drup.json.gz` (`13` deterministic 2WL DRUP proofs).
* **`certificates/simplex/`:** `HJ3*.json` (`rows` strings of `Tₙ⁽³⁾` + `sha256_rows`), `CERT_t13*.json` (`cells`, `colours`), `WCERT_*.json` (`omega`, `palette` dict).
* **`certificates/sat_unsat/`, `nof/`, `phj/`, `vdw/`:** `T8_s6_p106_ge1.drup.gz`, `T11_s5_p166_ge1.drup.gz`, `pruned_rainbow_gadgets_v28_drup.json`, `T8_s16_ge1.drup.gz`, `T11_s5_ge1.drup.gz`, `new_rainbow_gadgets_drup_verified.json`, `T14_C4flip_64cubes_unsat.json`, `wscan_D3_12_n14_exact.json`, `bracket_phase_transition.json`, `collapse_torus_and_6_invariants.json`, DIMACS `.cnf` files `t14c4_independent.cnf` and `t22rot_independent.cnf`, `nof_two_sided_certificates.json`, `phj_certificates.json` (`cyclic`, `interval`, `exact`), and `W_*_3_N*.json` (`r, k=3, N, coloring`).

</details>

<details>
<summary>Lean 4.35.0 module index (18 Tier-1 pure-kernel modules + 1 Tier-2 module)</summary>

| Module | Selected Theorems | Role |
| :--- | :--- | :--- |
| [`HJBounds/Basic.lean`](lean/HJBounds/Basic.lean) | `lavrov_exact_identity`, `line_free_pair_identity`, `simplex_lift`, `oneWeight_lift` | Combinatorial lines, 4-point identity, simplex & one-weight lifts |
| [`HJBounds/LavrovParity.lean`](lean/HJBounds/LavrovParity.lean) | `card_perm4`, `lavrovDegree_even`, `lavrov_not_all_15_odd`, `lavrov_at_most_14_odd` | Parity argument across all 24 permutations in `S₄` |
| [`HJBounds/SOSQuartic.lean`](lean/HJBounds/SOSQuartic.lean) | `q0_nonneg`, `q0_ge_neg`, `q1_nonneg`, `q1_ge_neg` | Homogenized integer SOS proofs for `Q₀` and `Q₁` |
| [`HJBounds/SpectralBridge.lean`](lean/HJBounds/SpectralBridge.lean) | `gershgorin_quad_bound`, `cholesky_gershgorin_psd`, `chain_pair_lower_bound`, `hj42_contradiction_bridge` | Cholesky + Gershgorin residual PSD lower bound & contradiction bridge |
| [`HJBounds/SimplexReweight.lean`](lean/HJBounds/SimplexReweight.lean) | `simplex4_orthogonal_decomp`, `tv_bounded_range`, `chain_spin_pair_eq`, `simplex_reweight_master_bridge` | 3D orthogonal decomposition, finite-sum `1/6` TV bound, master bridge |
| [`HJBounds/SymmetricT2Parity.lean`](lean/HJBounds/SymmetricT2Parity.lean) | `T2_four_mono_pair_ceiling`, `fejer_riesz_sos_lower_bound`, `cert_K20_exact_n16499`, `cert_K60_exact_n1266`, `c3_rot_fixed_cell_obstruction`, `c4_flip_outer_corner_bichromatic` | `T₂⁽⁴⁾` 5-corner parity (`7/15` cap), finite Fejér–Riesz SOS, `κ_sym(4,2) ≤ 19`, `HJ_sym(4,2) ≤ 1,266`, and `C₃`-rot / `C₄`-flip obstructions |
| [`HJBounds/ExactFejerKappaAll.lean`](lean/HJBounds/ExactFejerKappaAll.lean) | `cert_fejer_K46_exact_realization`, `cert_fejer_K46_n128335`, `cert_fejer_K90_exact_realization`, `cert_fejer_K90_n10688`, `fejer_threshold_46_sharp` | Zero-float exact rational Fejér realizations proving `κ_all(4,2) ≤ 45` (`128,335`) & `HJ(4,2) ≤ 10,688` |
| [`HJBounds/HarmonicGapFrame.lean`](lean/HJBounds/HarmonicGapFrame.lean) | `six_sum_shifted_prod_eq`, `spaced_len_le_ceilDiv`, `harmonic_second_moment_bound`, `cert_kappa_all_3_3_le_464`, `cert_kappa_all_3_4_le_21669473`, `cert_kappa_all_3_5_le_3240088745232689175` | Spaced-set ceiling bound, 2nd-moment harmonic envelope, and `κ_all(3, r)` for `r = 3, 4, 5` |
| [`HJBounds/EquivariantAlgebra.lean`](lean/HJBounds/EquivariantAlgebra.lean) | `no_transposition_flip`, `no_double_transposition_flip_even`, `t14_no_C2d_flip` | Fixed-cell parity obstructions on `Tₙ⁽⁴⁾` |
| [`HJBounds/Witnesses.lean`](lean/HJBounds/Witnesses.lean) | `hj42_ge_14_oneweight`, `hj42_c4flip_ge_14`, `checkT13C4Equiv_true`, `hj33_sym_ge_22` | Pure-kernel `decide` verification of `T₁₃⁽⁴⁾` (`C₄`-flip + one-weight) & `T₂₁⁽³⁾` |
| [`HJBounds/HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean) | `top_block_pigeonhole`, `hj32_level_bound`..`hj36_level_bound`, `diagActive_disjoint` | Exact integer frame recursion `r = 2..6` & diagonal interval disjointness |
| [`HJBounds/RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean) | `radix_encoding_injective`, `simplex_quotient_step`, `crt_lift_mod_m`, `gr_divisible_scales_tight`, `pencil_size_ge_4_all`, `modular_ap_to_bracket_hj_infinite`, `radic_torus_bracket_hj_infinite`, `hj_sym_bracket4_3_2_unsat` | Radix injectivity, `π_q` step, CRT zipper congruences, GR scales, `|P(x)| ≥ 4`, universal carry-free `r`-adic torus `K`-bracket infinity, and 12-leaf `κ_sym(3, 2) = 3` proof |
| [`HJBounds/NOFCommunication.lean`](lean/HJBounds/NOFCommunication.lean) | `yes_point_in_cylinder3`, `cylinder_no_lt_N_iff_up_free`, `cylinder_no_gt_N_iff_down_free`, `nof_cylinder_bijection_3` | Exact cylinder-intersection / two-sided corner-free bijection for NOF `Exactly-N_3` |
| [`HJBounds/PottsAndNormalizer.lean`](lean/HJBounds/PottsAndNormalizer.lean) | `pottsCornerSum_dichotomy`, `potts_2d_psd_gram`, `d4_conjugacy`, `tau02_preserves_c4flip`, `tau02_preserves_upCornerFree4`, `normalizer_preserves_c2d_inv` | Rationalized `120°` Potts corner dichotomy, 2D Gram PSD bridge, and `D₄` normalizer symmetry breaking |
| [`HJBounds/OffDiagonalHJ.lean`](lean/HJBounds/OffDiagonalHJ.lean) | `hasBlueAdj2_iff_partial2`, `offdiag_simplex_lift`, `offdiag_oneWeight_lift`, `offdiag_ell_simplex_lift`, `offdiag_k3_simplex_lift`, `HJ4_3322_Lower`, `offdiag_3322_simplex_lift` | Contiguous 2-line / `ℓ`-line / 3-line & 4-colour `(3,3,2,2;4)` simplex/one-weight off-diagonal lifts (CFR Question D) |
| [`HJBounds/CollapseAndBracketTheory.lean`](lean/HJBounds/CollapseAndBracketTheory.lean) | `simplex_bracket_lift`, `indiscernible_boundary_insertion_t3`, `collapse_implies_symmetric_hj_lower`, `torus_quotient_two_sided_3`, `bulk_boundary_shell_lift`, `antipodal_product_two_sided`, `cert_kappa_sym_3_3_le_141`, `cert_HJsym33_K142_le_162789`, `cert_HJsym33_K160_le_4395` | 3-letter indiscernible boundary insertion (`κ_all(3,r) = κ_sym(3,r)`), critical-bracket cube symmetrization (`Collapse ⇒ HJ_sym = HJ`), torus NOF lift, bulk–shell lift, antipodal product, and pure-kernel multi-scale Potts SOS (`κ_sym(3,3) ≤ 141`, `HJ_sym^[160](3,3) ≤ 4,395`) |
| [`HJBounds/HypergraphRamseyAndSlicePotts.lean`](lean/HJBounds/HypergraphRamseyAndSlicePotts.lean) | `hypergraph_ramsey`, `simultaneous_hypergraph_ramsey`, `extract_order_indiscernibles_t3`, `unconditional_theorem1_bracket_transfer_t3`, `kappa_all_eq_kappa_sym_t3_iff`, `ordered_triple_boundary_insertion_t3`, `slice_sdp_potts_master_bridge`, `sym_bracket4_3_2_has_mono_line`, `unconditional_HJ_bracket4_3_2_finite`, `gallai_bracket4_3_3_infinite`, `offdiag_332_bracket6_infinite`, `unconditional_offdiag_322_bracket4_finite`, `pruned_gadget_shift_injective_3`, `cert_kappa_sym_3_3_le_137`, `cert_HJsym33_K138_le_48978`, `cert_HJsym33_K142_le_7509`, `cert_HJsym33_K160_le_1836`, `cert_HJsym33_K300_le_652` | Pure-kernel finite hypergraph Ramsey & simultaneous order-indiscernibles extraction closing Theorem 1 (`κ_all(3,r) = κ_sym(3,r)`), `κ_all(3,2) = 3`, ordered-triple transfer & exact thresholds, per-row slice Potts SOS bridge, and `S₃`-orbit-pruned SOS (`κ_sym(3,3) ≤ 137`, `HJ_sym^[138..300] ≤ 48,978..652` [plus `51,626/7,578/1,839`]) |
| [`HJBounds/BoundaryAndDichotomyTheorems.lean`](lean/HJBounds/BoundaryAndDichotomyTheorems.lean) | `collapse_lonely_vertex_bound`, `hj_diagonal_fixed_point`, `pebble_quotient_pos`, `torus_corner_lifts_to_simplex`, `shiftUp_shiftDown_id`, `large_corner_escapes_bulk`, `antipode_involutive`, `antipode_preserves_slice` | Lonely-vertex collapse bound, diagonal fixed-point & sharp `M = t(N-1)+1` pebble-quotient dichotomy, bulk–boundary shell escape & antipodal involution |
| [`HJBounds/AlgebraicCertificates.lean`](lean/HJBounds/AlgebraicCertificates.lean) | `thm_HJ_4_5_ge_1556` .. `thm_poly_block_18_9_19` | Tier 2 (`native_decide`): 16 `m`-fold zippers, negative control & 44 polychromatic blocks (`h = 3..9`) |

See [`lean/README.md`](lean/README.md) for `#print axioms` audit instructions.

</details>

---

## Publications and related repositories

* **Published upper-bounds companion preprint ([arXiv:2612.00469](https://arxiv.org/abs/2612.00469)):** Y. Mouhib, *Upper bounds and bracket ceilings for Hales–Jewett numbers: `HJ(4, 2) ≤ 134`, `HJ_sym(4, 2) ≤ 48`, and `HJ(3, r) < r^(2^r)`* (2026). All `v1` certificates from `arXiv:2612.00469` (Shifted-Dirichlet `n = 134..150`, `T₂⁽⁴⁾` parity `HJ_sym ≤ 48`, pure-kernel Fejér `κ_all(4, 2) ≤ 45`, `HJ(4, 2) ≤ 10,688`, `HJ(3, 3) ≤ 571`, `HJ(3, r) ≤ (1 + r⁻²) Π_r < r^(2^r)`, harmonic-gap ceilings `κ_all(3, 3..5)`, `r`-adic torus & exact `κ_sym(3, 2) = 3`, initial `κ_sym(3, 3) ≤ 159`) are archived here alongside our subsequent verified `v2.7–v2.13` tightenings: Theorem III profile-free zero-TV slice-mixing (`HJ(4, 2) ≤ HJ^[88](4, 2) ≤ 91`, plus active `HJ^[85](4, 2) ≤ 150`, `HJ^[100] ≤ 140`, DSIR `≤ 132`), exact `[4]⁴` & `S₅-[4]⁵` minimax sharpness (`Φ*([4]⁴) = 1/15`, `Φ*_S5([4]⁵) = 1/5`), Theorem III-3D 10-SYT Jucys–Murphy Cholesky (`HJ_sym(4, 2) ≤ 37`, brackets `K=35..22 → 37, 38, 45, 59`), Theorems IV/IVb/V (`HJ_sym^[20](4, 2) ≤ 483, 448, 196`), Machin-`π` torus ceiling (`τ_max(4, 2) ≤ 16`), 3-letter indiscernible boundary insertion & critical-bracket cube symmetrization (`κ_all(3, r) = κ_sym(3, r)`, `Collapse ⇒ HJ_sym = HJ`), `S₃`-orbit-pruned multi-scale `120°` Potts rainbow superposition (**`κ_all(3, 3) = κ_sym(3, 3) ≤ 137`** minimax-optimal via `K = 137` 2D dual barrier; sharp curve **`HJ_sym^[138..300] ≤ 48,978..652`** alongside Lean `48,978 / 7,509 / 1,836 / 652` and unpruned `91,260..667`), and two-sided **`κ_sym^±(3, 3) ≤ 58`** (`K=58` dual barrier), **`HJ_sym^±(3, 3) ≤ 460`**, & **`τ_max(3, 3) ≤ 40`** (`6,397,758`-step C99 BDRUP replay across 6 `.bdrup.xz` shards).
* **Forthcoming lower-bounds companion preprint (in preparation):** *Polychromatic blow-ups on the type simplex, cyclic zippers, and character-sum lower bounds for Hales–Jewett numbers*: decoupled simplex blow-ups with `44` power-residue blocks (`t = 6..18`, `h = 3..9`, pushing `r = 8, 9` up to **`HJ(18, 9) ≥ 1.12 × 10²⁴`**), off-diagonal `HJ(10, 2) ≥ 8 > 7 = G(10, 2)` refutation of CFR Open Question D alongside `HJ(9,2) ≥ 8`, `HJ(11,2) ≥ 9`, `HJ(12,2) ≥ 9`, `HJ(3,3,2,2;4) ≥ 12`, `HJ_sym(4,3) = 8`, `HJ(5,3) ≥ 11`, `HJ(6,3) ≥ 13`, and **`HJ(7, 3) ≥ 15`** (`OffDiagonalHJ.lean`), `p`-adic subgroup `m`-fold cyclic zippers (`HJ(4, 5) ≥ 1,556`, `HJ(4, 6) ≥ 3,838`), 14 newer Rabung certificates (`t ≤ 18`), sharpened Weil character-sum asymptotics & Fourier-`L¹` detector optimality, `C₃`-rotation simplex colourings, Green's corner-free asymptotics for `HJ(3, r)`, `W(4, 6) > 255,606`, and simultaneous Number-On-Forehead `Exactly-N_t` protocols.
* **Additional exploratory datasets archived here:** Polynomial Hales–Jewett witnesses `phj_certificates.json`, `24` small-`N` SAT two-sided NOF witnesses, and line-graph 4-clique-coherence checks are documented in [`docs/RESULTS_AND_TABLES.md`](docs/RESULTS_AND_TABLES.md).
* **Published companion preprint ([arXiv:2611.22205](https://arxiv.org/abs/2611.22205)):** Y. Mouhib, *More Lower Bounds for Hales–Jewett and van der Waerden Numbers*. Archived at backward-compatible paths `src/verify_all.py`, `certificates/algebraic.json`, `methods/METHODS.md`, and `REFERENCES.md`.
* **Earlier symmetric & SAT companion ([arXiv:2606.22155](https://arxiv.org/abs/2606.22155)):** Y. Mouhib, *Lower Bounds for the Hales–Jewett Numbers via Symmetric and One-Weight Colorings* (and ETH Zürich MSc Thesis). Code and DRAT-checked Gallai/Rado certificates live in [`ysmouhib/hj-certificates`](https://github.com/ysmouhib/hj-certificates) ([Zenodo DOI](https://doi.org/10.5281/zenodo.21537624)).
* **Contributed Proposition 3 Rabung certificates:** We thank **Alexander LaVerdi** ([`alexanderlvdi/new-records-2026-11`](https://github.com/alexanderlvdi/new-records-2026-11)) for sharing 10 larger-prime generalised Rabung certificates (`(6, 3)` and `(10..18, 2)`, up to `HJ(18, 2) ≥ 23,646,674`), archived in [`certificates/algebraic.json`](certificates/algebraic.json) and propagated through [`certificates/algebraic/blowup_chain.json`](certificates/algebraic/blowup_chain.json) (upstream `alexanderlvdi/new-records-2026-11` subsequently extended this series on Nov 30, 2026 to `HJ(19, 2) ≥ 23,699,972` at `p = 23,699,971`).
* **Interactive Explorer:** [The Hales–Jewett Explorer](https://ysmouhib.github.io/hales-jewett-explorer/) ([`ysmouhib/hales-jewett-explorer`](https://github.com/ysmouhib/hales-jewett-explorer)).

---

## Citation & License

Released under the [MIT License](LICENSE).

```bibtex
@misc{Mouhib2026Reproducibility,
  author       = {Younes Mouhib},
  title        = {Hales--Jewett numbers: certificates, verifiers and Lean~4 proofs (v2.13.0)},
  year         = {2026},
  publisher    = {GitHub / Zenodo},
  doi          = {10.5281/zenodo.24297573},
  howpublished = {\url{https://github.com/ysmouhib/hj-vdw-reproducibility}},
  note         = {Companion to arXiv:2612.00469, arXiv:2611.22205, arXiv:2606.22155, and the 2026 lower-bounds preprint}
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
