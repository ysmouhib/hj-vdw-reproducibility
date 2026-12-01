# Hales–Jewett numbers: certificates, verifiers and Lean 4 proofs

[![CI](https://github.com/ysmouhib/hj-vdw-reproducibility/actions/workflows/verify.yml/badge.svg)](https://github.com/ysmouhib/hj-vdw-reproducibility/actions/workflows/verify.yml)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20%28Zero%20sorry%29-blue.svg)](lean/lean-toolchain)
[![Python 3.10+](https://img.shields.io/badge/Python-3.10%2B%20%28Stdlib%20%2B%20NumPy%29-3776ab.svg)](requirements.txt)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24297573.svg)](https://doi.org/10.5281/zenodo.24297573)
[![arXiv](https://img.shields.io/badge/arXiv-2611.22205-b31b1b.svg)](https://arxiv.org/abs/2611.22205)
[![Live Explorer](https://img.shields.io/badge/Interactive%20Explorer-ysmouhib.github.io-1f6feb)](https://ysmouhib.github.io/hales-jewett-explorer/)

**Author:** Younes Mouhib (Independent Researcher · `ysmouhib@gmail.com`)

This repository archives certificates, independent Python verification scripts, search code, and a 17-module, 289-theorem (223 public, 66 helper; 656 total `.thmInfo` kernel declarations audited dynamically via `Lean.collectAxioms`) pure-kernel Lean 4.35.0 formal core (`HJBounds`, plus 57 Tier-2 `AlgebraicCertificates` theorems) for upper and lower bounds on the Hales–Jewett numbers `HJ(t, r)` and related Ramsey quantities (see [`docs/BLUEPRINT.md`](docs/BLUEPRINT.md) for the full dependency graph and claim-to-proof mapping). Together, the certificates and formal proofs establish `14 ≤ HJ(4, 2) ≤ 134` (`HJ^[118](4, 2) ≤ 134`; with coordinate-symmetric / one-weight threshold **`14 ≤ HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 38`** [milestones `40, 42, 44, 48`], symmetric brackets `HJ_sym^[40](4, 2) ≤ 50`, `HJ_sym^[35](4, 2) ≤ 51`, `HJ_sym^[30](4, 2) ≤ 59`, 3D torus ceiling `τ_max(4, 2) ∈ [11, 16]`, exhaustive `105/105` rank-2 `(ℤ/14ℤ)²` UNSAT at `K = 13`, and pure Lean kernel zero-float rational bounds `HJ(4, 2) ≤ 10,688` and `HJ_sym(4, 2) ≤ 1,266`), `22 ≤ HJ(3, 3) ≤ 571`, off-diagonal `HJ(10, 2) ≥ 8 > 7 = G(10, 2)` (unconditionally refuting Open Question D of Conlon–Farnsworth–Robertson, `arXiv:2607.18111`) along with `HJ(9, 2) ≥ 8`, `HJ(11, 2) ≥ 9`, `HJ(12, 2) ≥ 9`, `HJ(3, 3, 2, 2; 4) ≥ 12`, `HJ_sym(4, 3) = 8`, `HJ(5, 3) ≥ 11`, and `HJ(6, 3) ≥ 13`, bracket-line ceilings `κ_sym(3, 2) = κ_all(3, 2) = 3` (pure Lean kernel), **`κ_all(3, r) = κ_sym(3, r)` for all `r ≥ 2`** (proved unconditionally via `hypergraph_ramsey` + `indiscernible_boundary_insertion_t3` in `kappa_all_eq_kappa_sym_t3_iff`, yielding `unconditional_HJ_bracket4_3_2_finite` for `κ_all(3, 2) = 3`), **`κ_all(3, 3) = κ_sym(3, 3) ∈ [12, 141]`** (with pure-kernel & zero-float multi-scale Potts SOS bounds **`HJ_sym^[160](3, 3) ≤ 4,395`** and **`HJ_sym^[142](3, 3) ≤ 162,789`**, `1,026,335`-step C99 2WL RUP proofs across 4 new rainbow gadgets, `τ_max(3, 3) ≥ 12`, and two-sided `HJ_sym^±(3, 3) ≥ 18` / `HJ_rot^±(3, 3) = 18`), `κ_sym(4, 2) ∈ [12, 19]`, `κ_all(4, 2) ∈ [12, 45]`, `κ_all(3, 4) ≤ 21,669,473`, and `κ_all(3, 5) ≤ 3,240,088,745,232,689,175`, **Critical-Bracket Cube Symmetrization** (`collapse_implies_symmetric_hj_lower`: `Collapse ⇒ HJ_sym(t, r) = HJ_sym^±(t, r) = τ_max(t, r) = HJ(t, r)`), the Universal Carry-Free `r`-Adic Torus Theorem (`HJ^[r^(t-1)-1](t, r) = ∞` for all `t, r ≥ 2`) plus `K_inf(4, 2) ≥ 10` (`W(4, 2) = 35` standard-weight ceiling `K_max = 10` and `56,846`-palette `K=13` 1D census), tightened upper bounds for `HJ(3, 4)`, `HJ(3, 5)`, and `HJ(3, 6)`, new lower-bound constructions via subgroup `m`-fold cyclic zippers, `40` power-residue polychromatic blocks (`t = 6..18`, `h = 3..7`, incl. first septimic `h = 7` blocks pushing `HJ(18, 7), HJ(18, 8) ≥ 1.9187 × 10²¹`), `46` decoupled simplex blow-ups, and `C₃`-rotation simplex colourings, plus cross-field equivalences for Number-On-Forehead (`Exactly-N_t`) communication complexity and 120° Potts Gram / normalizer symmetry breaking. It serves as the companion repository to [arXiv:2611.22205](https://arxiv.org/abs/2611.22205) and two companion preprints (*Upper bounds and bracket ceilings for Hales–Jewett numbers* and *Polychromatic blow-ups on the type simplex, cyclic zippers, and character-sum lower bounds for Hales–Jewett numbers*); earlier lower-bound work (`HJ(3, 3) ≥ 22`, `HJ(4, 2) ≥ 14`) appears in [arXiv:2606.22155](https://arxiv.org/abs/2606.22155) and [`ysmouhib/hj-certificates`](https://github.com/ysmouhib/hj-certificates).

> [!NOTE]
> **Companion Preprints & Verification:** Section (d) (`src/verify_all.py`, `certificates/algebraic.json`, `certificates/vdw/`) accompanies the published preprint [arXiv:2611.22205](https://arxiv.org/abs/2611.22205) (building on [arXiv:2606.22155](https://arxiv.org/abs/2606.22155)). Sections (a) and (c) accompany *Upper bounds and bracket ceilings for Hales–Jewett numbers: HJ(4, 2) ≤ 134, HJ_sym(4, 2) ≤ 48, and HJ(3, r) < r^(2^r)* (2026), and Section (b) accompanies *Polychromatic blow-ups on the type simplex, cyclic zippers, and character-sum lower bounds for Hales–Jewett numbers* (in preparation); all Lean 4.35.0 and zero-float Python verification suites run in CI.

<p align="center">
  <img src="illustrations/00_overview.svg" width="940" alt="Repository architecture overview">
</p>

---

## Main results

Each result below separates the bound, its prior baseline in the literature or in [arXiv:2611.22205](https://arxiv.org/abs/2611.22205), and its verification level. See [How each result is verified](#how-each-result-is-verified) for the exact scope of each check.

### (a) Upper bounds

| Bound | Previous | Verification | Certificate | Checker | Lean |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `HJ(4, 2) ≤ HJ^[118](4, 2) ≤ 134` | `≤ 136`, `≤ 150` (`< 10¹¹`, [Lavrov 2016](https://arxiv.org/abs/1504.02753)) | Exact (`Fraction` / int) + Numerical | [`CERT_HJ42_CLASSIC_SDP_n134.json`](certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n134.json) + [`.npz`](certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n134_g.npz) | [`code/independent_audit_hj42_zero_float.py`](code/independent_audit_hj42_zero_float.py), [`code/independent_audit_classic_hj42_sdp.py`](code/independent_audit_classic_hj42_sdp.py), [`code/review/audit_hj42_independent.py`](code/review/audit_hj42_independent.py) | [`SimplexReweight.lean`](lean/HJBounds/SimplexReweight.lean), [`SpectralBridge.lean`](lean/HJBounds/SpectralBridge.lean), [`LavrovParity.lean`](lean/HJBounds/LavrovParity.lean) |
| `HJ(4, 2) ≤ HJ^[114](4, 2) ≤ 136` | `≤ 150` (and `< 10¹¹`, [Lavrov 2016](https://arxiv.org/abs/1504.02753)) | Exact (`Fraction` / int) + Numerical | [`CERT_HJ42_CLASSIC_SDP_n136.json`](certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n136.json) + [`.npz`](certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n136_g.npz) | [`code/independent_audit_hj42_zero_float.py`](code/independent_audit_hj42_zero_float.py), [`code/independent_audit_classic_hj42_sdp.py`](code/independent_audit_classic_hj42_sdp.py), [`code/review/audit_hj42_independent.py`](code/review/audit_hj42_independent.py) | [`SimplexReweight.lean`](lean/HJBounds/SimplexReweight.lean), [`SpectralBridge.lean`](lean/HJBounds/SpectralBridge.lean), [`LavrovParity.lean`](lean/HJBounds/LavrovParity.lean) |
| `HJ(4, 2) ≤ HJ^[126](4, 2) ≤ 150` | `< 10¹¹` ([Lavrov 2016](https://arxiv.org/abs/1504.02753)) | Exact (`Fraction` / int) + Numerical | [`CERT_HJ42_CLASSIC_SDP_n150.json`](certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n150.json) + [`.npz`](certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n150_g.npz) | [`code/independent_audit_hj42_zero_float.py`](code/independent_audit_hj42_zero_float.py), [`code/independent_audit_classic_hj42_sdp.py`](code/independent_audit_classic_hj42_sdp.py), [`code/review/audit_hj42_independent.py`](code/review/audit_hj42_independent.py) | [`SimplexReweight.lean`](lean/HJBounds/SimplexReweight.lean), [`SpectralBridge.lean`](lean/HJBounds/SpectralBridge.lean), [`LavrovParity.lean`](lean/HJBounds/LavrovParity.lean) |
| `HJ(4, 2) ≤ 10,688` | `< 10¹¹` ([Lavrov 2016](https://arxiv.org/abs/1504.02753)) | Lean kernel + Exact (`Fraction`) | [`EXACT_FEJER_K90_n10688.json`](certificates/hj42_upper/EXACT_FEJER_K90_n10688.json) | [`code/verify_all.py`](code/verify_all.py) | `cert_fejer_K90_n10688` ([`ExactFejerKappaAll.lean`](lean/HJBounds/ExactFejerKappaAll.lean)) |
| **`HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 38`** *(archived `≤ 40, 42, 44, 48`)* | `≤ 48` (`T₂` 1D slice SDP), `≤ 1,266` (zero-float SOS) | Lean kernel (`T₂` parity) + Exact (`Q` / 100-bit int Gershgorin, zero float) | [`CERT_HJsym42_ZEROTV3D_n38.json`](certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_n38.json) + [`.npz`](certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_n38_weights.npz) (`n40`, `n42`, `n44`) | [`code/independent_audit_hjsym42_zerotv3d.py`](code/independent_audit_hjsym42_zerotv3d.py) | `T2_four_mono_pair_ceiling` ([`SymmetricT2Parity.lean`](lean/HJBounds/SymmetricT2Parity.lean)), `radix_encoding_injective` |
| `HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 48` | `≤ 150` (unrestricted classic) | Exact (`Fraction` / int) + Numerical | [`CERT_HJsym42_T2_FINSDP_n48.json`](certificates/hj42_upper/CERT_HJsym42_T2_FINSDP_n48.json) + [`.npz`](certificates/hj42_upper/CERT_HJsym42_T2_FINSDP_n48_g.npz) | [`code/independent_audit_hj42_zero_float.py`](code/independent_audit_hj42_zero_float.py), [`code/independent_audit_hjsym42_T2.py`](code/independent_audit_hjsym42_T2.py), [`code/review/audit_hj42_independent.py`](code/review/audit_hj42_independent.py) | `T2_four_mono_pair_ceiling` ([`SymmetricT2Parity.lean`](lean/HJBounds/SymmetricT2Parity.lean)), [`SpectralBridge.lean`](lean/HJBounds/SpectralBridge.lean) |
| `HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 1,266` | `≤ 10,688` (zero-float classic) | Lean kernel + Exact (`Fraction`) | [`EXACT_RATIONAL_SOS_HJsym42_K60_n1266.json`](certificates/hj42_upper/EXACT_RATIONAL_SOS_HJsym42_K60_n1266.json) | [`code/verify_all.py`](code/verify_all.py) | `cert_K60_exact_n1266`, `cert_K60_elementary_n1297` ([`SymmetricT2Parity.lean`](lean/HJBounds/SymmetricT2Parity.lean)) |
| `HJ(3, 3) ≤ 571` | `3³⁶ + 732` (Conlon scheme, [arXiv:1810.09767](https://arxiv.org/abs/1810.09767)) | Paper proof + Lean (recursion arithmetic) + Exact | [`frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json) | [`code/verify_all.py`](code/verify_all.py) | `hj33_level_bound` ([`HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean)) |
| `HJ(3, 4) ≤ 21,985,372` | `≈ 1.1 × 10¹³⁰` (Conlon scheme) | Paper proof + Lean (recursion arithmetic) + Exact | [`frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json) | [`code/verify_all.py`](code/verify_all.py) | `hj34_level_bound` ([`HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean)) |
| `HJ(3, 5) ≤ 3,240,153,710,264,187,520` | `≈ 7.3 × 10⁹⁰⁵` (Conlon scheme) | Paper proof + Lean (recursion arithmetic) + Exact | [`frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json) | [`code/verify_all.py`](code/verify_all.py) | `hj35_level_bound` ([`HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean)) |
| `HJ(3, 6) ≤ 2.578606... × 10⁴³` | `≈ 8.0 × 10⁶⁰⁵⁰` (Conlon scheme) | Paper proof + Lean (recursion arithmetic) + Exact | [`frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json) | [`code/verify_all.py`](code/verify_all.py) | `hj36_level_bound` ([`HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean)) |

> [!NOTE]
> The exact integer for `r = 6` in [`frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json) is `25,786,061,996,950,059,084,152,353,272,059,494,870,024,756`. Earlier milestone `HJ(4, 2)` and `HJ_sym(4, 2)` certificates are also archived and audited: Simplex Nonparametric `S₄`-orbit ([`CERT_HJ42_NONPARAM_n276.json`](certificates/hj42_upper/CERT_HJ42_NONPARAM_n276.json), `HJ(4, 2) ≤ 276`), a compact 17.6 KB pure-JSON Chevalley-10 certificate ([`CERT_HJ42_CHEV10_n340.json`](certificates/hj42_upper/CERT_HJ42_CHEV10_n340.json), `HJ(4, 2) ≤ 340`, audited by [`code/independent_audit_simplex_hj42.py`](code/independent_audit_simplex_hj42.py)), a Multinomial SOS-quartic certificate ([`CERT_HJ42_FINAL_BEST_n6931.json`](certificates/hj42_upper/CERT_HJ42_FINAL_BEST_n6931.json), `HJ(4, 2) ≤ 6,931`, audited by [`code/independent_audit_hj42.py`](code/independent_audit_hj42.py)), `CERT_HJsym42_T2_FINSDP_n49.json` (`HJ_sym(4,2) ≤ 49`), and zero-float-audited symmetric bracket certificates **`HJ_sym^[40](4,2) ≤ 50`**, **`HJ_sym^[35](4,2) ≤ 51`**, and **`HJ_sym^[30](4,2) ≤ 59`** (alongside archived `51, 52, 62`) plus the zero-float Machin-`π` 3D torus certificate **`τ_max(4, 2) ≤ 16`** ([`CERT_tau_max_42_le_16_ZERO_FLOAT.json`](certificates/hj42_upper/CERT_tau_max_42_le_16_ZERO_FLOAT.json)). Asymptotically, let `Π_r = r^(2^(r-1)) · ∏_{i<r} (r-i)^(2^(r-1-i))`, the limit of the frame recursion for large blocks. Choosing `λ = r²·2ʳ` gives `HJ(3, r) ≤ (1 + r⁻²) Π_r < r^(2ʳ)` for `r ≥ 4`, hence `(HJ(3, r))^(2⁻ʳ) ≤ r - 1 - 1/r - 3/r² - 14/r³ + O(r⁻⁴)`; [`code/review/verify_hj3_asymptotic.py`](code/review/verify_hj3_asymptotic.py) runs that choice in exact integers for `r ≤ 14`.

### (b) New lower bounds (zippers, `40` polychromatic blocks, septimic `h = 7` blow-ups, `C₃`-rotation, and off-diagonal extensions)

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
| `9 ≤ t ≤ 18`, `3 ≤ r ≤ 8` (`40` `h = 3..7` blocks incl. first-ever `h = 7` septimic `q = 29, 43`, `h = 6` up to `q = 199` & non-sym `h = 5` up to `q = 401`, + LaVerdi `r = 2` bases, e.g. `HJ(18, 6) ≥ 4.462 × 10¹⁹`, `HJ(17, 7..8) ≥ 3.0915 × 10²⁰`, `HJ(18, 7..8) ≥ 1,918,695,312,053,969,231,914`) | Kim ([arXiv:2610.32000](https://arxiv.org/abs/2610.32000)) and previous `h = 3..6` chain | Exact + `native_decide` | [`blowup_chain.json`](certificates/algebraic/blowup_chain.json), [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | [`code/review/verify_blowup_chain.py`](code/review/verify_blowup_chain.py), [`code/verify_all.py`](code/verify_all.py) | `simplex_quotient_step`, Tier 2 `thm_poly_block_*` (`40` blocks) |
| `HJ(3, 4) ≥ 54` (`T₅₃⁽³⁾`), `HJ(3, 5) ≥ 86` (`T₈₅⁽³⁾`), `HJ(3, 6) ≥ 162` (`3 · HJ(3, 4)`), `HJ(3, 7) ≥ 174` (`T₁₇₃⁽³⁾`) | `51`, `85`, `117`, `172` | Exact | [`HJ34_T53_rot.json`](certificates/simplex/HJ34_T53_rot.json)..[`HJ37_T173_rot.json`](certificates/simplex/HJ37_T173_rot.json), [`blowup_chain.json`](certificates/algebraic/blowup_chain.json) | [`code/verify_all.py`](code/verify_all.py) | `simplex_lift` ([`Basic.lean`](lean/HJBounds/Basic.lean)) |
| Off-diagonal **`HJ(10, 2) ≥ 8 > 7 = G(10, 2)`** (refutes CFR Open Question D), `HJ(8, 2) ≥ 7`, `HJ(9, 2) ≥ 8`, `HJ(11, 2) ≥ 9`, `HJ(12, 2) ≥ 9`, `HJ_sym(4, 2) = 4`, `HJ_sym(6, 2) = 6`, **`HJ(3, 3, 2, 2; 4) ≥ 12`**, exact **`HJ_sym(4, 3) = 8`**, `HJ(5, 3) ≥ 11`, `HJ(6, 3) ≥ 13` | `G(10, 2) = 7` & `HJ(3,3,2,2;4) ≥ 11` ([arXiv:2607.18111](https://arxiv.org/abs/2607.18111)) | SAT solver (`28 SAT, 3 UNSAT`) + C99 cube brute force + Lean kernel | [`offdiag_hj_k2_certificates.json`](certificates/off_diagonal/offdiag_hj_k2_certificates.json), [`offdiag_hj_extensions.json`](certificates/off_diagonal/offdiag_hj_extensions.json) | [`code/off_diagonal/verify_offdiag_hj.py`](code/off_diagonal/verify_offdiag_hj.py) | `hasBlueAdj2_iff_partial2`, `offdiag_simplex_lift`, `offdiag_oneWeight_lift`, `offdiag_ell_simplex_lift`, `offdiag_k3_simplex_lift`, `HJ4_3322_Lower`, `offdiag_3322_simplex_lift` ([`OffDiagonalHJ.lean`](lean/HJBounds/OffDiagonalHJ.lean)) |

### (c) Restricted colouring classes, bracket-line ceilings (`κ_sym`, `κ_all`), and cross-field structures

| Bound / Structure | Previous | Verification | Certificate | Checker | Lean |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `κ_sym(4, 2) ≤ 19` (`HJ_sym^[20](4,2) ≤ 16,499`) | `< 10¹¹ - 1` (`≤ 47` from `HJ_sym ≤ 48`) | Lean kernel + Exact (`Fraction`) | [`EXACT_RATIONAL_SOS_HJsym42_K20_n16499.json`](certificates/hj42_upper/EXACT_RATIONAL_SOS_HJsym42_K20_n16499.json) | [`code/verify_all.py`](code/verify_all.py) | `cert_K20_exact_n16499`, `cert_K20_dominance_all` ([`SymmetricT2Parity.lean`](lean/HJBounds/SymmetricT2Parity.lean)) |
| `κ_all(4, 2) ≤ 45` (`HJ^[46](4,2) ≤ 128,335`) | `< 10¹¹ - 1` (`≤ 149` from `HJ ≤ 150`) | Lean kernel + Exact (`Fraction`) | [`EXACT_FEJER_K46_n128335.json`](certificates/hj42_upper/EXACT_FEJER_K46_n128335.json) | [`code/verify_all.py`](code/verify_all.py) | `cert_fejer_K46_n128335`, `cert_fejer_K46_exact_realization` ([`ExactFejerKappaAll.lean`](lean/HJBounds/ExactFejerKappaAll.lean)) |
| **`κ_all(3, 3) = κ_sym(3, 3) ≤ 141`** (`HJ_sym^[142](3,3) ≤ 162,789`, **`HJ_sym^[160](3,3) ≤ 4,395`**; single-gadget `≤ 159` [`70,996`], `≤ 175, 190, 260`; Harmonic-Gap `≤ 464`) | `≤ 159` (`κ_sym`) / `≤ 464` (`κ_all`) | Paper proof (Ramsey step) + Lean kernel (`indiscernible_boundary_insertion_t3`, `cert_kappa_sym_3_3_le_141`, `cert_HJsym33_K160_le_4395`) + Exact `Fraction` SOS + 2WL RUP (`T₁₁|_{1..5}`, `T₉|_{1..6,7}`, `T₁₀|_{1..6}`, `T₈|_{1..6}`) + SAT (`T₉..T₁₁|_{1..8}`) | [`CERT_kappa33_MULTISCALE_SOS.json`](certificates/hj3r_upper/CERT_kappa33_MULTISCALE_SOS.json), [`K160.json`](certificates/hj3r_upper/CERT_kappa33_MULTISCALE_SOS_K160.json), [`T11_s5_ge1.drup.gz`](certificates/sat_unsat/T11_s5_ge1.drup.gz), [`new_rainbow_gadgets_drup_verified.json`](certificates/sat_unsat/new_rainbow_gadgets_drup_verified.json) | [`code/independent_audit_kappa_sym33.py`](code/independent_audit_kappa_sym33.py) | [`CollapseAndBracketTheory.lean`](lean/HJBounds/CollapseAndBracketTheory.lean), [`PottsAndNormalizer.lean`](lean/HJBounds/PottsAndNormalizer.lean), [`HarmonicGapFrame.lean`](lean/HJBounds/HarmonicGapFrame.lean) |
| **`τ_max(4, 2) ≤ 16`** (`τ_max(4, 2) ∈ [11, 16]`), `105/105` `(ℤ/14ℤ)²` pairs UNSAT (`K = 13`), **`τ_max(3, 3) ≥ 12`** (`(ℤ/12ℤ)²`), `HJ_sym^±(3, 3) ≥ 18` (`HJ_rot^±(3, 3) = 18`), & **Collapse ⇒ `HJ_sym = HJ`** | `—` | Lean kernel (`collapse_implies_symmetric_hj_lower`, `torus_quotient_two_sided_3`) + Exact Machin-`π` `Fraction` + CaDiCaL Cube-and-Conquer | [`CERT_tau_max_42_le_16_ZERO_FLOAT.json`](certificates/hj42_upper/CERT_tau_max_42_le_16_ZERO_FLOAT.json), [`collapse_torus_and_6_invariants.json`](certificates/sat_unsat/collapse_torus_and_6_invariants.json) | [`code/independent_audit_hj42_zero_float.py`](code/independent_audit_hj42_zero_float.py), [`code/sat_equivariant/verify_collapse_and_6_invariants.py`](code/sat_equivariant/verify_collapse_and_6_invariants.py) | [`CollapseAndBracketTheory.lean`](lean/HJBounds/CollapseAndBracketTheory.lean) |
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

1. **Lean kernel:** Proved in pure core Lean 4.35.0 (`zero Mathlib`, `zero sorry`, `zero native_decide` in the Tier-1 library [`lean/HJBounds.lean`](lean/HJBounds.lean), 17 modules, 289 source theorems [223 public, 66 helper], and 656 total `.thmInfo` kernel declarations), checked via `lake build HJBounds` and dynamically across every constant by `Lean.collectAxioms` in [`code/audit_lean_axioms.py`](code/audit_lean_axioms.py). Finite instances in Tier 1 (`decide`) rely exclusively on the Lean kernel reducer; optional Tier-2 certificate checks in [`HJBounds/AlgebraicCertificates.lean`](lean/HJBounds/AlgebraicCertificates.lean) (`16` zippers + `40` polychromatic blocks + negative control) use `native_decide` and are kept separate.
2. **Exact:** Checked deterministically in arbitrary-precision integer or rational Python arithmetic (`fractions.Fraction`, integer matrix products `L_int @ L_intᵀ` with exact rational Gershgorin radii in [`code/independent_audit_hjsym42_zerotv3d.py`](code/independent_audit_hjsym42_zerotv3d.py) for `HJ_sym(4, 2) ≤ 38` [`margin = +1.557134 × 10⁻⁴`], `≤ 40` [`+2.446825 × 10⁻⁴`], `≤ 42` [`+8.844235 × 10⁻⁴`], `≤ 44` [`+5.971021 × 10⁻⁴`], and [`code/independent_audit_hj42_zero_float.py`](code/independent_audit_hj42_zero_float.py) for `HJ(4, 2) ≤ HJ^[118](4, 2) ≤ 134` [`margin = +8.807450 × 10⁻⁵`], `HJ(4, 2) ≤ HJ^[114](4, 2) ≤ 136` [`+6.508723 × 10⁻⁵`], `HJ(4, 2) ≤ 150` [`+8.5597 × 10⁻⁵`], `HJ_sym(4, 2) ≤ 48` [`+1.2849 × 10⁻⁴`], `HJ_sym^[40..30](4, 2) ≤ 50, 51, 59`, and Machin-`π` zero-float `τ_max(4, 2) ≤ 16`, exact multi-scale rational SOS `κ_all(3, 3) = κ_sym(3, 3) ≤ 141` + sharp `HJ_sym^[160](3, 3) ≤ 4,395` & `HJ_sym^[142](3, 3) ≤ 162,789` in [`code/independent_audit_kappa_sym33.py`](code/independent_audit_kappa_sym33.py), `decimal.Decimal` at 110 digits for multinomial moments, and finite enumeration of corners/translates/APs).
3. **Numerical:** Evaluated in IEEE-754 `float64` arithmetic by standalone scripts sharing zero code with any optimizer ([`code/independent_audit_classic_hj42_sdp.py`](code/independent_audit_classic_hj42_sdp.py) [`n = 134` margin `+9.162772 × 10⁻⁵`; `n = 136` `+6.738730 × 10⁻⁵`; `n = 150` `+8.9235 × 10⁻⁵`], [`code/independent_audit_hjsym42_T2.py`](code/independent_audit_hjsym42_T2.py), [`code/independent_audit_simplex_hj42.py`](code/independent_audit_simplex_hj42.py), [`code/independent_audit_hj42.py`](code/independent_audit_hj42.py)). For the flagship bounds `HJ(4, 2) ≤ 134`, `≤ 136`, `≤ 150`, and `HJ_sym(4, 2) ≤ 48` (plus `K = 40, 35, 30 → 50, 51, 59`), **both** the standalone `float64` auditors and the 100% zero-float integer/rational auditor [`code/independent_audit_hj42_zero_float.py`](code/independent_audit_hj42_zero_float.py) pass independently, while pure zero-float rational bounds `HJ(4, 2) ≤ 10,688`, `HJ_sym(4, 2) ≤ 1,266`, `HJ^[46](4, 2) ≤ 128,335` (`κ_all(4, 2) ≤ 45`), `HJ_sym^[20](4, 2) ≤ 16,499` (`κ_sym(4, 2) ≤ 19`), `κ_sym(3, 3) ≤ 141`, and `HJ_sym^[160](3, 3) ≤ 4,395` are proved inside the Lean 4 kernel itself.
4. **SAT solver / RUP proof:** Settled by `CaDiCaL 1.9.5` / `Glucose 4.2` / `CaDiCaL 3.0.0`. Specifically: (i) [`T8_s16_ge1.drup.gz`](certificates/sat_unsat/T8_s16_ge1.drup.gz) (`37,329` steps) and [`T11_s5_ge1.drup.gz`](certificates/sat_unsat/T11_s5_ge1.drup.gz) (`101,410` steps) are archived directly in Git and checked by a zero-dependency 2WL RUP checker inside [`code/independent_audit_kappa_sym33.py`](code/independent_audit_kappa_sym33.py) (alongside freestanding C99 2WL RUP verification of `T9_s6_ge2`, `T9_s7_ge2`, and `T10_s6_int_le2_bdry0` totaling `1,026,335` RUP steps in [`new_rainbow_gadgets_drup_verified.json`](certificates/sat_unsat/new_rainbow_gadgets_drup_verified.json)); (ii) the `64`-cube `C₄-flip` UNSAT proof on `T₁₄⁽⁴⁾` (`25,011,349` DRUP lines, `1.62 GB`) and `16`-cube `V₄-flip` UNSAT proof on `T₁₃⁽⁴⁾` (`4,749,715` DRUP lines) passed independent 2WL RUP verification (`RupCheck.cs` / Python 2WL) with per-cube SHA-256 digests archived in [`T14_C4flip_drup_verified.json`](certificates/sat_unsat/T14_C4flip_drup_verified.json) and [`equivariant_probes_v4_c2d.json`](certificates/sat_unsat/equivariant_probes_v4_c2d.json); and (iii) the `105/105` rank-2 `(ℤ/14ℤ)²` UNSAT pairs (`64` unbounded cubes on `6` hard pairs, [`collapse_torus_and_6_invariants.json`](certificates/sat_unsat/collapse_torus_and_6_invariants.json)), `145` one-weight runs (`T14_oneweight_D3_to_13_unsat.json`), inductive `T₉..T₁₁` rainbow subcases, off-diagonal simplex certificates ([`offdiag_hj_k2_certificates.json`](certificates/off_diagonal/offdiag_hj_k2_certificates.json), [`offdiag_hj_extensions.json`](certificates/off_diagonal/offdiag_hj_extensions.json)), and finite-bracket phase transition / `56,846`-palette census ([`bracket_phase_transition.json`](certificates/sat_unsat/bracket_phase_transition.json)) are re-playable directly.

**Exact Lean coverage:** Lean 4 (`HJBounds`) proves the exact structural theorems (`lavrov_exact_identity`, `lavrov_at_most_14_odd`, `T2_four_mono_pair_ceiling`, `fejer_riesz_sos_lower_bound`, `simplex4_orthogonal_decomp`, `tv_bounded_range`, `chain_spin_pair_eq`, `cholesky_gershgorin_psd`, `simplex_reweight_master_bridge`, `spaced_len_le_ceilDiv`, `six_sum_shifted_prod_eq`, `harmonic_second_moment_bound`, `nof_cylinder_bijection_3`, `pottsCornerSum_dichotomy`, `potts_2d_psd_gram`, `d4_conjugacy`, `tau02_preserves_c4flip`, `hasBlueAdj2_iff_partial2`, `offdiag_simplex_lift`, `offdiag_oneWeight_lift`, `offdiag_ell_simplex_lift`, `offdiag_k3_simplex_lift`, `HJ4_3322_Lower`, `offdiag_3322_simplex_lift`, `modular_ap_to_bracket_hj_infinite`, `radic_torus_bracket_hj_infinite`, `hj_sym_bracket4_3_2_unsat`, `simplex_bracket_lift`, `indiscernible_boundary_insertion_t3`, `collapse_implies_symmetric_hj_lower`, `torus_quotient_two_sided_3`, `bulk_boundary_shell_lift`, `antipodal_product_two_sided`) AND the pure-integer zero-float realizations (`cert_K20_exact_n16499` for `κ_sym(4,2) ≤ 19`, `cert_K60_exact_n1266` for `HJ_sym(4,2) ≤ 1,266`, `cert_fejer_K46_n128335` for `κ_all(4,2) ≤ 45`, `cert_fejer_K90_n10688` for `HJ(4,2) ≤ 10,688`, `cert_kappa_sym_3_3_le_141` for `κ_sym(3,3) ≤ 141`, `cert_HJsym33_K142_le_162789`, `cert_HJsym33_K160_le_4395` for `HJ_sym^[160](3,3) ≤ 4,395`, `cert_kappa_all_3_3_le_464`, `cert_kappa_all_3_4_le_21669473`, and `cert_kappa_all_3_5_le_3240088745232689175`). The reductions from a line-free colouring on `[4]ⁿ` or `Tₙ⁽⁴⁾` to those finite-sum hypotheses are paper proofs checked in exact rationals on `[4]⁵` and `T₇⁽⁴⁾` by [`code/independent_audit_hj42_zero_float.py`](code/independent_audit_hj42_zero_float.py) (and numerically on `[4]⁶` by [`code/verify_simplex_identities_4_6.py`](code/verify_simplex_identities_4_6.py)); Lean does **not** execute the large `1,419`-tuple / `134`-slice sums for `HJ(4, 2) ≤ 134` (or `n = 136, 150`) or `HJ_sym(4, 2) ≤ 48` (which are verified in exact Python `Fraction` arithmetic by `independent_audit_hj42_zero_float.py`).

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

# 3. 100% zero-float 3D S_4-block & per-slice rational audits of HJ_sym(4, 2) <= 38, HJ(4, 2) <= 134 & HJ_sym(4, 2) <= 48:
python code/independent_audit_hjsym42_zerotv3d.py --self-test certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_n38.json
python code/independent_audit_hj42_zero_float.py          # ~2m, < 1 GB RAM (~0.87 GB peak): zero-float exact rational audit of n=48, K=40/35/30 & n=134
python code/independent_audit_classic_hj42_sdp.py certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n134.json
python code/independent_audit_hjsym42_T2.py certificates/hj42_upper/CERT_HJsym42_T2_FINSDP_n48.json

# 4. Zero-float multi-scale SOS + standalone 2WL RUP audit of kappa_all(3, 3) = kappa_sym(3, 3) <= 141 (omit --skip-sat for full CaDiCaL replay):
python code/independent_audit_kappa_sym33.py --skip-sat certificates/hj3r_upper/CERT_kappa33_MULTISCALE_SOS.json
python code/independent_audit_kappa_sym33.py --skip-sat certificates/hj3r_upper/CERT_kappa33_MULTISCALE_SOS_K160.json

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
python code/off_diagonal/verify_offdiag_hj.py            # Off-diagonal HJ(k,2), HJ(3,3,2,2;4) & HJ(k,3) (28 SAT, 3 UNSAT)
python code/sat_equivariant/verify_bracket_phase_transition.py # Finite-bracket phase transition & 56,846-palette K=13 census
python code/sat_equivariant/verify_collapse_and_6_invariants.py # Collapse/torus rigidity, (Z/14Z)^2 105-pair UNSAT, (Z/12Z)^2 & 6-invariant lab
```

---

## Methods

### 1. Type simplex reduction and base-`(n+1)` radix equivalence

<p align="center">
  <img src="illustrations/01_type_simplex_and_radix.svg" width="900" alt="Type simplex and radix equivalence">
</p>

Under coordinate-permutation invariance (`Sₙ`), each word `x ∈ [t]ⁿ` projects to its letter-count vector `type(x) = (a₁, …, aₜ)` in the `(t-1)`-simplex `Tₙ⁽ᵗ⁾`, while every combinatorial line of scale `k` and passive count `v ∈ T_{n-k}⁽ᵗ⁾` projects to an upward corner `{v + k e₁, …, v + k eₜ}`. Choosing base `B = n + 1` and weights `ω^rad = (0, 1, B, …, B^(t-2))` makes `a ↦ ⟨ω^rad, a⟩` injective on `Tₙ⁽ᵗ⁾` without carries, so symmetric colourings on `[t]ⁿ` coincide with one-weight colourings (`HJ_ow(t, r) = HJ_sym(t, r)`).

### 2. Simplex-reweighted Dirichlet & Zero-TV 3D `S₄`-block collapse (`HJ(4, 2) ≤ 134`, `HJ_sym(4, 2) ≤ 38`, `κ_all(4, 2) ≤ 45`)

<p align="center">
  <img src="illustrations/02_simplex_reweighted_hj42_276.svg" width="900" alt="Simplex-reweighted 3D Gaussian collapse">
</p>

On `[4]⁴`, Lavrov's 15-line star forces at least one even line (`44/90` pair-agreement cap), and sampling passive letters directly on `T_{n-Σa}⁽⁴⁾` from `S₄`-symmetric densities `g_a` replaces i.i.d. multinomial concentration (`O(√n)`) by macroscopic simplex width `σ = Θ(n)`. Against any product target `h_M(u) ∝ ∏_{j=0}^3 f(u_j)` on `T_M⁽⁴⁾` (a Shifted-Dirichlet gauge `f(u) = ((u + 20)/(154))^{2.07}` with `1,419` active tuples, `K_R = 127`, effective support `K_eff = 118`, and deep C99 RL/TVMD refinement for `HJ(4, 2) ≤ HJ^[118](4, 2) ≤ 134` — alongside `136`, wall-vanishing `0.5`-shifted Dirichlet for `150`, 3D Gaussian for `276`, and uniform simplex with exact rational Fejér weights for pure-kernel `κ_all(4, 2) ≤ 45` and `HJ(4, 2) ≤ 10,688`), fixing `m = u₀ + u₁` decouples the 3D simplex expectation cleanly into independent 1D maximal-chain slices over `[1, n]`. On `Tₙ⁽⁴⁾` itself, replacing `[4]⁴` by the `5`-corner simplex `T₂⁽⁴⁾` triples the parity gap from `1/90` to `1/30` (`7/15` cap in `SymmetricT2Parity.lean`), certifying `τ_max(4, 2) ≤ 16`, `κ_sym(4, 2) ≤ 19`, pure-kernel `HJ_sym(4, 2) ≤ 1,266`, symmetric brackets `HJ_sym^[40](4,2) ≤ 50`, `HJ_sym^[35](4,2) ≤ 51`, `HJ_sym^[30](4,2) ≤ 59` (plus archived `51, 52, 62`), and `HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 48` via 1D slice SDP — and optimizing `S₄`-orbit gadget/slack weights directly in full 3D (`ZERO TV ERROR`) across the 10-SYT Jucys–Murphy blocks cuts the zero-float bound all the way to **`HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 38`** (with archived milestones `≤ 40, 42, 44`).

```math
\sum_{j=0}^{3} \left(u_j - \frac{M}{4}\right)^2 = \frac{1}{2}(u_0 - u_1)^2 + \frac{1}{2}(u_2 - u_3)^2 + \frac{1}{4}\left(2(u_0 + u_1) - M\right)^2
```

```math
\mathrm{LHS}_{\mathrm{lower}}^{\mathrm{simp}} = \sum_{m=1}^{n} \max\left(0,\; \frac{1}{2}\sum_{i < j} W_{ij}^{(m)} - \frac{1}{4}(\Lambda_m + \varepsilon_m)\right) - \frac{1}{2}\sum_k (t_k - p_k) \;>\; \frac{44}{90} + \frac{1}{6}\sum_k \sum_{u \in T_{n-k}^{(4)}} \max\big(0,\; p_k h_{n-k}(u) - \bar{\mu}_k(u)\big)
```

### 3. Frame valid-pair disjointness, harmonic-gap moments & multi-scale rainbow superposition (`HJ(3, 3) ≤ 571`, `κ_all(3, 3) = κ_sym(3, 3) ≤ 141`, `κ_all(3, 4) ≤ 21,669,473`)

<p align="center">
  <img src="illustrations/03_frame_and_sunflower_hj33_571.svg" width="900" alt="Frame valid-pair disjointness for HJ(3, r)">
</p>

Partitioning `[N]` into `r` blocks of sizes `n₁, …, n_r`, each block `k` defines split words `σ_k(p) = 1^p 2^(n_k - p)` and middle words `τ_k(p, q) = 1^p 3^(q - p) 2^(n_k - q)`. Tracking the exact minimum count `s_k` of valid `k`-frames across `E_k` possible colour/interval types via balanced-pair convexity `bp(T, P)` yields monochromatic forcing whenever `(n₁ + 1) s_{r-1} > E_{r-1}`:

```math
E_1 = \binom{n_r + 1}{2} r(r-1), \quad s_1 = \mathrm{bp}(n_r + 1, r), \qquad s_{k+1} = \mathrm{bp}\big(s_k(n_{r-k}+1), E_k\big), \quad E_{k+1} = \binom{n_{r-k}+1}{2} E_k(r-k-1)
```

For `r = 3`, `[446, 85, 40]` gives `HJ(3, 3) ≤ 571`, while tracking inner active-length moments (`harmonic_second_moment_bound` in `HarmonicGapFrame.lean`) certifies `κ_all(3, 4) ≤ 21,669,473` and `κ_all(3, 5) ≤ 3,240,088,745,232,689,175` (plus `κ_all(3, 3) ≤ 464`). On `Tₙ⁽³⁾`, superposing `120°` Potts vectors (`PottsAndNormalizer.lean`, `CollapseAndBracketTheory.lean`) across five RUP/SAT-certified rainbow gadgets (`T₁₁|_{1..5} ≥ 1`, `T₉|_{1..6} ≥ 2`, `T₉|_{1..7} ≥ 2`, `T₁₀|_{1..6} ≥ 3`, `T₁₁|_{1..8} ≥ 7`) together with 3-letter indiscernible boundary insertion (`indiscernible_boundary_insertion_t3`) proves **`κ_all(3, 3) = κ_sym(3, 3) ≤ 141`**, **`HJ_sym^[142](3, 3) ≤ 162,789`**, and **`HJ_sym^[160](3, 3) ≤ 4,395`**.

### 4. Subgroup `m`-fold cyclic zippers (`m ∣ r`) and central-symmetry folding

<p align="center">
  <img src="illustrations/04_subgroup_mfold_cyclic_zipper.svg" width="900" alt="Subgroup m-fold cyclic zippers">
</p>

For prime `p ≡ 1 (mod r)` and any divisor `m ∣ r`, lifting `S ⊆ 𝔽_p` and slope tuple `ε ∈ ℤ_m^t` via the Chinese Remainder Theorem (`w̃_a ≡ s_a mod p`, `w̃_a ≡ ε_a mod m`) couples power-residue characters with additive subgroup modes `((r/m) q ε_a) mod r` over `(y, q) ∈ 𝔽_p × ℤ_m`. The `p`-adic palette `f(x) = χ(u mod p) + (r/m)(u mod m)` for `x = p^ν u` with `p ∤ u` (and `f(0) = 0`) uses the `p`-adic valuation of the level and requires besides Condition `(Z)` only `gcd(ε₂ - ε₁, …, εₜ - ε₁, m) = 1`. (A period-`mp` palette `Ψ` recolouring only the constant word `1^{mp}` also works under the stronger Condition `(G)` that `qε₂, …, qεₜ` are not all equal mod `m` for `1 ≤ q < m`; all 16 certificates satisfy `(Z)`, `(E)`, and `(G)`.) Central symmetry `c - S = S` halves the shift checks and reduces `t = 4, 5` candidates to `O(p)` canonical forms.

### 5. Decoupled simplex polychromatic blow-up (`π_q`)

<p align="center">
  <img src="illustrations/05_decoupled_simplex_blowup.svg" width="900" alt="Decoupled simplex polychromatic blow-up">
</p>

* **Decoupled simplex polychromatic blow-up (`π_q`):** Pairing coordinatewise floor projection `π_q : Tₙ⁽ᵗ⁾ → T_{⌊n/q⌋}⁽ᵗ⁾` (which preserves corners whenever `q ∣ k`) with a fine modular `(S_ω, h)`-polychromatic block modulo `q` (handling scales `q ∤ k`) proves `HJ_ow(t, r) ≥ q · HJ_ow(t, r - ⌈r/h⌉)` directly on the simplex without paying a `1/(t-1)` van der Waerden projection factor. Our `40` verified blocks span `h = 3..7` across `t = 6..18`, including non-symmetric `t = 12` `h = 5, 6` blocks (`q = 31, 13`) and first-ever `h = 7` septimic blocks (`q = 29, 43`) yielding `r = 7, 8` blow-ups up to `HJ(18, 7), HJ(18, 8) ≥ 1,918,695,312,053,969,231,914`.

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
├── CITATION.cff                        # Software citation metadata (v2.8.0)
├── .zenodo.json                        # Zenodo metadata (Concept DOI 10.5281/zenodo.24297573)
├── requirements.txt                    # Python dependency list (numpy)
├── REFERENCES.md                       # Mathematical and software references
├── .gitattributes                      # Normalized LF endings under certificates/ (manifest hashes)
├── .github/workflows/verify.yml        # Automated CI: Lean build + CollectAxioms + verify_all + zero-float & dense auditors
├── lean/                               # Pure-kernel Lean 4.35.0 formal proof package
│   ├── lean-toolchain                  # leanprover/lean4:v4.35.0
│   ├── lakefile.toml                   # Lake configuration
│   ├── README.md                       # Formal architecture & CollectAxioms audit instructions
│   ├── HJBounds.lean                   # Tier 1 pure-kernel root (17 modules, 289 source theorems, zero sorry/native_decide)
│   └── HJBounds/                       # Basic, LavrovParity, SimplexReweight, SymmetricT2Parity, ExactFejerKappaAll,
│                                       # HarmonicGapFrame, SOSQuartic, SpectralBridge, HJ3rRecursion,
│                                       # EquivariantAlgebra, Witnesses, RadixAndBlowUp, NOFCommunication,
│                                       # PottsAndNormalizer, OffDiagonalHJ, CollapseAndBracketTheory,
│                                       # HypergraphRamseyAndSlicePotts, AlgebraicCertificates (Tier 2)
├── certificates/                       # 104 indexed certificate, NPZ, DRUP & CNF files (manifest.json, 106,746,803 bytes)
│   ├── manifest.json                   # SHA-256 checksums and byte sizes
│   ├── algebraic.json                  # Backward-compatible mirror of algebraic/algebraic.json
│   ├── hj42_upper/                     # Classic SDP (134, 136, 150), Zero-TV 3D Sym (38, 40, 42, 44), Sym T2 (48..49, K=30..40), tau_max<=16, Fejer/SOS, Simplex, Mult.
│   ├── hj3r_upper/                     # Frame partitions (r = 2..6), frame-family colourings, harmonic-gap (r = 3,4,5), multi-scale Potts SOS kappa_all=kappa_sym<=141 (HJ_sym^[160]<=4395), <=159..285
│   ├── algebraic/                      # 46 Rabung (incl. 10 A. LaVerdi), 16 m-fold zippers, 40 polychromatic blocks (h=3..7), 46 blow-ups, blowup_chain.json (3 <= t <= 18, 2 <= r <= 8)
│   ├── off_diagonal/                   # Symmetry-reduced T_n^(k) off-diagonal HJ(k,2), HJ(3,3,2,2;4) & HJ(k,3) witnesses (Question D refutation)
│   ├── simplex/                        # 13 SAT simplex & one-weight witnesses
│   ├── sat_unsat/                      # T8 & T11 2WL RUP traces (.drup.gz), 4-gadget RUP metadata, T14 C4-flip & T13 V4-flip RUP metadata, (Z/14Z)^2 105-pair UNSAT & 6-invariant lab, CNFs
│   ├── nof/                            # Two-sided corner-free witnesses & NOF cylinder checks
│   ├── phj/                            # Polynomial Hales–Jewett certificates
│   └── vdw/                            # Van der Waerden 3-AP colourings
├── code/                               # Verifiers, zero-shared-code auditors, and search algorithms
│   ├── verify_all.py                   # Master verification script
│   ├── audit_lean_axioms.py            # Static lint + exhaustive Lean.collectAxioms kernel auditor (all 656 .thmInfo decls)
│   ├── independent_audit_hjsym42_zerotv3d.py # 100% zero-float 10-SYT JM Cholesky auditor for HJ_sym(4,2) <= 38, 40, 42, 44
│   ├── independent_audit_hj42_zero_float.py # 100% zero-float exact rational auditor for HJ(4,2)<=134/136/150, HJ_sym<=48, K=40/35/30 & tau_max<=16
│   ├── independent_audit_classic_hj42_sdp.py # Zero-shared-code dense float64 auditor for Classic HJ(4,2) <= 134, 136, 150
│   ├── independent_audit_hjsym42_T2.py # Zero-shared-code dense float64 auditor for HJ_sym(4,2) <= 48 & bracket curve
│   ├── independent_audit_kappa_sym33.py # Multi-scale & single-gadget exact Fraction SOS + 2WL RUP + 524k FFT auditor for kappa_sym(3,3) <= 141..285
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
<summary>Certificate file formats (JSON, NPZ, DRUP &amp; CNF schemas across 104 indexed files)</summary>

* **`certificates/hj42_upper/`:**
  * Classic product-SDP (`CERT_HJ42_CLASSIC_SDP_n134.json`, `n136.json`, `n150.json` + `.npz`): stores `method`, `kind`, `n`, `K_R`, `f_profile`, `active` (`[a, weight]`), `g_npz` (compact `g_i` and per-slice `d_m` vectors), `t_vec`, `slice_lams`, `lhs_lower`, `rhs_upper`, `margin`, `gershgorin_pad`.
  * Symmetric `T₂⁽⁴⁾` SDP & Zero-TV 3D Block SDP (`CERT_HJsym42_ZEROTV3D_n38.json`, `n40`, `n42`, `n44` + `_weights.npz`; `CERT_HJsym42_T2_FINSDP_n48.json` + `.npz`, `n49`, `CERT_HJsym42_BRACKET_K*.json` + `.npz`): stores `n`, `K`/`D`, `tr_D_cert`, `d_orb`/`f_profile`, `t_vec`, and `.npz` gadget/slack weights (`y`, `r`) or `g_d` orbit distributions.
  * Exact rational Fejér & SOS (`EXACT_FEJER_K46_n128335.json`, `EXACT_FEJER_K90_n10688.json`, `EXACT_RATIONAL_SOS_HJsym42_K20_n16499.json`, `EXACT_RATIONAL_SOS_HJsym42_K60_n1266.json`): exact fraction strings / integer numerators & denominators.
  * Simplex-reweighted (`CERT_HJ42_NONPARAM_n276.json` + `.npz`, `CERT_HJ42_CHEV10_n340.json`, `DECONV_n380`, `SIMPLEX_n420`) and Multinomial (`CERT_HJ42_FINAL_BEST_n6931.json`, etc.).
* **`certificates/hj3r_upper/`:** `frame_upper_bounds.json` (`r = 2..6`), `frames_family_colourings.json` (two frame-family tightness colourings checked by `code/review/verify_frames_family.py`), `harmonic_gap_bracket_hj33.json` (`K = 465..550`), `harmonic_gap_bracket_hj34.json`, `harmonic_gap_bracket_hj35.json`, `CERT_kappa33_MULTISCALE_SOS.json` (`κ_all(3,3) = κ_sym(3,3) ≤ 141`, `HJ_sym^[142] ≤ 162,789`), `CERT_kappa33_MULTISCALE_SOS_K160.json` (`HJ_sym^[160] ≤ 4,395`), `CERT_kappa33_PURE_DRUP_SOS.json`, `SHARPNESS_WITNESSES_NEW_GADGETS.json`, `CERT_HJsym33_T11s18_bracket_curve.json`, and `CERT_kappa_sym_3_3_*.json`.
* **`certificates/algebraic/`:** `mfold_zipper_certificates.json` (`t, r, m, p, g, S, epsilon, crt_weights, HJ_lower_bound, kappa_ow_lower_bound`), `polychromatic_blocks_and_blowups.json` (`40` blocks `h = 3..7`, `46` blow-ups), `blowup_chain.json` (`81` cells across `3 ≤ t ≤ 18, 2 ≤ r ≤ 8`), `algebraic.json` (46 Rabung records, incl. 10 contributed by A. LaVerdi), `recursion.txt` (Weil primes).
* **`certificates/off_diagonal/`:** `offdiag_hj_k2_certificates.json` (`15` symmetry-reduced `T_n^(k)` records covering `k = 4, 6, 8, 9, 10, 11, 12`) and `offdiag_hj_extensions.json` (`HJ(3, 3, 2, 2; 4) ≥ 12` and `HJ(k, 3)` for `k = 4, 5, 6`).
* **`certificates/simplex/`:** `HJ3*.json` (`rows` strings of `Tₙ⁽³⁾` + `sha256_rows`), `CERT_t13*.json` (`cells`, `colours`), `WCERT_*.json` (`omega`, `palette` dict).
* **`certificates/sat_unsat/`, `nof/`, `phj/`, `vdw/`:** `T8_s16_ge1.drup.gz`, `T11_s5_ge1.drup.gz`, `new_rainbow_gadgets_drup_verified.json`, `T14_C4flip_64cubes_unsat.json`, `wscan_D3_12_n14_exact.json`, `bracket_phase_transition.json`, `collapse_torus_and_6_invariants.json`, DIMACS `.cnf` files `t14c4_independent.cnf` and `t22rot_independent.cnf`, `nof_two_sided_certificates.json`, `phj_certificates.json` (`cyclic`, `interval`, `exact`), and `W_*_3_N*.json` (`r, k=3, N, coloring`).

</details>

<details>
<summary>Lean 4.35.0 module index (17 Tier-1 pure-kernel modules + 1 Tier-2 module)</summary>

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
| [`HJBounds/HypergraphRamseyAndSlicePotts.lean`](lean/HJBounds/HypergraphRamseyAndSlicePotts.lean) | `hypergraph_ramsey`, `simultaneous_hypergraph_ramsey`, `extract_order_indiscernibles_t3`, `unconditional_theorem1_bracket_transfer_t3`, `kappa_all_eq_kappa_sym_t3_iff`, `ordered_triple_boundary_insertion_t3`, `slice_sdp_potts_master_bridge`, `sym_bracket4_3_2_has_mono_line`, `unconditional_HJ_bracket4_3_2_finite`, `torus_pullback_avoids_bad_lines3`, `gallai_bracket4_3_3_infinite`, `offdiag_332_bracket6_infinite`, `offdiag_322_bracket3_infinite` | Pure-kernel finite hypergraph Ramsey & simultaneous order-indiscernibles extraction closing Theorem 1 (`κ_all(3,r) = κ_sym(3,r)`), unconditional `HJ^[4](3,2) < ∞` (`κ_all(3,2) = 3`), ordered-triple transfer & exact Gallai/off-diagonal torus bracket lower bounds (`gallai_bracket4_3_3_infinite`, `offdiag_332_bracket6_infinite`, `offdiag_322_bracket3_infinite`), and per-row Cholesky/Gershgorin 3-direction slice Potts SOS bridge |
| [`HJBounds/AlgebraicCertificates.lean`](lean/HJBounds/AlgebraicCertificates.lean) | `thm_HJ_4_5_ge_1556` .. `thm_poly_block_12_5_31` | Tier 2 (`native_decide`): 16 `m`-fold zippers, negative control & 40 polychromatic blocks (`h = 3..7`) |

See [`lean/README.md`](lean/README.md) for `#print axioms` audit instructions.

</details>

---

## Publications and related repositories

* **Companion preprints (2026):**
  * *Upper bounds and bracket ceilings for Hales–Jewett numbers: HJ(4, 2) ≤ 134, HJ_sym(4, 2) ≤ 48, and HJ(3, r) < r^(2^r)* (the upper-bounds preprint): balanced-pair frame counting and ordered-Bell asymptotics (`HJ(3, 3) ≤ 571`, `HJ(3, r) ≤ (1 + r⁻²) Π_r < r^(2^r)`, tightness colourings), harmonic-gap bracket ceilings (`κ_all(3, 3) ≤ 464`, `κ_all(3, 4) ≤ 21,669,473`, `κ_all(3, 5) ≤ 3.2400887 × 10¹⁸`), exact rational Fejér & Shifted-Dirichlet product-target bounds (`κ_all(4, 2) ≤ 45`, `HJ(4, 2) ≤ 10,688`, `HJ(4, 2) ≤ 150`, `HJ(4, 2) ≤ HJ^[118](4, 2) ≤ 134`), `T₂⁽⁴⁾` parity bounds (`τ_max(4, 2) ≤ 16`, `κ_sym(4, 2) ≤ 19`, `HJ_sym(4, 2) ≤ 1,266`, `HJ_sym(4, 2) ≤ 48`, `HJ_sym^[40,35,30] ≤ 50, 51, 59`), universal carry-free `r`-adic torus & finite-bracket phase transition (`radic_torus_bracket_hj_infinite`, exact `κ_sym(3, 2) = 3`, `bracket_phase_transition.json`), 3-letter indiscernible boundary insertion & critical-bracket cube symmetrization (`κ_all(3, r) = κ_sym(3, r)`, `Collapse ⇒ HJ_sym = HJ` in `CollapseAndBracketTheory.lean`), and multi-scale `120°` Potts rainbow superposition (`κ_all(3, 3) = κ_sym(3, 3) ≤ 141`, `HJ_sym^[142](3, 3) ≤ 162,789`, `HJ_sym^[160](3, 3) ≤ 4,395`, plus single-gadget `≤ 159` [`70,996`]).
  * *Polychromatic blow-ups on the type simplex, cyclic zippers, and character-sum lower bounds for Hales–Jewett numbers* (the lower-bounds preprint): decoupled simplex blow-ups with `40` power-residue blocks (`t = 6..18`, `h = 3..7`, pushing `r = 7, 8` up to `HJ(18, 7), HJ(18, 8) ≥ 1.9187 × 10²¹`), off-diagonal `HJ(10, 2) ≥ 8 > 7 = G(10, 2)` refutation of CFR Open Question D alongside `HJ(9,2) ≥ 8`, `HJ(11,2) ≥ 9`, `HJ(12,2) ≥ 9`, `HJ(3,3,2,2;4) ≥ 12`, `HJ_sym(4,3) = 8`, `HJ(5,3) ≥ 11`, `HJ(6,3) ≥ 13` (`OffDiagonalHJ.lean`), `p`-adic subgroup `m`-fold cyclic zippers (`HJ(4, 5) ≥ 1,556`, `HJ(4, 6) ≥ 3,838`), 14 newer Rabung certificates (`t ≤ 18`), sharpened Weil character-sum asymptotics & Fourier-`L¹` detector optimality, `C₃`-rotation simplex colourings, Green's corner-free asymptotics for `HJ(3, r)`, `W(4, 6) > 255,606`, and simultaneous Number-On-Forehead `Exactly-N_t` protocols.
  * Additional exploratory datasets archived here (Polynomial Hales–Jewett witnesses `phj_certificates.json`, `24` small-`N` SAT two-sided NOF witnesses, and line-graph 4-clique-coherence checks) are documented in [`docs/RESULTS_AND_TABLES.md`](docs/RESULTS_AND_TABLES.md) outside the two preprints.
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
  title        = {Hales--Jewett numbers: certificates, verifiers and Lean~4 proofs (v2.8.0)},
  year         = {2026},
  publisher    = {GitHub / Zenodo},
  doi          = {10.5281/zenodo.24297573},
  howpublished = {\url{https://github.com/ysmouhib/hj-vdw-reproducibility}},
  note         = {Companion to arXiv:2611.22205 and the 2026 upper- and lower-bound preprints}
}
```
