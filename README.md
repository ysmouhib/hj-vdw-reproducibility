# Hales–Jewett numbers: certificates, verifiers and Lean 4 proofs

[![CI](https://github.com/ysmouhib/hj-vdw-reproducibility/actions/workflows/verify.yml/badge.svg)](https://github.com/ysmouhib/hj-vdw-reproducibility/actions/workflows/verify.yml)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20%28Zero%20sorry%29-blue.svg)](lean/lean-toolchain)
[![Python 3.10+](https://img.shields.io/badge/Python-3.10%2B%20%28Stdlib%20%2B%20NumPy%29-3776ab.svg)](requirements.txt)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24297572.svg)](https://doi.org/10.5281/zenodo.24297572)
[![arXiv](https://img.shields.io/badge/arXiv-2611.22205-b31b1b.svg)](https://arxiv.org/abs/2611.22205)
[![Live Explorer](https://img.shields.io/badge/Interactive%20Explorer-ysmouhib.github.io-1f6feb)](https://ysmouhib.github.io/hales-jewett-explorer/)

**Author:** Younes Mouhib (Department of Mathematics, ETH Zürich · `ymouhib@ethz.ch`)

This repository archives certificates, independent Python verification scripts, search code, and a 12-module Lean 4.35.0 formal core (`HJBounds`) for upper and lower bounds on the Hales–Jewett numbers `HJ(t, r)` and related Ramsey quantities. Together, the certificates and formal proofs establish `14 ≤ HJ(4, 2) ≤ 220` (with coordinate-symmetric / one-weight threshold `14 ≤ HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 49`, exact zero-float rational `HJ(4, 2) ≤ 10,688`, and pure Lean kernel `HJ(4, 2) ≤ 10,950`), `22 ≤ HJ(3, 3) ≤ 571`, bracket-line ceilings `κ_sym(4, 2) ∈ [12, 19]`, `κ_all(4, 2) ∈ [12, 45]`, `κ_sym(3, 3) ∈ [12, 190]`, and `κ_all(3, 3) ∈ [12, 464]`, tightened upper bounds for `HJ(3, 4)`, `HJ(3, 5)`, and `HJ(3, 6)`, and new lower-bound constructions via subgroup `m`-fold cyclic zippers, decoupled simplex blow-ups, and `C₃`-rotation simplex colourings. It serves as the companion repository to [arXiv:2611.22205](https://arxiv.org/abs/2611.22205) and a forthcoming preprint (*in preparation*); earlier lower-bound work (`HJ(3, 3) ≥ 22`, `HJ(4, 2) ≥ 14`) appears in [arXiv:2606.22155](https://arxiv.org/abs/2606.22155) and [`ysmouhib/hj-certificates`](https://github.com/ysmouhib/hj-certificates).

<p align="center">
  <img src="illustrations/00_overview.svg" width="940" alt="Repository architecture overview">
</p>

---

## Main results

Each result below separates the bound, its prior baseline in the literature or in [arXiv:2611.22205](https://arxiv.org/abs/2611.22205), and its verification level. See [How each result is verified](#how-each-result-is-verified) for the exact scope of each check.

### (a) Upper bounds

| Bound | Previous | Verification | Certificate | Checker | Lean |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `HJ(4, 2) ≤ 220` | `< 10¹¹` ([Lavrov 2016](https://arxiv.org/abs/1504.02753)) | Numerical | [`CERT_HJ42_CLASSIC_SDP_n220.json`](certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n220.json) + [`.npz`](certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n220_g.npz) | [`code/independent_audit_classic_hj42_sdp.py`](code/independent_audit_classic_hj42_sdp.py) | [`SimplexReweight.lean`](lean/HJBounds/SimplexReweight.lean), [`SpectralBridge.lean`](lean/HJBounds/SpectralBridge.lean), [`LavrovParity.lean`](lean/HJBounds/LavrovParity.lean) |
| `HJ(4, 2) ≤ 10,688` (`10,950` in Lean) | `< 10¹¹` ([Lavrov 2016](https://arxiv.org/abs/1504.02753)) | Exact (`Fraction`) + Lean kernel (`10,950`) | [`EXACT_FEJER_K90_n10688.json`](certificates/hj42_upper/EXACT_FEJER_K90_n10688.json) | [`code/verify_all.py`](code/verify_all.py) | `cert_fejer_K90_n10950` ([`ExactFejerKappaAll.lean`](lean/HJBounds/ExactFejerKappaAll.lean)) |
| `HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 49` | `≤ 276` (unrestricted simplex) | Numerical | [`CERT_HJsym42_T2_FINSDP_n49.json`](certificates/hj42_upper/CERT_HJsym42_T2_FINSDP_n49.json) + [`.npz`](certificates/hj42_upper/CERT_HJsym42_T2_FINSDP_n49_g.npz) | [`code/independent_audit_hjsym42_T2.py`](code/independent_audit_hjsym42_T2.py) | `T2_four_mono_pair_ceiling` ([`SymmetricT2Parity.lean`](lean/HJBounds/SymmetricT2Parity.lean)), [`SpectralBridge.lean`](lean/HJBounds/SpectralBridge.lean) |
| `HJ(3, 3) ≤ 571` | `3³⁶ + 732` (Conlon scheme, [arXiv:1810.09767](https://arxiv.org/abs/1810.09767)) | Paper proof + Lean (recursion arithmetic) + Exact | [`frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json) | [`code/verify_all.py`](code/verify_all.py) | `hj33_level_bound` ([`HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean)) |
| `HJ(3, 4) ≤ 21,985,372` | `≈ 1.1 × 10¹³⁰` (Conlon scheme) | Paper proof + Lean (recursion arithmetic) + Exact | [`frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json) | [`code/verify_all.py`](code/verify_all.py) | `hj34_level_bound` ([`HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean)) |
| `HJ(3, 5) ≤ 3,240,153,710,264,187,520` | Double-exponential (Conlon scheme) | Paper proof + Lean (recursion arithmetic) + Exact | [`frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json) | [`code/verify_all.py`](code/verify_all.py) | `hj35_level_bound` ([`HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean)) |
| `HJ(3, 6) ≤ 2.578606... × 10⁴³` | Double-exponential (Conlon scheme) | Paper proof + Lean (recursion arithmetic) + Exact | [`frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json) | [`code/verify_all.py`](code/verify_all.py) | `hj36_level_bound` ([`HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean)) |

> [!NOTE]
> The exact integer for `r = 6` in [`frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json) is `25,786,061,996,950,059,084,152,353,272,059,494,870,024,756`. Three earlier milestone `HJ(4, 2)` certificates are also archived and audited: Simplex Nonparametric `S₄`-orbit ([`CERT_HJ42_NONPARAM_n276.json`](certificates/hj42_upper/CERT_HJ42_NONPARAM_n276.json), `HJ(4, 2) ≤ 276`), a compact 17.6 KB pure-JSON Chevalley-10 certificate ([`CERT_HJ42_CHEV10_n340.json`](certificates/hj42_upper/CERT_HJ42_CHEV10_n340.json), `HJ(4, 2) ≤ 340`, audited by [`code/independent_audit_simplex_hj42.py`](code/independent_audit_simplex_hj42.py)), and a Multinomial SOS-quartic certificate ([`CERT_HJ42_FINAL_BEST_n6931.json`](certificates/hj42_upper/CERT_HJ42_FINAL_BEST_n6931.json), `HJ(4, 2) ≤ 6,931`, audited by [`code/independent_audit_hj42.py`](code/independent_audit_hj42.py)), together with symmetric bracket certificates `HJ_sym^[40](4,2) ≤ 56`, `HJ_sym^[35](4,2) ≤ 56`, and `HJ_sym^[30](4,2) ≤ 72` (`CERT_HJsym42_BRACKET_K*.json`). Asymptotically, let `Π_r = r^(2^(r-1)) · ∏_{i<r} (r-i)^(2^(r-1-i))`, the limit of the frame recursion for large blocks. Choosing `λ = r²·2ʳ` gives `HJ(3, r) ≤ (1 + r⁻²) Π_r < r^(2ʳ)` for `r ≥ 4`, hence `(HJ(3, r))^(2⁻ʳ) ≤ r - 1 - 1/r - 3/r² - 14/r³ + O(r⁻⁴)`; [`code/review/verify_hj3_asymptotic.py`](code/review/verify_hj3_asymptotic.py) runs that choice in exact integers for `r ≤ 14`.

### (b) New lower bounds (zippers, blow-ups, and `C₃`-rotation simplex colourings)

| Bound | Previous | Verification | Certificate | Checker | Lean |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `HJ(4, 5) ≥ 1,556` (`κ_ow ≥ 1,554`; `m=5, p=311`) | `1,302` (`arXiv:2611.22205`) | Exact + `native_decide` | [`mfold_zipper_certificates.json`](certificates/algebraic/mfold_zipper_certificates.json) | [`code/verify_all.py`](code/verify_all.py) | `crt_lift_mod_m` ([`RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean)), Tier 2 [`AlgebraicCertificates.lean`](lean/HJBounds/AlgebraicCertificates.lean) |
| `HJ(4, 6) ≥ 3,838` (`κ_ow ≥ 3,836`; `m=3, p=1,279`) | `3,548` (`arXiv:2611.22205`) | Exact + `native_decide` | [`mfold_zipper_certificates.json`](certificates/algebraic/mfold_zipper_certificates.json) | [`code/verify_all.py`](code/verify_all.py) | `crt_lift_mod_m`, Tier 2 [`AlgebraicCertificates.lean`](lean/HJBounds/AlgebraicCertificates.lean) |
| `HJ_ow(5, 5) ≥ 15,512` (`m=1`) & `11,906` (`m=5`) | `24,686` (transfer of `W(5, 5) > 98,741`): not a record, see `37,090` below | Exact + `native_decide` | [`mfold_zipper_certificates.json`](certificates/algebraic/mfold_zipper_certificates.json) | [`code/verify_all.py`](code/verify_all.py) | `crt_lift_mod_m`, Tier 2 [`AlgebraicCertificates.lean`](lean/HJBounds/AlgebraicCertificates.lean) |
| `HJ_ow(5, 6) ≥ 39,015` (`κ_ow ≥ 39,013`; `m=2, p=19,507`) | `34,034` (`arXiv:2611.22205`); superseded by `107,236` below | Exact + `native_decide` | [`mfold_zipper_certificates.json`](certificates/algebraic/mfold_zipper_certificates.json) | [`code/verify_all.py`](code/verify_all.py) | `crt_lift_mod_m`, Tier 2 [`AlgebraicCertificates.lean`](lean/HJBounds/AlgebraicCertificates.lean) |
| `HJ(5, 5) ≥ 37,090` (`κ_ow ≥ 37,084`) | `24,686` (transfer of `W(5, 5) > 98,741`) | Exact | [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | [`code/verify_all.py`](code/verify_all.py) | `simplex_quotient_step` ([`RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean)) |
| `HJ(5, 6) ≥ 107,236` (`κ_ow ≥ 107,152`) | `34,034` (`arXiv:2611.22205`) | Exact | [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | [`code/verify_all.py`](code/verify_all.py) | `simplex_quotient_step` ([`RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean)) |
| `HJ(6, 4) ≥ 253,512` (`κ_ow ≥ 253,008`) | `31,470` (`arXiv:2611.22205`; the `51,122` from `W(4, 6) > 255,606` is new in the forthcoming preprint and checked by [`code/review/verify_kim_w46.py`](code/review/verify_kim_w46.py)) | Exact | [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | [`code/verify_all.py`](code/verify_all.py) | `simplex_quotient_step` ([`RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean)) |
| `HJ(6, 5) ≥ 1,267,560` (`κ_ow ≥ 1,265,044`) | `157,348` (transfer of `W(5, 6) > 786,740`) | Exact | [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | [`code/verify_all.py`](code/verify_all.py) | `simplex_quotient_step` ([`RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean)) |
| `HJ(6, 6) ≥ 3,295,656` (`κ_ow ≥ 3,289,116`) | `311,110` (transfer of `W(6, 6) > 1,555,549`) | Exact + `native_decide` | [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | [`code/verify_all.py`](code/verify_all.py) | `simplex_quotient_step`, Tier 2 block `(6,3,13)` |
| `HJ(7, 4) ≥ 1,853,682` (`κ_ow ≥ 1,852,320`) | `380,792` (transfer of `W(4, 7) > 2,284,751`) | Exact | [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | [`code/verify_all.py`](code/verify_all.py) | `simplex_quotient_step` ([`RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean)) |
| `HJ(7, 5) ≥ 12,975,774` (`κ_ow ≥ 12,966,246`) | `2,665,543` (transfer of `W(5, 7) > 15,993,257`) | Exact | [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | [`code/verify_all.py`](code/verify_all.py) | `simplex_quotient_step` ([`RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean)) |
| `HJ(7, 6) ≥ 90,830,418` (`κ_ow ≥ 90,763,728`; `7 · HJ(7, 5)`, pigeonhole block `q = 7`, `h = 6`) | `18,658,800` (transfer of `W(6, 7) > 111,952,799`) | Exact | [`blowup_chain.json`](certificates/algebraic/blowup_chain.json) | [`code/review/verify_blowup_chain.py`](code/review/verify_blowup_chain.py) | `simplex_quotient_step`; the weaker `68,586,234` via block `(7,3,37)` is in `polychromatic_blocks_and_blowups.json` |
| `HJ(8, 4) ≥ 16,012,002` (`κ_ow ≥ 16,008,000`) | `1,755,451` (transfer of `W(4, 8) > 12,288,155`) | Exact | [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | [`code/verify_all.py`](code/verify_all.py) | `simplex_quotient_step` ([`RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean)) |
| `HJ(8, 6) ≥ 1,745,308,218` (`κ_ow ≥ 1,744,872,108`) | `86,017,085` (transfer of `W(6, 8) > 602,119,595`) | Exact + `native_decide` | [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | [`code/verify_all.py`](code/verify_all.py) | `simplex_quotient_step`, Tier 2 block `(8,3,109)` |
| `HJ(6, 3) ≥ 6,552`, `HJ(7, 3) ≥ 50,394`, `HJ(8, 3) ≥ 436,218` (blocks `(6,3,13)`, `(7,3,37)`, `(8,3,109)` on `HJ(t, 2)`), `HJ(8, 5) ≥ 112,084,014` (`7 · HJ(8, 4)`) | `6,200`, `19,844`, `62,402` (`arXiv:2611.22205`); `12,288,155` (transfer of `W(5, 8) > 86,017,085`) | Exact | [`blowup_chain.json`](certificates/algebraic/blowup_chain.json) | [`code/review/verify_blowup_chain.py`](code/review/verify_blowup_chain.py) | `simplex_quotient_step` |
| All `9 ≤ t ≤ 18`, `3 ≤ r ≤ 6` (Kim's progression blocks and arc palettes, Rabung blocks), e.g. `HJ(9, 3) ≥ 992,990`, `HJ(18, 6) ≥ 3.51 × 10¹⁸` | Kim ([arXiv:2610.32000](https://arxiv.org/abs/2610.32000)) and the vdW table | Exact | [`blowup_chain.json`](certificates/algebraic/blowup_chain.json) | [`code/review/verify_blowup_chain.py`](code/review/verify_blowup_chain.py) | `—` |
| `HJ(3, 4) ≥ 54` (`T₅₃⁽³⁾`) | `51` (`arXiv:2611.22205`) | Exact | [`HJ34_T53_rot.json`](certificates/simplex/HJ34_T53_rot.json) | [`code/verify_all.py`](code/verify_all.py) | `simplex_lift` ([`Basic.lean`](lean/HJBounds/Basic.lean)) |
| `HJ(3, 5) ≥ 86` (`T₈₅⁽³⁾`) | `85` (transfer of `W(5, 3) > 170`) | Exact | [`HJ35_T85_rot.json`](certificates/simplex/HJ35_T85_rot.json) | [`code/verify_all.py`](code/verify_all.py) | `simplex_lift` ([`Basic.lean`](lean/HJBounds/Basic.lean)) |
| `HJ(3, 6) ≥ 162` (`3 · HJ(3, 4)`: pigeonhole block `q = h = 3` on `T₅₃⁽³⁾`; `T₁₁₉⁽³⁾` alone gives `120`) | `117` (transfer of `W(6, 3) > 233`) | Exact | [`blowup_chain.json`](certificates/algebraic/blowup_chain.json), [`HJ36_T119_rot.json`](certificates/simplex/HJ36_T119_rot.json) | [`code/review/verify_blowup_chain.py`](code/review/verify_blowup_chain.py), [`code/verify_all.py`](code/verify_all.py) | `simplex_lift` ([`Basic.lean`](lean/HJBounds/Basic.lean)) |
| `HJ(3, 7) ≥ 174` (`T₁₇₃⁽³⁾`) | `172` (transfer of `W(7, 3) > 343`) | Exact | [`HJ37_T173_rot.json`](certificates/simplex/HJ37_T173_rot.json) | [`code/verify_all.py`](code/verify_all.py) | `simplex_lift` ([`Basic.lean`](lean/HJBounds/Basic.lean)) |

### (c) Restricted colouring classes and bracket-line ceilings (`κ_sym`, `κ_all`)

| Bound | Previous | Verification | Certificate | Checker | Lean |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `κ_sym(4, 2) ≤ 19` (`HJ_sym^[20](4,2) ≤ 16,499`) | `≤ 275` | Lean kernel (`37,000`) + Exact (`16,499`) | [`EXACT_RATIONAL_SOS_HJsym42_K20_n16499.json`](certificates/hj42_upper/EXACT_RATIONAL_SOS_HJsym42_K20_n16499.json) | [`code/verify_all.py`](code/verify_all.py) | `cert_K20_dominance_all`, `cert_K20_elementary_n37000` ([`SymmetricT2Parity.lean`](lean/HJBounds/SymmetricT2Parity.lean)) |
| `κ_all(4, 2) ≤ 45` (`HJ^[46](4,2) ≤ 128,335`) | `≤ 275` | Lean kernel (`129,000`) + Exact (`128,335`) | [`EXACT_FEJER_K46_n128335.json`](certificates/hj42_upper/EXACT_FEJER_K46_n128335.json) | [`code/verify_all.py`](code/verify_all.py) | `cert_fejer_K46_exact_realization`, `cert_fejer_K46_n129000` ([`ExactFejerKappaAll.lean`](lean/HJBounds/ExactFejerKappaAll.lean)) |
| `κ_all(3, 3) ≤ 464` (`HJ^[465](3,3) ≤ 1,169,998`) | `≤ 570` | Paper proof + Lean kernel + Exact | [`harmonic_gap_bracket_hj33.json`](certificates/hj3r_upper/harmonic_gap_bracket_hj33.json) | [`code/verify_all.py`](code/verify_all.py) | `cert_kappa_all_3_3_le_464` ([`HarmonicGapFrame.lean`](lean/HJBounds/HarmonicGapFrame.lean)) |
| `κ_sym(3, 3) ≤ 190` (and `≤ 260` on `T₉⁽³⁾`) | `≤ 570` | SAT solver (no proof file) + Numerical | [`CERT_kappa_sym_3_3_T10s19_ge5_le_190.json`](certificates/hj3r_upper/CERT_kappa_sym_3_3_T10s19_ge5_le_190.json) | [`code/independent_audit_kappa_sym33.py`](code/independent_audit_kappa_sym33.py) | `—` |
| `HJ_{C₄-flip}(4, 2) ≥ 14` (`T₁₃⁽⁴⁾`) | `—` | Lean kernel + Exact | [`CERT_t13c4_cms.json`](certificates/simplex/CERT_t13c4_cms.json) | [`code/verify_all.py`](code/verify_all.py) | `hj42_c4flip_ge_14`, `checkT13C4Equiv_true` ([`Witnesses.lean`](lean/HJBounds/Witnesses.lean)) |
| `HJ_{C₄-flip}(4, 2) ≤ 14` (`T₁₄⁽⁴⁾` UNSAT) | `—` | SAT solver (no proof file) | [`T14_C4flip_64cubes_unsat.json`](certificates/sat_unsat/T14_C4flip_64cubes_unsat.json), [`t14c4_independent.cnf`](certificates/sat_unsat/t14c4_independent.cnf) | [`code/sat_equivariant/cube_T14_C4flip.py`](code/sat_equivariant/cube_T14_C4flip.py) | `—` |
| Fixed-cell & outer-corner equivariant obstructions (`C₃-rot`, `C₄-flip`, `C2d_flip`, `V4_flip`, transpositions) | `—` | Lean kernel | `—` (pure theorems) | `—` | [`EquivariantAlgebra.lean`](lean/HJBounds/EquivariantAlgebra.lean), [`SymmetricT2Parity.lean`](lean/HJBounds/SymmetricT2Parity.lean) |

Baseline unrestricted witnesses from [arXiv:2606.22155](https://arxiv.org/abs/2606.22155) (`HJ(3, 3) ≥ 22` in [`HJ33_T21_calibration.json`](certificates/simplex/HJ33_T21_calibration.json) and `HJ(4, 2) ≥ 14` in [`WCERT_t4r2n13_0-1-5-6.json`](certificates/simplex/WCERT_t4r2n13_0-1-5-6.json)) are also checked by the Lean kernel in [`Witnesses.lean`](lean/HJBounds/Witnesses.lean) (`hj33_sym_ge_22`, `hj42_ge_14_oneweight`). The colour-preserving action `C2d_inv = ⟨(12)(34)⟩` on `T₁₄⁽⁴⁾` remains open.

### (d) Rabung certificates, the one-weight asymptotic bound, and the `arXiv:2611.22205` archive

[`certificates/algebraic.json`](certificates/algebraic.json) holds 36 generalised Rabung certificates. Nineteen of them form Table 1 of [arXiv:2611.22205](https://arxiv.org/abs/2611.22205) (v1, `t ≤ 11`), and three more are mentioned there (`(5, 6)` with `p = 33,223`, `(9, 3)`, `(10, 3)`). The other 14, improvements for `(6, 3)`, `(7, 3)`, `(8, 2)`, `(8, 3)`, `(9, 2)`, `(10, 2)`, `(11, 2)` and the first certificates for `12 ≤ t ≤ 18` with two colours, are new in the forthcoming preprint, as is the one-weight asymptotic bound below. All are verifiable through both the original [`src/verify_all.py`](src/verify_all.py) and [`code/verify_all.py`](code/verify_all.py). Here `W(r, k)` denotes the van der Waerden number with `r` colours first and arithmetic progression length `k` second.

| Bound | Previous | Verification | Certificate | Checker | Lean |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 36 Generalized Rabung bounds (`4 ≤ t ≤ 18`, up to `HJ(18, 2) ≥ 8,525,262`) | Table 1 of `arXiv:2611.22205` (19 certificates); 14 records are new | Exact | [`certificates/algebraic.json`](certificates/algebraic.json) | [`src/verify_all.py`](src/verify_all.py), [`code/verify_all.py`](code/verify_all.py) | `—` |
| `HJ_ow(t, r) ≥ (1 - o(1)) · (log₂ r / (2(r-1))) · (t-1) r^(t-1)` | `Ω(rᵗ / t)` (vdW transfer) | Analytic + Exact (explicit checks) | `—` (formula check in `[9/11]`) | [`code/verify_all.py`](code/verify_all.py) | `—` |
| `W(8, 3) > 522`, `W(11, 3) > 1,193`, `W(17, 3) > 3,620` | `> 515`, `> 1,187`, `> 3,561` | Exact | [`certificates/vdw/`](certificates/vdw/) | [`src/verify_all.py`](src/verify_all.py), [`code/verify_all.py`](code/verify_all.py) | `—` |

Additional archived checks in [`code/verify_all.py`](code/verify_all.py) cover Polynomial Hales–Jewett witnesses ([`phj_certificates.json`](certificates/phj/phj_certificates.json), checked exhaustively by [`code/phj_and_vdw/verify_phj.py`](code/phj_and_vdw/verify_phj.py)), Graham–Rothschild subspace pigeonhole arithmetic (`gr_divisible_scales_tight`), and line-graph triangle counts on `[2]³`, `[2]⁴`, `[3]²`, `[3]³`, `[3]⁴` plus `|P(x)| ≥ 4` for `t ≥ 2, n ≥ 4` (`pencil_size_ge_4_all`).

---

## How each result is verified

We tag every result above with one of four verification levels:

1. **Lean kernel:** Proved in pure core Lean 4.35.0 (`zero Mathlib`, `zero sorry`, `zero native_decide` in the Tier-1 library [`lean/HJBounds.lean`](lean/HJBounds.lean)), checked via `lake build HJBounds` and `#print axioms`. Finite instances in Tier 1 (`decide`) rely exclusively on the Lean kernel reducer; optional Tier-2 certificate checks in [`HJBounds/AlgebraicCertificates.lean`](lean/HJBounds/AlgebraicCertificates.lean) use `native_decide` and are kept separate.
2. **Exact:** Checked deterministically in arbitrary-precision integer or rational Python arithmetic (`fractions.Fraction`, `decimal.Decimal` at 110 digits for multinomial moments, finite enumeration of corners/translates/APs).
3. **Numerical:** Evaluated in IEEE-754 `float64` arithmetic by standalone scripts sharing zero code with any optimizer ([`code/independent_audit_classic_hj42_sdp.py`](code/independent_audit_classic_hj42_sdp.py), [`code/independent_audit_hjsym42_T2.py`](code/independent_audit_hjsym42_T2.py), [`code/independent_audit_simplex_hj42.py`](code/independent_audit_simplex_hj42.py), [`code/independent_audit_hj42.py`](code/independent_audit_hj42.py)), using an a-posteriori Cholesky–Gershgorin matrix residual `ε_m = ‖L Lᵀ - A^(m)‖_∞` (or a `2`nd-order Taylor–Lipschitz pad on a `524,288`-point FFT grid for `κ_sym(3, 3)`). This is **not interval arithmetic**; for `HJ(4, 2) ≤ 220` (`margin = +1.545863 × 10⁻⁴`, `Gershgorin pad = 8.650 × 10⁻¹⁷`) and `HJ_sym(4, 2) ≤ 49` (`margin = +3.772396 × 10⁻⁶`, `Gershgorin pad = 3.89 × 10⁻¹⁷`), the audited margins exceed floating-point residuals by more than ten orders of magnitude, while pure zero-float rational bounds `HJ(4, 2) ≤ 10,688` (`10,950` in Lean), `κ_all(4, 2) ≤ 45`, and `κ_sym(4, 2) ≤ 19` are verified independently in exact integer/rational arithmetic.
4. **SAT solver:** Settled by an external CDCL SAT solver (`CaDiCaL 1.9.5` or `CaDiCaL 3.0.0`). UNSAT claims without a checked DRUP/LRAT proof file shipped in the repository (`T14_C4flip_64cubes_unsat.json`, `t22rot_independent.cnf`, and the `62` `T₁₀⁽³⁾` rainbow subcases re-playable in [`code/independent_audit_kappa_sym33.py`](code/independent_audit_kappa_sym33.py)) are tagged explicitly as *SAT solver (no checked proof file)*.

**Exact Lean coverage:** Lean 4 (`HJBounds`) proves the exact structural theorems (`lavrov_exact_identity`, `lavrov_at_most_14_odd`, `T2_four_mono_pair_ceiling`, `fejer_riesz_sos_lower_bound`, `simplex4_orthogonal_decomp`, `tv_bounded_range`, `chain_spin_pair_eq`, `cholesky_gershgorin_psd`, `simplex_reweight_master_bridge`, `spaced_len_le_ceilDiv`, `six_sum_shifted_prod_eq`) AND the pure-integer zero-float realizations (`cert_K20_elementary_n37000` for `κ_sym(4,2) ≤ 19`, `cert_fejer_K46_n129000` for `κ_all(4,2) ≤ 45`, `cert_fejer_K90_n10950` for `HJ(4,2) ≤ 10,950`, `cert_kappa_all_3_3_le_464` for `κ_all(3,3) ≤ 464`). The reductions from a line-free colouring on `[4]ⁿ` or `Tₙ⁽⁴⁾` to those finite-sum hypotheses are paper proofs checked numerically on `[4]⁶`, `[4]⁵`, and `T₇⁽⁴⁾` by [`code/verify_simplex_identities_4_6.py`](code/verify_simplex_identities_4_6.py) and [`code/verify_sym_T2_and_product_sdp.py`](code/verify_sym_T2_and_product_sdp.py); Lean does **not** execute the `float64` TV sums and dense `N × N` Cholesky factorizations for `HJ(4, 2) ≤ 220, 276, 340, 6931` or `HJ_sym(4, 2) ≤ 49`.

---

## Quick start

```bash
# Prerequisites: Python 3.10+ and NumPy (for upper-bound auditors). Optionally Lean 4.35.0 via elan.
pip install numpy

# 1. Lean 4.35.0 Tier-1 pure-kernel build (~30s):
cd lean && lake build HJBounds && cd ..
# Expected: Build completed successfully (15 jobs).

# 2. Fast certificate suite skipping the dense upper-bound Cholesky audits (~5s):
python code/verify_all.py --skip-lean --skip-upper
# Expected final line: ALL VERIFICATIONS PASSED 100% (...s): ...

# 3. Standalone zero-shared-code audits of HJ(4, 2) <= 220 (~95s, <150 MB RAM) and HJ_sym(4, 2) <= 49 (~0.15s):
python code/independent_audit_classic_hj42_sdp.py certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n220.json
# Expected final line: *** 100% INDEPENDENTLY CERTIFIED: CLASSIC HJ(4, 2) <= 220 ***
python code/independent_audit_hjsym42_T2.py certificates/hj42_upper/CERT_HJsym42_T2_FINSDP_n49.json
# Expected final line: *** 100% INDEPENDENTLY CERTIFIED: HJ_sym(4, 2) <= 49 ***

# 4. Rainbow-forcing Fourier/Lipschitz audit of kappa_sym(3, 3) <= 190 (0.15s FFT check; omit --skip-sat with python-sat for full 62-case CaDiCaL replay):
python code/independent_audit_kappa_sym33.py --skip-sat certificates/hj3r_upper/CERT_kappa_sym_3_3_T10s19_ge5_le_190.json

# 5. Standalone full-dense Gershgorin audits of milestone HJ(4, 2) <= 276 (~26s), <= 340 (~78s), and <= 6,931 (~110s):
python code/independent_audit_simplex_hj42.py certificates/hj42_upper/CERT_HJ42_NONPARAM_n276.json
python code/independent_audit_hj42.py certificates/hj42_upper/CERT_HJ42_FINAL_BEST_n6931.json
# Note: CERT_HJ42_CHEV10_n340.json needs > 8 GB RAM in independent_audit_simplex_hj42.py.

# 6. Brute-force verification of Simplex, Product-SDP & T_2^(4) Parity Identities on [4]^6, [4]^5 & T_7^(4) (~2s):
python code/verify_simplex_identities_4_6.py
python code/verify_sym_T2_and_product_sdp.py

# 7. Backward-compatible arXiv:2611.22205 pure-stdlib verifier (~2s):
python src/verify_all.py

# 8. Review verifiers (stdlib; the HJ(4,2)<=276 re-audit also uses NumPy, ~2 min, 0.3 GB):
python code/review/verify_blowup_chain.py      # every cell of the blow-up tables, blocks, negative control
python code/review/verify_zipper_theorem.py    # conditions (Z) and (G); zipper_check.c evaluates every line
python code/review/verify_hj3_asymptotic.py    # frame recursion: r = 3 global minimum, lambda = r^2 2^r for r <= 14
python code/review/identities_bruteforce_4_5.py
python code/review/verify_kim_w46.py           # W(4,6) > 255,606; kim_w46_check.c checks all 6.5e9 progressions
python code/review/audit_hj42_independent.py certificates/hj42_upper/CERT_HJ42_NONPARAM_n276.json
```

---

## Methods

### 1. Type simplex reduction and base-`(n+1)` radix equivalence

<p align="center">
  <img src="illustrations/01_type_simplex_and_radix.svg" width="900" alt="Type simplex and radix equivalence">
</p>

Under coordinate-permutation invariance (`Sₙ`), each word `x ∈ [t]ⁿ` projects to its letter-count vector `type(x) = (a₁, …, aₜ)` in the `(t-1)`-simplex `Tₙ⁽ᵗ⁾`, while every combinatorial line of scale `k` and passive count `v ∈ T_{n-k}⁽ᵗ⁾` projects to an upward corner `{v + k e₁, …, v + k eₜ}`. Choosing base `B = n + 1` and weights `ω^rad = (0, 1, B, …, B^(t-2))` makes `a ↦ ⟨ω^rad, a⟩` injective on `Tₙ⁽ᵗ⁾` without carries, so symmetric colourings on `[t]ⁿ` coincide with one-weight colourings (`HJ_ow(t, r) = HJ_sym(t, r)`).

### 2. Simplex-reweighted Dirichlet & Gaussian collapse (`HJ(4, 2) ≤ 220`, `HJ_sym(4, 2) ≤ 49`, `κ_all(4, 2) ≤ 45`)

<p align="center">
  <img src="illustrations/02_simplex_reweighted_hj42_276.svg" width="900" alt="Simplex-reweighted 3D Gaussian collapse">
</p>

On `[4]⁴`, Lavrov's 15-line star forces at least one even line (`44/90` pair-agreement cap), and sampling passive letters directly on `T_{n-Σa}⁽⁴⁾` from `S₄`-symmetric densities `g_a` replaces i.i.d. multinomial concentration (`O(√n)`) by macroscopic simplex width `σ = Θ(n)`. Against any product target `h_M(u) ∝ ∏_{j=0}^3 f(u_j)` on `T_M⁽⁴⁾` (a 3D Gaussian for `n = 276`, a wall-vanishing Dirichlet profile `f(u) = ((u + 0.5)/(n/4))^{1.75}` with pooling-cap LP and exact per-slice diagonal SDP for `HJ(4, 2) ≤ 220`, or the uniform simplex with exact rational Fejér weights for `κ_all(4, 2) ≤ 45` and zero-float `HJ(4, 2) ≤ 10,688`), fixing `m = u₀ + u₁` decouples the 3D simplex expectation cleanly into independent 1D maximal-chain slices over `[1, n]`. On `Tₙ⁽⁴⁾` itself, replacing `[4]⁴` by the `5`-corner simplex `T₂⁽⁴⁾` triples the parity gap from `1/90` to `1/30` (`7/15` cap in `SymmetricT2Parity.lean`), certifying `κ_sym(4, 2) ≤ 19` and `HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 49`.

```math
\sum_{j=0}^{3} \left(u_j - \frac{M}{4}\right)^2 = \frac{1}{2}(u_0 - u_1)^2 + \frac{1}{2}(u_2 - u_3)^2 + \frac{1}{4}\left(2(u_0 + u_1) - M\right)^2
```

```math
\mathrm{LHS}_{\mathrm{lower}}^{\mathrm{simp}} = \sum_{m=1}^{n} \max\left(0,\; \frac{1}{2}\sum_{i < j} W_{ij}^{(m)} - \frac{1}{4}(\Lambda_m + \varepsilon_m)\right) - \frac{1}{2}\sum_k (t_k - p_k) \;>\; \frac{44}{90} + \frac{1}{6}\sum_k \sum_{u \in T_{n-k}^{(4)}} \max\big(0,\; p_k h_{n-k}(u) - \bar{\mu}_k(u)\big)
```

### 3. Frame valid-pair disjointness for `HJ(3, r)` (`HJ(3, 3) ≤ 571`)

<p align="center">
  <img src="illustrations/03_frame_and_sunflower_hj33_571.svg" width="900" alt="Frame valid-pair disjointness for HJ(3, r)">
</p>

Partitioning `[N]` into `r` blocks of sizes `n₁, …, n_r`, each block `k` defines split words `σ_k(p) = 1^p 2^(n_k - p)` and middle words `τ_k(p, q) = 1^p 3^(q - p) 2^(n_k - q)`. Tracking the exact minimum count `s_k` of valid `k`-frames across `E_k` possible colour/interval types via balanced-pair convexity `bp(T, P)` yields monochromatic forcing whenever `(n₁ + 1) s_{r-1} > E_{r-1}`:

```math
E_1 = \binom{n_r + 1}{2} r(r-1), \quad s_1 = \mathrm{bp}(n_r + 1, r), \qquad s_{k+1} = \mathrm{bp}\big(s_k(n_{r-k}+1), E_k\big), \quad E_{k+1} = \binom{n_{r-k}+1}{2} E_k(r-k-1)
```

For `r = 3`, `[446, 85, 40]` gives `HJ(3, 3) ≤ 571` (`447 × 40,240 > 17,982,600`), and choosing `λ = r²·2ʳ` gives `HJ(3, r) ≤ (1 + r⁻²) Π_r` for `r ≥ 4`, that is `(HJ(3, r))^(2⁻ʳ) ≤ r - 1 - 1/r - 3/r² - 14/r³ + O(r⁻⁴)`, where `Π_r = r^(2^(r-1)) ∏_{i<r} (r-i)^(2^(r-1-i))` is the limit of the recursion for large blocks.

### 4. Subgroup `m`-fold cyclic zippers (`m ∣ r`) and central-symmetry folding

<p align="center">
  <img src="illustrations/04_subgroup_mfold_cyclic_zipper.svg" width="900" alt="Subgroup m-fold cyclic zippers">
</p>

For prime `p ≡ 1 (mod r)` and any divisor `m ∣ r`, lifting `S ⊆ 𝔽_p` and slope tuple `ε ∈ ℤ_m^t` via the Chinese Remainder Theorem (`w̃_a ≡ s_a mod p`, `w̃_a ≡ ε_a mod m`) couples power-residue characters with additive subgroup modes `((r/m) q ε_a) mod r` over `(y, q) ∈ 𝔽_p × ℤ_m`. The colouring is `Ψ(x) = χ(x mod p) + (r/m)(x mod m)` for `p ∤ x` and `Ψ(x) = (r/m)((x/p) mod m)` for `p ∣ x`, and only the constant word `1^{mp}` is recoloured. Besides the character condition (Z) this needs condition (G): for `1 ≤ q < m` the residues `qε_2, …, qε_t` are not all equal. All 16 certificates satisfy it; recolouring every level divisible by `mp` instead is not line-free in general. Central symmetry `c - S = S` halves the shift checks and reduces `t = 4, 5` candidates to `O(p)` canonical forms.

### 5. Decoupled simplex polychromatic blow-up (`π_q`)

<p align="center">
  <img src="illustrations/05_decoupled_simplex_blowup.svg" width="900" alt="Decoupled simplex polychromatic blow-up">
</p>

Pairing coordinatewise floor projection `π_q : Tₙ⁽ᵗ⁾ → T_{⌊n/q⌋}⁽ᵗ⁾` (which preserves corners whenever `q ∣ k`) with a fine modular `(S_ω, h)`-polychromatic block modulo `q` (handling scales `q ∤ k`) proves `HJ_ow(t, r) ≥ q · HJ_ow(t, r - ⌈r/h⌉)` directly on the simplex without paying a `1/(t-1)` van der Waerden projection factor.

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
   Edit and run [`solve_classic_dirichlet_sdp.py`](code/upper_hj42/solve_classic_dirichlet_sdp.py), [`solve_hjsym42_T2_sdp.py`](code/upper_hj42/solve_hjsym42_T2_sdp.py), [`solve_simplex_nonparam_hj42.py`](code/upper_hj42/solve_simplex_nonparam_hj42.py), [`harmonic_gap_frame_hj33.py`](code/upper_hj3r/harmonic_gap_frame_hj33.py), or [`solve_kappa_sym33_rainbow.py`](code/upper_hj3r/solve_kappa_sym33_rainbow.py), then audit any candidate JSON independently:
   ```bash
   python code/independent_audit_classic_hj42_sdp.py path/to/new_classic_hj42_cert.json
   python code/independent_audit_hjsym42_T2.py path/to/new_hjsym42_cert.json
   ```

4. **Attack open SAT instances (`code/sat_equivariant/`):**
   [`code/sat_equivariant/equivariant_atlas.py`](code/sat_equivariant/equivariant_atlas.py) encodes the open `C2d_inv = ⟨(12)(34)⟩` action on `T₁₄⁽⁴⁾` (344 orbits), [`benchmark_exporter.py`](code/sat_equivariant/benchmark_exporter.py) exports standalone DIMACS CNF benchmarks and checks witnesses for any `(t, r, n)`, and [`cube_T14_C4flip.py`](code/sat_equivariant/cube_T14_C4flip.py) / [`prove_t14c4_drup.py`](code/sat_equivariant/prove_t14c4_drup.py) provide Cube-and-Conquer and DRUP proof templates (see [`docs/OPEN_PROBLEMS_AND_DIRECTIONS.md`](docs/OPEN_PROBLEMS_AND_DIRECTIONS.md)).

---

## Repository layout

```text
hj-vdw-reproducibility/
├── README.md                           # Overview, verified bounds, quickstart, and methods
├── LICENSE                             # MIT License
├── CITATION.cff                        # Software citation metadata (v2.0.1+)
├── .zenodo.json                        # Zenodo metadata
├── requirements.txt                    # Python dependency list (numpy)
├── REFERENCES.md                       # Mathematical and software references
├── .gitattributes                      # No line-ending conversion under certificates/ (manifest hashes)
├── .github/workflows/verify.yml        # Automated CI: Lean build + verify_all + dense auditors + review verifiers
├── lean/                               # Pure-kernel Lean 4.35.0 formal proof package
│   ├── lean-toolchain                  # leanprover/lean4:v4.35.0
│   ├── lakefile.toml                   # Lake configuration
│   ├── README.md                       # Formal architecture & axiom audit instructions
│   ├── HJBounds.lean                   # Tier 1 pure-kernel root (12 modules, zero sorry/native_decide)
│   └── HJBounds/                       # Basic, LavrovParity, SimplexReweight, SymmetricT2Parity, ExactFejerKappaAll,
│                                       # HarmonicGapFrame, SOSQuartic, SpectralBridge, HJ3rRecursion,
│                                       # EquivariantAlgebra, Witnesses, RadixAndBlowUp, AlgebraicCertificates
├── certificates/                       # 58 indexed certificate & CNF files (manifest.json)
│   ├── manifest.json                   # SHA-256 checksums and byte sizes
│   ├── algebraic.json                  # Backward-compatible mirror of algebraic/algebraic.json
│   ├── hj42_upper/                     # Classic SDP (220), Sym T2 (49, K=30..40), Exact Fejer/SOS, Simplex (276..420) & Mult. (6,931..20,500)
│   ├── hj3r_upper/                     # Frame partitions (r = 2..6), harmonic-gap bracket curve, kappa_sym(3,3) <= 190 & 260
│   ├── algebraic/                      # 36 Rabung, 16 m-fold zippers, 4 polychromatic blocks, 10 blow-ups,
│   │                                   # blowup_chain.json (blocks and the step of every cell, 3 ≤ t ≤ 18)
│   ├── simplex/                        # 13 SAT simplex & one-weight witnesses
│   ├── sat_unsat/                      # T14 C4-flip 64-cube summary JSON and independent CNFs
│   ├── phj/                            # Polynomial Hales–Jewett certificates
│   └── vdw/                            # Van der Waerden 3-AP colourings
├── code/                               # Verifiers, zero-shared-code auditors, and search algorithms
│   ├── verify_all.py                   # Master 12-part verification script
│   ├── independent_audit_classic_hj42_sdp.py # Zero-shared-code auditor for Classic HJ(4,2) <= 220
│   ├── independent_audit_hjsym42_T2.py # Zero-shared-code auditor for HJ_sym(4,2) <= 49 & bracket curve
│   ├── independent_audit_kappa_sym33.py # Rainbow-forcing SAT + 524k FFT auditor for kappa_sym(3,3) <= 190 & 260
│   ├── independent_audit_simplex_hj42.py # Pure-NumPy dense auditor for HJ(4,2) <= 276 & 340
│   ├── independent_audit_hj42.py       # Pure-NumPy + 110-digit Decimal auditor for HJ(4,2) <= 6,931
│   ├── verify_simplex_identities_4_6.py # Brute-force check on [4]^6 of Identities 1 & 2
│   ├── verify_sym_T2_and_product_sdp.py # Brute-force check on [4]^5 & T_7^(4) of Product-SDP & T_2^(4) identities
│   ├── review/                         # Independent review verifiers (blow-up chain, zipper theorem, HJ(3,r)
│   │                                   # asymptotics, identities on [4]^5, HJ(4,2) re-audit, W(4,6) > 255,606)
│   ├── upper_hj42/                     # Dirichlet SDP, Sym T2 SDP, Exact Fejer, Simplex & Multinomial solvers
│   ├── upper_hj3r/                     # Frame, Harmonic-Gap & Rainbow-Forcing kappa_sym(3,3) solvers
│   ├── algebraic_search/               # Rabung, m-fold zipper, and polychromatic block scanners
│   ├── sat_equivariant/                # Orbit-quotient encoders, CNF benchmark exporter, Cube-and-Conquer & DRUP
│   └── phj_and_vdw/                    # C++ tabu search, CryptoMiniSat encoders, PHJ verifier
├── src/                                # Backward-compatible arXiv:2611.22205 scripts
├── docs/                               # Detailed results, methods, open problems, audit protocol
├── methods/METHODS.md                  # Backward-compatible arXiv:2611.22205 method notes
└── illustrations/                      # 6 standalone SVG figures (00_overview .. 05)
```

<details>
<summary>Certificate file formats (JSON &amp; CNF schemas across 58 indexed files)</summary>

* **`certificates/hj42_upper/`:**
  * Classic product-SDP (`CERT_HJ42_CLASSIC_SDP_n220.json` + `.npz`): stores `method`, `kind`, `n`, `K_R`, `f_profile`, `active` (`[a, weight]`), `g_npz` (compact `g_i` and per-slice `d_m` vectors), `t_vec`, `slice_lams`, `lhs_lower`, `rhs_upper`, `margin`, `gershgorin_pad`.
  * Symmetric `T₂⁽⁴⁾` SDP (`CERT_HJsym42_T2_FINSDP_n49.json` + `.npz`, `CERT_HJsym42_BRACKET_K*.json` + `.npz`): stores `n`, `D`, `K_R`, `f_profile`, `c`, `t_vec`, `d_vecs`, and `.npz` `g_d` orbit distributions.
  * Exact rational Fejér & SOS (`EXACT_FEJER_K46_n128335.json`, `EXACT_FEJER_K90_n10688.json`, `EXACT_RATIONAL_SOS_HJsym42_K20_n16499.json`): exact fraction strings / integer numerators & denominators.
  * Simplex-reweighted (`CERT_HJ42_NONPARAM_n276.json` + `.npz`, `CERT_HJ42_CHEV10_n340.json`, `DECONV_n380`, `SIMPLEX_n420`) and Multinomial (`CERT_HJ42_FINAL_BEST_n6931.json`, etc.).
* **`certificates/hj3r_upper/`:** `frame_upper_bounds.json` (`r = 2..6`), `harmonic_gap_bracket_hj33.json` (`K = 465..550`), and `CERT_kappa_sym_3_3_*.json` (`gadget, K, m_gad, corners, min_rainbows, D, c, R, min_g, bonus, pad2, margin`).
* **`certificates/algebraic/`:** `mfold_zipper_certificates.json` (`t, r, m, p, g, S, epsilon, crt_weights, HJ_lower_bound, kappa_ow_lower_bound`), `polychromatic_blocks_and_blowups.json`, `blowup_chain.json`, `algebraic.json` (36 Rabung records), `recursion.txt` (Weil primes).
* **`certificates/simplex/`:** `HJ3*.json` (`rows` strings of `Tₙ⁽³⁾` + `sha256_rows`), `CERT_t13*.json` (`cells`, `colours`), `WCERT_*.json` (`omega`, `palette` dict).
* **`certificates/sat_unsat/`, `phj/`, `vdw/`:** `T14_C4flip_64cubes_unsat.json`, DIMACS `.cnf` files `t14c4_independent.cnf` and `t22rot_independent.cnf`, `phj_certificates.json` (`cyclic`, `interval`, `exact`), and `W_*_3_N*.json` (`r, k=3, N, coloring`).

</details>

<details>
<summary>Lean 4.35.0 module index (12 Tier-1 pure-kernel modules + 1 Tier-2 module)</summary>

| Module | Selected Theorems | Role |
| :--- | :--- | :--- |
| [`HJBounds/Basic.lean`](lean/HJBounds/Basic.lean) | `lavrov_exact_identity`, `line_free_pair_identity`, `simplex_lift`, `oneWeight_lift` | Combinatorial lines, 4-point identity, simplex & one-weight lifts |
| [`HJBounds/LavrovParity.lean`](lean/HJBounds/LavrovParity.lean) | `card_perm4`, `lavrovDegree_even`, `lavrov_not_all_15_odd`, `lavrov_at_most_14_odd` | Parity argument across all 24 permutations in `S₄` |
| [`HJBounds/SOSQuartic.lean`](lean/HJBounds/SOSQuartic.lean) | `q0_nonneg`, `q0_ge_neg`, `q1_nonneg`, `q1_ge_neg` | Homogenized integer SOS proofs for `Q₀` and `Q₁` |
| [`HJBounds/SpectralBridge.lean`](lean/HJBounds/SpectralBridge.lean) | `gershgorin_quad_bound`, `cholesky_gershgorin_psd`, `chain_pair_lower_bound`, `hj42_contradiction_bridge` | Cholesky + Gershgorin residual PSD lower bound & contradiction bridge |
| [`HJBounds/SimplexReweight.lean`](lean/HJBounds/SimplexReweight.lean) | `simplex4_orthogonal_decomp`, `tv_bounded_range`, `chain_spin_pair_eq`, `simplex_reweight_master_bridge` | 3D orthogonal decomposition, finite-sum `1/6` TV bound, master bridge |
| [`HJBounds/SymmetricT2Parity.lean`](lean/HJBounds/SymmetricT2Parity.lean) | `T2_four_mono_pair_ceiling`, `fejer_riesz_sos_lower_bound`, `cert_K20_dominance_all`, `cert_K20_elementary_n37000`, `c3_rot_fixed_cell_obstruction`, `c4_flip_outer_corner_bichromatic` | `T₂⁽⁴⁾` 5-corner parity (`7/15` cap), finite Fejér–Riesz SOS, `κ_sym(4,2) ≤ 19`, and `C₃`-rot / `C₄`-flip obstructions |
| [`HJBounds/ExactFejerKappaAll.lean`](lean/HJBounds/ExactFejerKappaAll.lean) | `cert_fejer_K46_exact_realization`, `cert_fejer_K46_n129000`, `cert_fejer_K90_exact_realization`, `cert_fejer_K90_n10950`, `fejer_threshold_46_sharp` | Zero-float exact rational Fejér realizations proving `κ_all(4,2) ≤ 45` & `HJ(4,2) ≤ 10,950` |
| [`HJBounds/HarmonicGapFrame.lean`](lean/HJBounds/HarmonicGapFrame.lean) | `six_sum_shifted_prod_eq`, `spaced_len_le_ceilDiv`, `harmonic_gap_double_count`, `cert_kappa_all_3_3_le_464`, `cert_HJ33_bracket_K470`..`K550` | Spaced-set ceiling bound, `O(1)` length distribution, and `κ_all(3,3) ≤ 464` (`HJ^[465] ≤ 1,169,998`) |
| [`HJBounds/EquivariantAlgebra.lean`](lean/HJBounds/EquivariantAlgebra.lean) | `no_transposition_flip`, `no_double_transposition_flip_even`, `t14_no_C2d_flip` | Fixed-cell parity obstructions on `Tₙ⁽⁴⁾` |
| [`HJBounds/Witnesses.lean`](lean/HJBounds/Witnesses.lean) | `hj42_ge_14_oneweight`, `hj42_c4flip_ge_14`, `checkT13C4Equiv_true`, `hj33_sym_ge_22` | Pure-kernel `decide` verification of `T₁₃⁽⁴⁾` (`C₄`-flip + one-weight) & `T₂₁⁽³⁾` |
| [`HJBounds/HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean) | `top_block_pigeonhole`, `hj32_level_bound`..`hj36_level_bound`, `diagActive_disjoint` | Exact integer frame recursion `r = 2..6` & diagonal interval disjointness |
| [`HJBounds/RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean) | `radix_encoding_injective`, `simplex_quotient_step`, `crt_lift_mod_m`, `gr_divisible_scales_tight`, `pencil_size_ge_4_all` | Radix injectivity, `π_q` step, CRT zipper congruences, GR scales, `|P(x)| ≥ 4` |
| [`HJBounds/AlgebraicCertificates.lean`](lean/HJBounds/AlgebraicCertificates.lean) | `thm_HJ_4_5_ge_1556` .. `thm_poly_block_8_4_13` | Tier 2 (`native_decide`): 16 `m`-fold zippers & 4 polychromatic blocks |

See [`lean/README.md`](lean/README.md) for `#print axioms` audit instructions.

</details>

---

## Publications and related repositories

* **New preprint (*in preparation*):** Presents `HJ(4, 2) ≤ 220` (Dirichlet pooling-cap per-slice SDP), `HJ_sym(4, 2) ≤ 49`, zero-float rational `HJ(4, 2) ≤ 10,688`, bracket ceilings `κ_sym(4, 2) ≤ 19`, `κ_all(4, 2) ≤ 45`, `κ_all(3, 3) ≤ 464`, and `κ_sym(3, 3) ≤ 190`, `HJ(3, 3) ≤ 571` and general `HJ(3, r)` upper bounds, subgroup `m`-fold cyclic zippers, decoupled simplex polychromatic blow-ups, `C₃`-rotation simplex colourings, equivariant `C₄`-flip thresholds, and the 12-module Lean 4 library housed here.
* **Published companion preprint ([arXiv:2611.22205](https://arxiv.org/abs/2611.22205)):** Y. Mouhib, *More Lower Bounds for Hales–Jewett and van der Waerden Numbers*. Archived at backward-compatible paths `src/verify_all.py`, `certificates/algebraic.json`, `methods/METHODS.md`, and `REFERENCES.md`.
* **Earlier symmetric & SAT companion ([arXiv:2606.22155](https://arxiv.org/abs/2606.22155)):** Y. Mouhib, *Lower Bounds for the Hales–Jewett Numbers via Symmetric and One-Weight Colorings* (and ETH Zürich MSc Thesis). Code and DRAT-checked Gallai/Rado certificates live in [`ysmouhib/hj-certificates`](https://github.com/ysmouhib/hj-certificates) ([Zenodo DOI](https://doi.org/10.5281/zenodo.21537624)).
* **Interactive Explorer:** [The Hales–Jewett Explorer](https://ysmouhib.github.io/hales-jewett-explorer/) ([`ysmouhib/hales-jewett-explorer`](https://github.com/ysmouhib/hales-jewett-explorer)).

---

## Citation & License

Released under the [MIT License](LICENSE).

```bibtex
@misc{Mouhib2026Reproducibility,
  author       = {Younes Mouhib},
  title        = {Hales--Jewett numbers: certificates, verifiers and Lean~4 proofs (v2.0.1)},
  year         = {2026},
  publisher    = {GitHub / Zenodo},
  doi          = {10.5281/zenodo.24297572},
  howpublished = {\url{https://github.com/ysmouhib/hj-vdw-reproducibility}},
  note         = {Companion to arXiv:2611.22205 and forthcoming preprint}
}
```
