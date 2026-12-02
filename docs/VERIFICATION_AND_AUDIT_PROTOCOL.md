# Verification and Audit Protocol

This document specifies how every certificate and mathematical claim in this repository is checked, what each check proves, and what remains outside formal kernel verification.

---

## 1. Four Verification Levels

Every entry in [`README.md`](../README.md) and [`docs/RESULTS_AND_TABLES.md`](RESULTS_AND_TABLES.md) is tagged with one of four levels:

1. **Lean kernel:** Verified inside pure core Lean 4.35.0 (`lean/HJBounds.lean`, 17 modules, 311 theorems — 232 public and 79 helper; 740 total `.thmInfo` kernel declarations: 138 constructive `[]`, 602 within `[propext, Classical.choice, Quot.sound]`, zero Mathlib, zero `sorry`, zero `native_decide`). All finite `decide` theorems are reduced inside the Lean kernel (`cert_kappa_sym_3_3_le_137`, `cert_HJsym33_K138_le_51626`, `cert_HJsym33_K142_le_7578`, `cert_HJsym33_K160_le_1839`, `pruned_gadget_shift_injective_3`, `kappa_all_eq_kappa_sym_t3_iff`, `offdiag_42_sym_bracket3_unsat`, etc.). Note that `HJ3rRecursion.lean` and `HarmonicGapFrame.lean` check the integer arithmetic of the frame recursion, spaced-set ceiling, and 2nd-moment harmonic bounds (`cert_kappa_all_3_3_le_464`, `cert_kappa_all_3_4_le_21669473`, `cert_kappa_all_3_5_le_3240088745232689175`), `ExactFejerKappaAll.lean` and `SymmetricT2Parity.lean` prove the pure-rational zero-float realizations (`HJ(4, 2) ≤ 10,688`, `HJ_sym(4, 2) ≤ 1,266`, `κ_all(4, 2) ≤ 45`, `κ_sym(4, 2) ≤ 19`), `RadixAndBlowUp.lean` proves `radic_torus_bracket_hj_infinite` (all `t, r ≥ 2`) and `hj_sym_bracket4_3_2_unsat` (`κ_sym(3, 2) = 3`), `OffDiagonalHJ.lean` proves `hasBlueAdj2_iff_partial2`, `(4,2;4)` collapse refutation, and off-diagonal simplex/one-weight lifts, `NOFCommunication.lean` proves the two-sided corner cylinder bijection, and `PottsAndNormalizer.lean` proves the rationalized `120°` Potts corner dichotomy, 2D Gram PSD bridge, and `D₄` normalizer symmetries.
2. **Exact:** Verified deterministically in arbitrary-precision integer or rational Python arithmetic (`int`, `fractions.Fraction`, multi-limb integer matrix products `L_int @ L_intᵀ` with exact integer/rational Gershgorin radii):
   * **Stream A Zero-TV bounds:** [`code/independent_audit_hj42_thm3_zerotv.py`](../code/independent_audit_hj42_thm3_zerotv.py) (`HJ(4, 2) ≤ HJ^[91](4, 2) ≤ 94`, 90-bit margin `+7.389124 × 10⁻⁶`), [`code/independent_audit_hjsym42_zerotv3d.py`](../code/independent_audit_hjsym42_zerotv3d.py) (`HJ_sym(4, 2) ≤ 37`, 100-bit margin `+1.004572 × 10⁻⁵`, plus `K=35→39`, `K=30→40`, `K=25→50`, `K=22→66`, and archived `38, 40, 42, 44`), [`code/independent_audit_hjsym42_thm4b.py`](../code/independent_audit_hjsym42_thm4b.py) (Theorems IV/IVb: `HJ_sym^[20](4, 2) ≤ 483` [`+2.884475 × 10⁻⁶`] & `≤ 448` [90-bit `+5.900913 × 10⁻⁶`]), and [`code/independent_audit_hjsym42_thm5.py`](../code/independent_audit_hjsym42_thm5.py) (Theorem V: `HJ_sym^[20](4, 2) ≤ 280`, 88-bit 2-limb `int64` across `19,740` slices, margin `+2.245368 × 10⁻⁵`).
   * **Archived Product-SDP & Torus bounds:** [`code/independent_audit_hj42_zero_float.py`](../code/independent_audit_hj42_zero_float.py) (`HJ(4, 2) ≤ 134, 136, 150`, `HJ_sym(4, 2) ≤ 48`, `K=40/35/30`, and Machin-`π` `τ_max(4, 2) ≤ 16`).
   * **Stream B Exact SOS, Exhaustive & Tier-2:** [`code/independent_audit_kappa_sym33.py`](../code/independent_audit_kappa_sym33.py) (`κ_sym(3, 3) ≤ 137`, `HJ_sym^[138] ≤ 51,626`, `HJ_sym^[142] ≤ 7,578`, `HJ_sym^[160] ≤ 1,839`, plus baseline `≤ 141`), `decimal.Decimal` at `110` digits, and Tier-2 Lean `native_decide` (`lean/HJBounds/AlgebraicCertificates.lean`, 16 zippers + negative control + 44 polychromatic blocks `h = 3..9` = 61 declarations).
3. **Numerical:** Verified by standalone zero-shared-code NumPy scripts ([`code/independent_audit_classic_hj42_sdp.py`](../code/independent_audit_classic_hj42_sdp.py), [`code/independent_audit_hjsym42_T2.py`](../code/independent_audit_hjsym42_T2.py), [`code/review/audit_hj42_independent.py`](../code/review/audit_hj42_independent.py), [`code/independent_audit_simplex_hj42.py`](../code/independent_audit_simplex_hj42.py), [`code/independent_audit_hj42.py`](../code/independent_audit_hj42.py)) in IEEE-754 `float64` / `longdouble` arithmetic with explicit a-posteriori Cholesky–Gershgorin residuals.
4. **SAT solver / RUP proof:** Settled by CDCL solvers (`CaDiCaL 1.9.5` / `CaDiCaL 3.0.0` / `Glucose 4.2`). [`T8_s6_p106_ge1.drup.gz`](../certificates/sat_unsat/T8_s6_p106_ge1.drup.gz) (`46,896` steps), [`T11_s5_p166_ge1.drup.gz`](../certificates/sat_unsat/T11_s5_p166_ge1.drup.gz) (`182,013` steps), [`T8_s16_ge1.drup.gz`](../certificates/sat_unsat/T8_s16_ge1.drup.gz) (`37,329` steps), and [`T11_s5_ge1.drup.gz`](../certificates/sat_unsat/T11_s5_ge1.drup.gz) (`101,410` steps) are archived directly in Git and checked by a zero-dependency 2WL RUP checker in [`code/independent_audit_kappa_sym33.py`](../code/independent_audit_kappa_sym33.py); [`pruned_rainbow_gadgets_v28_drup.json`](../certificates/sat_unsat/pruned_rainbow_gadgets_v28_drup.json) records `7,207,728` RUP steps (`14,022,334` lines); `T14_C4flip_drup_verified.json` (`64` cubes, `25,011,349` DRUP lines) and `equivariant_probes_v4_c2d.json` (`16` cubes, `4,749,715` DRUP lines) record per-cube SHA-256 digests of 2WL RUP-verified traces; `offdiag_hj_k2_certificates.json`, `offdiag_hj_extensions.json` (`36 SAT, 6 UNSAT`), and `collapse_and_symmetry_census.json` are verified via [`code/off_diagonal/verify_offdiag_hj.py`](../code/off_diagonal/verify_offdiag_hj.py); `bracket_phase_transition.json` is checked via [`code/sat_equivariant/verify_bracket_phase_transition.py`](../code/sat_equivariant/verify_bracket_phase_transition.py); and `T14_oneweight_D3_to_13_unsat.json` (`145` tuples) and the `T₉..T₁₁` rainbow subcases are re-playable via `CaDiCaL 1.9.5`.

---

## 2. Manifest Integrity (`128` Indexed Files)

[`certificates/manifest.json`](../certificates/manifest.json) tracks `128` certificate, DRUP, array, and CNF files (total `196,474,487` bytes) with per-file `size_bytes` and `sha256` digests matching `certificates/` one-to-one (excluding `manifest.json` itself). The digests are those of the stored bytes (LF line endings), and [`.gitattributes`](../.gitattributes) turns off line-ending conversion under `certificates/` so that a Windows checkout with `core.autocrlf` gets identical bytes. Both [`code/verify_all.py`](../code/verify_all.py) (part `[0/12]`) and [`src/verify_all.py`](../src/verify_all.py) check every size and digest.

| Directory | File Count | Contents |
| :--- | :--- | :--- |
| `certificates/` | `1` | `algebraic.json` (backward-compatible mirror of `algebraic/algebraic.json`) |
| `certificates/algebraic/` | `5` | `algebraic.json` (46 Rabung, incl. 10 A. LaVerdi), `blowup_chain.json` (`90` cells, `3 ≤ t ≤ 18, 2 ≤ r ≤ 9`), `mfold_zipper_certificates.json` (16 zippers), `polychromatic_blocks_and_blowups.json` (`44` blocks `h = 3..9`, `50` blow-ups), `recursion.txt` |
| `certificates/hj3r_upper/` | `20` | `frame_upper_bounds.json`, `frames_family_colourings.json`, `harmonic_gap_bracket_hj33..35.json`, `CERT_HJsym33_T11s18_bracket_curve.json`, `SHARPNESS_WITNESSES_NEW_GADGETS.json`, `SHARPNESS_WITNESSES_PRUNED_V28.json`, `CERT_kappa33_PRUNED_SOS_K138/142/160.json`, and prior `CERT_kappa*.json` |
| `certificates/hj42_upper/` | `64` | `CERT_HJ42_THM3_ZEROTV_n94.json` + `_data.npz`, `CERT_HJsym42_ZEROTV3D_n37/K35_n39/K30_n40/K25_n50/K22_n66` + `_weights.npz`, `CERT_HJsym42_SZEGO_SOS_K20_n483.json`, `THM4B_FINITE_TOEP_K20_n448.json`, `THM5_1D_K20_n280.json` + `_data.npz`, archived `n134/136/150/n38..n44/T2_FINSDP_n48..49/BRACKET`, `tau_max <= 16`, 4 exact rational Fejér/SOS JSONs, Simplex, Multinomial |
| `certificates/nof/` | `1` | `nof_two_sided_certificates.json` (`24` two-sided corner-free witnesses & bijection checks) |
| `certificates/off_diagonal/` | `3` | `offdiag_hj_k2_certificates.json` (`k = 4..12`), `offdiag_hj_extensions.json` (`HJ(3,3,2,2;4) ≥ 12`, `HJ(4..7, 3)`, ordered triples), `collapse_and_symmetry_census.json` |
| `certificates/phj/` | `1` | `phj_certificates.json` |
| `certificates/sat_unsat/` | `15` | `T8_s6_p106_ge1.drup.gz`, `T11_s5_p166_ge1.drup.gz`, `pruned_rainbow_gadgets_v28_drup.json`, `T8_s16_ge1.drup.gz`, `T11_s5_ge1.drup.gz`, `new_rainbow_gadgets_drup_verified.json`, `T14_C4flip_*`, `equivariant_probes_v4_c2d.json`, `T14_oneweight_D3_to_13_unsat.json`, `bracket_phase_transition.json`, `collapse_torus_and_6_invariants.json`, `wscan_D3_12_n14_exact.json`, CNFs |
| `certificates/simplex/` | `13` | `HJ33_T21`, `LSCERT_t21sym_1`, `HJ34..HJ37`, `CERT_t13*`, `WCERT_t4r2n13_*` |
| `certificates/vdw/` | `5` | `W_8_3_N517`, `W_8_3_N522`, `W_10_3_N893`, `W_11_3_N1193`, `W_17_3_N3620` |

---

## 3. Automated Checks and CI Pipeline

GitHub Actions ([`.github/workflows/verify.yml`](../.github/workflows/verify.yml)) executes:

1. `python code/verify_all.py --skip-upper` (checking `manifest.json` SHA-256 checksums, Lean `lake build HJBounds` + `Lean.collectAxioms` audit across all `740` `.thmInfo` decls + Tier 2 `61` decls, exact Fejér/SOS, `HJ(3, r)` frame & harmonic-gap bounds, pruned `κ_sym(3, 3) ≤ 137` + baseline `≤ 141` exact SOS + 2WL RUP + FFT audits, `16` zippers, `44` blocks, `50` blow-ups + `90`-cell `blowup_chain.json`, `46` Rabung, `13` simplex/one-weight witnesses, `5` vdW colourings, Weil/Fourier-L1 asymptotics, `G([t]ⁿ)` coherence, `T₁₄⁽⁴⁾` / `T₁₃⁽⁴⁾` equivariant & `145`-tuple `wscan`, PHJ, NOF two-sided verification, `36 SAT / 6 UNSAT` off-diagonal witnesses + census, and bracket phase transition certificates);
2. `python code/verify_simplex_identities_4_6.py` and `python code/verify_sym_T2_and_product_sdp.py`;
3. Zero-TV pure-integer/rational auditors for the flagship `v2.9.0` `HJ(4, 2)` and `HJ_sym(4, 2)` bounds:
   * `python code/independent_audit_hj42_thm3_zerotv.py --self-test certificates/hj42_upper/CERT_HJ42_THM3_ZEROTV_n94.json`
   * `python code/independent_audit_hjsym42_zerotv3d.py --self-test ...n37.json ...K35_n39.json ...K30_n40.json`
   * `python code/independent_audit_hjsym42_thm4b.py --self-test`
   * `python code/independent_audit_hjsym42_thm5.py --self-test certificates/hj42_upper/CERT_HJsym42_THM5_1D_K20_n280.json`
   (alongside `CERT_HJsym42_T2_FINSDP_n48.json` and classic `n134, n136, n150` zero-float & dense checks);
4. `python src/verify_all.py` (backward-compatible verifier);
5. Review & cross-field verifiers in [`code/review/`](../code/review/).

Memory: [`code/independent_audit_hj42_zero_float.py`](../code/independent_audit_hj42_zero_float.py) stays below `1 GB` RAM across all certificates (`~0.87 GB` peak RSS on `n = 134, 136, 150`), and [`code/review/audit_hj42_independent.py`](../code/review/audit_hj42_independent.py) stays below `1.2 GB` (`~0.3 GB` for `n = 134, 136, 150`); the older unpooled dense float64 auditors peak near `3.5 GB` (`n = 276`), `6 GB` (`n = 150`), and `8 GB` (`n = 340`; GitHub standard runners provide `16 GB`).

---

## 4. Exact Rational / Multi-Limb Integer vs. IEEE-754 Double-Precision Audits for Spectral Upper Bounds

Flagship zero-TV (`n = 94`, `n_sym = 37`, `K = 20 → 280 / 448 / 483`) and archived product-SDP certificates pass 100% zero-float exact rational / integer Gershgorin verification:

* `CERT_HJ42_THM3_ZEROTV_n94.json` (`K_R = 91`, `3,942` tuples, `2,256` unique `(u₂ ≤ u₃)` slices, `ZERO TV ERROR`): zero-float 90-bit integer Gershgorin exact rational margin `+7.389123850444 × 10⁻⁶` (`tr(D_cert) = 0.044414887949 < 2/45`, 90-bit pad `+3.588 × 10⁻¹¹`, `LHS ≥ 0.488896278013 > 44/90`, [`independent_audit_hj42_thm3_zerotv.py`](../code/independent_audit_hj42_thm3_zerotv.py)).
* `CERT_HJsym42_ZEROTV3D_n37.json` (`K35_n39`, `K30_n40`, `K25_n50`, `K22_n66`; `ZERO TV ERROR`): zero-float 100-bit integer Gershgorin exact rational margins `+1.004572396551 × 10⁻⁵` (`n = 37`, `V = 9,880`), `+1.675158127724 × 10⁻⁴` (`K=35 → 39`), `+1.488007454790 × 10⁻⁴` (`K=30 → 40`), `+2.415436764526 × 10⁻⁴` (`K=25 → 50`), and `+1.291705896062 × 10⁻⁴` (`K=22 → 66`, `V = 52,394`, [`independent_audit_hjsym42_zerotv3d.py`](../code/independent_audit_hjsym42_zerotv3d.py)).
* `CERT_HJsym42_SZEGO_SOS_K20_n483.json` (Thm IV), `THM4B_FINITE_TOEP_K20_n448.json` (Thm IVb), & `THM5_1D_K20_n280.json` (Thm V): zero-float margins `+2.884475009868 × 10⁻⁶` (`n = 483`), `+5.900913228393 × 10⁻⁶` (`n = 448`, 90-bit pad `+3.416 × 10⁻¹⁰`), and `+2.245368363337 × 10⁻⁵` (`n = 280`, `19,740` slices, 88-bit 2-limb `int64` pad `+3.312 × 10⁻¹⁰`, [`independent_audit_hjsym42_thm4b.py`](../code/independent_audit_hjsym42_thm4b.py), [`independent_audit_hjsym42_thm5.py`](../code/independent_audit_hjsym42_thm5.py)).
* Archived `CERT_HJ42_CLASSIC_SDP_n134.json` (`x2_d20_a2.07`, `1,419` tuples, `K_R = 127`, `K_eff = 118`): zero-float exact rational margin `+8.807450 × 10⁻⁵` (`E_TV ≤ 0.0033407989`, `LHS ≥ 0.4895337631 > RHS ≤ 0.4894456887`); streaming dense `float64` margin `+9.162772 × 10⁻⁵` (`133/134` slices, Gershgorin pad `8.186 × 10⁻¹⁷`); review auditor `+1.768 × 10⁻⁴` (`0.3 GB` RAM).
* `CERT_HJ42_CLASSIC_SDP_n136.json` (`x2_d22_a2.28`, `1,418` tuples, `K_R = 120`, `K_eff = 114`): zero-float exact rational margin `+6.508723 × 10⁻⁵` (`E_TV ≤ 0.0041125720`, `LHS ≥ 0.4896394048 > RHS ≤ 0.4895743176`); streaming dense `float64` margin `+6.738730 × 10⁻⁵` (`135/136` slices, Gershgorin pad `8.190 × 10⁻¹⁷`); review auditor `+1.274 × 10⁻⁴` (`0.3 GB` RAM).
* `CERT_HJ42_CLASSIC_SDP_n150.json` (`fc_a0.90_c72`, `1,423` tuples): zero-float exact rational margin `+8.559699 × 10⁻⁵`; dense `float64` margin `+8.923489 × 10⁻⁵` (Gershgorin pad `8.431 × 10⁻¹⁷`); review auditor `+2.310 × 10⁻⁴` (`0.3 GB` RAM).
* `CERT_HJsym42_T2_FINSDP_n48.json`: zero-float exact rational margin `+1.284872 × 10⁻⁴`; dense `float64` margin `+1.291961 × 10⁻⁴` (`+1.531 × 10⁻⁴` with review auditor).
* `CERT_HJsym42_BRACKET_K40_n51.json`, `K35_n52.json`, `K30_n62.json`: zero-float exact rational margins `+1.0098 × 10⁻⁴`, `+4.2580 × 10⁻⁵`, `+8.1099 × 10⁻⁵` (review auditor `+6.019 × 10⁻⁴`, `+4.951 × 10⁻⁴`, `+7.635 × 10⁻⁴`).
* `CERT_HJ42_NONPARAM_n276.json`: dense `float64` margin `+7.921458 × 10⁻⁶` (`+2.986 × 10⁻⁴` with review auditor).
* `CERT_HJ42_CHEV10_n340.json`: dense `float64` margin `+2.687895 × 10⁻⁴` (`+3.757 × 10⁻⁴` with review auditor).
* `CERT_HJ42_FINAL_BEST_n6931.json`: dense `float64` margin `+1.041 × 10⁻⁷`, with `110`-digit `Decimal` multinomial moments.
