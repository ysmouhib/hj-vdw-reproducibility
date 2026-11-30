# Verification and Audit Protocol

This document specifies how every certificate and mathematical claim in this repository is checked, what each check proves, and what remains outside formal kernel verification.

---

## 1. Four Verification Levels

Every entry in [`README.md`](../README.md) and [`docs/RESULTS_AND_TABLES.md`](RESULTS_AND_TABLES.md) is tagged with one of four levels:

1. **Lean kernel:** Verified inside pure core Lean 4.35.0 (`lean/HJBounds.lean`, 14 modules, 205 theorems — 172 public and 33 helper: zero Mathlib, zero `sorry`, zero `native_decide`). All finite `decide` theorems are reduced inside the Lean kernel. Note that `HJ3rRecursion.lean` and `HarmonicGapFrame.lean` check the integer arithmetic of the frame recursion, spaced-set ceiling, and 2nd-moment harmonic bounds (`cert_kappa_all_3_3_le_464`, `cert_kappa_all_3_4_le_21669473`, `cert_kappa_all_3_5_le_3240088745232689175`), `ExactFejerKappaAll.lean` and `SymmetricT2Parity.lean` prove the pure-rational zero-float realizations (`HJ(4, 2) ≤ 10,688`, `HJ_sym(4, 2) ≤ 1,266`, `κ_all(4, 2) ≤ 45`, `κ_sym(4, 2) ≤ 19`), `NOFCommunication.lean` proves the two-sided corner cylinder bijection, and `PottsAndNormalizer.lean` proves the rationalized `120°` Potts corner dichotomy, 2D Gram PSD bridge, and `D₄` normalizer symmetries. The reductions from a line-free colouring on `[4]ⁿ` or `Tₙ⁽⁴⁾` to the finite-sum hypotheses of `SimplexReweight.lean` / `SpectralBridge.lean` are paper proofs checked in exact rationals on `[4]⁵`, `T₇⁽⁴⁾`, `T₈⁽⁴⁾`, and `T₉⁽⁴⁾` by [`code/independent_audit_hj42_zero_float.py`](../code/independent_audit_hj42_zero_float.py) and [`code/review/identities_symmetric_T2.py`](../code/review/identities_symmetric_T2.py) (and numerically on `[4]⁶` by [`code/verify_simplex_identities_4_6.py`](../code/verify_simplex_identities_4_6.py)).
2. **Exact:** Verified deterministically in pure arbitrary-precision Python (`int`, `fractions.Fraction`, integer matrix products `L_int @ L_intᵀ` with exact rational Gershgorin radii in [`code/independent_audit_hj42_zero_float.py`](../code/independent_audit_hj42_zero_float.py) for `HJ(4, 2) ≤ 150`, `HJ_sym(4, 2) ≤ 48`, and `HJ_sym^[40,35,30](4, 2) ≤ 51, 52, 62`, exact rational SOS in [`code/independent_audit_kappa_sym33.py`](../code/independent_audit_kappa_sym33.py) for `κ_sym(3, 3) ≤ 159`, `decimal.Decimal` at `110` digits, and exhaustive simplex/word/translate/AP checks) via [`code/verify_all.py`](../code/verify_all.py), [`code/review/`](../code/review/), [`code/nof/verify_nof_two_sided.py`](../code/nof/verify_nof_two_sided.py), or Tier-2 Lean `native_decide` (`lean/HJBounds/AlgebraicCertificates.lean`, 16 zippers + 19 blocks + negative control).
3. **Numerical:** Verified by standalone zero-shared-code NumPy scripts ([`code/independent_audit_classic_hj42_sdp.py`](../code/independent_audit_classic_hj42_sdp.py), [`code/independent_audit_hjsym42_T2.py`](../code/independent_audit_hjsym42_T2.py), [`code/review/audit_hj42_independent.py`](../code/review/audit_hj42_independent.py), [`code/independent_audit_simplex_hj42.py`](../code/independent_audit_simplex_hj42.py), [`code/independent_audit_hj42.py`](../code/independent_audit_hj42.py)) in IEEE-754 `float64` / `longdouble` arithmetic with explicit a-posteriori Cholesky–Gershgorin residuals.
4. **SAT solver / RUP proof:** Settled by CDCL solvers (`CaDiCaL 1.9.5` / `CaDiCaL 3.0.0`). [`T8_s16_ge1.drup.gz`](../certificates/sat_unsat/T8_s16_ge1.drup.gz) (`37,329` steps) is archived directly in Git and checked by a zero-dependency 2WL RUP checker in [`code/independent_audit_kappa_sym33.py`](../code/independent_audit_kappa_sym33.py); `T14_C4flip_drup_verified.json` (`64` cubes, `25,011,349` DRUP lines) and `equivariant_probes_v4_c2d.json` (`16` cubes, `4,749,715` DRUP lines) record per-cube SHA-256 digests of 2WL RUP-verified traces re-generable via `code/sat_equivariant/`; and `T14_oneweight_D3_to_13_unsat.json` (`145` tuples) and the `T₉..T₁₁` rainbow subcases are re-playable directly via `CaDiCaL 1.9.5`.

---

## 2. Manifest Integrity (`75` Indexed Files)

[`certificates/manifest.json`](../certificates/manifest.json) tracks `75` certificate, DRUP, array, and CNF files (total `52,339,762` bytes) with per-file `size_bytes` and `sha256` digests matching `git ls-files certificates/` one-to-one (excluding `manifest.json` itself). The digests are those of the stored bytes (LF line endings), and [`.gitattributes`](../.gitattributes) turns off line-ending conversion under `certificates/` so that a Windows checkout with `core.autocrlf` gets identical bytes. Both [`code/verify_all.py`](../code/verify_all.py) (part `[0/12]`) and [`src/verify_all.py`](../src/verify_all.py) check every size and digest.

| Directory | File Count | Contents |
| :--- | :--- | :--- |
| `certificates/` | `1` | `algebraic.json` (backward-compatible mirror of `algebraic/algebraic.json`) |
| `certificates/algebraic/` | `5` | `algebraic.json` (46 Rabung, incl. 10 A. LaVerdi), `blowup_chain.json` (`3 ≤ t ≤ 18`), `mfold_zipper_certificates.json` (16 zippers), `polychromatic_blocks_and_blowups.json` (19 blocks, 32 blow-ups), `recursion.txt` |
| `certificates/hj3r_upper/` | `12` | `frame_upper_bounds.json`, `frames_family_colourings.json` (two frame-family tightness colourings), `harmonic_gap_bracket_hj33..35.json`, `CERT_HJsym33_T11s18_bracket_curve.json`, and 6 `CERT_kappa_sym_3_3_*.json` (exact rational SOS + FFT) |
| `certificates/hj42_upper/` | `29` | `CERT_HJ42_CLASSIC_SDP_n150.json` + `_g.npz`, `CERT_HJsym42_T2_FINSDP_n48/n49` + `_g.npz`, `BRACKET_K30/35/40` (`≤ 62, 52, 51`) + `_g.npz`, 4 exact rational Fejér/SOS JSONs (`1266, 10688, 16499, 128335`), `NONPARAM_n276` + `_g.npz`, `CHEV10_n340`, and Multinomial milestones |
| `certificates/nof/` | `1` | `nof_two_sided_certificates.json` (`24` two-sided corner-free witnesses & bijection checks) |
| `certificates/phj/` | `1` | `phj_certificates.json` |
| `certificates/sat_unsat/` | `8` | `T8_s16_ge1.drup.gz`, `T14_C4flip_drup_verified.json`, `equivariant_probes_v4_c2d.json`, `T14_oneweight_D3_to_13_unsat.json`, `T14_C4flip_64cubes_unsat.json`, `wscan_D3_12_n14_exact.json`, `t14c4_independent.cnf`, `t22rot_independent.cnf` |
| `certificates/simplex/` | `13` | `HJ33_T21`, `LSCERT_t21sym_1`, `HJ34..HJ37`, `CERT_t13*`, `WCERT_t4r2n13_*` |
| `certificates/vdw/` | `5` | `W_8_3_N517`, `W_8_3_N522`, `W_10_3_N893`, `W_11_3_N1193`, `W_17_3_N3620` |

---

## 3. Automated Checks and CI Pipeline

GitHub Actions ([`.github/workflows/verify.yml`](../.github/workflows/verify.yml)) executes:

1. `python code/verify_all.py --skip-upper` (checking `manifest.json` SHA-256 checksums, Lean `lake build HJBounds` + `#print axioms` audit across 88 exported milestone theorems of the 205 theorems in `HJBounds` + `AlgebraicCertificates`, exact Fejér/SOS `10,688` & `1,266`, `HJ(3, r)` frame & harmonic-gap bounds, `κ_sym(3, 3) ≤ 159` exact SOS + 2WL RUP + FFT audits, `16` zippers, `19` blocks, `32` blow-ups + `blowup_chain.json`, `46` Rabung, `13` simplex/one-weight witnesses, `5` vdW colourings, Weil/Fourier-L1 asymptotics, `G([t]ⁿ)` coherence, `T₁₄⁽⁴⁾` / `T₁₃⁽⁴⁾` equivariant & `145`-tuple `wscan`, PHJ, and NOF two-sided verification);
2. `python code/verify_simplex_identities_4_6.py` and `python code/verify_sym_T2_and_product_sdp.py`;
3. `python src/verify_all.py` (backward-compatible verifier);
4. Review & cross-field verifiers in [`code/review/`](../code/review/): `verify_blowup_chain.py`, `verify_zipper_theorem.py` (with `zipper_check.c` and `zipper_periodic_check.c`), `verify_hj3_asymptotic.py`, `verify_frames_family.py`, `identities_bruteforce_4_5.py`, `identities_symmetric_T2.py`, `verify_recursion.py`, `verify_rabung.py` (all `61,445,656` translates), `verify_kim_w46.py` + `kim_w46_check.c`, and `verify_nof_two_sided.py`;
5. Zero-float exact rational & zero-shared-code Cholesky–Gershgorin audits: `independent_audit_hj42_zero_float.py`, `independent_audit_hjsym42_T2.py` (`n = 48, 49, K = 40, 35, 30`), `independent_audit_classic_hj42_sdp.py` (`n = 150`), `audit_hj42_independent.py` (`n = 150, 276, 340, 420` and `HJ_sym` `n = 48, 49, K = 40`, staying below `1.2 GB` RAM, `0.3 GB` for `n = 150`), and `independent_audit_simplex_hj42.py` (`n = 276`).

Memory: [`code/independent_audit_hj42_zero_float.py`](../code/independent_audit_hj42_zero_float.py) stays near `0.2 GB` RAM across all certificates (including `n = 150`), and [`code/review/audit_hj42_independent.py`](../code/review/audit_hj42_independent.py) stays below `1.2 GB` (`0.3 GB` for `n = 150`); the older unpooled dense float64 auditors peak near `3.5 GB` (`n = 276`), `6 GB` (`n = 150`), and `8 GB` (`n = 340`; GitHub standard runners provide `16 GB`).

---

## 4. Exact Rational vs. IEEE-754 Double-Precision Audits for Spectral Upper Bounds

Flagship product-SDP certificates pass **both** 100% zero-float exact rational verification (`independent_audit_hj42_zero_float.py`, integer `L_int @ L_intᵀ` + exact rational Gershgorin radii) and standalone `float64` / `longdouble` audits:

* `CERT_HJ42_CLASSIC_SDP_n150.json` (`fc_a0.90_c72`, `1,423` tuples): zero-float exact rational margin `+8.559699 × 10⁻⁵`; dense `float64` margin `+8.923489 × 10⁻⁵` (Gershgorin pad `8.431 × 10⁻¹⁷`); review auditor `+2.310 × 10⁻⁴` (`0.3 GB` RAM).
* `CERT_HJsym42_T2_FINSDP_n48.json`: zero-float exact rational margin `+1.284872 × 10⁻⁴`; dense `float64` margin `+1.291961 × 10⁻⁴` (`+1.531 × 10⁻⁴` with review auditor).
* `CERT_HJsym42_BRACKET_K40_n51.json`, `K35_n52.json`, `K30_n62.json`: zero-float exact rational margins `+1.0098 × 10⁻⁴`, `+4.2580 × 10⁻⁵`, `+8.1099 × 10⁻⁵` (review auditor `+6.019 × 10⁻⁴`, `+4.951 × 10⁻⁴`, `+7.635 × 10⁻⁴`).
* `CERT_HJ42_NONPARAM_n276.json`: dense `float64` margin `+7.921458 × 10⁻⁶` (`+2.986 × 10⁻⁴` with review auditor).
* `CERT_HJ42_CHEV10_n340.json`: dense `float64` margin `+2.687895 × 10⁻⁴` (`+3.757 × 10⁻⁴` with review auditor).
* `CERT_HJ42_FINAL_BEST_n6931.json`: dense `float64` margin `+1.041 × 10⁻⁷`, with `110`-digit `Decimal` multinomial moments.
