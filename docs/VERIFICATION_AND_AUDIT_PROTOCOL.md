# Verification and Audit Protocol

This document specifies how every certificate and mathematical claim in this repository is checked, what each check proves, and what remains outside formal kernel verification.

---

## 1. Four Verification Levels

Every entry in [`README.md`](../README.md) and [`docs/RESULTS_AND_TABLES.md`](RESULTS_AND_TABLES.md) is tagged with one of four levels:

1. **Lean kernel:** Verified inside pure core Lean 4.35.0 (`lean/HJBounds.lean`, 14 modules: zero Mathlib, zero `sorry`, zero `native_decide`). All finite `decide` theorems are reduced inside the Lean kernel. Note that `HJ3rRecursion.lean` and `HarmonicGapFrame.lean` check the integer arithmetic of the frame recursion, spaced-set ceiling, and 2nd-moment harmonic bounds (`cert_kappa_all_3_3_le_464`, `cert_kappa_all_3_4_le_21669473`, `cert_kappa_all_3_5_le_3240088745232689175`), `ExactFejerKappaAll.lean` and `SymmetricT2Parity.lean` prove the pure-rational zero-float realizations (`HJ(4, 2) ≤ 10,688`, `HJ_sym(4, 2) ≤ 1,266`, `κ_all(4, 2) ≤ 45`, `κ_sym(4, 2) ≤ 19`), `NOFCommunication.lean` proves the two-sided corner cylinder bijection, and `PottsAndNormalizer.lean` proves the rationalized `120°` Potts corner dichotomy, 2D Gram PSD bridge, and `D₄` normalizer symmetries. The reductions from a line-free colouring on `[4]ⁿ` or `Tₙ⁽⁴⁾` to the finite-sum hypotheses of `SimplexReweight.lean` / `SpectralBridge.lean` are paper proofs checked numerically on `[4]⁶`, `[4]⁵`, and `T₇⁽⁴⁾` by [`code/verify_simplex_identities_4_6.py`](../code/verify_simplex_identities_4_6.py) and [`code/verify_sym_T2_and_product_sdp.py`](../code/verify_sym_T2_and_product_sdp.py).
2. **Exact:** Verified deterministically in pure arbitrary-precision Python (`int`, `fractions.Fraction`, `decimal.Decimal` at `110` digits, exhaustive simplex/word/AP checks) via [`code/verify_all.py`](../code/verify_all.py), [`code/review/verify_blowup_chain.py`](../code/review/verify_blowup_chain.py), [`code/review/verify_zipper_theorem.py`](../code/review/verify_zipper_theorem.py), [`code/nof/verify_nof_two_sided.py`](../code/nof/verify_nof_two_sided.py), or Tier-2 Lean `native_decide` (`lean/HJBounds/AlgebraicCertificates.lean`, 16 zippers + 19 blocks + negative control).
3. **Numerical:** Verified by standalone zero-shared-code NumPy scripts ([`code/independent_audit_classic_hj42_sdp.py`](../code/independent_audit_classic_hj42_sdp.py), [`code/independent_audit_hjsym42_T2.py`](../code/independent_audit_hjsym42_T2.py), [`code/independent_audit_simplex_hj42.py`](../code/independent_audit_simplex_hj42.py), [`code/independent_audit_hj42.py`](../code/independent_audit_hj42.py), [`code/independent_audit_kappa_sym33.py`](../code/independent_audit_kappa_sym33.py)) in IEEE-754 `float64` arithmetic with explicit a-posteriori Cholesky–Gershgorin residuals `ε_m = ‖L_m L_mᵀ - A^(m)‖_∞` (or a `524,288`-pt FFT + 2nd-order Taylor–Lipschitz pad).
4. **SAT solver:** Settled by external CDCL solvers (`CaDiCaL 1.9.5` / `CaDiCaL 3.0.0`). UNSAT claims whose DRUP/LRAT proof trace is not archived in the repository (`T14_C4flip_64cubes_unsat.json`, `wscan_D3_12_n14_exact.json`, and the `T₁₁⁽³⁾` / `T₁₀⁽³⁾` rainbow case splits) are reported explicitly as *SAT solver (no checked proof file)*.

---

## 2. Manifest Integrity (`68` Indexed Files)

[`certificates/manifest.json`](../certificates/manifest.json) tracks `68` certificate, array, and CNF files (total `51,649,704` bytes) with per-file `size_bytes` and `sha256` digests matching `git ls-files certificates/` one-to-one (excluding `manifest.json` itself). [`.gitattributes`](../.gitattributes) turns off line-ending conversion under `certificates/` so that a Windows checkout with `core.autocrlf` gets identical bytes. Both [`code/verify_all.py`](../code/verify_all.py) (part `[0/12]`) and [`src/verify_all.py`](../src/verify_all.py) check every size and digest.

| Directory | File Count | Contents |
| :--- | :--- | :--- |
| `certificates/` | `1` | `algebraic.json` (backward-compatible mirror of `algebraic/algebraic.json`) |
| `certificates/algebraic/` | `5` | `algebraic.json` (36 Rabung), `blowup_chain.json` (`3 ≤ t ≤ 18`), `mfold_zipper_certificates.json` (16 zippers), `polychromatic_blocks_and_blowups.json` (19 blocks, 32 blow-ups), `recursion.txt` |
| `certificates/hj3r_upper/` | `9` | `frame_upper_bounds.json`, `harmonic_gap_bracket_hj33..35.json`, `CERT_HJsym33_T11s18_bracket_curve.json`, and 4 `CERT_kappa_sym_3_3_*.json` (`≤ 159, 175, 190, 260`) |
| `certificates/hj42_upper/` | `29` | `CERT_HJ42_CLASSIC_SDP_n150.json` + `_g.npz`, `CERT_HJsym42_T2_FINSDP_n48/n49` + `_g.npz`, `BRACKET_K30/35/40` + `_g.npz`, 4 exact rational Fejér/SOS JSONs (`1266, 10688, 16499, 128335`), `NONPARAM_n276` + `_g.npz`, `CHEV10_n340`, and Multinomial milestones |
| `certificates/nof/` | `1` | `nof_two_sided_certificates.json` (`24` two-sided corner-free witnesses & bijection checks) |
| `certificates/phj/` | `1` | `phj_certificates.json` |
| `certificates/sat_unsat/` | `4` | `T14_C4flip_64cubes_unsat.json`, `wscan_D3_12_n14_exact.json`, `t14c4_independent.cnf`, `t22rot_independent.cnf` |
| `certificates/simplex/` | `13` | `HJ33_T21`, `LSCERT_t21sym_1`, `HJ34..HJ37`, `CERT_t13*`, `WCERT_t4r2n13_*` |
| `certificates/vdw/` | `5` | `W_8_3_N517`, `W_8_3_N522`, `W_10_3_N893`, `W_11_3_N1193`, `W_17_3_N3620` |

---

## 3. Automated Checks and CI Pipeline

GitHub Actions ([`.github/workflows/verify.yml`](../.github/workflows/verify.yml)) executes:

1. `python code/verify_all.py --skip-upper` (checking `manifest.json` SHA-256 checksums, Lean `lake build HJBounds` + `#print axioms` audit across 88 theorems + `AlgebraicCertificates`, exact Fejér/SOS `10,688` & `1,266`, `HJ(3, r)` frame & harmonic-gap bounds, `κ_sym(3, 3) ≤ 159..260` FFT audits, `16` zippers, `19` blocks, `32` blow-ups + `blowup_chain.json`, `36` Rabung, `13` simplex/one-weight witnesses, `5` vdW colourings, Weil/Fourier-L1 asymptotics, `G([t]ⁿ)` coherence, `T₁₄⁽⁴⁾` `C₄-flip` & `109`-tuple `wscan`, PHJ, and NOF two-sided verification);
2. `python code/verify_simplex_identities_4_6.py` and `python code/verify_sym_T2_and_product_sdp.py`;
3. `python src/verify_all.py` (backward-compatible verifier);
4. Review & cross-field verifiers (`verify_blowup_chain.py`, `verify_zipper_theorem.py`, `verify_hj3_asymptotic.py`, `identities_bruteforce_4_5.py`, `verify_kim_w46.py` + `kim_w46_check.c`, `verify_nof_two_sided.py`);
5. Zero-shared-code dense Cholesky–Gershgorin audits: `independent_audit_hjsym42_T2.py` (`n = 48, 49, K = 40`), `independent_audit_classic_hj42_sdp.py` (`n = 150`), `audit_hj42_independent.py` (`n = 276`), and `independent_audit_simplex_hj42.py` (`n = 276`).

---

## 4. IEEE-754 Double-Precision Disclosure for Spectral Upper Bounds

The dense audits execute in hardware IEEE-754 `float64` (not certified interval arithmetic), subtracting `0.25 · (hi_l + ε_m) · d_sum · scale` with `ε_m = ‖L_m L_mᵀ - A^(m)‖_∞` on every slice:

* `CERT_HJ42_CLASSIC_SDP_n150.json`: certified margin `+7.809818 × 10⁻⁵`, accumulated Gershgorin pad `8.641 × 10⁻¹⁷` (`149/150` slices).
* `CERT_HJsym42_T2_FINSDP_n48.json`: certified margin `+1.291961 × 10⁻⁴`, accumulated Gershgorin pad `7.405 × 10⁻¹⁷` (`47/48` slices).
* `CERT_HJ42_NONPARAM_n276.json`: certified margin `+7.921458 × 10⁻⁶`, accumulated Gershgorin pad `6.771 × 10⁻¹⁷`.
* `CERT_HJ42_CHEV10_n340.json`: certified margin `+2.687895 × 10⁻⁴`, accumulated Gershgorin pad `7.039 × 10⁻¹⁷`.
* `CERT_HJ42_FINAL_BEST_n6931.json`: certified margin `+1.041 × 10⁻⁷`, accumulated Gershgorin pad `7.04 × 10⁻¹⁷`, with `110`-digit `Decimal` multinomial moment evaluation.
