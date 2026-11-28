# Verification and Audit Protocol

This document specifies how every certificate and mathematical claim in this repository is checked, what each check proves, and what remains outside formal kernel verification.

---

## 1. Four Verification Levels

Every entry in [`README.md`](../README.md) and [`docs/RESULTS_AND_TABLES.md`](RESULTS_AND_TABLES.md) is tagged with one of four levels:

1. **Lean kernel:** Verified inside pure core Lean 4.35.0 (`lean/HJBounds.lean`, 9 modules: zero Mathlib, zero `sorry`, zero `native_decide`). All finite `decide` theorems are reduced inside the Lean kernel. Note that `HJ3rRecursion.lean` checks the integer arithmetic of the frame recursion (`levelCount`, `hj3rBound`, `top_block_pigeonhole`) rather than formalizing the combinatorial frame criterion itself, and `SimplexReweight.lean` / `SpectralBridge.lean` prove the listed algebraic identities plus the final contradiction arithmetic `simplex_reweight_master_bridge` *given* its hypotheses; the reduction from a line-free colouring to those hypotheses is a paper proof checked numerically on `[4]⁶` by [`code/verify_simplex_identities_4_6.py`](../code/verify_simplex_identities_4_6.py).
2. **Exact:** Verified deterministically in pure arbitrary-precision Python (`int`, `fractions.Fraction`, `decimal.Decimal` at `110` digits, exhaustive simplex/word/AP checks) via [`code/verify_all.py`](../code/verify_all.py), [`code/verify_simplex_identities_4_6.py`](../code/verify_simplex_identities_4_6.py), [`code/phj_and_vdw/verify_phj.py`](../code/phj_and_vdw/verify_phj.py), or Tier-2 Lean `native_decide` (`lean/HJBounds/AlgebraicCertificates.lean`).
3. **Numerical:** Verified by standalone zero-shared-code NumPy scripts ([`code/independent_audit_simplex_hj42.py`](../code/independent_audit_simplex_hj42.py), [`code/independent_audit_hj42.py`](../code/independent_audit_hj42.py)) in IEEE-754 `float64` arithmetic with explicit a-posteriori Cholesky–Gershgorin residuals `ε_m = ‖L_m L_mᵀ - A^(m)‖_∞` and `110`-digit `Decimal` multinomial moment checks (for `n = 6,931`).
4. **SAT solver:** Settled by external CDCL solvers (`CaDiCaL 1.9.5` / `CaDiCaL 3.0.0`). UNSAT claims whose DRUP/LRAT proof trace is not archived in the repository (`T14_C4flip_64cubes_unsat.json`) are reported explicitly as *SAT solver (no checked proof file)*.

---

## 2. Manifest Integrity (`42` Indexed Files)

[`certificates/manifest.json`](../certificates/manifest.json) tracks `42` certificate, array, and CNF files (total `15,030,840` bytes) with per-file `size_bytes` and `sha256` digests matching `git ls-files certificates/` one-to-one (excluding `manifest.json` itself). The digests are those of the stored bytes (LF line endings); [`.gitattributes`](../.gitattributes) turns off line-ending conversion under `certificates/` so that a Windows checkout with `core.autocrlf` gets the same bytes. Both [`code/verify_all.py`](../code/verify_all.py) (part `[0/11]`) and [`src/verify_all.py`](../src/verify_all.py) check every size and digest.

| Directory | File Count | Contents |
| :--- | :--- | :--- |
| `certificates/` | `1` | `algebraic.json` (backward-compatible mirror of `algebraic/algebraic.json`) |
| `certificates/algebraic/` | `5` | `algebraic.json` (36 Rabung), `blowup_chain.json` (blocks and every blow-up cell, `3 ≤ t ≤ 18`), `mfold_zipper_certificates.json` (16 zippers), `polychromatic_blocks_and_blowups.json` (4 blocks, 10 blow-ups), `recursion.txt` |
| `certificates/hj3r_upper/` | `1` | `frame_upper_bounds.json` (`r = 2..6`) |
| `certificates/hj42_upper/` | `13` | `CERT_HJ42_NONPARAM_n276.json` + `_g.npz`, `CERT_HJ42_CHEV10_n340.json`, `DECONV_n380`, `SIMPLEX_n420`, `FINAL_BEST_n6931`, `HALO_BEST_n7885`, `GENA_BETA_n10000`, `EXACTLP_n20500`, and `SUB7K`/`7000` variants |
| `certificates/phj/` | `1` | `phj_certificates.json` |
| `certificates/sat_unsat/` | `3` | `T14_C4flip_64cubes_unsat.json`, `t14c4_independent.cnf`, `t22rot_independent.cnf` |
| `certificates/simplex/` | `13` | `HJ33_T21`, `LSCERT_t21sym_1`, `HJ34..HJ37`, `CERT_t13*`, `WCERT_t4r2n13_*` |
| `certificates/vdw/` | `5` | `W_8_3_N517`, `W_8_3_N522`, `W_10_3_N893`, `W_11_3_N1193`, `W_17_3_N3620` |

---

## 3. Automated Checks and CI Pipeline

GitHub Actions ([`.github/workflows/verify.yml`](../.github/workflows/verify.yml)) executes:

1. `python code/verify_all.py --skip-upper` (checking `manifest.json` SHA-256 checksums, Lean `lake build HJBounds` + `#print axioms` audit, `HJ(3, r)` frame bounds, `16` `m`-fold zippers, `4` polychromatic blocks, `10` blow-ups, `36` Rabung bounds, `13` simplex/one-weight witnesses, `5` vdW colourings, Weil/Fourier-L1 asymptotics, `G([t]ⁿ)` & GR checks, `T₁₄⁽⁴⁾` metadata consistency, and PHJ verification);
2. `python code/verify_simplex_identities_4_6.py` (exhaustive brute-force verification on `[4]⁶` of Lavrov's 15-line cap and both simplex-reweighting slice identities);
3. `python code/independent_audit_simplex_hj42.py certificates/hj42_upper/CERT_HJ42_CHEV10_n340.json`;
4. `python code/independent_audit_simplex_hj42.py certificates/hj42_upper/CERT_HJ42_NONPARAM_n276.json`;
5. `python src/verify_all.py` (the backward-compatible verifier, including the manifest digests);
6. the review verifiers in [`code/review/`](../code/review/): `verify_blowup_chain.py`, `verify_zipper_theorem.py` (with `zipper_check.c`), `verify_hj3_asymptotic.py`, `identities_bruteforce_4_5.py`, `verify_kim_w46.py` (with `kim_w46_check.c`, `W(4, 6) > 255,606`), and `audit_hj42_independent.py` on the `n = 276` certificate (own total-variation code and its own SDP diagonal certificates; about 2 minutes and 0.3 GB).

Memory: the `n = 276` dense audit peaks near 3.5 GB and the `n = 340` audit needs more than 8 GB (GitHub's standard runners have 16 GB).

To additionally run the full `110`-digit `Decimal` + dense Cholesky audit on `n = 6,931` (`CERT_HJ42_FINAL_BEST_n6931.json`, `~110s` in pure NumPy), run `python code/verify_all.py` without `--skip-upper` or call [`code/independent_audit_hj42.py`](../code/independent_audit_hj42.py) directly.

---

## 4. IEEE-754 Double-Precision Disclosure for Spectral Upper Bounds

The dense audits in [`code/independent_audit_simplex_hj42.py`](../code/independent_audit_simplex_hj42.py) and [`code/independent_audit_hj42.py`](../code/independent_audit_hj42.py) execute in hardware IEEE-754 `float64` (not certified interval arithmetic). To guard against floating-point drift, each slice factorization checks `ε_m = ‖L_m L_mᵀ - A^(m)‖_∞` and subtracts `0.25 · (hi_l + ε_m) · d_sum · scale` explicitly:

* `CERT_HJ42_NONPARAM_n276.json`: certified margin `+7.921458 × 10⁻⁶`, maximum Gershgorin `ε_m = 3.126 × 10⁻¹⁸`, accumulated Gershgorin pad `6.771 × 10⁻¹⁷`, normalization check `< 10⁻¹⁵` (the residuals depend on the BLAS build: another machine printed `4.369 × 10⁻¹⁸` and `9.470 × 10⁻¹⁷` with the same margin).
* `CERT_HJ42_CHEV10_n340.json`: certified margin `+2.687895 × 10⁻⁴`, maximum Gershgorin `ε_m = 3.203 × 10⁻¹⁸`, accumulated Gershgorin pad `7.039 × 10⁻¹⁷`.
* `CERT_HJ42_FINAL_BEST_n6931.json`: certified margin `+1.041 × 10⁻⁷` (`+8.78 × 10⁻⁸` with the SciPy banded backend), total Gershgorin pad `7.04 × 10⁻¹⁷`, coupled with `110`-digit `Decimal` multinomial moment evaluation (`495` subsets across `467` slices).

Although the positive margins exceed floating-point residuals by more than ten orders of magnitude (and for `n = 276` by more than `10¹⁰`), formal interval-arithmetic replay remains a future enhancement.
