# Results and Certificate Tables

Every bound in these tables is tied directly to an archived certificate or formal proof in the repository, together with its verification level (`Lean kernel`, `Exact`, `Numerical`, or `SAT solver`).

---

## 1. Upper Bounds

### 1A. Progression of `HJ(4, 2)` Upper Bounds

| Bound | Method | Verification | Certificate | Auditor |
| :--- | :--- | :--- | :--- | :--- |
| `HJ(4, 2) < 10¹¹` | Equal-block Lavrov (2016) | Literature ([arXiv:1504.02753](https://arxiv.org/abs/1504.02753)) | `—` | `—` |
| `HJ(4, 2) ≤ 20,500` | Multinomial Exact LP | Archived (superseded by `n = 6,931`) | [`CERT_HJ42_EXACTLP_n20500_M80_K320.json`](../certificates/hj42_upper/CERT_HJ42_EXACTLP_n20500_M80_K320.json) | `—` |
| `HJ(4, 2) ≤ 10,000` | Multinomial Gena-Beta | Archived (superseded by `n = 6,931`) | [`CERT_HJ42_GENA_BETA_n10000_K110.json`](../certificates/hj42_upper/CERT_HJ42_GENA_BETA_n10000_K110.json) | `—` |
| `HJ(4, 2) ≤ 7,885` | Multinomial Halo | Archived (superseded by `n = 6,931`) | [`CERT_HJ42_HALO_BEST_n7885.json`](../certificates/hj42_upper/CERT_HJ42_HALO_BEST_n7885.json) | `—` |
| `HJ(4, 2) ≤ 7,300` | Multinomial Halo10 (`K_R=145`) | Archived (superseded by `n = 6,931`) | [`CERT_HJ42_SUB7K_n7300_KR145.json`](../certificates/hj42_upper/CERT_HJ42_SUB7K_n7300_KR145.json) | `—` |
| `HJ(4, 2) ≤ 7,100` | Multinomial Halo10 (`K_R=138`) | Archived (superseded by `n = 6,931`) | [`CERT_HJ42_SUB7K_n7100_KR138.json`](../certificates/hj42_upper/CERT_HJ42_SUB7K_n7100_KR138.json) | `—` |
| `HJ(4, 2) ≤ 7,000` | Multinomial Halo10b (`K_R=135`) | Archived (superseded by `n = 6,931`) | [`CERT_HJ42_7000_KR135_cd8.json`](../certificates/hj42_upper/CERT_HJ42_7000_KR135_cd8.json) | `—` |
| `HJ(4, 2) ≤ 7,000` | Multinomial Halo10b (`K_R=140`) | Archived (superseded by `n = 6,931`) | [`CERT_HJ42_7000_KR140_cd12.json`](../certificates/hj42_upper/CERT_HJ42_7000_KR140_cd12.json) | `—` |
| `HJ(4, 2) ≤ 6,931` | Multinomial Halo10b + SOS `Q₀, Q₁` | Numerical (`110`-digit `Decimal` + dense Cholesky) | [`CERT_HJ42_FINAL_BEST_n6931.json`](../certificates/hj42_upper/CERT_HJ42_FINAL_BEST_n6931.json) | [`code/independent_audit_hj42.py`](../code/independent_audit_hj42.py) |
| `HJ(4, 2) ≤ 420` | Simplex-Reweighted Gaussian (`K_R=130`) | Archived (superseded by `n = 340, 276`) | [`CERT_HJ42_SIMPLEX_n420.json`](../certificates/hj42_upper/CERT_HJ42_SIMPLEX_n420.json) | `—` |
| `HJ(4, 2) ≤ 380` | Simplex-Reweighted Deconvolved (`K_R=145`) | Archived (superseded by `n = 340, 276`) | [`CERT_HJ42_DECONV_n380.json`](../certificates/hj42_upper/CERT_HJ42_DECONV_n380.json) | `—` |
| `HJ(4, 2) ≤ 340` | Simplex-Reweighted Chev10 (`17.6 KB` pure JSON) | Numerical (margin `+2.687895 × 10⁻⁴`) | [`CERT_HJ42_CHEV10_n340.json`](../certificates/hj42_upper/CERT_HJ42_CHEV10_n340.json) | [`code/independent_audit_simplex_hj42.py`](../code/independent_audit_simplex_hj42.py) |
| `HJ(4, 2) ≤ 276` | Simplex-Reweighted Nonparametric `S₄`-orbit | Numerical (margin `+7.921458 × 10⁻⁶`) | [`CERT_HJ42_NONPARAM_n276.json`](../certificates/hj42_upper/CERT_HJ42_NONPARAM_n276.json) + [`.npz`](../certificates/hj42_upper/CERT_HJ42_NONPARAM_n276_g.npz) | [`code/independent_audit_simplex_hj42.py`](../code/independent_audit_simplex_hj42.py) |
| `HJ(4, 2) ≤ 10,950` / `≤ 10,688` | Exact Rational Fejér (`K = 90`, `90` tuples, zero slack) on Uniform `Tₙ⁽⁴⁾` | Lean kernel (`10,950`) + Exact `Fraction` (`10,688`) | [`EXACT_FEJER_K90_n10688.json`](../certificates/hj42_upper/EXACT_FEJER_K90_n10688.json), `cert_fejer_K90_n10950` | [`code/verify_all.py`](../code/verify_all.py), [`ExactFejerKappaAll.lean`](../lean/HJBounds/ExactFejerKappaAll.lean) |
| **`HJ(4, 2) ≤ 220`** | Dirichlet `(u+0.5)^1.75` Product Target + Pooling-Cap LP (`cap=0.0025`, `394` tuples) + Exact Per-Slice Diagonal SDP | Numerical (margin `+1.545863 × 10⁻⁴`, Gershgorin `8.650 × 10⁻¹⁷`) | [`CERT_HJ42_CLASSIC_SDP_n220.json`](../certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n220.json) + [`.npz`](../certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n220_g.npz) | [`code/independent_audit_classic_hj42_sdp.py`](../code/independent_audit_classic_hj42_sdp.py) |

### 1B. Symmetric / One-Weight Bounds and Bracket-Line Ceilings (`κ_sym`, `κ_all`)

Let `HJ^[K](t, r)` denote the `K`-bounded active-length Hales–Jewett threshold (`1 ≤ |γ| ≤ K`) and `κ_all(t, r) = sup{K : HJ^[K](t, r) = ∞}` (with `κ_sym(t, r) = κ_ow(t, r)` its coordinate-symmetric restriction).

| Bound | Method | Verification | Certificate / Lean Theorem | Auditor |
| :--- | :--- | :--- | :--- | :--- |
| **`HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 49`** | `T₂⁽⁴⁾` 5-corner mod-4 parity (`7/15` cap) + Finite-Slice SDP + Exact Sparse-LP `S₄`-orbit TV | Numerical (margin `+3.772396 × 10⁻⁶`, Gershgorin `3.89 × 10⁻¹⁷`) | [`CERT_HJsym42_T2_FINSDP_n49.json`](../certificates/hj42_upper/CERT_HJsym42_T2_FINSDP_n49.json) + [`.npz`](../certificates/hj42_upper/CERT_HJsym42_T2_FINSDP_n49_g.npz) | [`code/independent_audit_hjsym42_T2.py`](../code/independent_audit_hjsym42_T2.py) |
| `HJ_sym^[40](4, 2) ≤ 56`, `HJ_sym^[35](4, 2) ≤ 56`, `HJ_sym^[30](4, 2) ≤ 72` | `T₂⁽⁴⁾` Bracket-Restricted Per-Slice SDP + Exact LP TV | Numerical (margins `+1.12 × 10⁻³`, `+5.61 × 10⁻⁴`, `+5.98 × 10⁻⁴`) | [`CERT_HJsym42_BRACKET_K40_n56.json`](../certificates/hj42_upper/CERT_HJsym42_BRACKET_K40_n56.json), [`K35_n56`](../certificates/hj42_upper/CERT_HJsym42_BRACKET_K35_n56.json), [`K30_n72`](../certificates/hj42_upper/CERT_HJsym42_BRACKET_K30_n72.json) | [`code/independent_audit_hjsym42_T2.py`](../code/independent_audit_hjsym42_T2.py) |
| **`κ_sym(4, 2) ≤ 19`** (`HJ_sym^[20](4, 2) ≤ 16,499` / `≤ 37,000`) | `T₂⁽⁴⁾` parity + Exact Finite Fejér–Riesz SOS (`a₀ = 259,158 / 4,000,000 < 1/15`) | Lean kernel (`37,000`) + Exact `Fraction` (`16,499`) | [`EXACT_RATIONAL_SOS_HJsym42_K20_n16499.json`](../certificates/hj42_upper/EXACT_RATIONAL_SOS_HJsym42_K20_n16499.json), `cert_K20_dominance_all`, `cert_K20_elementary_n37000` | [`code/verify_all.py`](../code/verify_all.py), [`SymmetricT2Parity.lean`](../lean/HJBounds/SymmetricT2Parity.lean) |
| **`κ_all(4, 2) ≤ 45`** (`HJ^[46](4, 2) ≤ 128,335` / `≤ 129,000`) | Exact 46-tuple Rational Fejér Realization (`P c = t^Fej(46)`, `1/92 < 1/90`) | Lean kernel (`129,000`) + Exact `Fraction` (`128,335`) | [`EXACT_FEJER_K46_n128335.json`](../certificates/hj42_upper/EXACT_FEJER_K46_n128335.json), `cert_fejer_K46_exact_realization`, `cert_fejer_K46_n129000` | [`code/verify_all.py`](../code/verify_all.py), [`ExactFejerKappaAll.lean`](../lean/HJBounds/ExactFejerKappaAll.lean) |
| **`κ_all(3, 3) ≤ 464`** (`HJ^[465](3, 3) ≤ 1,169,998`) + bracket curve `K = 470..550` | Harmonic-Gap Spaced-Set Frame Theorem on `(138, 58)` (`E₂ = 98,461,206`) | Paper proof + Lean kernel (`cert_kappa_all_3_3_le_464`) + Exact | [`harmonic_gap_bracket_hj33.json`](../certificates/hj3r_upper/harmonic_gap_bracket_hj33.json), `spaced_len_le_ceilDiv`, `cert_kappa_all_3_3_le_464` | [`code/verify_all.py`](../code/verify_all.py), [`HarmonicGapFrame.lean`](../lean/HJBounds/HarmonicGapFrame.lean) |
| **`κ_sym(3, 3) ≤ 190`** (`K = 191`; also `≤ 260` at `K = 261`) | Rainbow forcing `\|R(T₁₀⁽³⁾|_{1..9})\| ≥ 5` (`62` CaDiCaL UNSAT cases) + 524k FFT Lipschitz bound | SAT solver (no DRUP trace) + Numerical (margin `+5.464 × 10⁻⁵`) | [`CERT_kappa_sym_3_3_T10s19_ge5_le_190.json`](../certificates/hj3r_upper/CERT_kappa_sym_3_3_T10s19_ge5_le_190.json), [`T9ge3_le_260.json`](../certificates/hj3r_upper/CERT_kappa_sym_3_3_T9ge3_le_260.json) | [`code/independent_audit_kappa_sym33.py`](../code/independent_audit_kappa_sym33.py) |

### 1C. Frame Valid-Pair Upper Bounds for `HJ(3, r)`

All frame partitions below are archived in [`certificates/hj3r_upper/frame_upper_bounds.json`](../certificates/hj3r_upper/frame_upper_bounds.json) and checked in [`code/verify_all.py`](../code/verify_all.py); in [`lean/HJBounds/HJ3rRecursion.lean`](../lean/HJBounds/HJ3rRecursion.lean), Lean 4 checks the integer recursion arithmetic (`levelCount` / `hj3rBound`) and `top_block_pigeonhole`, while the combinatorial frame-forcing criterion itself is a paper proof.

| `r` | Upper Bound | Previous (Conlon scheme, `arXiv:1810.09767` / exact) | Block Sizes `(n₁, …, n_r)` | Lean 4 Theorem |
| :--- | :--- | :--- | :--- | :--- |
| `2` | `HJ(3, 2) ≤ 8` | `4` (exact `HJ(3, 2)`) | `[6, 2]` | `hj32_level_bound` |
| `3` | `HJ(3, 3) ≤ 571` | `3³⁶ + 732` (Conlon scheme) | `[446, 85, 40]` | `hj33_level_bound` |
| `4` | `HJ(3, 4) ≤ 21,985,372` | `≈ 1.1 × 10¹³⁰` (Conlon scheme) | `[21607805, 316101, 45296, 16170]` | `hj34_level_bound` |
| `5` | `HJ(3, 5) ≤ 3,240,153,710,264,187,520` | Double-exponential (Conlon scheme) | `[3240076884632112528, 76338741782769, 440888111201, 35819949496, 10182231526]` | `hj35_level_bound` |
| `6` | `HJ(3, 6) ≤ 2.578606... × 10⁴³` (`44`-digit exact integer) | Double-exponential (Conlon scheme) | 6-block partition in `frame_upper_bounds.json` | `hj36_level_bound` |

For large `r`, put `Π_r = r^(2^(r-1)) ∏_{i<r} (r-i)^(2^(r-1-i))`, the limit of the recursion for large blocks (`Π_4 = 21,233,664`, `Π_5 = 3.24 × 10¹⁸`). The block sizes `R_1 = λr`, `R_{k+1} = ⌈λ E_k / s_k⌉` with `λ = r²·2ʳ` give `HJ(3, r) ≤ (1 + r⁻²) Π_r < r^(2ʳ)` for `r ≥ 4`, hence `(HJ(3, r))^{2⁻ʳ} ≤ r - 1 - 1/r - 3/r² - 14/r³ + O(r⁻⁴)`; the archived records are `1.035 Π_4`, `(1 + 4.7 × 10⁻⁵) Π_5` and `(1 + 2.8 × 10⁻¹¹) Π_6`. For `r = 3`, a search over all `n₂, n₃ ≥ 1` with `n₂ + n₃ < 571` confirms that `571` is the global minimum of the frame recursion (attained at `46` triples with `n₃ ∈ [40, 49]`). Both are checked by [`code/review/verify_hj3_asymptotic.py`](../code/review/verify_hj3_asymptotic.py); [`code/verify_all.py`](../code/verify_all.py) searches the range `n₂ < 220`, `n₃ < 120`.

---

## 2. Lower Bounds

### 2A. Subgroup `m`-Fold Cyclic Zippers (`16` entries in `mfold_zipper_certificates.json`)

Checked in pure integer Python ([`code/verify_all.py`](../code/verify_all.py), including condition (G) of the corrected theorem, and [`code/review/verify_zipper_theorem.py`](../code/review/verify_zipper_theorem.py) with direct line evaluation in C/NumPy) and in Lean 4 Tier 2 (`native_decide`, [`lean/HJBounds/AlgebraicCertificates.lean`](../lean/HJBounds/AlgebraicCertificates.lean), which checks both (Z) and (G)). Only new bounds and direct records relative to [`arXiv:2611.22205`](https://arxiv.org/abs/2611.22205) are tabulated individually below; all `16` entries (including the `11` demonstration tuples across `t = 4, 5`) reside in [`certificates/algebraic/mfold_zipper_certificates.json`](../certificates/algebraic/mfold_zipper_certificates.json).

| `(t, r)` | `m` | `p` | `HJ_ow(t, r) ≥` | `κ_ow(t, r) ≥` | Previous (`arXiv:2611.22205`) | Status in Certificate JSON |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `(4, 5)` | `5` | `311` | `1,556` (`HJ ≥ 1,556`) | `1,554` | `1,302` | Record via `m=5` zipper |
| `(4, 6)` | `3` | `1,279` | `3,838` (`HJ ≥ 3,838`) | `3,836` | `3,548` | Record via `m=3` zipper |
| `(5, 5)` | `1` | `15,511` | `15,512` | `15,510` | `24,686` (transfer of `W(5, 5) > 98,741`) | Not a record (`37,090` below via blow-up) |
| `(5, 5)` | `5` | `2,381` | `11,906` | `11,904` | `24,686` (transfer of `W(5, 5) > 98,741`) | Not a record |
| `(5, 6)` | `3` | `11,731` | `35,194` | `35,192` | `34,034` | Superseded by the blow-up `107,236` |
| `(5, 6)` | `6` | `6,073` | `36,439` | `36,437` | `34,034` | Superseded by the blow-up `107,236` |
| `(5, 6)` | `2` | `19,507` | `39,015` | `39,013` | `34,034` | Superseded by the blow-up `107,236` |

### 2B. Power-Residue Polychromatic Blocks and Decoupled Blow-Ups

All `4` modular polychromatic blocks are verified in pure integer Python ([`code/verify_all.py`](../code/verify_all.py)) and in Lean 4 Tier 2 (`AlgebraicCertificates.lean`):

| Block `(t, h, q)` | Primitive Root `g` | Weight Vector `S` | Lean 4 Tier-2 Lemma |
| :--- | :--- | :--- | :--- |
| `(6, 3, 13)` | `2` | `[0, 1, 2, 3, 6, 10]` | `thm_poly_block_6_3_13` |
| `(7, 3, 37)` | `2` | `[0, 1, 4, 9, 24, 29, 33]` | `thm_poly_block_7_3_37` |
| `(8, 3, 109)` | `6` | `[0, 1, 6, 12, 21, 81, 92, 94]` | `thm_poly_block_8_3_109` |
| `(8, 4, 13)` | `2` | `[0, 1, 2, 3, 4, 5, 8, 10]` | `thm_poly_block_8_4_13` |

Applying `simplex_quotient_step` (`HJBounds/RadixAndBlowUp.lean`) via [`certificates/algebraic/polychromatic_blocks_and_blowups.json`](../certificates/algebraic/polychromatic_blocks_and_blowups.json) gives `10` verified blow-up bounds:

| `(t, r)` | `HJ(t, r) ≥` | `κ_ow(t, r) ≥` | Multiplier `(h, q) × Base` | Previous (`arXiv:2611.22205`) |
| :--- | :--- | :--- | :--- | :--- |
| `(5, 5)` | `37,090` | `37,084` | `(5, 5) × HJ(5, 4) ≥ 7,418` (`pigeonhole_prime_5`) | `24,686` (transfer of `W(5, 5) > 98,741`) |
| `(5, 6)` | `107,236` | `107,152` | `(2, 83) × HJ(5, 3) ≥ 1,292` (`rabung_p83`) | `34,034` |
| `(6, 4)` | `253,512` | `253,008` | `(2, 503) × HJ(6, 2) ≥ 504` (`rabung_p503`) | `31,470` (`51,122` from `W(4, 6) > 255,606` is new in the forthcoming preprint; [`code/review/verify_kim_w46.py`](../code/review/verify_kim_w46.py)) |
| `(6, 5)` | `1,267,560` | `1,265,044` | `(5, 5) × HJ(6, 4) ≥ 253,512` (`pigeonhole_prime_5`) | `157,348` (transfer of `W(5, 6) > 786,740`) |
| `(6, 6)` | `3,295,656` | `3,289,116` | `(3, 13) × HJ(6, 4) ≥ 253,512` (`power_residue_h3_q13`) | `311,110` (transfer of `W(6, 6) > 1,555,549`) |
| `(7, 4)` | `1,853,682` | `1,852,320` | `(2, 1361) × HJ(7, 2) ≥ 1,362` (`rabung_p1361`) | `380,792` (transfer of `W(4, 7) > 2,284,751`) |
| `(7, 5)` | `12,975,774` | `12,966,246` | `(7, 7) × HJ(7, 4) ≥ 1,853,682` (`pigeonhole_prime_7`) | `2,665,543` (transfer of `W(5, 7) > 15,993,257`) |
| `(7, 6)` | `68,586,234` | `68,535,876` | `(3, 37) × HJ(7, 4) ≥ 1,853,682` (`power_residue_h3_q37`); superseded by `7 · HJ(7, 5) = 90,830,418` below | `18,658,800` (transfer of `W(6, 7) > 111,952,799`) |
| `(8, 4)` | `16,012,002` | `16,008,000` | `(2, 4001) × HJ(8, 2) ≥ 4,002` (`rabung_p4001`) | `1,755,451` (transfer of `W(4, 8) > 12,288,155`) |
| `(8, 6)` | `1,745,308,218` | `1,744,872,108` | `(3, 109) × HJ(8, 4) ≥ 16,012,002` (`power_residue_h3_q109`) | `86,017,085` (transfer of `W(6, 8) > 602,119,595`) |

[`blowup_chain.json`](../certificates/algebraic/blowup_chain.json) records, with the block and base of each step, the best value for every cell with `3 ≤ t ≤ 18` and `2 ≤ r ≤ 6` (checked by [`code/review/verify_blowup_chain.py`](../code/review/verify_blowup_chain.py), which also re-checks every block and runs the blow-up theorem by complete corner enumeration with a negative control). Beyond the table above it gives:

| `(t, r)` | `HJ(t, r) ≥` | `κ_ow(t, r) ≥` | Step | Previous |
| :--- | :--- | :--- | :--- | :--- |
| `(3, 6)` | `162` | `—` | pigeonhole `q = h = 3` × `HJ(3, 4) ≥ 54` (`T₅₃⁽³⁾`) | `117` (transfer of `W(6, 3) > 233`) |
| `(6, 3)` | `6,552` | `6,538` | `(3, 13) × HJ(6, 2) ≥ 504` | `6,200` (`arXiv:2611.22205`) |
| `(7, 3)` | `50,394` | `50,356` | `(3, 37) × HJ(7, 2) ≥ 1,362` | `19,844` (`arXiv:2611.22205`) |
| `(7, 6)` | `90,830,418` | `90,763,728` | pigeonhole `q = 7`, `h = 6` × `HJ(7, 5) ≥ 12,975,774` | `18,658,800` |
| `(8, 3)` | `436,218` | `436,108` | `(3, 109) × HJ(8, 2) ≥ 4,002` | `62,402` (`arXiv:2611.22205`) |
| `(8, 5)` | `112,084,014` | `112,056,006` | pigeonhole `q = 7`, `h = 5` × `HJ(8, 4) ≥ 16,012,002` | `12,288,155` (transfer of `W(5, 8) > 86,017,085`) |
| `9 ≤ t ≤ 18`, `3 ≤ r ≤ 6` | e.g. `HJ(9, 3) ≥ 992,990`, `HJ(18, 6) ≥ 3.51 × 10¹⁸` | | Kim's progression blocks and arc palettes, Rabung blocks | Kim ([arXiv:2610.32000](https://arxiv.org/abs/2610.32000)) |

### 2C. `C₃`-Rotation Simplex Colourings for `HJ(3, r)`

All witness matrices are verified exhaustively across upward corners by [`code/verify_all.py`](../code/verify_all.py) via `HJBounds.simplex_lift`:

| Bound | Simplex | Previous (`arXiv:2611.22205`) | Certificate |
| :--- | :--- | :--- | :--- |
| `HJ(3, 4) ≥ 54` | `T₅₃⁽³⁾` | `51` (`HJ34_T50.json`) | [`HJ34_T53_rot.json`](../certificates/simplex/HJ34_T53_rot.json) |
| `HJ(3, 5) ≥ 86` | `T₈₅⁽³⁾` | `85` (transfer of `W(5, 3) > 170`) | [`HJ35_T85_rot.json`](../certificates/simplex/HJ35_T85_rot.json) |
| `HJ(3, 6) ≥ 120` (the blow-up gives `162`, Section 2B) | `T₁₁₉⁽³⁾` | `117` (transfer of `W(6, 3) > 233`) | [`HJ36_T119_rot.json`](../certificates/simplex/HJ36_T119_rot.json) |
| `HJ(3, 7) ≥ 174` | `T₁₇₃⁽³⁾` | `172` (transfer of `W(7, 3) > 343`) | [`HJ37_T173_rot.json`](../certificates/simplex/HJ37_T173_rot.json) |

Baseline unrestricted witnesses archived and checked by Lean 4 Tier 1 ([`Witnesses.lean`](../lean/HJBounds/Witnesses.lean)): `HJ(3, 3) ≥ 22` ([`HJ33_T21_calibration.json`](../certificates/simplex/HJ33_T21_calibration.json), `arXiv:2606.22155`) and `HJ(4, 2) ≥ 14` ([`WCERT_t4r2n13_0-1-5-6.json`](../certificates/simplex/WCERT_t4r2n13_0-1-5-6.json), [`CERT_t13c4_cms.json`](../certificates/simplex/CERT_t13c4_cms.json)).

---

## 3. Restricted Colouring Classes and Equivariant SAT Status

| Setting | Result | Verification | Evidence / Code |
| :--- | :--- | :--- | :--- |
| `C₄-flip` on `T₁₃⁽⁴⁾` | `HJ_{C₄-flip}(4, 2) ≥ 14` (SAT) | Lean kernel (`hj42_c4flip_ge_14`) + Exact | [`CERT_t13c4_cms.json`](../certificates/simplex/CERT_t13c4_cms.json), [`CERT_t13_C4_flip_cadical195.json`](../certificates/simplex/CERT_t13_C4_flip_cadical195.json) |
| `C₄-flip` on `T₁₄⁽⁴⁾` | `HJ_{C₄-flip}(4, 2) ≤ 14` (UNSAT, 64 cubes, 172 orbits) | SAT solver (CaDiCaL 1.9.5; no checked DRUP proof file archived) | [`T14_C4flip_64cubes_unsat.json`](../certificates/sat_unsat/T14_C4flip_64cubes_unsat.json), [`t14c4_independent.cnf`](../certificates/sat_unsat/t14c4_independent.cnf), [`cube_T14_C4flip.py`](../code/sat_equivariant/cube_T14_C4flip.py) |
| Transposition flip (all `n`) & `C2d_flip` / `V4_flip` (even `n`) | Empty (fixed-cell parity contradiction) | Lean kernel | `no_transposition_flip`, `no_double_transposition_flip_even`, `t14_no_C2d_flip` ([`EquivariantAlgebra.lean`](../lean/HJBounds/EquivariantAlgebra.lean)) |
| `C₃-rot` (`3 ∣ n`) on `Tₙ⁽³⁾` & `C₄-flip` (`4 ∣ n`) on `Tₙ⁽⁴⁾` | Empty (fixed-cell contradiction); outer scale-`n` corner is automatically rainbow / `2+2` balanced | Lean kernel | `c3_rot_fixed_cell_obstruction`, `c4_flip_fixed_cell_obstruction`, `c4_flip_outer_corner_bichromatic`, `c3_rot_outer_corner_rainbow` ([`SymmetricT2Parity.lean`](../lean/HJBounds/SymmetricT2Parity.lean)) |
| `C2d_inv = ⟨(12)(34)⟩` on `T₁₄⁽⁴⁾` | **Open** (344 orbits) | SAT benchmark encoding | [`equivariant_atlas.py`](../code/sat_equivariant/equivariant_atlas.py), [`benchmark_exporter.py`](../code/sat_equivariant/benchmark_exporter.py) |
| `C₃`-rot on `T₂₂⁽³⁾` | **Open benchmark CNF** | Reproducible CNF generator / SAT benchmark | [`t22rot_independent.cnf`](../certificates/sat_unsat/t22rot_independent.cnf), [`prove_t22rot_drup.py`](../code/sat_equivariant/prove_t22rot_drup.py) |

---

## 4. Rabung Certificates, the `arXiv:2611.22205` Archive, PHJ, and Auxiliary Checks

| Result Family | Verified Content | Verification | Evidence |
| :--- | :--- | :--- | :--- |
| Generalized Rabung (`4 ≤ t ≤ 18`) | 36 records up to `HJ(18, 2) ≥ 8,525,262`: the 19 of Table 1 of `arXiv:2611.22205` (`t ≤ 11`), 3 more mentioned there, and 14 new ones (forthcoming preprint) | Exact | [`certificates/algebraic.json`](../certificates/algebraic.json), [`code/verify_all.py`](../code/verify_all.py) |
| One-weight lower bound (new in the forthcoming preprint) | `HJ_ow(t, r) ≥ (1 - o(1)) · (log₂ r / (2(r-1))) · (t-1) r^(t-1)` | Analytic + Exact (`r=2..6`) | [`code/verify_all.py`](../code/verify_all.py) |
| Van der Waerden (`W(r, k)`) | `W(8, 3) > 522`, `W(11, 3) > 1,193`, `W(17, 3) > 3,620` | Exact | [`certificates/vdw/`](../certificates/vdw/), [`code/verify_all.py`](../code/verify_all.py) |
| Polynomial Hales–Jewett (`PHJ`) | Cyclic (`42, 98, 74`) & interval (`14, 6, 8, 3`) witnesses | Exact | [`phj_certificates.json`](../certificates/phj/phj_certificates.json), [`verify_phj.py`](../code/phj_and_vdw/verify_phj.py) |
| GR subspaces & `G([t]ⁿ)` | `gr_divisible_scales_tight`, `pencil_size_ge_4_all`, triangle counts on `[2]³, [2]⁴, [3]², [3]³, [3]⁴` | Exact + Lean kernel | [`RadixAndBlowUp.lean`](../lean/HJBounds/RadixAndBlowUp.lean), [`code/verify_all.py`](../code/verify_all.py) |
