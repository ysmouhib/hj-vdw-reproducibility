# Open Problems and Directions

This document records the open mathematical and computational problems directly connected to the certificates and formal infrastructure in this repository.

---

## 1. Narrowing `14 ≤ HJ(4, 2) ≤ 134` and `14 ≤ HJ_sym(4, 2) ≤ 48`

* **Classic upper bound (`≤ 134`):** The Wall-Law Shifted-Dirichlet `((u+20)/154)^{2.07}` gauge (`max_sa = 78`, `max_single = 24`, `1,419` active tuples, `K_R = 127`, effective support `K_eff = 118` with `t_k = p_k = 0` for `119 ≤ k ≤ 127`) + deep C99 RL/TVMD + per-slice diagonal SDP certificate in [`CERT_HJ42_CLASSIC_SDP_n134.json`](../certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n134.json) improves on `n = 136` (`CERT_HJ42_CLASSIC_SDP_n136.json`), `n = 150` (`CERT_HJ42_CLASSIC_SDP_n150.json`), and archived `n = 144` / `n = 138`, achieving a 100% zero-float exact rational margin of `+8.807450 × 10⁻⁵` ([`code/independent_audit_hj42_zero_float.py`](../code/independent_audit_hj42_zero_float.py); streaming dense `float64` `+9.162772 × 10⁻⁵`). Pushing below `130–134` likely requires non-product target measures `h_M(u)` with cross-coordinate correlations or multi-scale hypergraph parity gadgets beyond Lavrov's 15-line `[4]⁴` star ([`code/upper_hj42/solve_classic_shifted_dirichlet_sdp.py`](../code/upper_hj42/solve_classic_shifted_dirichlet_sdp.py)).
* **Symmetric / one-weight upper bound (`≤ 48` and brackets `K = 40 → 51, K = 35 → 52, K = 30 → 62`):** On `Tₙ⁽⁴⁾`, the `T₂⁽⁴⁾` 5-corner mod-4 parity (`7/15` cap) + finite-slice SDP + exact sparse-LP TV solver ([`code/upper_hj42/solve_hjsym42_T2_sdp.py`](../code/upper_hj42/solve_hjsym42_T2_sdp.py)) certifies `HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 48` (`CERT_HJsym42_T2_FINSDP_n48.json`) as well as `HJ_sym^[40](4,2) ≤ 51`, `HJ_sym^[35](4,2) ≤ 52`, and `HJ_sym^[30](4,2) ≤ 62` (all verified in zero-float exact rational arithmetic). Pushing substantially below `48` requires multi-scale parity or monochromatic-forcing gadgets on `T₃⁽⁴⁾` or `T₄⁽⁴⁾` with pair-agreement cap strictly below `7/15`.
* **Lower bound (`≥ 14`):** Symmetric witness `HJ_sym(4, 2) ≥ 14` is established by [`WCERT_t4r2n13_0-1-5-6.json`](../certificates/simplex/WCERT_t4r2n13_0-1-5-6.json) and [`CERT_t13c4_cms.json`](../certificates/simplex/CERT_t13c4_cms.json), while all `145` canonical coprime one-weight tuples of span `3 ≤ D ≤ 13` are now eliminated at `n = 14` ([`T14_oneweight_D3_to_13_unsat.json`](../certificates/sat_unsat/T14_oneweight_D3_to_13_unsat.json)). Whether unrestricted `HJ(4, 2)` or `HJ_sym(4, 2)` equals `14` remains open.

---

## 2. Narrowing `22 ≤ HJ(3, 3) ≤ 571` and `12 ≤ κ_sym(3, 3) ≤ 159`

* **Upper bound (`≤ 571`):** Exhaustive Python search over all `n₂, n₃ ≥ 1` with `n₂ + n₃ < 571` confirms that `571` is the global minimum of the `r = 3` frame valid-pair recursion (`[446, 85, 40]`). Zero-boundary triangular Potts verification yields `HJ_sym^[160](3, 3) ≤ 70,996` and `κ_sym(3, 3) ≤ 159` in [`CERT_kappa_sym_3_3_T11s18_exact_sos_K160.json`](../certificates/hj3r_upper/CERT_kappa_sym_3_3_T11s18_exact_sos_K160.json) (and explicit sharpness colourings show `|R(T₁₁⁽³⁾|_{1..8})| = 7` is exact, while `T₁₁⁽³⁾|_{1..8}` already gives `HJ_sym^[300](3, 3) ≤ 127,871`), so breaking `571` on `HJ_sym(3, 3)` (or `HJ(3, 3)`) requires a denser gadget such as `T₁₂⁽³⁾|_{1..8}` or non-scalar cross-block correlation bounds.
* **Lower bound (`≥ 22`) and `T₂₂⁽³⁾`:** Settling `C₃`-rotational colourability on `T₂₂⁽³⁾` ([`t22rot_independent.cnf`](../certificates/sat_unsat/t22rot_independent.cnf)) and unrestricted `T₂₂⁽³⁾` remains open; DRUP proof logging templates live in [`code/sat_equivariant/prove_t22rot_drup.py`](../code/sat_equivariant/prove_t22rot_drup.py).

---

## 3. Equivariant and One-Weight Thresholds on `T₁₄⁽⁴⁾`

* **Compact LRAT proof compression:** While `T8_s16_ge1.drup.gz` (`37,329` steps) is archived directly and checked by our standalone 2WL RUP verifier, and both the `64`-cube `C₄-flip` proof on `T₁₄⁽⁴⁾` (`25,011,349` lines, `1.62 GB`; [`T14_C4flip_drup_verified.json`](../certificates/sat_unsat/T14_C4flip_drup_verified.json)) and the `16`-cube `V₄-flip` proof on `T₁₃⁽⁴⁾` (`4,749,715` lines; [`equivariant_probes_v4_c2d.json`](../certificates/sat_unsat/equivariant_probes_v4_c2d.json)) passed independent 2WL RUP verification (`prove_t14c4_drup.py`, `resolve_v4_flip.py`), trimming and compressing those multi-hundred-MB DRUP traces into compact binary LRAT certificates would allow shipping the full proof streams directly in Git alongside the `T₁₁⁽³⁾|_{1..8}` rainbow subcases.
* **Open colour-preserving subgroup `C2d_inv = ⟨(12)(34)⟩` on `T₁₄⁽⁴⁾` (and `T₁₃⁽⁴⁾`):** [`code/sat_equivariant/equivariant_atlas.py`](../code/sat_equivariant/equivariant_atlas.py) reduces `T₁₄⁽⁴⁾` `C2d_inv` to `344` boolean variables (`62/64` cubes remain open at `250,000` conflicts/cube in `equivariant_probes_v4_c2d.json`).
* **One-weight spans `D ≥ 14` on `T₁₄⁽⁴⁾`:** Extending [`code/sat_equivariant/wscan_finish_D11_12.py`](../code/sat_equivariant/wscan_finish_D11_12.py) beyond `D = 13` (`145` tuples settled) to `14 ≤ D ≤ 25`.

---

## 4. Asymptotic Gap for `HJ(3, r)` and Higher-Alphabet Blow-Ups

The frame valid-pair recursion gives `HJ(3, r) ≤ (1 + r⁻²) Π_r < r^(2ʳ)` (`r ≥ 4`), whereas Green's corner-free sets give `log₂ HJ(3, r) ≥ (0.301 - o(1))(log₂ r)²`. Following our `40` verified power-residue blocks across `h = 3..7` (now including first-ever `h = 7` septimic blocks `q = 29` at `t = 16` and `q = 43` at `t = 17, 18` propagating `r = 7, 8` towers up to `HJ(18, 7), HJ(18, 8) ≥ 1,918,695,312,053,969,231,914`, plus non-symmetric `t = 12` `h = 5, 6` blocks `q = 31, 13`), extending `h = 7` down to `t = 12..15` or finding smaller `h = 8` octic blocks would sharpen the `r ≥ 7` blow-up chains.

---

## 5. Lean 4 Kernel Export for `HJ(4, 2) ≤ 134, 136, 150` and `HJ_sym(4, 2) ≤ 48`

While [`code/independent_audit_hj42_zero_float.py`](../code/independent_audit_hj42_zero_float.py) verifies `HJ(4, 2) ≤ 134` (and `≤ 136, 150`), `HJ_sym(4, 2) ≤ 48`, and `HJ_sym^[40](4,2) ≤ 51`, `HJ_sym^[35](4,2) ≤ 52`, `HJ_sym^[30](4,2) ≤ 62` in 100% zero-float arbitrary-precision Python integer/rational arithmetic (using floating-point numbers solely as untrusted hints to construct integer `L_int @ L_intᵀ` Cholesky factors and exact rational Gershgorin residuals), and Lean 4 (`HJBounds`) proves pure-kernel bounds `HJ(4, 2) ≤ 10,688`, `HJ_sym(4, 2) ≤ 1,266`, `κ_all(4, 2) ≤ 45`, `κ_sym(4, 2) ≤ 19`, and `κ_all(3, 3..5)`, streaming those `1,419`-tuple / `134`-slice integer Cholesky sums directly through the Lean 4 kernel (`SpectralBridge.lean` + `SimplexReweight.lean`) remains an attractive formal-engineering target.

---

## 6. Structural Conjectures on Symmetry and Bracket Ceilings

Together with the certified bounds in this repository:
* `κ_sym(3, 2) = κ_all(3, 2) = 3` (exact in Lean 4 kernel), `HJ(3, 2) = 4`;
* `κ_sym(4, 2) ∈ [12, 19]`, `κ_all(4, 2) ∈ [12, 45]`, `HJ_sym(4, 2) ∈ [14, 48]`, `HJ(4, 2) ∈ [14, 134]`;
* `κ_sym(3, 3) ∈ [12, 159]`, `κ_all(3, 3) ∈ [12, 464]`, `HJ_sym(3, 3) ∈ [22, 571]`, `HJ(3, 3) ∈ [22, 571]`;
* `κ_all(3, 4) ≤ 21,669,473 < 21,985,371` and `κ_all(3, 5) ≤ 3,240,088,745,232,689,175`.

1. **Collapse Conjecture (`κ_all` vs `HJ`):** Does `κ_all(t, r) = HJ(t, r) - 1` hold for all `t, r ≥ 2`? (Known exact for `(3, 2)`: `κ_all(3, 2) = 3 = HJ(3, 2) - 1`; since `κ_all(4, 2) ≤ 45`, proving `HJ(4, 2) > 46` would immediately refute it!)
2. **Symmetric Extremality vs. Separation (`HJ_sym` vs `HJ`):** Determining the smallest `(t, r)` where `HJ_sym(t, r) < HJ(t, r)`.
3. **Symmetric Offset (`φ(t, r) = HJ_sym(t, r) - 1 - κ_sym(t, r)`):** Understanding why boundary corners allow `HJ_sym(3, 3) ≥ 22` above the best known periodic `κ_sym(3, 3) ≥ 12` (`κ_sym(3, 3) ≤ 159`).
4. **Two-Sided vs. One-Sided Simplex Density (`NOF Exactly-N_t`):** Closing the small-`N` gap between upward-only corner-free witnesses (`HJ_sym`) and simultaneous upward+downward corner-free witnesses (`nof_two_sided_certificates.json`).

---

## 7. Off-Diagonal Contiguous-Line Thresholds & Bracket Collapse Transition

* **First open Conjecture A case (`k = 8`, CFR `arXiv:2607.18111`):** Our symmetry-reduced witnesses in [`offdiag_hj_k2_certificates.json`](../certificates/off_diagonal/offdiag_hj_k2_certificates.json) and [`offdiag_hj_extensions.json`](../certificates/off_diagonal/offdiag_hj_extensions.json) refute CFR Open Question D at `k = 10` (`HJ(10, 2) ≥ HJ_sym(10, 2) ≥ 8 > 7 = G(10, 2)`) and certify `HJ(8, 2) ≥ 7 = G(8, 2)`, `HJ(9, 2) ≥ 8`, `HJ(11, 2) ≥ 9`, `HJ(12, 2) ≥ 9`, `HJ(3, 3, 2, 2; 4) ≥ 12` (beating CFR `≥ 11`), exact `HJ_sym(4, 3) = 8`, `HJ(5, 3) ≥ 11`, and `HJ(6, 3) ≥ 13`. Settling `T_7^(8)` (and `T_8^(10)`) via Cube-and-Conquer DRUP SAT would decide the borderline `k = 8` case of CFR Conjecture A (`HJ(8, 2) > 7`), while deciding `T_12^(3)` for `HJ(3, 3, 2, 2; 4)` and `T_11^(5)` / `T_13^(6)` for `HJ(k, 3)` remain natural next targets.
* **Superpolynomial `HJ(k, 3; 2)` lift:** Combining Cao (2026, `arXiv:2609.31798`) `w(3, k) ≥ k^{c log k}` with `OffDiagonalHJ.lean` (`offdiag_oneWeight_lift` / `offdiag_k3_simplex_lift`) yields `HJ(k, 3; 2) ≥ ⌊(w(k, 3) - 2)/(k - 1)⌋ + 1 ≥ k^{c log k - 1 - o(1)}`; sharper explicit finite-`k` simplex constructions for `HJ(k, 3; 2)` (`k ≥ 7`) remain open.
* **Symmetric `(4, 2)` bracket transition (`K = 10..19`):** Closing the window between modular cyclic / Rabung lower bounds (`K_inf(4, 2) ≥ 10` for standard APs — proved maximal over all moduli `M` using `W(4, 2) = 35` — and `HJ_sym^[12](4, 2) = ∞` via general-weight `p = 13`, with all `56,846` general-weight 1D `Z_M` palettes `M = 14..36` UNSAT at `K = 13`) and the Lean-certified ceiling `κ_sym(4, 2) ≤ 19` (`HJ_sym^[20](4, 2) ≤ 16,499`), e.g. by searching 2D general-weight tori `Z_M^2` at `K = 13`.
