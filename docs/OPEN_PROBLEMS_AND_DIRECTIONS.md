# Open Problems and Directions

This document records the open mathematical and computational problems directly connected to the certificates and formal infrastructure in this repository.

---

## 1. Narrowing `14 ≤ HJ(4, 2) ≤ 150` and `14 ≤ HJ_sym(4, 2) ≤ 48`

* **Classic upper bound (`≤ 150`):** The Dirichlet `(u+0.5)^{0.95}` + flat-cap bridge-pooling (`w_j ≤ 0.00072`, `th = 4`, `1,419` active tuples, `K_R = 126`) + per-slice diagonal SDP certificate in [`CERT_HJ42_CLASSIC_SDP_n150.json`](../certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n150.json) achieves a margin of `+7.809818 × 10⁻⁵`. Pushing below `140` or `100` likely requires non-product target measures `h_M(u)` with cross-coordinate correlations or multi-scale hypergraph parity gadgets beyond Lavrov's 15-line `[4]⁴` star ([`code/upper_hj42/solve_classic_dirichlet_sdp.py`](../code/upper_hj42/solve_classic_dirichlet_sdp.py)).
* **Symmetric / one-weight upper bound (`≤ 48`):** On `Tₙ⁽⁴⁾`, the `T₂⁽⁴⁾` 5-corner mod-4 parity (`7/15` cap) + finite-slice SDP + exact sparse-LP TV solver ([`code/upper_hj42/solve_hjsym42_T2_sdp.py`](../code/upper_hj42/solve_hjsym42_T2_sdp.py)) certifies `HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 48` (`CERT_HJsym42_T2_FINSDP_n48.json`). Pushing substantially below `48` requires multi-scale parity or monochromatic-forcing gadgets on `T₃⁽⁴⁾` or `T₄⁽⁴⁾` with pair-agreement cap strictly below `7/15`.
* **Lower bound (`≥ 14`):** Symmetric witness `HJ_sym(4, 2) ≥ 14` is established by [`WCERT_t4r2n13_0-1-5-6.json`](../certificates/simplex/WCERT_t4r2n13_0-1-5-6.json) and [`CERT_t13c4_cms.json`](../certificates/simplex/CERT_t13c4_cms.json), while all `109` canonical coprime one-weight tuples of span `3 ≤ D ≤ 12` are now eliminated at `n = 14` ([`wscan_D3_12_n14_exact.json`](../certificates/sat_unsat/wscan_D3_12_n14_exact.json)). Whether unrestricted `HJ(4, 2)` or `HJ_sym(4, 2)` equals `14` remains open.

---

## 2. Narrowing `22 ≤ HJ(3, 3) ≤ 571` and `12 ≤ κ_sym(3, 3) ≤ 159`

* **Upper bound (`≤ 571`):** Exhaustive Python search over all `n₂, n₃ ≥ 1` with `n₂ + n₃ < 571` confirms that `571` is the global minimum of the `r = 3` frame valid-pair recursion (`[446, 85, 40]`). Lowering `HJ(3, 3)` below `571` (or `HJ_sym(3, 3)` below `571`, where `T₁₁⁽³⁾|_{1..8}` already gives `HJ_sym^[300](3, 3) ≤ 127,871` but finite-`n` boundary TV on `T_M⁽³⁾` exceeds `7/552` at `n ≤ 570`) requires either larger rainbow-forcing gadgets `T₁₂⁽³⁾` / `T₁₃⁽³⁾` or non-scalar cross-block correlation bounds.
* **Lower bound (`≥ 22`) and `T₂₂⁽³⁾`:** Settling `C₃`-rotational colourability on `T₂₂⁽³⁾` ([`t22rot_independent.cnf`](../certificates/sat_unsat/t22rot_independent.cnf)) and unrestricted `T₂₂⁽³⁾` remains open; DRUP proof logging templates live in [`code/sat_equivariant/prove_t22rot_drup.py`](../code/sat_equivariant/prove_t22rot_drup.py).

---

## 3. Equivariant and One-Weight Thresholds on `T₁₄⁽⁴⁾`

* **Checked DRUP/LRAT proof artifacts:** Archiving machine-checked DRUP/LRAT proof files for the `64` `C₄-flip` cubes (`T14_C4flip_64cubes_unsat.json`), the `109` `D = 3..12` one-weight runs (`wscan_D3_12_n14_exact.json`), and the `T₁₁⁽³⁾|_{1..8}` rainbow subcases (`CERT_kappa_sym_3_3_T11s18_ge7_le_159.json`) would upgrade those entries from *SAT solver (no checked proof file)* to *SAT + checked proof*.
* **Open colour-preserving subgroup `C2d_inv = ⟨(12)(34)⟩` on `T₁₄⁽⁴⁾`:** [`code/sat_equivariant/equivariant_atlas.py`](../code/sat_equivariant/equivariant_atlas.py) reduces this instance to `344` boolean variables (further Quotientable via `normalizer_preserves_c2d_inv` in [`PottsAndNormalizer.lean`](../lean/HJBounds/PottsAndNormalizer.lean)); its SAT/UNSAT status remains open.
* **One-weight spans `D ≥ 13` on `T₁₄⁽⁴⁾`:** Extending [`code/sat_equivariant/wscan_D3_12_exact.py`](../code/sat_equivariant/wscan_D3_12_exact.py) to `13 ≤ D ≤ 25`.

---

## 4. Asymptotic Gap for `HJ(3, r)` and Higher-Alphabet Blow-Ups

The frame valid-pair recursion gives `HJ(3, r) ≤ (1 + r⁻²) Π_r < r^(2ʳ)` (`r ≥ 4`), whereas Green's corner-free sets give `log₂ HJ(3, r) ≥ (0.301 - o(1))(log₂ r)²`. For larger alphabets `t ≥ 9`, searching for `h = 6` and `h = 7` power-residue polychromatic blocks at smaller primes `q ≡ 1 (mod h)` would directly sharpen the `r = 6` blow-up chain.

---

## 5. Certified Interval Arithmetic for `HJ(4, 2) ≤ 150` and `HJ_sym(4, 2) ≤ 48`

While pure-kernel zero-float bounds are proved inside Lean 4 for `HJ(4, 2) ≤ 10,688`, `HJ_sym(4, 2) ≤ 1,266`, `κ_all(4, 2) ≤ 45`, `κ_sym(4, 2) ≤ 19`, and `κ_all(3, 3..5)`, converting [`code/independent_audit_classic_hj42_sdp.py`](../code/independent_audit_classic_hj42_sdp.py) (`n = 150`) and [`code/independent_audit_hjsym42_T2.py`](../code/independent_audit_hjsym42_T2.py) (`n = 48`) from IEEE-754 `float64` Cholesky–Gershgorin auditing to certified dyadic interval arithmetic (or rational Cholesky export into `SpectralBridge.lean`) would eliminate floating-point hardware trust on the sharpest numerical thresholds.

---

## 6. Structural Conjectures on Symmetry and Bracket Ceilings

Together with the certified bounds in this repository:
* `κ_sym(4, 2) ∈ [12, 19]`, `κ_all(4, 2) ∈ [12, 45]`, `HJ_sym(4, 2) ∈ [14, 48]`, `HJ(4, 2) ∈ [14, 150]`;
* `κ_sym(3, 3) ∈ [12, 159]`, `κ_all(3, 3) ∈ [12, 464]`, `HJ_sym(3, 3) ∈ [22, 571]`, `HJ(3, 3) ∈ [22, 571]`;
* `κ_all(3, 4) ≤ 21,669,473 < 21,985,371` and `κ_all(3, 5) ≤ 3,240,088,745,232,689,175`.

1. **Collapse Conjecture (`κ_all` vs `HJ`):** Does `κ_all(t, r) = HJ(t, r) - 1` hold for all `t, r ≥ 2`? (Since `κ_all(4, 2) ≤ 45`, proving `HJ(4, 2) > 46` would immediately refute it!)
2. **Symmetric Extremality vs. Separation (`HJ_sym` vs `HJ`):** Determining the smallest `(t, r)` where `HJ_sym(t, r) < HJ(t, r)`.
3. **Symmetric Offset (`φ(t, r) = HJ_sym(t, r) - 1 - κ_sym(t, r)`):** Understanding why boundary corners allow `HJ_sym(3, 3) ≥ 22` above the best known periodic `κ_sym(3, 3) ≥ 12` (`κ_sym(3, 3) ≤ 159`).
4. **Two-Sided vs. One-Sided Simplex Density (`NOF Exactly-N_t`):** Closing the small-`N` gap between upward-only corner-free witnesses (`HJ_sym`) and simultaneous upward+downward corner-free witnesses (`nof_two_sided_certificates.json`).
