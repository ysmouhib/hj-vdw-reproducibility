# Open Problems and Directions

This document records the open mathematical and computational problems directly connected to the certificates and formal infrastructure in this repository.

---

## 1. Narrowing `14 ≤ HJ(4, 2) ≤ 276`

* **Upper bound (`≤ 276`):** The nonparametric `S₄`-orbit certificate in [`CERT_HJ42_NONPARAM_n276.json`](../certificates/hj42_upper/CERT_HJ42_NONPARAM_n276.json) achieves a margin of `+7.921458 × 10⁻⁶` against a 3D Gaussian target `h_M`. Replacing the Gaussian target with an optimized `S₄`-invariant target `h_M` directly in the finite-simplex variational program (without sacrificing the orthogonal/maximal-chain slice decoupling) is a natural next step inside [`code/upper_hj42/solve_simplex_nonparam_hj42.py`](../code/upper_hj42/solve_simplex_nonparam_hj42.py).
* **Lower bound (`≥ 14`):** Symmetric witness `HJ_sym(4, 2) ≥ 14` is established by [`WCERT_t4r2n13_0-1-5-6.json`](../certificates/simplex/WCERT_t4r2n13_0-1-5-6.json) and [`CERT_t13c4_cms.json`](../certificates/simplex/CERT_t13c4_cms.json). Whether unrestricted `HJ(4, 2)` equals `14` or admits a `2`-colouring on `[4]¹⁴` (necessarily breaking coordinate symmetry and/or `C₄`-flip) remains open.

---

## 2. Narrowing `22 ≤ HJ(3, 3) ≤ 571`

* **Upper bound (`≤ 571`):** Exhaustive Python search over all `n₂, n₃ ≥ 1` with `n₂ + n₃ < 571` confirms that `571` is the global minimum of the `r = 3` frame valid-pair recursion (`46` attaining triples with `n₃ ∈ [40, 49]`, represented in Lean by `[446, 85, 40]`). Lowering below `571` requires tightening the balanced-pair convexity step `bp(T, P)` by tracking cross-block structural correlations rather than scalar pair counts alone.
* **Lower bound (`≥ 22`) and `T₂₂⁽³⁾`:** Settling `C₃`-rotational colourability on `T₂₂⁽³⁾` ([`t22rot_independent.cnf`](../certificates/sat_unsat/t22rot_independent.cnf)) and unrestricted `T₂₂⁽³⁾` remains open; DRUP proof logging templates live in [`code/sat_equivariant/prove_t22rot_drup.py`](../code/sat_equivariant/prove_t22rot_drup.py).

---

## 3. Equivariant Thresholds on `T₁₄⁽⁴⁾`

* **`C₄-flip` DRUP proof artifact:** While `T₁₄⁽⁴⁾` `C₄-flip` was partitioned into `64` UNSAT cubes (`T14_C4flip_64cubes_unsat.json`), no checked DRUP/LRAT proof file is currently archived. Re-running [`code/sat_equivariant/prove_t14c4_drup.py`](../code/sat_equivariant/prove_t14c4_drup.py) with an archiveable DRUP/LRAT checker would upgrade this entry to a checked proof certificate.
* **Open colour-preserving subgroup `C2d_inv = ⟨(12)(34)⟩` on `T₁₄⁽⁴⁾`:** [`code/sat_equivariant/equivariant_atlas.py`](../code/sat_equivariant/equivariant_atlas.py) reduces this instance to `344` boolean variables; its SAT/UNSAT status remains open.
* **Odd-`n` `V4_flip` and `C2d_flip`:** `EquivariantAlgebra.lean` rules out even `n` by fixed-cell parity (`no_double_transposition_flip_even`); odd `n` (such as `n = 13` or `n = 15`) are not covered by that parity argument (`code/sat_equivariant/resolve_v4_flip.py`).

---

## 4. Partial One-Weight Scans on `Tₙ⁽⁴⁾` and `Tₙ⁽³⁾`

[`code/sat_equivariant/wscan_finish_D11_12.py`](../code/sat_equivariant/wscan_finish_D11_12.py) scans one-weight palettes of bounded span `D ∈ {11, 12, 13}` at `n = 14`; completing the full finite search across `D ≤ 10` with verifiable UNSAT certificates remains open.

---

## 5. Asymptotic Gap for `HJ(3, r)`

The frame valid-pair recursion yields `(HJ(3, r))^{2⁻ʳ} ≤ r - 1 - 1/r + O(r⁻²)` (`λ = r³`), whereas all known explicit lower bounds (`22, 54, 86, 120, 174` for `r = 3..7`) grow polynomially or sub-exponentially. Closing the gap between linear-base double-exponential upper bounds and explicit lower-bound constructions for `HJ(3, r)` (even determining whether `HJ(3, r) ≥ r^c` for `r = 4..7`) is wide open.

---

## 6. Higher-Alphabet Zippers, Polychromatic Blocks, and Rigorous Interval Audits

* **Higher `m`-fold cyclic zippers (`t ≥ 5`) and larger primes:** [`code/algebraic_search/t5_progressive_central.py`](../code/algebraic_search/t5_progressive_central.py) and [`code/algebraic_search/t5_sym4core_scanner.py`](../code/algebraic_search/t5_sym4core_scanner.py) target `t = 5, 6` central-symmetric tuples and power-residue polychromatic blocks `(t, h, q)` feeding the `π_q` blow-up recursion.
* **Interval-arithmetic / Lean export for `HJ(4, 2) ≤ 276`:** Converting [`code/independent_audit_simplex_hj42.py`](../code/independent_audit_simplex_hj42.py) from IEEE-754 `float64` Cholesky–Gershgorin auditing to certified dyadic interval arithmetic (or rational Cholesky export into `SpectralBridge.lean`) would eliminate floating-point trust entirely.
* **Van der Waerden (`W(r, k)`) and PHJ:** Further tabu and SAT search on `W(9, 3)`, `W(10, 3)`, `W(12, 3)`, and higher-degree PHJ witnesses (`code/phj_and_vdw/`).
