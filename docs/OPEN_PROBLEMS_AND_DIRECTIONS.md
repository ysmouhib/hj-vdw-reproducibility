# Open Problems and Directions

This document records the open mathematical and computational problems directly connected to the certificates and formal infrastructure in this repository.

---

## 1. Narrowing `14 ≤ HJ(4, 2) ≤ 220` and `14 ≤ HJ_sym(4, 2) ≤ 49`

* **Classic upper bound (`≤ 220`):** The Dirichlet `(u+0.5)^{1.75}` + pooling-cap + per-slice diagonal SDP certificate in [`CERT_HJ42_CLASSIC_SDP_n220.json`](../certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n220.json) achieves a margin of `+1.545863 × 10⁻⁴` across `394` active tuples (`K_R = 149`). Jointly optimizing tuple-dependent base measures beyond fixed-sum pooling or adding higher-order simplex parity gadgets beyond Lavrov's 15-line `[4]⁴` star is a natural path below `200` ([`code/upper_hj42/solve_classic_dirichlet_sdp.py`](../code/upper_hj42/solve_classic_dirichlet_sdp.py)).
* **Symmetric / one-weight upper bound (`≤ 49`):** On `Tₙ⁽⁴⁾`, the `T₂⁽⁴⁾` 5-corner mod-4 parity (`7/15` cap) + finite-slice SDP + exact sparse-LP TV solver ([`code/upper_hj42/solve_hjsym42_T2_sdp.py`](../code/upper_hj42/solve_hjsym42_T2_sdp.py)) certifies `HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 49` (`CERT_HJsym42_T2_FINSDP_n49.json`). Pushing below `49` requires multi-scale parity hypergraphs on `T₃⁽⁴⁾` or `T₄⁽⁴⁾` with pair-agreement cap strictly below `7/15`.
* **Lower bound (`≥ 14`):** Symmetric witness `HJ_sym(4, 2) ≥ 14` is established by [`WCERT_t4r2n13_0-1-5-6.json`](../certificates/simplex/WCERT_t4r2n13_0-1-5-6.json) and [`CERT_t13c4_cms.json`](../certificates/simplex/CERT_t13c4_cms.json). Whether unrestricted `HJ(4, 2)` or `HJ_sym(4, 2)` equals `14` remains open; standalone DIMACS CNF benchmarks can be exported via [`code/sat_equivariant/benchmark_exporter.py`](../code/sat_equivariant/benchmark_exporter.py).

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

The frame valid-pair recursion yields `HJ(3, r) ≤ (1 + r⁻²) Π_r` with `Π_r = r^(2^(r-1)) ∏_{i<r} (r-i)^(2^(r-1-i))`, i.e. `(HJ(3, r))^{2⁻ʳ} ≤ r - 1 - 1/r - 3/r² - 14/r³ + O(r⁻⁴)` (`λ = r²·2ʳ`); since `Π_r` is the limit of the recursion itself, a smaller base needs more than the scalar counting of frames. On the other side, the explicit lower bounds are `22, 54, 86, 162, 174` for `r = 3..7`, and Green's corner-free sets give `log₂ HJ(3, r) ≥ (0.301 - o(1)) (log₂ r)²` (forthcoming preprint), which is superpolynomial in `r`. The gap between `r^((0.3 - o(1)) log₂ r)` and roughly `r^(2ʳ)` is wide open.

---

## 6. Higher-Alphabet Zippers, Polychromatic Blocks, and Rigorous Interval Audits

* **Higher `m`-fold cyclic zippers (`t ≥ 5`) and larger primes:** [`code/algebraic_search/t5_progressive_central.py`](../code/algebraic_search/t5_progressive_central.py) and [`code/algebraic_search/t5_sym4core_scanner.py`](../code/algebraic_search/t5_sym4core_scanner.py) target `t = 5, 6` central-symmetric tuples and power-residue polychromatic blocks `(t, h, q)` feeding the `π_q` blow-up recursion.
* **Interval-arithmetic / Lean export for `HJ(4, 2) ≤ 220` and `HJ_sym(4, 2) ≤ 49`:** While pure-kernel zero-float bounds are already proved in Lean 4 for `HJ(4, 2) ≤ 10,950`, `κ_all(4, 2) ≤ 45`, `κ_sym(4, 2) ≤ 19`, and `κ_all(3, 3) ≤ 464`, converting [`code/independent_audit_classic_hj42_sdp.py`](../code/independent_audit_classic_hj42_sdp.py) (`n = 220`) and [`code/independent_audit_hjsym42_T2.py`](../code/independent_audit_hjsym42_T2.py) (`n = 49`) from IEEE-754 `float64` Cholesky–Gershgorin auditing to certified dyadic interval arithmetic (or rational Cholesky export into `SpectralBridge.lean`) and archiving DRUP/LRAT proofs for the `62` `T₁₀⁽³⁾` rainbow subcases (`κ_sym(3, 3) ≤ 190`) would eliminate floating-point and external SAT trust on the sharpest numerical thresholds.
* **Van der Waerden (`W(r, k)`) and PHJ:** Further tabu and SAT search on `W(9, 3)`, `W(10, 3)`, `W(12, 3)`, and higher-degree PHJ witnesses (`code/phj_and_vdw/`).

---

## 7. Structural Conjectures on Symmetry, Bracket Ceilings, and Diagonal Lines

Recall `κ_all(t, r) = sup{K : HJ^[K](t, r) = ∞}` and `κ_sym(t, r) = κ_ow(t, r) = sup{K : HJ_sym^[K](t, r) = ∞}`. Because an unrestricted `K`-bounded line-free colouring on `[t]^{HJ(t,r)}` cannot exist when `K ≥ HJ(t, r) - 1` unless the single diagonal scale-`n` line is monochromatic, one always has `κ_sym(t, r) ≤ κ_all(t, r) ≤ HJ(t, r) - 1` and `HJ_sym(t, r) ≤ HJ(t, r)`. Together with the new upper bounds in this repository:
* `κ_sym(4, 2) ∈ [12, 19]`, `κ_all(4, 2) ∈ [12, 45]`, `HJ_sym(4, 2) ∈ [14, 49]`, `HJ(4, 2) ∈ [14, 220]`;
* `κ_sym(3, 3) ∈ [12, 190]`, `κ_all(3, 3) ∈ [12, 464]`, `HJ_sym(3, 3) ∈ [22, 571]`, `HJ(3, 3) ∈ [22, 571]`.

Four structural questions organize this landscape (`arXiv:2606.22155` and forthcoming work):

1. **Collapse Conjecture (`κ_all` vs `HJ`):** Does `κ_all(t, r) = HJ(t, r) - 1` hold for all `t, r ≥ 2`, or is there a pair `(t, r)` where every infinite `K`-bounded line-free family breaks down strictly below `HJ(t, r) - 1`? (Notice that at `(4, 2)`, `κ_all(4, 2) ≤ 45` already implies that `HJ(4, 2) > 46` would immediately refute the Collapse Conjecture!)
2. **Symmetric Extremality vs. Separation (`HJ_sym` vs `HJ`):** For small parameters (`(3, 2)` where `HJ_sym = HJ = 4`, and possibly `(4, 2)` or `(3, 3)`), does `HJ_sym(t, r) = HJ(t, r)` hold, whereas for fixed `t = 3` and large `r` Jaber–Liu–Lovett–Ostuni–Sawhney (`arXiv:2504.07006`) gives `HJ_sym(3, r) ≤ exp((log r)^{O(1)})`? Determining the first `(t, r)` with `HJ_sym(t, r) < HJ(t, r)` remains open.
3. **Symmetric Offset Problem (`φ(t, r) = HJ_sym(t, r) - 1 - κ_sym(t, r)`):** At `(3, 3)`, `κ_sym(3, 3) ≥ 12` while `HJ_sym(3, 3) ≥ 22` (`T₂₁⁽³⁾` uses boundary corners beyond periodic one-weight descent), whereas `κ_sym(4, 2) ∈ [12, 19]` and `HJ_sym(4, 2) ∈ [14, 49]`. Characterizing the boundary slack `φ(t, r) ≥ 0` between periodic one-weight colourings (`κ_ow = κ_sym`) and finite simplex colourings (`HJ_sym`) is open even at `(3, 3)` and `(4, 2)`.
4. **Diagonal-Only / Unit-Line Thresholds:** Clarifying the asymptotic and small-parameter separation between full combinatorial lines `HJ(t, r)`, bounded-active-length lines `HJ^[K](t, r)`, interval-restricted lines `HJ^{(q)}(t, r)`, and geometric/diagonal lines (`arXiv:2607.02226`).
