# Methods and Algorithms

This document summarizes the mathematical methods and verification pipelines behind every certificate family in the repository.

---

## 1. Type Simplex Reduction and Base-`(n+1)` Radix Equivalence

For alphabet `[t] = {1, …, t}` and ambient dimension `n`, coordinate-permutation invariance (`Sₙ`) projects each word `x ∈ [t]ⁿ` to its letter-count vector `a = (a₁, …, aₜ)` in the `(t-1)`-simplex

$$
T_n^{(t)} = \left\{ (a_1, \dots, a_t) \in \mathbb{Z}_{\ge 0}^t : \sum_{j=1}^t a_j = n \right\}.
$$

A combinatorial line of scale (active length) `k ∈ {1, …, n}` and passive count `v ∈ T_{n-k}^{(t)}` projects to an upward corner `{v + k e₁, …, v + k eₜ}`. Any line-free `r`-colouring of `Tₙ⁽ᵗ⁾` lifts to an `Sₙ`-invariant line-free `r`-colouring of `[t]ⁿ` (`HJBounds.simplex_lift`), proving `HJ(t, r) ≥ HJ_sym(t, r)`.

Choosing base `B = n + 1` and radix weight vector `ω^rad = (0, 1, B, …, B^(t-2))`, each `a ∈ Tₙ⁽ᵗ⁾` satisfies `0 ≤ a_j < B`, so `a ↦ ⟨ω^rad, a⟩` is injective without carries (`HJBounds.radix_encoding_injective`). Consequently, symmetric and one-weight thresholds coincide:

$$
HJ_{\mathrm{ow}}(t, r) = HJ_{\mathrm{sym}}(t, r).
$$

See [`code/verify_all.py`](../code/verify_all.py), [`lean/HJBounds/Basic.lean`](../lean/HJBounds/Basic.lean), and [`lean/HJBounds/RadixAndBlowUp.lean`](../lean/HJBounds/RadixAndBlowUp.lean).

---

## 2. Upper Bounds for `HJ(4, 2)` via Lavrov Parity and Spectral Collapse

### 2.1. Lavrov's 15-Line Parity Obstruction

Let `c : [4]ⁿ → {0, 1}` be a line-free 2-colouring. On every embedded 4-cube `[4]⁴` of `[4]ⁿ`, the pair-agreement indicator splits cleanly into line-free components (`HJBounds.lavrov_exact_identity`), and across all `|S₄| = 24` permutations (`HJBounds.lavrov_at_most_14_odd`) at most `14` of the `15` combinatorial lines in Lavrov's parity graph can be monochromatic-free / odd simultaneously. Summing across lines forces a uniform cap of `44/90` pair-agreement gap against any distribution assigning positive weight to random pairs (`code/verify_simplex_identities_4_6.py`).

### 2.2. Simplex-Reweighted 3D Gaussian Collapse (`HJ(4, 2) ≤ 276`)

Instead of sampling passive letters via an i.i.d. multinomial distribution (which concentrates on width `O(√n)`), we sample `y ~ g_a` directly on `T_{n - Σa}^{(4)}` from an `S₄`-invariant finite simplex measure and compare against a Gaussian target density `h_M(u) ∝ exp(-Σ_{j=0}^3 (u_j - M/4)² / (2σ²))` of macroscopic width `σ = Θ(n)` on `T_M⁽⁴⁾`. The exact 3D orthogonal decomposition (`HJBounds.simplex4_orthogonal_decomp`) reads:

$$
\sum_{j=0}^{3} \left(u_j - \frac{M}{4}\right)^2 = \frac{1}{2}(u_0 - u_1)^2 + \frac{1}{2}(u_2 - u_3)^2 + \frac{1}{4}\left(2(u_0 + u_1) - M\right)^2.
$$

Holding `m = u₀ + u₁ ∈ {0, …, M}` fixed separates `(u₀ - u₁)` from `(u₂ - u₃)`, turning each slice `m ∈ {1, …, n}` into a coupled 1D quadratic form along maximal chains (`HJBounds.chain_spin_pair_eq`). Combining the finite-sum total-variation bound (`tv_bounded_range`) with dense `N × N` Cholesky residuals `ε_m = ‖L_m L_mᵀ - A^(m)‖_∞` (`cholesky_gershgorin_psd`) yields the contradiction inequality checked arithmetically (given its hypotheses) by `simplex_reweight_master_bridge`; the reduction from a line-free colouring to those hypotheses is a paper proof checked numerically on `[4]⁶` by [`code/verify_simplex_identities_4_6.py`](../code/verify_simplex_identities_4_6.py):

$$
\sum_{m=1}^{n} \max\left(0,\; \frac{1}{2}\sum_{i < j} W_{ij}^{(m)} - \frac{1}{4}(\Lambda_m + \varepsilon_m)\right) - \frac{1}{2}\sum_k (t_k - p_k) > \frac{44}{90} + \frac{1}{6}\sum_k \sum_{u \in T_{n-k}^{(4)}} \max\big(0,\; p_k h_{n-k}(u) - \bar{\mu}_k(u)\big).
$$

Notice that in this formulation, `t_k = p_k` on active components and `p_k h_{n-k}(u)` is compared against the `S₄`-averaged induced measure `\bar{μ}_k(u)`.

* **Solvers:** [`code/upper_hj42/solve_simplex_gauss_hj42.py`](../code/upper_hj42/solve_simplex_gauss_hj42.py), [`code/upper_hj42/solve_simplex_chev10_hj42.py`](../code/upper_hj42/solve_simplex_chev10_hj42.py), [`code/upper_hj42/solve_simplex_nonparam_hj42.py`](../code/upper_hj42/solve_simplex_nonparam_hj42.py), [`code/upper_hj42/polish_simplex_nonparam_hj42.py`](../code/upper_hj42/polish_simplex_nonparam_hj42.py).
* **Standalone pure-NumPy auditor:** [`code/independent_audit_simplex_hj42.py`](../code/independent_audit_simplex_hj42.py), certifying [`CERT_HJ42_NONPARAM_n276.json`](../certificates/hj42_upper/CERT_HJ42_NONPARAM_n276.json) + [`.npz`](../certificates/hj42_upper/CERT_HJ42_NONPARAM_n276_g.npz) (`n = 276`) and the pure-JSON Chevalley-10 certificate [`CERT_HJ42_CHEV10_n340.json`](../certificates/hj42_upper/CERT_HJ42_CHEV10_n340.json) (`n = 340`).

### 2.3. Multinomial RD17 + Homogenized SOS Quartics (`HJ(4, 2) ≤ 6,931`)

Earlier certificates in [`certificates/hj42_upper/`](../certificates/hj42_upper/) use balanced multinomial passive distributions paired with RD17 / Halo10b radial damping and explicit integer sum-of-squares quartics `Q₀, Q₁` (`lean/HJBounds/SOSQuartic.lean`) audited at 110-digit `Decimal` accuracy plus dense double-precision Cholesky–Gershgorin verification (`n = 6,931`, `7,885`, `10,000`, `20,500`).

* **Solvers:** [`code/upper_hj42/break_7000_hj42.py`](../code/upper_hj42/break_7000_hj42.py), [`code/upper_hj42/certify_analytic_hj42.py`](../code/upper_hj42/certify_analytic_hj42.py), [`code/upper_hj42/bochner_L1_hj42.py`](../code/upper_hj42/bochner_L1_hj42.py).
* **Auditor:** [`code/independent_audit_hj42.py`](../code/independent_audit_hj42.py).

---

## 3. Frame Valid-Pair Disjointness for `HJ(3, r)`

Partition `[N]` into `r` contiguous blocks of sizes `n₁, …, n_r` (`N = Σ n_j`). Inside each block `k`, define the split words `σ_k(p) = 1^p 2^(n_k - p)` and middle words `τ_k(p, q) = 1^p 3^(q - p) 2^(n_k - q)` for `0 ≤ p < q ≤ n_k`. On a line-free `r`-colouring `c : [3]^N → [r]`, whenever two rows in a block assign distinct colours `(D_0, …, D_j)` across a valid frame, balanced-pair convexity `bp(T, P)` lower-bounds the count `s_k` of valid `k`-frames across `E_k` colour/interval types:

$$
E_1 = \binom{n_r + 1}{2} r(r-1), \quad s_1 = \mathrm{bp}(n_r + 1, r), \qquad s_{k+1} = \mathrm{bp}\big(s_k(n_{r-k}+1), E_k\big), \quad E_{k+1} = \binom{n_{r-k}+1}{2} E_k(r-k-1).
$$

When `(n₁ + 1) s_{r-1} > E_{r-1}`, the pigeonhole step on the top block forces a monochromatic line (paper proof; the integer inequality `top_block_pigeonhole` and recursion arithmetic `hj3rBound` / `hj33_level_bound` are checked in [`lean/HJBounds/HJ3rRecursion.lean`](../lean/HJBounds/HJ3rRecursion.lean)). For `r = 3`, the optimal partition `[446, 85, 40]` establishes `HJ(3, 3) ≤ 571` (`447 × 40,240 > 17,982,600`), verified exhaustively in Python over all `n₂, n₃ ≥ 1` with `n₂ + n₃ < 571` ([`code/review/verify_hj3_asymptotic.py`](../code/review/verify_hj3_asymptotic.py)) and checked arithmetically in Lean 4 (`HJBounds.hj33_level_bound`). Block partitions up to `r = 6` appear in [`certificates/hj3r_upper/frame_upper_bounds.json`](../certificates/hj3r_upper/frame_upper_bounds.json).

Asymptotics. With `α_k = s_k / E_k`, the bound `bp(T, P) ≥ T(T - P)/(2P)` gives `α_{k+1} ≥ α_k² (1 - (α_k R_{k+1})⁻¹)/(r - k - 1)`. Choosing `R_1 = λr` and `R_{k+1} = ⌈λ/α_k⌉` gives `α_k⁻¹ ≤ θ^(2^k - 1) ρ_k` with `θ = (1 - 1/λ)⁻¹`, `ρ_1 = r²(r - 1)` and `ρ_{k+1} = (r - k - 1) ρ_k²`, so `n₁ ≤ θ^(2^(r-1) - 1) Π_r` with `Π_r = ρ_{r-1} = r^(2^(r-1)) ∏_{i<r} (r - i)^(2^(r-1-i))`, while the inner blocks add at most `(r - 1) λ θ^(2^(r-2)) Π_r^(1/2)`. With `λ = r²·2ʳ` both losses are `O(r⁻²) Π_r`, and in fact `HJ(3, r) ≤ (1 + r⁻²) Π_r < r^(2ʳ)` for `r ≥ 4`. Since `2⁻ʳ log Π_r = log r - Σ_{j ≤ J} a_j/(j r^j) + O(r^(-J-1))` with the ordered Bell numbers `a_j = 1, 3, 13, 75, …`, this gives `(HJ(3, r))^{2⁻ʳ} ≤ r - 1 - 1/r - 3/r² - 14/r³ + O(r⁻⁴)`. (With `λ = r³` one gets `r - 1 - 1/r + O(r⁻²)`, and with `λ = r²` only `r - 1 - 1/(2r) + O(r⁻²)`.) [`code/review/verify_hj3_asymptotic.py`](../code/review/verify_hj3_asymptotic.py) runs `λ = r²·2ʳ` in exact integers for `5 ≤ r ≤ 14` and checks the expansion. Diagonal-interval relaxations (`diagActive_disjoint` in `HJBounds/HJ3rRecursion.lean`) generalize valid pairs via two opposite corners without reducing the `571` bound.

* **Scripts:** [`code/upper_hj3r/bound.py`](../code/upper_hj3r/bound.py), [`code/upper_hj3r/part2_opt_sizes.py`](../code/upper_hj3r/part2_opt_sizes.py), [`code/upper_hj3r/part2_patterns.py`](../code/upper_hj3r/part2_patterns.py), [`code/upper_hj3r/check_disjointness.py`](../code/upper_hj3r/check_disjointness.py), [`code/upper_hj3r/upper_bounds_hj33_hj42.py`](../code/upper_hj3r/upper_bounds_hj33_hj42.py).

---

## 4. Subgroup `m`-Fold Cyclic Zippers and Central-Symmetry Folding

For a prime `p ≡ 1 (mod r)` with primitive root `g` and multiplicative discrete logarithm `χ : 𝔽_p^× → ℤ_r`, let `m ∣ r`, let `S = (s₁, …, sₜ) ⊆ 𝔽_p` with `s₁ = 0`, and let `ε = (ε₁, …, εₜ) ∈ ℤ_m^t` with `ε₁ = 0`. Lifting modulo `mp` via the Chinese Remainder Theorem (`w̃_a = s_a + p ((ε_a - s_a) mod m)` in `HJBounds.crt_lift_mod_m`) gives weights `W_a = w̃_a`, and the colouring of `ℤ_{mp}` is `Ψ(x) = χ(x mod p) + (r/m)(x mod m)` if `p ∤ x` and `Ψ(x) = (r/m)((x/p) mod m)` if `p ∣ x`. Two conditions are needed:

* **(Z)** for every `(y, q) ∈ 𝔽_p × ℤ_m` the colour set `{ (χ(y + s_a) + (r/m) q ε_a) mod r : y + s_a ≠ 0 }` has at least `2` elements;
* **(G)** for every `1 ≤ q < m` the residues `qε₂, …, qεₜ (mod m)` are not all equal.

Then `Ψ` is a `(W, mp - 1)`-level colouring, so `κ_ow(t, r) ≥ mp - 1`, and the colouring of `[t]^{mp}` by `Ψ(⟨W, type(w)⟩ mod mp)`, except that the constant word `1^{mp}` receives a colour `σ ≠ 0`, has no monochromatic line, so `HJ_ow(t, r) ≥ mp + 1`. (G) handles the lines through `1^{mp}` with `k = pq`; it does not follow from `(Z)` and `gcd(ε₂, …, εₜ, m) = 1` (for example `p = 13`, `r = m = 4`, `S = (0, 1, 2, 3)`, `ε = (0, 1, 3, 1)` satisfies `(Z)` and `gcd = 1`, yet fails `(G)` at `q = 2`, and `m = 2`, `ε = (0, 1, …, 1)` fails `(G)` at `q = 1`). Recolouring every level divisible by `mp` by `(r/m)((x/mp) mod m)` instead of recolouring only the single word `1^{mp}` is not line-free in general: for `(t, r, m, p) = (4, 4, 2, 241)` it leaves a monochromatic line in `[4]^{482}`. All 16 certificates satisfy (Z) and (G) ([`code/verify_all.py`](../code/verify_all.py), [`lean/HJBounds/AlgebraicCertificates.lean`](../lean/HJBounds/AlgebraicCertificates.lean)); [`code/review/verify_zipper_theorem.py`](../code/review/verify_zipper_theorem.py) and [`code/review/zipper_check.c`](../code/review/zipper_check.c) also evaluate every line directly.

* **Central-symmetry folding:** Imposing `c - S = S` in `𝔽_p` halves shifted evaluations and reduces search complexity to `O(p)` for `t = 4, 5` via canonical tuples `S_a^(4) = {0, 1, a, 1-a}`.
* **Scripts:** [`code/algebraic_search/exhaust_mfold_numpy.py`](../code/algebraic_search/exhaust_mfold_numpy.py), [`code/algebraic_search/t5_progressive_central.py`](../code/algebraic_search/t5_progressive_central.py), [`code/algebraic_search/t5_sym4core_scanner.py`](../code/algebraic_search/t5_sym4core_scanner.py), [`code/algebraic_search/rabsearch_exhaustive.cpp`](../code/algebraic_search/rabsearch_exhaustive.cpp), [`code/algebraic_search/exhaust_4_6.py`](../code/algebraic_search/exhaust_4_6.py).

---

## 5. Decoupled Simplex Polychromatic Blow-Up (`π_q`)

Let `ψ : ℤ_q → [h]` be a fine modular `(S_ω, h)`-polychromatic colouring such that every step `⟨ω, a⟩ mod q` along an upward corner with `q ∤ k` traverses all `h` residue classes `{0, …, h-1}`, and partition the `r` ambient colours into `h` balanced buckets `B₀ ⊔ ⋯ ⊔ B_{h-1}` (`|B_j| ≤ ⌈r/h⌉`). Applying the coordinatewise floor quotient projection

$$
\pi_q(a_1, \dots, a_t) = \left(n' - \sum_{j=2}^t \lfloor a_j / q \rfloor,\; \lfloor a_2 / q \rfloor,\; \dots,\; \lfloor a_t / q \rfloor\right)
$$

from `Tₙ⁽ᵗ⁾` to `T_{n'}⁽ᵗ⁾` (`n' = ⌊n/q⌋`) maps any scale-`(q k')` corner (`q ∣ k`) onto a valid scale-`k'` corner in `T_{n'}⁽ᵗ⁾` (`HJBounds.simplex_quotient_step`). Assigning points in residue class `j = ψ(⟨ω, a⟩ mod q)` to a line-free colouring over the `r - |B_j|` colours outside `B_j` yields:

$$
HJ_{\mathrm{ow}}(t, r) \ge q \cdot HJ_{\mathrm{ow}}\big(t,\; r - \lceil r/h \rceil\big),
$$

avoiding a `1/(t-1)` projection loss factor. Certificates live in [`certificates/algebraic/polychromatic_blocks_and_blowups.json`](../certificates/algebraic/polychromatic_blocks_and_blowups.json).

---

## 6. Equivariant SAT Encoding and Fixed-Cell Parity

Imposing a signed subgroup action on `Tₙ⁽⁴⁾` collapses variables from `|Tₙ⁽⁴⁾| = C(n+3, 3)` down to equivariant orbits (`172` orbits under `C₄-flip` and `344` orbits under `C2d_inv` on `T₁₄⁽⁴⁾`). In `HJBounds/EquivariantAlgebra.lean`:
* Transposition flips never yield valid 2-colourings at any `n` (`no_transposition_flip`);
* `C2d_flip = ⟨(13)(24)⟩` and `V4_flip` fail by a fixed-cell parity obstruction at every even `n` (`no_double_transposition_flip_even`, `t14_no_C2d_flip`).

* **Scripts:** [`code/sat_equivariant/equivariant_atlas.py`](../code/sat_equivariant/equivariant_atlas.py), [`code/sat_equivariant/cube_T14_C4flip.py`](../code/sat_equivariant/cube_T14_C4flip.py), [`code/sat_equivariant/prove_t14c4_drup.py`](../code/sat_equivariant/prove_t14c4_drup.py), [`code/sat_equivariant/prove_t22rot_drup.py`](../code/sat_equivariant/prove_t22rot_drup.py), [`code/sat_equivariant/resolve_v4_flip.py`](../code/sat_equivariant/resolve_v4_flip.py), [`code/sat_equivariant/wscan_finish_D11_12.py`](../code/sat_equivariant/wscan_finish_D11_12.py).

---

## 7. Van der Waerden (`W(r, k)`) and Polynomial Hales–Jewett (`PHJ`)

* **Van der Waerden (`W(r, k)` with `r` colours, AP length `k`):** C++ tabu search [`code/phj_and_vdw/vdw_tabu.cpp`](../code/phj_and_vdw/vdw_tabu.cpp) and Python SAT encoder [`code/phj_and_vdw/vdw_cms.py`](../code/phj_and_vdw/vdw_cms.py) produced the archived certificates `W(8, 3) > 522`, `W(11, 3) > 1,193`, and `W(17, 3) > 3,620` (`certificates/vdw/`).
* **Polynomial Hales–Jewett:** Cyclic (`P`-residue) and interval constructions verified exhaustively by [`code/phj_and_vdw/verify_phj.py`](../code/phj_and_vdw/verify_phj.py) on [`certificates/phj/phj_certificates.json`](../certificates/phj/phj_certificates.json) using generators [`code/phj_and_vdw/phj_cycscan.py`](../code/phj_and_vdw/phj_cycscan.py) and [`code/phj_and_vdw/phj_plus1.py`](../code/phj_and_vdw/phj_plus1.py).
