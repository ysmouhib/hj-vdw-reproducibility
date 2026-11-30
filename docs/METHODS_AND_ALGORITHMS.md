# Methods and Algorithms

This document summarizes the mathematical methods and verification pipelines behind every certificate family in the repository.

---

## 1. Type Simplex Reduction and Base-`(n+1)` Radix Equivalence

For alphabet `[t] = {1, …, t}` and ambient dimension `n`, coordinate-permutation invariance (`Sₙ`) projects each word `x ∈ [t]ⁿ` to its letter-count vector `a = (a₁, …, aₜ)` in the `(t-1)`-simplex

$$
T_n^{(t)} = \left\{ (a_1, \dots, a_t) \in \mathbb{Z}_{\ge 0}^t : \sum_{j=1}^t a_j = n \right\}.
$$

A combinatorial line of scale (active length) `k ∈ {1, …, n}` and passive count `v ∈ T_{n-k}^{(t)}` projects to an upward corner `{v + k e₁, …, v + k eₜ}`. Any line-free `r`-colouring of `Tₙ⁽ᵗ⁾` lifts to an `Sₙ`-invariant line-free `r`-colouring of `[t]ⁿ` (`HJBounds.simplex_lift`), proving `HJ(t, r) ≥ HJ_sym(t, r)`. Choosing base `B = n + 1` and radix weight vector `ω^rad = (0, 1, B, …, B^(t-2))`, `a ↦ ⟨ω^rad, a⟩` is injective without carries (`HJBounds.radix_encoding_injective`), so `HJ_ow(t, r) = HJ_sym(t, r)`.

---

## 2. Upper Bounds for `HJ(4, 2)` and `HJ_sym(4, 2)` via Lavrov Parity and Spectral Collapse

### 2.1. Lavrov's 15-Line Parity Obstruction

Let `c : [4]ⁿ → {0, 1}` be a line-free 2-colouring. On every embedded 4-cube `[4]⁴` of `[4]ⁿ`, the pair-agreement indicator splits into line-free components (`HJBounds.lavrov_exact_identity`), and across all `|S₄| = 24` permutations (`HJBounds.lavrov_at_most_14_odd`) at most `14` of the `15` combinatorial lines in Lavrov's parity graph can be odd simultaneously, forcing a `44/90` pair-agreement cap (`code/verify_simplex_identities_4_6.py`).

### 2.2. Simplex-Reweighted 3D Gaussian Collapse (`HJ(4, 2) ≤ 276`)

Sampling passive letters `y ~ g_a` directly on `T_{n - Σa}^{(4)}` from `S₄`-invariant simplex densities against a macroscopic Gaussian `h_M(u) ∝ exp(-Σ_{j=0}^3 (u_j - M/4)² / (2σ²))` (`σ = Θ(n)`) decouples `m = u₀ + u₁` from `(u₀ - u₁)` and `(u₂ - u₃)` (`HJBounds.simplex4_orthogonal_decomp`, `chain_spin_pair_eq`, `simplex_reweight_master_bridge`):

$$
\sum_{m=1}^{n} \max\left(0,\; \frac{1}{2}\sum_{i < j} W_{ij}^{(m)} - \frac{1}{4}(\Lambda_m + \varepsilon_m)\right) - \frac{1}{2}\sum_k (t_k - p_k) > \frac{44}{90} + \frac{1}{6}\sum_k \sum_{u \in T_{n-k}^{(4)}} \max\big(0,\; p_k h_{n-k}(u) - \bar{\mu}_k(u)\big).
$$

### 2.2B. Dirichlet Product Target, Flat-Cap Bridge-Pooling, and Exact Per-Slice Diagonal SDP (`HJ(4, 2) ≤ 150`)

Replacing the `M`-dependent Gaussian by an `M`-independent Dirichlet product density `h_M(u) = Z_M⁻¹ ∏_{j=0}^3 f(u_j)` with `f(u) = ((u + 0.5)/(n + 0.5))^{0.90}` provides three decisive gains:
1. **Smooth wall vanishing & zero center drift:** `h_M(u)` vanishes along every boundary `u_j = 0`, while on every fixed slice `m = u_0 + u_1` the passive sum `∑_{u_2+u_3=n-m} f(u_2)f(u_3) = S_2[n-m]` is independent of active lag `k`.
2. **Flat-cap bridge-pooling (`w_j ≤ 0.00072` for `∑ a_r ≥ 4`):** Capping *all* tuples `∑ a_r ≥ 4` inside the CDF-quantile Fourier LP and 2-round stratified eigenvector cutting-plane LP spreads weight across `1,423` active tuples (`K_R = 126`), placing `~41%` of the probability mass on diverse intermediate "bridge tuples" (`∑ a_r ∈ [16, 30]`). Under joint Richardson–Lucy + adaptive TV mirror descent on `S_4`-orbit densities `g_a`, low-lag subsets of large tuples cancel against high-lag subsets of bridge tuples (`E_TV / 6 = 0.0008489`, a `> 18×` reduction over uncapped product baselines).
3. **Exact per-slice diagonal SDP & zero-float integer Cholesky certification:** Optimizing an unconstrained positive diagonal vector `d^(m)` per slice (`∑_i d_i^(m) = 1`) yields `HJ(4, 2) ≤ 150` (`margin = +8.923489 × 10⁻⁵`, `Gersh = 8.431 × 10⁻¹⁷`; solver [`code/upper_hj42/solve_classic_dirichlet_sdp.py`](../code/upper_hj42/solve_classic_dirichlet_sdp.py), dense auditor [`code/independent_audit_classic_hj42_sdp.py`](../code/independent_audit_classic_hj42_sdp.py), and 100% zero-float exact rational auditor [`code/independent_audit_hj42_zero_float.py`](../code/independent_audit_hj42_zero_float.py)).

### 2.2C. Exact Zero-Float Rational Fejér Realization (`κ_all(4, 2) ≤ 45`, `HJ(4, 2) ≤ 10,688`)

Taking the uniform target `h_M(u) = 1 / C(M+3, 3)` and uniform base densities `g_a = h_{n - |a|}` eliminates Cholesky matrices and floating-point arithmetic completely. By `fejer_riesz_sos_lower_bound` on `p_0 = ⋯ = p_K = 1` and `fejer_threshold_46_sharp` (`1/(2K) < 1/90` iff `K ≥ 46`), exact rational LP realizations `P c = t^Fej(K)` with zero slack ([`lean/HJBounds/ExactFejerKappaAll.lean`](../lean/HJBounds/ExactFejerKappaAll.lean)) prove inside the Lean 4 kernel both `κ_all(4, 2) ≤ 45` (`HJ^[46](4, 2) ≤ 128,335`, `cert_fejer_K46_n128335`) and `HJ(4, 2) ≤ 10,688` (`K = 90`, `cert_fejer_K90_n10688`).

### 2.2D. Symmetric `T₂⁽⁴⁾` 5-Corner Mod-4 Parity (`HJ_sym(4, 2) ≤ 48`, Zero-Float `≤ 1,266`, `κ_sym(4, 2) ≤ 19`)

On `Tₙ⁽⁴⁾`, every homothetic copy `u + d T₂⁽⁴⁾` (`u ∈ T_{n-2d}⁽⁴⁾`) has `10` vertices and `5` upward corners covering every vertex twice, forcing at least one `2+2` balanced corner and capping monochromatic pairs at `7/15 = 1/2 - 1/30` (`T2_four_mono_pair_ceiling` in [`SymmetricT2Parity.lean`](../lean/HJBounds/SymmetricT2Parity.lean)).
* **Pure Lean 4 kernel zero-float SOS:** Using the exact piecewise uniform TV identity (`c_5 (1/c_2 - 1/c_1)` when `3 c_1 ≤ 4 c_2`), degree-`20` and degree-`60` Fejér–Riesz SOS polynomials prove `HJ_sym^[20](4, 2) ≤ 16,499` (`κ_sym(4, 2) ≤ 19`, `cert_K20_exact_n16499`) and `HJ_sym(4, 2) ≤ 1,266` (`cert_K60_exact_n1266`).
* **Finite-slice SDP + exact sparse-LP TV:** Joint eigenvector cutting-plane SDP (`D = 16`, `K_R = 48`) + HiGHS sparse-LP pooled `S₄`-orbit TV ([`code/upper_hj42/solve_hjsym42_T2_sdp.py`](../code/upper_hj42/solve_hjsym42_T2_sdp.py), audited by [`code/independent_audit_hjsym42_T2.py`](../code/independent_audit_hjsym42_T2.py)) certifies `HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 48` (`margin = +1.291961 × 10⁻⁴`).

---

## 3. Frame Valid-Pair Disjointness, Harmonic-Gap Moments, and Rainbow Forcing for `HJ(3, r)`

### 3.1. Frame Valid-Pair Recursion (`HJ(3, 3) ≤ 571`, `r = 2..6`)

Partitioning `[N]` into `r` blocks of sizes `n₁, …, n_r` and tracking balanced-pair convexity `bp(T, P)` across `E_k` colour/interval types forces a monochromatic line whenever `(n₁ + 1) s_{r-1} > E_{r-1}` (`[446, 85, 40]` gives `HJ(3, 3) ≤ 571`; `λ = r² · 2ʳ` gives `HJ(3, r) ≤ (1 + r⁻²) Π_r < r^(2ʳ)` for `r ≥ 4`).

### 3.2. Harmonic-Gap Spaced-Set & 2nd-Moment Frame Theorems (`κ_all(3, 3..5)`)

Under the `K`-bounded line restriction (`1 ≤ |γ| ≤ K`), top-block fibers over inner frame `e` of active length `L(e)` are `d_e`-spaced with `d_e = max(1, K - L(e) + 1)`, bounding fiber size by `⌈(n₁ + 1)/d_e⌉` (`spaced_len_le_ceilDiv` in [`HarmonicGapFrame.lean`](../lean/HJBounds/HarmonicGapFrame.lean)).
* **Exact histogram (`r = 3`):** Summing over `(n₂, n₃) = (138, 58)` proves `κ_all(3, 3) ≤ 464` (`HJ^[465](3, 3) ≤ 1,169,998`, `cert_kappa_all_3_3_le_464`).
* **`O(1)` 2nd-moment harmonic envelope (`r = 4, 5`):** Using the algebraic identity `1/(K - L + 1) ≤ 1/(K + 1) + L/(K + 1)² + L² / ((K + 1)² (K - L_max + 1))` (`harmonic_second_moment_bound`) and exact independent block moments `μ₁ = ∑ (n_i + 2)/3`, `σ² = ∑ (n_i - 1)(n_i + 2)/18` (`sumTriLin_closed`), Lean 4 certifies `κ_all(3, 4) ≤ 21,669,473` (`cert_kappa_all_3_4_le_21669473`, shaving `315,898` off `HJ(3, 4) - 1`) and `κ_all(3, 5) ≤ 3,240,088,745,232,689,175` (`cert_kappa_all_3_5_le_3240088745232689175`, shaving `64.97 × 10¹²` off `HJ(3, 5) - 1`).

### 3.3. `120°` Potts Gram Bridge & `T₁₁⁽³⁾` Rainbow Forcing (`κ_sym(3, 3) ≤ 159`)

Mapping `{0, 1, 2}` to `120°`-spaced vectors (`pottsCornerSum_dichotomy` and `potts_2d_psd_gram` in [`PottsAndNormalizer.lean`](../lean/HJBounds/PottsAndNormalizer.lean)) makes every monochromatic-free corner have pair inner product `0` (`2+1` bichromatic) or `-1/2` (`1+1+1` rainbow), so non-negative Fourier slack `R_k ≥ 0` incurs zero upper-bound penalty. By recursive $S_3$-symmetric SAT decomposition (`T_8|_{1..6} ≥ 1 → T_9|_{1..8} ≥ 3 → T_{10}|_{1..8} ≥ 5 → T_{11}|_{1..8} ≥ 7`, re-playable in [`code/independent_audit_kappa_sym33.py`](../code/independent_audit_kappa_sym33.py)), every corner-free 3-colouring of `T₁₁⁽³⁾` restricted to scales `1..8` (`276` corners, `m_gad = 8`) has at least `7` rainbow corners (`bonus = 7/552`), certifying `κ_sym(3, 3) ≤ 159` at `K = 160` (`D = 20`, margin `+7.1743 × 10⁻⁵` on a `524,288`-pt Lipschitz FFT grid).

---

## 4. Subgroup `m`-Fold Cyclic Zippers and Decoupled Polychromatic Blow-Ups

* **Subgroup `m`-fold cyclic zippers (`m ∣ r`):** CRT lifts `w̃_a = s_a + p((ε_a - s_a) mod m)` satisfying Conditions `(Z)` and `(E)` (plus `(G)` for the period-`mp` variant; `verifyMfoldZipper` in `AlgebraicCertificates.lean`, `code/review/verify_zipper_theorem.py`) yield `HJ_ow(t, r) ≥ mp + 1` and `κ_ow(t, r) ≥ mp - 1`; the theorem behind them is stated below.
* **Decoupled simplex polychromatic blow-up (`π_q`):** Pairing `π_q : Tₙ⁽ᵗ⁾ → T_{⌊n/q⌋}⁽ᵗ⁾` (`simplex_quotient_step`) with `19` power-residue polychromatic blocks (`h = 3, 4, 5` across `t = 6..18` in `polychromatic_blocks_and_blowups.json` and `blowup_chain.json`) gives `HJ_ow(t, r) ≥ q · HJ_ow(t, r - ⌈r/h⌉)` without van der Waerden projection loss.

For a prime `p ≡ 1 (mod r)` with primitive root `g` and multiplicative discrete logarithm `χ : 𝔽_p^× → ℤ_r`, let `m ∣ r`, let `S = (s₁, …, sₜ) ⊆ 𝔽_p`, and let `ε = (ε₁, …, εₜ) ∈ ℤ_m^t`. Lifting modulo `mp` via the Chinese Remainder Theorem (`w̃_a = s_a + p ((ε_a - s_a) mod m)` in `HJBounds.crt_lift_mod_m`) gives weights `W_a = w̃_a`; the `p`-adic palette is `f(0) = 0` and `f(x) = χ(u mod p) + (r/m)(u mod m)` for `x = p^ν u` with `p ∤ u`, and `w ↦ f(⟨W, type(w)⟩)` is the colouring. Two conditions suffice:

* **(Z)** for every `(y, q) ∈ 𝔽_p × ℤ_m` the colour set `{ (χ(y + s_a) + (r/m) q ε_a) mod r : y + s_a ≠ 0 }` has at least `2` elements;
* **(E)** the differences `ε₂ - ε₁, …, εₜ - ε₁` generate `ℤ_m`, i.e. `gcd(ε₂ - ε₁, …, εₜ - ε₁, m) = 1`.

Then `f` is a two-sided `(W, mp - 1)`-level colouring, so `κ_ow(t, r) ≥ mp - 1`, and `w ↦ f(⟨W, type(w)⟩)` has no monochromatic line in `[t]^{mp}`, so `HJ_ow(t, r) ≥ mp + 1`. A palette of period `mp` also works when `s₁ = ε₁ = 0`: `Ψ(x) = χ(x mod p) + (r/m)(x mod m)` for `p ∤ x` and `(r/m)((x/p) mod m)` for `p ∣ x`, with only the constant word `1^{mp}` recoloured by a colour `σ ≠ 0`, provided **(G)**: for every `1 ≤ q < m` the residues `qε₂, …, qεₜ (mod m)` are not all equal. Condition (G) implies (E) and is strictly stronger (`p = 13, r = m = 4, S = (0, 1, 2, 3), ε = (0, 1, 3, 1)` satisfies (Z) and (E) but fails (G) at `q = 2`). Recolouring every level divisible by `mp` instead of the single word `1^{mp}` is not line-free in general (`(t, r, m, p) = (4, 4, 2, 241)`). All 16 certificates satisfy (Z), (E), and (G) ([`code/verify_all.py`](../code/verify_all.py), [`lean/HJBounds/AlgebraicCertificates.lean`](../lean/HJBounds/AlgebraicCertificates.lean)); [`code/review/verify_zipper_theorem.py`](../code/review/verify_zipper_theorem.py) runs [`code/review/zipper_check.c`](../code/review/zipper_check.c) (evaluating `f`) and [`code/review/zipper_periodic_check.c`](../code/review/zipper_periodic_check.c) (evaluating `Ψ`).

* **Central-symmetry folding:** Imposing `c - S = S` in `𝔽_p` halves shifted evaluations and reduces search complexity to `O(p)` for `t = 4, 5` via canonical tuples `S_a^(4) = {0, 1, a, 1-a}`.
* **Scripts:** [`code/algebraic_search/exhaust_mfold_numpy.py`](../code/algebraic_search/exhaust_mfold_numpy.py), [`code/algebraic_search/t5_progressive_central.py`](../code/algebraic_search/t5_progressive_central.py), [`code/algebraic_search/t5_sym4core_scanner.py`](../code/algebraic_search/t5_sym4core_scanner.py), [`code/algebraic_search/rabsearch_exhaustive.cpp`](../code/algebraic_search/rabsearch_exhaustive.cpp), [`code/algebraic_search/exhaust_4_6.py`](../code/algebraic_search/exhaust_4_6.py).

---

## 5. Equivariant Normalizer Symmetry Breaking and Two-Sided NOF Communication

* **Normalizer `D₄` symmetry breaking on `Tₙ⁽⁴⁾` (`PottsAndNormalizer.lean`):** Because `τ₀₂ = (0 2)` normalizes both `C₄ = ⟨(0 1 2 3)⟩` (`τ₀₂ ρ τ₀₂ = ρ⁻¹`, `d4_conjugacy`) and `C2d = ⟨(0 2)(1 3)⟩`, precomposing with `τ₀₂` preserves corner-freeness (`tau02_preserves_upCornerFree4`) and both equivariant classes (`tau02_preserves_c4flip`, `normalizer_preserves_c2d_inv/flip`), halving asymmetric search branches rigorously.
* **Number-On-Forehead (`Exactly-N_t`) cylinder bijection (`NOFCommunication.lean`, `code/nof/verify_nof_two_sided.py`):** In the `t`-player NOF `Exactly-N_t` game on `{0, …, N}^t`, an intersection of player cylinder sets contains no `0`-input (`∑ x_i ≠ N`) while covering a nonempty subset `S ⊆ T_N⁽ᵗ⁾` of `1`-inputs (`∑ x_i = N`) iff `S` is simultaneously **upward and downward** corner-free (`nof_cylinder_bijection_3`). Explicit symmetric protocols built from Rabung (`p = 7, 13`), `m`-fold zipper (`mp = 111`), and `24` SAT two-sided witnesses are verified in [`code/nof/verify_nof_two_sided.py`](../code/nof/verify_nof_two_sided.py).
