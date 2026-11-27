# Hales–Jewett & Van der Waerden Bounds: Lean 4 Formal Proofs, Certificates, and Algorithms (`v2.0.0`)

[![CI](https://github.com/ysmouhib/hj-vdw-reproducibility/actions/workflows/verify.yml/badge.svg)](https://github.com/ysmouhib/hj-vdw-reproducibility/actions/workflows/verify.yml)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20%28Zero%20sorry%29-blue.svg)](lean/lean-toolchain)
[![Python 3.10+](https://img.shields.io/badge/Python-3.10%2B%20%28Stdlib%20%2B%20NumPy%29-3776ab.svg)](requirements.txt)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24297572.svg)](https://doi.org/10.5281/zenodo.24297572)
[![arXiv](https://img.shields.io/badge/arXiv-2611.22205-b31b1b.svg)](https://arxiv.org/abs/2611.22205)
[![Live Explorer](https://img.shields.io/badge/Interactive%20Explorer-ysmouhib.github.io-1f6feb)](https://ysmouhib.github.io/hales-jewett-explorer/)

**Author:** Younes Mouhib (Department of Mathematics, ETH Zürich · `ymouhib@ethz.ch`)

<p align="center">
  <img src="illustrations/00_architecture_overview.svg" width="940" alt="Repository Architecture: Upper Bounds, Lower Bounds, SAT Engines, and Lean 4.35.0 Formal Kernel">
</p>

This repository is a self-contained **research workbench, machine-checkable certificate archive (49 certificates), pure-kernel Lean 4.35.0 formal proof library (`HJBounds`), and C++/Python algorithmic suite** for **upper and lower bounds on Hales–Jewett numbers `HJ(t, r)`**, **Van der Waerden numbers `W(t; r)`**, **Graham–Rothschild subspace numbers `GR(t, m, 0, r)`**, **Polynomial Hales–Jewett numbers `PHJ(q, d; r)`**, and **line intersection graphs `G([t]ⁿ)`**.

It is designed so that **any researcher can**:
1. **Independently verify** every theorem, upper-bound spectral certificate, and lower-bound avoidance coloring in seconds without trusting any external SAT or LP solver.
2. **Build directly on top of our C++, Python, and Lean 4 engines** to search for new primes, new cyclic zippers, new simplex colorings, tighter upper-bound certificates, or new formal proofs.

### Companion Ecosystem
* **arXiv Preprint (Algebraic & Tabu Lower Bounds):** Y. Mouhib, *More Lower Bounds for Hales–Jewett and van der Waerden Numbers*, [arXiv:2611.22205](https://arxiv.org/abs/2611.22205). *(All `v1`/`v2` paths `src/verify_all.py`, `certificates/algebraic.json`, `methods/METHODS.md`, and `REFERENCES.md` remain 100% backward-compatible at their original locations.)*
* **arXiv Preprint & ETH MSc Thesis Archive (Foundational Symmetric Theory & DRAT Campaign):** Y. Mouhib, *Lower Bounds for the Hales–Jewett Numbers via Symmetric and One-Weight Colorings*, [arXiv:2606.22155](https://arxiv.org/abs/2606.22155) · Companion repository: [`ysmouhib/hj-certificates`](https://github.com/ysmouhib/hj-certificates) (Zenodo [`10.5281/zenodo.21537624`](https://doi.org/10.5281/zenodo.21537624)).
* **Interactive 3D & Simplex Browser Observatory:** [The Hales–Jewett Explorer v2.0](https://ysmouhib.github.io/hales-jewett-explorer/) · Source: [`ysmouhib/hales-jewett-explorer`](https://github.com/ysmouhib/hales-jewett-explorer).

---

## Table of Contents

1. [One-Command Verification Quickstart](#1-one-command-verification-quickstart)
2. [Mathematical Definitions & Core Notation](#2-mathematical-definitions--core-notation)
3. [Summary of Verified Results (`v2.0.0`)](#3-summary-of-verified-results-v200)
4. [Visual Guide to the Six Core Methods](#4-visual-guide-to-the-six-core-methods)
5. [How Researchers Can Build on This Repository (Step-by-Step)](#5-how-researchers-can-build-on-this-repository-step-by-step)
6. [Certificate File Schemas (JSON & CNF Formats)](#6-certificate-file-schemas-json--cnf-formats)
7. [Lean 4.35.0 Formal Proof Library (`lean/HJBounds/`)](#7-lean-4350-formal-proof-library-leanhjbounds)
8. [Complete Repository Directory Map](#8-complete-repository-directory-map)

---

## 1. One-Command Verification Quickstart

### A. Verify All 49 Certificates + Lean 4.35.0 Formal Kernel (`~20 seconds`)
Requires Python 3.10+ (with `numpy` for the upper-bound matrix auditors) and optionally Lean `v4.35.0` ([`elan`](https://github.com/leanprover/elan)):

```bash
pip install numpy

# Runs Lean 4 build + axiom audit (or pass --skip-lean if Lean is not installed)
# and verifies all frame upper bounds, 16 m-fold zippers, 4 polychromatic blocks,
# 10 decoupled blow-ups, 36 Rabung primes, 13 simplex/one-weight witnesses, 5 vdW certs,
# sharpened Weil recursion, Fourier-L1 optimality, G([t]^n) triangles, S4xZ2, and PHJ:
python3 code/verify_all.py --skip-upper

# Exact brute-force verification on all 4^6 = 4,096 words of [4]^6 of the
# two Simplex-Reweighted Lavrov identities for a non-symmetric coloring:
python3 code/verify_simplex_identities_4_6.py
```

### B. Run the Zero-Shared-Code Full-Dense Gershgorin Auditors for `HJ(4, 2) ≤ 276`, `340`, and `6,931`
Each auditor is a standalone pure-NumPy script that imports **nothing** from any solver, reconstructs full dense `N × N` Cholesky matrices `L · Lᵀ` on every 1D slice `m ∈ [1, n]`, bounds the exact `ℓ_∞` Gershgorin residual `ε_m = ‖L · Lᵀ - A^(m)‖_∞`, computes exact pooled finite-simplex Total Variation over every point of `T_{n-k}⁽⁴⁾`, and verifies `LHS_lower > RHS_upper`:

```bash
# 1. Audit the flagship HJ(4, 2) <= 276 nonparametric S4-orbit certificate (~25s):
python3 code/independent_audit_simplex_hj42.py certificates/hj42_upper/CERT_HJ42_NONPARAM_n276.json

# 2. Audit the compact 18 KB pure-JSON HJ(4, 2) <= 340 Chevalley-10 certificate (~60s):
python3 code/independent_audit_simplex_hj42.py certificates/hj42_upper/CERT_HJ42_CHEV10_n340.json

# 3. Audit the Multinomial SOS-Quartic HJ(4, 2) <= 6,931 certificate (110-digit Decimal moments, ~95s):
python3 code/independent_audit_hj42.py certificates/hj42_upper/CERT_HJ42_FINAL_BEST_n6931.json
```

### C. Backward-Compatible `arXiv:2611.22205` Verifier (Pure Python Stdlib Only)
```bash
python3 src/verify_all.py
```

---

## 2. Mathematical Definitions & Core Notation

To make this repository easy to navigate and extend, every script, Lean 4 file, and JSON certificate uses a single consistent notation:

* **Hypercube & Combinatorial Lines:** For alphabet size `t ≥ 2` and dimension `n ≥ 1`, the hypercube is `[t]ⁿ = {1, …, t}ⁿ`. A **root word** (wildcard word) `τ ∈ ([t] ∪ {*})ⁿ \ [t]ⁿ` has a non-empty **active wildcard set** `I(τ) = {i ∈ [n] : τᵢ = *}` of **scale** `k = |I(τ)| ≥ 1`. Substituting `a ∈ {1, …, t}` into every `*` simultaneously yields the **combinatorial line** `L_τ = {τ(1), τ(2), …, τ(t)} ⊂ [t]ⁿ`.
* **Hales–Jewett Number `HJ(t, r)`:** The smallest dimension `n` such that every `r`-coloring `c : [t]ⁿ → [r]` contains a monochromatic combinatorial line `L_τ`.
* **Type Simplex `Tₙ⁽ᵗ⁾` & Corners `C_{k,v}`:** Under coordinate permutation symmetry (`Sₙ`), a word `x ∈ [t]ⁿ` projects to its letter-count tuple (**type**) `type(x) = (a₁, …, aₜ)` in the discrete `(t-1)`-simplex:
  $$T_n^{(t)} = \left\{ (a_1, \dots, a_t) \in \mathbb{Z}_{\ge 0}^t : a_1 + \dots + a_t = n \right\}, \qquad \left|T_n^{(t)}\right| = \binom{n+t-1}{t-1}.$$
  A combinatorial line `L_τ` of scale `k = |I(τ)|` and passive letter counts `v ∈ T_{n-k}⁽ᵗ⁾` projects to an **upward corner** `C_{k,v} = {v + k e₁, …, v + k eₜ} ⊂ Tₙ⁽ᵗ⁾`. Avoiding monochromatic lines under a coordinate-symmetric coloring `c = c̄ ∘ type` is **100% equivalent** to avoiding monochromatic corners on `Tₙ⁽ᵗ⁾` (defining the symmetric threshold `HJ_sym(t, r)`).
* **One-Weight Colorings `HJ_ow(t, r)` & Radix Equivalence:** A coloring is **one-weight** with weight vector `ω = (ω₁, …, ωₜ) ∈ ℤᵗ` and 1D palette `f : ℤ → [r]` if `c(x) = f(⟨ω, type(x)⟩)`. On `Tₙ⁽ᵗ⁾`, every corner `C_{k,v}` maps to a 1D affine **homothet** `b + k · S_ω` where `b = ⟨ω, v⟩` and `S_ω = {ω₁, …, ωₜ}`. Choosing base `B = n + 1` and radix weights `ω^rad = (0, 1, B, B², …, B^(t-2))` makes `a ↦ ⟨ω^rad, a⟩` injective on `Tₙ⁽ᵗ⁾`, proving **`HJ_ow(t, r) = HJ_sym(t, r)`** (formalized in [`lean/HJBounds/RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean)).
* **Bracket Ceiling `κ_ow(t, r)`:** The largest scale threshold `K` such that a single one-weight coloring avoids monochromatic lines of all scales `1 ≤ k ≤ K` in **every dimension `n` simultaneously** (`HJ_ow^[K](t, r) = ∞`). Every periodic one-weight coloring of period `M` avoiding all non-diagonal homothets `b + k · S_ω mod M` (`M ∤ k`) certifies both **`HJ_ow(t, r) ≥ M + 1`** (by splitting the single scale-`M` main diagonal at `b = 0`) and **`κ_ow(t, r) ≥ M - 1`**.

---

## 3. Summary of Verified Results (`v2.0.0`)

| Quantity / Problem | Previous Best | **Verified Bound (`v2.0.0`)** | Certificate / Script / Lean 4 Proof |
| :--- | :--- | :--- | :--- |
| **`HJ(4, 2)` Upper Bound** | `≤ 10¹¹` (Lavrov 2016) | **`≤ 276`** (`3.62 × 10⁸×` drop via Simplex 3D Gaussian collapse)<br>**`≤ 340`** (18 KB pure-JSON Chevalley-10 certificate)<br>**`≤ 6,931`** (Multinomial SOS-Quartic certificate)<br>**`≤ 90,000`** (closed-form zero-LP Gaussian kernel) | [`CERT_HJ42_NONPARAM_n276.json`](certificates/hj42_upper/CERT_HJ42_NONPARAM_n276.json)<br>[`CERT_HJ42_CHEV10_n340.json`](certificates/hj42_upper/CERT_HJ42_CHEV10_n340.json)<br>[`CERT_HJ42_FINAL_BEST_n6931.json`](certificates/hj42_upper/CERT_HJ42_FINAL_BEST_n6931.json)<br>[`SimplexReweight.lean`](lean/HJBounds/SimplexReweight.lean), [`SpectralBridge.lean`](lean/HJBounds/SpectralBridge.lean) |
| **`HJ(3, 3)` Upper Bound** | `≤ 3³⁶ + 732 ≈ 1.50 × 10¹⁷` (Conlon 2022) | **`≤ 571`** (`2.63 × 10¹⁴×` drop; exact global min via blocks `[446, 85, 40]` under Frame & Sunflower Diagonal Witnesses) | [`frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json)<br>[`HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean) (`hj33_level_bound`, `diagActive_disjoint`) |
| **`HJ(3, 4..6)` & General `HJ(3, r)`** | Double-exponential (Conlon 2022) | **`HJ(3, 4) ≤ 21,985,372`**<br>**`HJ(3, 5) ≤ 3.2402 × 10¹⁸`**<br>**`HJ(3, 6) ≤ 2.5786 × 10⁴³`**<br>Asymptotic base `(HJ(3, r))^(2^-r) ≤ r - 1 - 1/r + O(r⁻²)` | [`frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json)<br>[`HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean) (`hj34..hj36_level_bound`) |
| **Subgroup `m`-Fold Cyclic Zippers (`m ∣ r`)** | Rabung / vdW transfers | **`HJ(4, 5) ≥ 1,556`** (`m=5, p=311`)<br>**`HJ(4, 6) ≥ 3,838`** (`m=3, p=1,279`)<br>**`HJ_ow(5, 5) ≥ 15,512`** (`m=1`) & **`11,906`** (`m=5`)<br>**`HJ_ow(5, 6) ≥ 39,015`** (`m=2, p=19,507`) | 16 certificates in [`mfold_zipper_certificates.json`](certificates/algebraic/mfold_zipper_certificates.json)<br>[`RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean) (`crt_lift_mod_m`) |
| **Decoupled Simplex Blow-Ups (`π_q`)** | `HJ_sum` / Rabung | **10 World Records:**<br>`HJ(5, 5) ≥ 37,090` · `HJ(5, 6) ≥ 107,236`<br>`HJ(6, 4) ≥ 253,512` · `HJ(6, 5) ≥ 1,267,560` · `HJ(6, 6) ≥ 3,295,656`<br>`HJ(7, 4) ≥ 1,853,682` · `HJ(7, 5) ≥ 12,975,774` · `HJ(7, 6) ≥ 68,586,234`<br>`HJ(8, 4) ≥ 16,012,002` · **`HJ(8, 6) ≥ 1,745,308,218`** | [`polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json)<br>[`RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean) (`simplex_quotient_step`) |
| **Generalized Rabung (`4 ≤ t ≤ 18`)** | Pouly / Berlekamp / vdW | **36 certificates** including `HJ(4, 3) ≥ 164`, `HJ(4, 4) ≥ 762`, `HJ(5, 2) ≥ 84`, `HJ(5, 4) ≥ 7,418`, `HJ(6, 2) ≥ 504`, `HJ(6, 3) ≥ 6,248`, `HJ(7, 3) ≥ 22,622`, `HJ(8, 3) ≥ 72,020`, up to **`HJ(18, 2) ≥ 8,525,262`** | [`certificates/algebraic/algebraic.json`](certificates/algebraic/algebraic.json) |
| **Simplex & Equivariant SAT Frontiers** | Open at `n = 14, 22` | **`HJ_{C₄-flip}(4, 2) = 14`** (exact; 64-cube UNSAT on `T₁₄⁽⁴⁾`)<br>**`HJ_{V₄-flip}(4, 2) = 12`** (exact)<br>One-weight `D ≤ 13` (`142/142` UNSAT at `n = 14`); `t22rot` UNSAT<br>`C₃`-rotation witnesses: **`HJ(3, 4..7) ≥ 54, 86, 120, 174`** | [`T14_C4flip_64cubes_unsat.json`](certificates/sat_unsat/T14_C4flip_64cubes_unsat.json)<br>[`certificates/simplex/`](certificates/simplex/)<br>[`Witnesses.lean`](lean/HJBounds/Witnesses.lean), [`EquivariantAlgebra.lean`](lean/HJBounds/EquivariantAlgebra.lean) |
| **Sharpened Weil & Fourier-`L¹` Ceiling** | `Ω(rᵗ / t)` (CFS 2026 vdW transfer) | `HJ_ow(t, r) ≥ (1 - o(1)) (log₂ r / (2(r-1))) (t - 1) r^(t-1)`<br>For `r = 2`: **`(1 - o(1)) (t - 1) 2^(t-2)`** (beats vdW transfer by `(t-1)/2`)<br>Sharp detector ceiling: **`SNR(P) ≤ 1 / ((M - 2) 2^(M - 1) + 1)`** (`∀ M, r ≥ 2`) | [`code/verify_all.py`](code/verify_all.py) (Section `[9/11]`) |
| **Van der Waerden, GR, PHJ & `G([t]ⁿ)`** | Literature baselines / Question 7.35 | **`W(3; 8) > 522`**, **`W(3; 11) > 1,193`**, **`W(3; 17) > 3,620`**<br>**`GR_ow(t, m, 0, r) ≥ m · m₀ p + 1`**<br>**`PHJ(1, 2; 2) = 3`** (exact), **`PHJ(2, 2; 2..4) ≥ 14, 42, 98`**, **`PHJ(2, 3; 3) ≥ 74`**<br>Non-pencil cliques in `G([t]ⁿ)` have size `3`; word-pencils `= K_{≥4}` (`∀ n ≥ 4`) | [`certificates/vdw/`](certificates/vdw/), [`phj_certificates.json`](certificates/phj/phj_certificates.json)<br>[`RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean) (`gr_divisible_scales_tight`, `pencil_size_ge_4_all`) |

For the complete multi-page tables across all parameter pairs, see [`docs/RESULTS_AND_TABLES.md`](docs/RESULTS_AND_TABLES.md).

---

## 4. Visual Guide to the Six Core Methods

### Method 1: Type Simplex Reduction & Base-`(n+1)` Radix Equivalence
<p align="center">
  <img src="illustrations/01_type_simplex_and_radix.svg" width="920" alt="Type Simplex T_n^(t) and Base-(n+1) Radix Equivalence">
</p>

### Method 2: Simplex-Reweighted 3D Gaussian Orthogonal Collapse (`HJ(4, 2) ≤ 276`)
<p align="center">
  <img src="illustrations/02_simplex_reweighted_hj42_276.svg" width="920" alt="Simplex-Reweighted 3D Gaussian Collapse: HJ(4, 2) <= 276">
</p>

### Method 3: Frame Valid-Pair Disjointness & Sunflower Diagonal Witnesses (`HJ(3, 3) ≤ 571`)
<p align="center">
  <img src="illustrations/03_frame_and_sunflower_hj33_571.svg" width="920" alt="Frame Disjointness and Sunflower Diagonal Witnesses: HJ(3, 3) <= 571">
</p>

### Method 4: Subgroup `m`-Fold Cyclic Zippers (`m | r`) & Central-Symmetry Folding
<p align="center">
  <img src="illustrations/04_subgroup_mfold_cyclic_zipper.svg" width="920" alt="Subgroup m-Fold Cyclic Zippers and Central-Symmetry Folding">
</p>

### Method 5: Decoupled Simplex Polychromatic Blow-Ups (`π_q : Tₙ⁽ᵗ⁾ → T_{⌊n/q⌋}⁽ᵗ⁾`)
<p align="center">
  <img src="illustrations/05_decoupled_simplex_blowup.svg" width="920" alt="Decoupled Simplex Polychromatic Blow-Up up to HJ(8, 6) >= 1,745,308,218">
</p>

### Method 6: Intrinsic 4-Clique-Coherence on Unlabeled `G([t]ⁿ)` (Question 7.35)
<p align="center">
  <img src="illustrations/06_line_graph_cliques_q735.svg" width="920" alt="Intrinsic 4-Clique-Coherence on Unlabeled G([t]^n)">
</p>

Detailed algorithmic specifications and complexity analyses for all 12 methods are documented in [`docs/METHODS_AND_ALGORITHMS.md`](docs/METHODS_AND_ALGORITHMS.md).

---

## 5. How Researchers Can Build on This Repository (Step-by-Step)

Whether you want to hunt for larger lower-bound primes, push `HJ(4, 2)` or `HJ(3, 3)` upper bounds further, attack the open SAT instances on `T₁₄⁽⁴⁾` and `T₂₂⁽³⁾`, or formalize new Ramsey theorems in Lean 4, here are the exact entrypoints:

### Workflow A: Search for New Algebraic Lower Bounds (Rabung, `m`-Fold Zippers & Polychromatic Blocks)

1. **Exhaustive C++ Bitset-Prefix Scanner for Generalized Rabung (`m = 1`):**
   Compile [`code/algebraic_search/rabsearch_exhaustive.cpp`](code/algebraic_search/rabsearch_exhaustive.cpp) (or `src/rabsearch_exhaustive.cpp`) and scan any prime `p ≡ 1 (mod r)`:
   ```bash
   g++ -O3 -std=c++17 code/algebraic_search/rabsearch_exhaustive.cpp -o rabsearch_exhaustive
   ./rabsearch_exhaustive 34033 6 /tmp/reproduced_5_6.json
   ```
2. **Fast Vectorized NumPy Scanner for Subgroup `m`-Fold Cyclic Zippers (`m | r`):**
   Use [`code/algebraic_search/exhaust_mfold_numpy.py`](code/algebraic_search/exhaust_mfold_numpy.py) (or [`exhaust_4_6.py`](code/algebraic_search/exhaust_4_6.py)) to scan centrally symmetric 4-tuples `S = {0, 1, a, 1-a}` and 5-tuples `S = {0, 1, a, 1-a, (p+1)/2}` across all divisors `m | r` using 64-bit active-constraint failure masks:
   ```bash
   python3 code/algebraic_search/exhaust_mfold_numpy.py
   ```
3. **Central-Symmetry 5-Tuple & Polychromatic Block Scanners:**
   Use [`code/algebraic_search/t5_progressive_central.py`](code/algebraic_search/t5_progressive_central.py) and [`code/algebraic_search/t5_sym4core_scanner.py`](code/algebraic_search/t5_sym4core_scanner.py) to search for higher-degree power-residue polychromatic blocks (`h = 3, 4, 5`) that feed directly into the Decoupled Simplex Blow-Up recursion `HJ_ow(t, r) ≥ q · HJ_ow(t, r - ⌈r/h⌉)`.

### Workflow B: Search for New Simplex (`Tₙ⁽³⁾`, `Tₙ⁽⁴⁾`), One-Weight, and Van der Waerden Certificates

1. **Compile the C++ Incremental Tabu / Breakout-Weight Engines:**
   ```bash
   sh src/build.sh
   ```
   This builds four high-speed C++17 binaries under `build/`:
   * **`simplex_warm_weighted`** ([`code/phj_and_vdw/simplex_warm_weighted.cpp`](code/phj_and_vdw/simplex_warm_weighted.cpp)) — Incremental corner-tabu search on `Tₙ⁽³⁾` with directional warm-starting from an `(n-1)`-simplex certificate:
     ```bash
     ./build/simplex_warm_weighted 50 60 1 /tmp/T50_new.json certificates/simplex/HJ34_T49_warm_start.json 1
     ```
   * **`simplex3_rot`** ([`code/phj_and_vdw/simplex3_rot.cpp`](code/phj_and_vdw/simplex3_rot.cpp)) — `C₃`-rotation-equivariant breakout-tabu search on `Tₙ⁽³⁾` enforcing `c̄(a₂, a₃, a₁) = π(c̄(a₁, a₂, a₃))` (used to discover `HJ(3, 4) ≥ 54`, `HJ(3, 5) ≥ 86`, `HJ(3, 6) ≥ 120`, and `HJ(3, 7) ≥ 174`).
   * **`vdw_tabu`** ([`code/phj_and_vdw/vdw_tabu.cpp`](code/phj_and_vdw/vdw_tabu.cpp)) — Whole-coloring endpoint-extension tabu repair for 3-term arithmetic progressions `W(3; r)` (used to discover `W(3; 8) > 522`, `W(3; 11) > 1,193`, `W(3; 17) > 3,620`):
     ```bash
     ./build/vdw_tabu 523 8 60 1 /tmp/W83_N523.json certificates/vdw/W_8_3_N522.json
     ```
2. **Exact CDCL SAT Encoders (`CryptoMiniSat` / `CaDiCaL`):**
   * [`code/phj_and_vdw/simplex_cms.py`](code/phj_and_vdw/simplex_cms.py) — Full simplex CNF & Hamming-ball neighborhood repair (`--warm W --radius D`).
   * [`code/algebraic_search/oneweight_cms.py`](code/algebraic_search/oneweight_cms.py) — Exact 1D realized-level homothet SAT solver for one-weight colorings `--omega w₁,w₂,…,wₜ`.
   * [`code/phj_and_vdw/phj_cycscan.py`](code/phj_and_vdw/phj_cycscan.py) & [`phj_plus1.py`](code/phj_and_vdw/phj_plus1.py) — Cyclic `d`-th power subgroup and interval scanners for Polynomial Hales–Jewett numbers `PHJ(q, d; r)`.

### Workflow C: Push Upper Bounds Further (`HJ(4, 2)` Simplex Collapse & `HJ(3, r)` Frames/Sunflowers)

1. **Simplex-Reweighted `HJ(4, 2)` Upper-Bound Solvers ([`code/upper_hj42/`](code/upper_hj42/)):**
   * [`solve_simplex_gauss_hj42.py`](code/upper_hj42/solve_simplex_gauss_hj42.py) — Baseline 3D Simplex Gaussian & deconvolved-width solver (`n = 420 → 380`).
   * [`solve_simplex_chev10_hj42.py`](code/upper_hj42/solve_simplex_chev10_hj42.py) — 10-parameter `S₄`-invariant Chevalley power-sum + boundary-wall exponential family solver (`n = 340` pure-JSON certificate).
   * [`solve_simplex_nonparam_hj42.py`](code/upper_hj42/solve_simplex_nonparam_hj42.py) & [`polish_simplex_nonparam_hj42.py`](code/upper_hj42/polish_simplex_nonparam_hj42.py) — Joint Pooled Richardson–Lucy EM + Backtracking Exact-TV Mirror Descent over free `S₄`-symmetric orbit distributions `g_a` (`n = 276`).
   * **Audit Any New Upper-Bound Certificate:** Pass your generated JSON certificate to [`code/independent_audit_simplex_hj42.py`](code/independent_audit_simplex_hj42.py):
     ```bash
     python3 code/independent_audit_simplex_hj42.py path/to/your_new_cert.json
     ```
2. **Frame Valid-Pair & Part II Sunflower Diagonal-Witness Optimizers for `HJ(3, r)` ([`code/upper_hj3r/`](code/upper_hj3r/)):**
   * [`code/upper_hj3r/bound.py`](code/upper_hj3r/bound.py) & [`upper_bounds_hj33_hj42.py`](code/upper_hj3r/upper_bounds_hj33_hj42.py) — Exact arbitrary-precision coordinate optimizer for the valid-pair frame recursion `(E_k, s_k)`.
   * [`code/upper_hj3r/part2_opt_sizes.py`](code/upper_hj3r/part2_opt_sizes.py) & [`part2_patterns.py`](code/upper_hj3r/part2_patterns.py) — Part II Sunflower Diagonal-Witness optimizer and sorted-labels adversary enumerator (`w_Gt`, `w_AB`, `15 × 15` pattern matrices).

### Workflow D: Attack the Open SAT Frontiers (`T₁₄⁽⁴⁾`, `T₂₂⁽³⁾`, and `C2d_inv`)

All 12 prioritized open problems and concrete computational attack plans are detailed in [`docs/OPEN_PROBLEMS_AND_DIRECTIONS.md`](docs/OPEN_PROBLEMS_AND_DIRECTIONS.md). The three most immediate SAT targets are ready to run in [`code/sat_equivariant/`](code/sat_equivariant/):

1. **Close the Solitary Open `S₄ × ℤ₂` Subgroup Action `C2d_inv` on `T₁₄⁽⁴⁾` (344 orbits, 916 corner clauses):**
   Use [`code/sat_equivariant/equivariant_atlas.py`](code/sat_equivariant/equivariant_atlas.py) to export the exact 344-variable orbit-quotient CNF for `H = ⟨(12)(34)⟩` (trivial character) and partition it into lookahead cubes following [`code/sat_equivariant/cube_T14_C4flip.py`](code/sat_equivariant/cube_T14_C4flip.py).
2. **Attack Unrestricted `T₁₄⁽⁴⁾` (680 cells, 2,380 corners) & `T₂₂⁽³⁾` (276 cells, 2,024 corners):**
   Standalone solver-independent DIMACS CNF files [`certificates/sat_unsat/t14c4_independent.cnf`](certificates/sat_unsat/t14c4_independent.cnf) and [`certificates/sat_unsat/t22rot_independent.cnf`](certificates/sat_unsat/t22rot_independent.cnf) and DRUP verification drivers ([`prove_t14c4_drup.py`](code/sat_equivariant/prove_t14c4_drup.py), [`prove_t22rot_drup.py`](code/sat_equivariant/prove_t22rot_drup.py)) are provided as templates.

---

## 6. Certificate File Schemas (JSON & CNF Formats)

Every certificate in [`certificates/`](certificates/) is human-readable JSON (or standard DIMACS `.cnf` / `.log`) and indexed by SHA-256 in [`certificates/manifest.json`](certificates/manifest.json):

| Certificate Category | Location | Schema Fields & Meaning |
| :--- | :--- | :--- |
| **Simplex-Reweighted `HJ(4, 2)` Upper Bounds** | [`certificates/hj42_upper/`](certificates/hj42_upper/) | `method` (`"simplex_gaussian_chevalley10_exact_tv"` or `"simplex_gaussian_nonparam_exact_tv"`), `n` (certified dimension `276` or `340`), `sig` (3D Gaussian width `σ`), `K_R` (step cutoff), `active` (list of `[tuple_a, weight_c, theta_or_g]`), `t_vec` (`t_k ≥ (Pc)_k`), `coarse_ms`, `coarse_ws` (slice SDP Halo weights). |
| **Multinomial SOS `HJ(4, 2)` Upper Bounds** | [`certificates/hj42_upper/`](certificates/hj42_upper/) | `certified_n` (`6931`), `K_tup`, `K_R`, `active` (`[[a1,a2,a3,a4], weight]`), `t_vec`, `sos_specs` (exact rational `(r, v, w)` for `Q0, Q1`), `coarse_ms`, `coarse_ws`. |
| **Frame `HJ(3, r)` Upper Bounds** | [`certificates/hj3r_upper/frame_upper_bounds.json`](certificates/hj3r_upper/frame_upper_bounds.json) | `r` (`2..6`), `blocks` (`[n_1, n_2, ..., n_r]` exact integer block partition), `upper_bound` (`∑ n_i`), `E_final`, `s_final`. |
| **Subgroup `m`-Fold Cyclic Zippers** | [`certificates/algebraic/mfold_zipper_certificates.json`](certificates/algebraic/mfold_zipper_certificates.json) | `t`, `r`, `m` (`m ∣ r`), `p` (prime `p ≡ 1 mod r`), `g` (primitive root), `S` (`t` residues in `𝔽_p`), `epsilon` (`t` slopes in `ℤ_m`), `crt_weights` (`w̃_a ∈ ℤ_{mp}`), `HJ_lower_bound` (`mp + 1`), `kappa_ow_lower_bound` (`mp - 1`). |
| **Polychromatic Blocks & Blow-Ups** | [`certificates/algebraic/polychromatic_blocks_and_blowups.json`](certificates/algebraic/polychromatic_blocks_and_blowups.json) | `polychromatic_blocks`: `(t, h, q, g, S)` hitting all `h` power-residue classes on every shift; `blowup_records`: `(t, r, h, q, s_base_colours, base_HJ, HJ_lower_bound)`. |
| **Generalized Rabung (`m = 1`)** | [`certificates/algebraic/algebraic.json`](certificates/algebraic/algebraic.json) | `t`, `r`, `p`, `g`, `S` (mixed-parity `t`-subset of `𝔽_p`), `HJ` (`p + 1`), `kappa_ow` (`p - 1`), `palette_sha256`. |
| **3-Letter Simplex Colorings `Tₙ⁽³⁾`** | [`certificates/simplex/HJ3*.json`](certificates/simplex/) | `t` (`3`), `r`, `n`, `rows` (list of `n + 1` strings where `rows[a][b]` is the color in `0..r-1` of `(a, b, n-a-b)`), `sha256_rows`. |
| **4-Letter Simplex & One-Weight Witnesses** | [`certificates/simplex/CERT_t13*.json`](certificates/simplex/), [`WCERT_*.json`](certificates/simplex/) | `cells` (list of `(a₁,a₂,a₃,a₄) ∈ T₁₃⁽⁴⁾`), `colours` (`0/1` assignment); or `omega` (`[0, 1, 5, 6]` / `[0, 2, 3, 5]`) and `palette` (`level → colour`). |
| **Van der Waerden & Polynomial HJ** | [`certificates/vdw/`](certificates/vdw/), [`certificates/phj/`](certificates/phj/) | `vdw`: `(r, k=3, N, coloring, sha256_coloring)`; `phj`: `cyclic` (`P, d, r, S, f, empty`), `interval` (`S, d, r, g`), and `exact` (`upper_odd_cycle` 7-cycle for `PHJ(1,2;2) = 3`). |

---

## 7. Lean 4.35.0 Formal Proof Library (`lean/HJBounds/`)

The formal proof library in [`lean/`](lean/) is built on **pure core Lean 4.35.0** (`zero Mathlib dependency`, `zero sorry`) and is divided into a **Tier 1 Pure-Kernel Core** ([`lean/HJBounds.lean`](lean/HJBounds.lean), which never invokes `native_decide`) and an optional **Tier 2 Executable Algebraic Verifier** ([`lean/HJBounds/AlgebraicCertificates.lean`](lean/HJBounds/AlgebraicCertificates.lean)).

| Lean 4 Module | Key Formalized Theorems | What It Proves |
| :--- | :--- | :--- |
| [`HJBounds/Basic.lean`](lean/HJBounds/Basic.lean) | `lavrov_exact_identity`, `line_free_pair_identity`, `simplex_lift`, `oneWeight_lift` | Combinatorial lines, exact 4-point line identity `6q(ℓ) = 2 + 1_odd + 4·1_mono`, and lifts from `Tₙ⁽ᵗ⁾` and 1D homothets to `[t]ⁿ`. |
| [`HJBounds/LavrovParity.lean`](lean/HJBounds/LavrovParity.lean) | `card_perm4`, `lavrovDegree_even`, `lavrov_not_all_15_odd`, `lavrov_at_most_14_odd` | Complete kernel proof across all 24 permutations `π ∈ S₄` that every point of `[4]⁴` has even degree `{0, 2, 4}` in Lavrov's 15-line star, forcing `≤ 14/15` odd lines. |
| [`HJBounds/SimplexReweight.lean`](lean/HJBounds/SimplexReweight.lean) | `simplex4_orthogonal_decomp`, `tv_bounded_range`, `chain_spin_pair_eq`, `simplex_reweight_master_bridge` | Exact 3D simplex orthogonal decomposition `(4u₀-M)² + … = 8(u₀-u₁)² + 8(u₂-u₃)² + 4(2(u₀+u₁)-M)²`, finite-simplex `1/6` TV transfer, maximal-chain spin identity, and contradiction bridge for `HJ(4, 2) ≤ 276`. |
| [`HJBounds/SOSQuartic.lean`](lean/HJBounds/SOSQuartic.lean) | `q0_nonneg`, `q0_ge_neg`, `q1_nonneg`, `q1_ge_neg` | Exact integer homogenized Sum-of-Squares proofs of both rational quartic Total Variation envelopes `Q₀` and `Q₁`. |
| [`HJBounds/SpectralBridge.lean`](lean/HJBounds/SpectralBridge.lean) | `gershgorin_quad_bound`, `gram_quad_nonneg`, `cholesky_gershgorin_psd`, `chain_pair_lower_bound`, `hj42_contradiction_bridge` | Formal proof that an approximate Cholesky factor `L` plus `ℓ_∞` Gershgorin residual `ε_m = ‖L·Lᵀ - A^(m)‖_∞` certifies `(Λ_m + ε_m)I + H^(m) ⪰ 0`. |
| [`HJBounds/HJ3rRecursion.lean`](lean/HJBounds/HJ3rRecursion.lean) | `top_block_pigeonhole`, `hj32..hj36_level_bound`, `diagLineEval_at_one`, `diagLineEval_at_two`, `diagActive_disjoint` | Pure-kernel `decide` verification of `HJ(3, 3) ≤ 571` (`[446, 85, 40]`), `HJ(3, 4) ≤ 21,985,372`, `HJ(3, 5) ≤ 3.2402 × 10¹⁸`, `HJ(3, 6) ≤ 2.5786 × 10⁴³`, and Part II Diagonal Chain Witness active-interval disjointness. |
| [`HJBounds/EquivariantAlgebra.lean`](lean/HJBounds/EquivariantAlgebra.lean) | `no_transposition_flip`, `no_double_transposition_flip_even`, `t14_no_C2d_flip` | Algebraic fixed-cell parity obstructions eliminating transposition-flip and even-`n` double-transposition-flip (`V₄-flip`, `C₂ᵈ-flip`) colorings on `Tₙ⁽⁴⁾`. |
| [`HJBounds/Witnesses.lean`](lean/HJBounds/Witnesses.lean) | `hj42_ge_14_oneweight`, `hj42_c4flip_ge_14`, `checkT13C4Equiv_true`, `hj33_sym_ge_22` | GMP-bitpacked pure-kernel `decide` verification of `HJ_ow(4, 2) ≥ 14`, `HJ_{C₄-flip}(4, 2) ≥ 14` (all 560 cells and 1,820 corners of `T₁₃⁽⁴⁾`), and `HJ_sym(3, 3) ≥ 22` (all 253 cells and 1,771 corners of `T₂₁⁽³⁾`). |
| [`HJBounds/RadixAndBlowUp.lean`](lean/HJBounds/RadixAndBlowUp.lean) | `radix_encoding_injective`, `simplex_quotient_step`, `blowup_scale_multiple_level_invariant`, `crt_lift_mod_p`, `crt_lift_mod_m`, `crt_lift_lt_mp`, `gr_divisible_scales_tight`, `pencil_size_ge_4_all` | Base-`B` radix injectivity, Simplex Quotient Projection Lemma (`π_q`), CRT congruences for `m`-fold cyclic zippers, Graham–Rothschild linear-in-`m` scale pigeonhole, and unconditional `|P(x)| ≥ 4 > 3` for all `t ≥ 2, n ≥ 4` on `G([t]ⁿ)`. |

See [`lean/README.md`](lean/README.md) for instructions on auditing axioms with `#print axioms`.

---

## 8. Complete Repository Directory Map

```text
hj-vdw-reproducibility/
├── README.md                           # This guide
├── LICENSE                             # MIT License
├── CITATION.cff                        # GitHub citation metadata (v2.0.0)
├── .zenodo.json                        # Automated Zenodo release metadata
├── requirements.txt                    # Python dependencies (numpy for upper-bound matrix auditors)
├── REFERENCES.md                       # Software and bibliographic references
├── .github/workflows/verify.yml        # Automated CI running Lean 4.35.0 + all 49 certificate checks
├── lean/                               # Pure-kernel Lean 4.35.0 formal proof package (zero Mathlib)
│   ├── lean-toolchain                  # leanprover/lean4:v4.35.0
│   ├── lakefile.toml                   # Lake build configuration
│   ├── README.md                       # Formal architecture & axiom audit guide
│   ├── HJBounds.lean                   # Tier 1 pure-kernel root (9 modules, zero sorry, zero native_decide)
│   └── HJBounds/                       # Basic, LavrovParity, SimplexReweight, SOSQuartic, SpectralBridge,
│                                       # HJ3rRecursion, EquivariantAlgebra, Witnesses, RadixAndBlowUp, AlgebraicCertificates
├── certificates/                       # All 49 machine-verified certificates (indexed in manifest.json)
│   ├── manifest.json                   # SHA-256 checksums and exact byte sizes of all 49 files
│   ├── algebraic.json                  # Backward-compatible 36 Generalized Rabung certificates
│   ├── hj42_upper/                     # Simplex-Reweighted (276, 340, 380, 420) & Multinomial (6,931..20,500) certs
│   ├── hj3r_upper/                     # Exact frame & diagonal-witness block decompositions (r = 2..6)
│   ├── algebraic/                      # 36 Rabung, 16 m-fold zippers, 4 polychromatic blocks, 10 blow-ups
│   ├── simplex/                        # 13 SAT simplex & one-weight witnesses (T_13^(4)..T_173^(3))
│   ├── sat_unsat/                      # Independent CNFs, 64-cube UNSAT JSON, S4xZ2 atlas & D<=13 scan logs
│   ├── phj/                            # Polynomial Hales–Jewett cyclic, interval, and exact odd-7-cycle certs
│   └── vdw/                            # Whole-coloring tabu Van der Waerden certificates (W(3;8,11,17))
├── code/                               # Verification suites, pure-NumPy auditors, and search algorithms
│   ├── verify_all.py                   # Master 11-part end-to-end verification suite
│   ├── independent_audit_simplex_hj42.py # Zero-shared-code pure-NumPy auditor for HJ(4,2) <= 276 & 340
│   ├── independent_audit_hj42.py       # Zero-shared-code pure-NumPy/110-digit Decimal auditor for HJ(4,2) <= 6,931
│   ├── verify_simplex_identities_4_6.py # Exact brute-force checker of Simplex-Reweighted Identities 1 & 2 on [4]^6
│   ├── upper_hj42/                     # Simplex-Reweighted & Multinomial LP/SDP solvers and MaxSAT scripts
│   ├── upper_hj3r/                     # Frame & Part II Sunflower diagonal-witness optimizers and sharpness testers
│   ├── algebraic_search/               # C++ & Python Rabung, m-fold zipper, and polychromatic block scanners
│   ├── sat_equivariant/                # Independent CNF encoders, DRUP drivers, 64-cube C4-flip, S4xZ2 atlas, wscan
│   └── phj_and_vdw/                    # C++ simplex/vdW tabu engines, CryptoMiniSat encoders, and PHJ scanners
├── src/                                # Backward-compatible arXiv:2611.22205 entrypoints (verify_all.py, build.sh, C++)
├── docs/                               # Technical documentation & open-problem roadmaps
│   ├── EXECUTIVE_BREAKTHROUGHS.md      # Concise summary of major quantitative & structural breakthroughs
│   ├── METHODS_AND_ALGORITHMS.md       # Complete specification of all 12 mathematical & computational methods
│   ├── RESULTS_AND_TABLES.md           # Consolidated master tables of all verified upper & lower bounds
│   ├── OPEN_PROBLEMS_AND_DIRECTIONS.md # 12 prioritized open problems with concrete attack plans
│   └── VERIFICATION_AND_AUDIT_PROTOCOL.md # Two-layer verification architecture & epistemic hygiene audit log
├── methods/
│   └── METHODS.md                      # Backward-compatible arXiv:2611.22205 reproduction notes
└── illustrations/                      # 7 standalone SVG conceptual and architectural diagrams
    ├── 00_architecture_overview.svg
    ├── 01_type_simplex_and_radix.svg
    ├── 02_simplex_reweighted_hj42_276.svg
    ├── 03_frame_and_sunflower_hj33_571.svg
    ├── 04_subgroup_mfold_cyclic_zipper.svg
    ├── 05_decoupled_simplex_blowup.svg
    └── 06_line_graph_cliques_q735.svg
```

---

## Citation & License

Released under the [MIT License](LICENSE). If you build upon these certificates, formal proofs, auditors, or search algorithms, please cite:

```bibtex
@misc{Mouhib2026Reproducibility,
  author       = {Younes Mouhib},
  title        = {Hales--Jewett and Van der Waerden Bounds: {Lean~4} Formal Proofs, Certificates, and Algorithms (v2.0.0)},
  year         = {2026},
  publisher    = {GitHub / Zenodo},
  doi          = {10.5281/zenodo.24297572},
  howpublished = {\url{https://github.com/ysmouhib/hj-vdw-reproducibility}},
  note         = {Companion to arXiv:2611.22205 and arXiv:2606.22155}
}
```
