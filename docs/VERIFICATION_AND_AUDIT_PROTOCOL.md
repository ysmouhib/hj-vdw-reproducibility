# Verification Architecture and Epistemic Hygiene Protocol

This monograph enforces a strict separation between **formal kernel-checked theorems**, **independently audited computer-assisted certificates**, **multi-solver SAT proofs**, and **open problems**. Every quantitative claim in the companion articles maps directly to a reproducible artifact in this repository.

---

## 1. Two-Layer Verification Architecture

### Layer A: Pure-Kernel Lean 4.35.0 Formal Proof Library (`lean/HJBounds/`)
- **Toolchain:** `leanprover/lean4:v4.35.0` (zero Mathlib dependency; builds in `< 15s` via `cd lean && lake build HJBounds`).
- **Tier 1 Policy (Default Root `HJBounds.lean`, 9 modules):**
  - **ZERO `sorry`**
  - **ZERO `native_decide`** (never trusts the Lean compiler/runtime to evaluate decision procedures)
  - **ZERO custom axioms** (audited via `#print axioms` to depend solely on standard Lean core axioms `propext`, `Quot.sound`, `Classical.choice` or zero axioms for pure `decide` theorems).
- **Tier 2 Optional Module (`HJBounds/AlgebraicCertificates.lean`):**
  - Uses `native_decide` solely for large finite-field prime loops ($p$ up to $19\,507$) across all 16 $m$-fold zipper certificates and 4 polychromatic blocks; strictly segregated from the Tier 1 pure-kernel root `HJBounds.lean`.

| Lean 4 Module | Key Theorems | Verification Tier |
| :--- | :--- | :--- |
| `HJBounds/Basic.lean` | `lavrov_exact_identity`, `simplex_lift`, `oneWeight_lift` | Tier 1 (pure kernel) |
| `HJBounds/LavrovParity.lean` | `card_perm4`, `lavrovDegree_even`, `lavrov_at_most_14_odd` (all $24$ $\pi\in S_4$) | Tier 1 (pure kernel) |
| `HJBounds/SOSQuartic.lean` | `q0_nonneg`, `q0_ge_neg`, `q1_nonneg`, `q1_ge_neg` | Tier 1 (pure kernel) |
| `HJBounds/SpectralBridge.lean` | `cholesky_gershgorin_psd`, `chain_pair_lower_bound`, `hj42_contradiction_bridge` | Tier 1 (pure kernel) |
| `HJBounds/SimplexReweight.lean` | `simplex4_orthogonal_decomp`, `tv_bounded_range`, `chain_spin_pair_eq`, `simplex_reweight_master_bridge` | Tier 1 (pure kernel) |
| `HJBounds/EquivariantAlgebra.lean` | `no_transposition_flip`, `no_double_transposition_flip_even`, `t14_no_C2d_flip` | Tier 1 (pure kernel) |
| `HJBounds/Witnesses.lean` | `hj42_ge_14_oneweight`, `hj42_c4flip_ge_14`, `checkT13C4Equiv_true`, `hj33_sym_ge_22` | Tier 1 (pure kernel `decide`) |
| `HJBounds/HJ3rRecursion.lean` | `top_block_pigeonhole`, `hj32..hj36_level_bound`, `diagLineEval_at_one`, `diagLineEval_at_two`, `diagActive_disjoint` | Tier 1 (pure kernel) |
| `HJBounds/RadixAndBlowUp.lean` | `radix_encoding_injective`, `simplex_quotient_step`, `blowup_scale_multiple_level_invariant`, `crt_lift_mod_p/m/lt_mp`, `gr_divisible_scales_tight`, `pencil_size_ge_4_all` | Tier 1 (pure kernel) |
| `HJBounds/AlgebraicCertificates.lean` | All 16 $m$-fold zippers + 4 polychromatic blocks | Tier 2 (`native_decide`, optional) |

---

### Layer B: Zero-Shared-Code Python Verification Suite (`code/verify_all.py` & `code/independent_audit_hj42.py`)
Running `python code/verify_all.py` (or `python code/verify_all.py --skip-lean` when Lean is not installed) executes 11 end-to-end checks:
1. **Lean 4 build & axiom audit** (`lake build HJBounds` + `#print axioms`).
2. **Zero-shared-code full-dense $N\times N$ Gershgorin audit of $\mathrm{HJ}(4, 2) \le 6\,931$:**
   - Imports **nothing** from any solver script; runs on pure Python stdlib + NumPy (no SciPy required!).
   - Verifies Lavrov's 15-line parity on all 24 permutations $\pi \in S_4$.
   - Verifies both SOS quartics `Q0` and `Q1` in exact `fractions.Fraction` arithmetic (`0` identity error).
   - Evaluates all 495 unique multinomial passive moment subsets in **110-digit `decimal.Decimal` arithmetic**.
   - Iterates over **every single integer** $m \in [3\,232, 3\,698]$ (all 467 integers, zero interpolation!), computes a Cholesky factor $L$, explicitly reconstructs full dense $N\times N$ matrices $LL^T$ and $A^{(m)} = \Lambda_m I + H^{(m)}$ (zero trust in LAPACK!), computes exact $\epsilon_m = \|LL^T - A^{(m)}\|_\infty$, tracks $|\sum d_i - 1|$, and confirms `STRICT MARGIN = +1.041e-7 > 0` (`1.48e9 x` above total Gershgorin pad `7.04e-17`).
3. **$\mathrm{HJ}(3, r)$ exact arbitrary-precision integer recursion ($r = 2 \dots 6$)** + exhaustive uniqueness check for $(446, 85, 40)$.
4. **All 16 Subgroup $m$-Fold Cyclic Zipper certificates** (verifying Condition ($\mathrm{Z}_{p,r}^{(m)}$) on every shift $y\in\mathbb{F}_p$ and slope $q\in\mathbb{Z}_m$, CRT lifts, and $\gcd$ condition).
5. **All 4 Polychromatic Blocks & 10 Decoupled Simplex Blow-Up records** + concrete $\pi_q$ corner-homomorphism check on $T_{11}^{(4)}$ ($q=3$).
6. **All 36 Generalized Rabung baseline certificates** (direct power-residue translate checks).
7. **All 13 Simplex & One-Weight SAT witnesses** (checking every corner/homothet + exact $C_4$-flip equivariance).
8. **All 5 Van der Waerden certificates** (checking every 3-AP).
9. **Sharpened Weil Greedy Recursion** ($t = 8, 10, 12, 14, 16, 20$) & **Corrected Fourier-$L^1$ Optimality** ($M=2..5, r=2..5$).
10. **Non-Pencil Triangle Classification & 4-Clique-Coherence on $G([t]^n)$** (exhaustive graph enumeration on $[2]^3, [2]^4, [3]^2, [3]^3, [3]^4$).
11. **$S_4 \times \mathbb{Z}_2$ fixed-cell obstructions on $T_{14}^{(4)}$ + all PHJ cyclic, interval, and exact odd-7-cycle certificates.**

---

## 2. Independent Audit Log: Errors Caught and Corrected from Prior Drafts

In accordance with strict epistemic hygiene, every claim from earlier working notes and preprints was re-derived from first principles and computationally stress-tested before inclusion in this monograph. Four substantive issues were caught and resolved:

| Prior Draft / Artifact | Discrepancy Found During Audit | Resolution in This Monograph |
| :--- | :--- | :--- |
| `HJ_New_Bounds_and_Theory.tex` (Thm 3.2, Fourier-$L^1$) | Stated $\operatorname{SNR}(P) \le ((M-1)r^M - Mr^{M-1} + 1)^{-1}$ with unique equality iff $P = c_0\mathbf{1}_\Omega$. False for $r\ge 3$ (at $M=2, r=3$, $\operatorname{SNR}(\mathbf{1}_\Omega) = 1 \neq 1/4$, and non-proportional optimal detectors exist). | Proved and verified the exact sharp theorem $\operatorname{SNR}(P) \le ((M-2)2^{M-1}+1)^{-1}$ for all $M, r \ge 2$, matching $N_M^{\mathrm{sharp}}$ identically, with exact equality characterization ($L_P(K)=\widehat{P}(0)$, unique iff $r=2$). |
| `HJ_New_Bounds_and_Theory.tex` (Thm 4.1, Euler Zigzag) | Claimed carry-free volume $\frac{1}{2}(1+E_{t-1}/(t-1)!)$ via Euler zigzag numbers and wrote density exponent $1 - 1/s$ instead of $1/s$. Exact Irwin–Hall integration proved $\Pr[|\sum_{i=1}^{t-1}(X_i-1/2)|\le 1/2]$ is $115/192$ at $t=5$ (not $116/192$) and decays as $\sqrt{6/(\pi(t-1))} \to 0$. | Completely removed the erroneous Euler-zigzag formula; retained only the 100% rigorous $t=3$ Green + JLLOS bracket and general-$t$ Rankin/HPSSS corner-covering transfer $\Omega_t((\log_2 r)^{\lceil\log_2 t\rceil})$. |
| `HJ_New_Bounds_and_Theory.tex` (Thm 6.6c) & `T14_C4flip_64cubes_unsat.json` | Claimed `C2d_inv` $=\langle(12)(34)\rangle$-invariant on $T_{14}^{(4)}$ was UNSAT in `1.90s`. Verified log `equivariant_atlas.log` shows `C2s_inv` $=\langle(12)\rangle$ (372 orb) is UNSAT in `0.38s`, whereas `C2d_inv` (344 orb) timed out (`UNKNOWN` at 3h limit). | Reported `C2d_inv` on $T_{14}^{(4)}$ strictly as **`OPEN` / `UNKNOWN`** everywhere in the paper, tables, and Open Problem 4. |
| `HJ_Formal_Repo/certificates/frame_upper_bounds.json` (`r=6`) | Sum typo in `upper_bound` (`...475534` vs exact sum `...9625884`). | Recomputed exact integer sum AND optimized `r=6` down by $7.79\times 10^{34}$ to `25786061996950059084152353272059494870024756`, now formally Lean 4 `decide`-verified as `hj36_level_bound`. |

Additionally, in the $\mathrm{HJ}(4, 2) \le 6\,931$ spectral lower-bound proof, we made explicit the **maximal-chain conditioning** $C_0 \subsetneq \dots \subsetneq C_m$ in $\{u,v\}^M \cong [2]^m$ so that $x_i = 2c(C_i)-1 \in \{-1, +1\}$ satisfies $x_i^2 = 1$ deterministically (eliminating an imprecise layer-average phrasing in earlier notes).
