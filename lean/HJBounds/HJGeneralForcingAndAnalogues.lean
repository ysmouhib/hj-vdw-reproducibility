import HJBounds.HJ42ForcingRules

/-!
# HJGeneralForcingAndAnalogues.lean

Pure-kernel (`Init`-only, zero `Mathlib`, zero `sorry`, zero `native_decide`, zero `Classical.choice`,
zero `Lean.ofReduceBool`) Lean 4.35.0 formalization of **Generalized Multi-Uniformity, Multi-Color,
Four-Layer Hales–Jewett Forcing Theory & Cross-Domain Mathematical Analogues**:

1. **Section 1 — Arbitrary Uniformity `k ≥ 2` Even Elementary Symmetric Ideal & Universal `T_2^(2m)` Odd Stars:**
   - `general_k_lineFree_iff_evenSym_zero`: `LineFreeK xs ↔ evenSym xs = 0` for all `xs ∈ {-1, +1}^k`.
   - `odd_k3_deterministic_corr_vs_even_k4_parity_duality`: exact `k = 3` deterministic correlation
     (`e_2 = -1`, zero slack) vs `k = 4` parity-coupled degree-4 ideal (`1 + C_L + Q_L = 0`).
   - `T2_even_alphabet_star_f2_sound`: for ALL `m ≥ 1`, the `(2m + 1)`-edge `2`-regular star `T_2^(2m)`
     (unifying the triangle `K_3` at `m = 1`, `T_2^(4)` 5-star at `m = 2`, `T_2^(6)` 7-star at `m = 3`)
     forces at least one `F_2`-even hyperedge.

2. **Section 2 — Universal `2`-to-`1` Alphabet Folding & Parametric Frobenius–Cayley–Hamilton Cycle Family `FC_{4, s}`:**
   - `alphabet_two_to_one_folding_annihilates_cube_lines`: every `2`-to-`1` alphabet pairing
     `[2m] ↠ [m]` annihilates 100% of combinatorial lines of `[2m]^d` over `F_2` for all `m, d`.
   - `frobenius_cayley_hamilton_4_all_s_sound`: for EVERY `s ≥ 3`, the closed-form 19-corner,
     38-vertex `2`-regular cycle `FC_{4, s}` on `T_{2s}^(4),[2s-1]` (`p_s^2 + ∑_{j=1}^4 σ_j p_{2s-j} = 0`)
     is both `F2Sound` and `Sound` (proved parametrically for all `s ≥ 3` via `ForcingRule.map_sound`).

3. **Section 3 — The 4-Layer Hierarchy (`Layer 2A ⊊ Layer 2B`): Dual-Fano `AG(3, 2)` Simplex-Code Separation:**
   - `fano_AG32_f2Sound_and_sound_bound_3`: the 8-vertex, 7-edge 4-uniform affine-hyperplane
     hypergraph `AG(3, 2)` satisfies `F2Sound` and `Sound` with `bound = 3` (density `3/7`).
   - `fano_AG32_every_odd_cycle_len_ge_3`: every odd `F_2`-cohomology cycle on `AG(3, 2)` has
     length `≥ 3`, capping the entire Layer-2A odd-cycle LP cone at `1/3 = 7/21 < 9/21 = 3/7`.

4. **Section 4 — Exact `3N` Newton–Koszul–Gröbner Kernel Theorem on `T_N^(4)` & Pure Odd-Scale Dyadic Catalyst Transition:**
   - `pairFoldColoring_annihilates_all_corners` & `simplex4_f2_kernel_characterization_all_N`:
     for EVERY `N ≥ 1`, `z : T_N^(4) → Bool` annihilates all scale-1 & scale-3 corners iff
     `z(u) = g1(u0+u1) ⊕ g2(u0+u2) ⊕ g3(u0+u3)` (normalized `3N`-dimensional Gröbner staircase).
   - `dyadic_three_bit_odd_polarization_K7_all_N`: explicit 3-bit dyadic coloring `zDyad` is
     `[1..7]`-corner-free on `T_N^(4)` for ALL `N`, with `0` balanced odd-scale corners and `100%`
     balanced even-scale corners.
   - `pure_odd_scale_dyadic_catalyst_T8_strictly_non_parity`: at `N = 8`, the 18 minimal even-base
     dyadic `{2, 4, 8}` zero-weight catalyst corners force `B_1 + B_3 ≥ 1` (`StrictlyNonParity`).

5. **Section 5 — Multi-Color `HJ(3, 3)` Potts Rainbow Duality & `CHJ_sym(3, 3) > 7` over `F_3`:**
   - `hj33_potts_rainbow_duality_and_f3_obstruction`: `LineFree3 c L → pottsCorr3 c L = -3 * rainbowInd3 c L`
     and `f3LineZero c L = rainbowInd3 c L + monoInd3 c L`.
   - `f3_simplex3_affine_gauge_invariance`: exact `2`-parameter `F_3` affine kernel invariance on `T_N^(3)`.
   - `chj_sym_33_gt_7_witness`: certified 36-trit nowhere-zero `F_3`-coboundary on `T_7^(3)` (`0/84` mono+rainbow).

6. **Section 6 — Asymptotic Zero-Slack Saturation of Extended Odd-Window SOS at the Mod-11 Floor:**
   - `mod11_saturates_odd_window_11_unit_squares`: `colMod11` has `3/11` balanced density on every
     scale `k ∈ 1..10`, unit square `S^2 = 1` on every length-11 window, and `66 + 4 * ∑(11-k)*3 = 6 * 11^2`.
-/

namespace HJ42.GeneralAndAnalogues

open HJ42.ForcingRules

-- =============================================================================
-- SECTION 1: GENERAL UNIFORMITY `k ≥ 2` SYMMETRIC IDEAL & `T_2^(2m)` ODD STARS
-- =============================================================================

/-- Product `∏_{x ∈ xs} (1 + x)`. -/
def prodPlus : List Int → Int
  | [] => 1
  | x :: xs => (1 + x) * prodPlus xs

/-- Product `∏_{x ∈ xs} (1 - x)`. -/
def prodMinus : List Int → Int
  | [] => 1
  | x :: xs => (1 - x) * prodMinus xs

/-- Simultaneous pair `(∑ e_{2j}(xs), ∑ e_{2j+1}(xs))` of even and odd elementary symmetric sums. -/
def evenOddSym : List Int → Int × Int
  | [] => (1, 0)
  | x :: xs =>
    let p := evenOddSym xs
    (p.1 + x * p.2, p.2 + x * p.1)

/-- Even elementary symmetric sum `∑_{j=0}^{⌊k/2⌋} e_{2j}(xs)`. -/
def evenSym (xs : List Int) : Int := (evenOddSym xs).1

/-- Odd elementary symmetric sum `∑_{j=0}^{⌊(k-1)/2⌋} e_{2j+1}(xs)`. -/
def oddSym (xs : List Int) : Int := (evenOddSym xs).2

/-- Every entry of `xs` is a `±1` spin. -/
def AllSigns (xs : List Int) : Prop :=
  ∀ x ∈ xs, IsSign x

/-- A `k`-tuple of spins is non-monochromatic (line-free / Property B) iff it contains both `+1` and `-1`. -/
def LineFreeK (xs : List Int) : Prop :=
  (∃ x ∈ xs, x = 1) ∧ (∃ y ∈ xs, y = -1)

theorem prodPlus_prodMinus_eq_evenOdd (xs : List Int) :
    prodPlus xs = evenSym xs + oddSym xs ∧
    prodMinus xs = evenSym xs - oddSym xs := by
  induction xs with
  | nil =>
    refine ⟨rfl, rfl⟩
  | cons x tl ih =>
    rcases ih with ⟨hp, hm⟩
    unfold evenSym oddSym at hp hm ⊢
    simp only [prodPlus, prodMinus, evenOddSym]
    rw [hp, hm]
    refine ⟨?_, ?_⟩
    · simp only [Int.add_mul, Int.mul_add, Int.one_mul]; omega
    · simp only [Int.sub_mul, Int.mul_sub, Int.one_mul]; omega

theorem prodPlus_add_prodMinus (xs : List Int) :
    prodPlus xs + prodMinus xs = 2 * evenSym xs := by
  rcases prodPlus_prodMinus_eq_evenOdd xs with ⟨hp, hm⟩
  rw [hp, hm]; omega

private theorem prodPlus_nonneg (xs : List Int) (hs : AllSigns xs) : 0 ≤ prodPlus xs := by
  induction xs with
  | nil => decide
  | cons x tl ih =>
    unfold prodPlus
    have hx : IsSign x := hs x (List.Mem.head _)
    have h1 : 0 ≤ 1 + x := by rcases hx with rfl | rfl <;> decide
    exact Int.mul_nonneg h1 (ih (fun y hy => hs y (List.Mem.tail _ hy)))

private theorem prodMinus_nonneg (xs : List Int) (hs : AllSigns xs) : 0 ≤ prodMinus xs := by
  induction xs with
  | nil => decide
  | cons x tl ih =>
    unfold prodMinus
    have hx : IsSign x := hs x (List.Mem.head _)
    have h1 : 0 ≤ 1 - x := by rcases hx with rfl | rfl <;> decide
    exact Int.mul_nonneg h1 (ih (fun y hy => hs y (List.Mem.tail _ hy)))

private theorem prodMinus_eq_zero_of_mem_one (xs : List Int) (h : ∃ x ∈ xs, x = 1) :
    prodMinus xs = 0 := by
  induction xs with
  | nil => rcases h with ⟨_, hm, _⟩; nomatch hm
  | cons x tl ih =>
    rcases h with ⟨a, ha, rfl⟩
    rcases List.mem_cons.mp ha with rfl | htl
    · unfold prodMinus; simp
    · unfold prodMinus; rw [ih ⟨1, htl, rfl⟩, Int.mul_zero]

private theorem prodPlus_eq_zero_of_mem_neg_one (xs : List Int) (h : ∃ y ∈ xs, y = -1) :
    prodPlus xs = 0 := by
  induction xs with
  | nil => rcases h with ⟨_, hm, _⟩; nomatch hm
  | cons x tl ih =>
    rcases h with ⟨a, ha, rfl⟩
    rcases List.mem_cons.mp ha with rfl | htl
    · unfold prodPlus; simp
    · unfold prodPlus; rw [ih ⟨-1, htl, rfl⟩, Int.mul_zero]

private theorem prodPlus_ge_one_of_all_one (xs : List Int) (h : ∀ x ∈ xs, x = 1) :
    1 ≤ prodPlus xs := by
  induction xs with
  | nil => decide
  | cons x tl ih =>
    have hx : x = 1 := h x (List.Mem.head _)
    have htl := ih (fun y hy => h y (List.Mem.tail _ hy))
    unfold prodPlus; rw [hx]
    omega

private theorem prodMinus_ge_one_of_all_neg_one (xs : List Int) (h : ∀ x ∈ xs, x = -1) :
    1 ≤ prodMinus xs := by
  induction xs with
  | nil => decide
  | cons x tl ih =>
    have hx : x = -1 := h x (List.Mem.head _)
    have htl := ih (fun y hy => h y (List.Mem.tail _ hy))
    unfold prodMinus; rw [hx]
    omega

private theorem allSigns_trichotomy (xs : List Int) (hs : AllSigns xs) :
    (∀ x ∈ xs, x = 1) ∨ (∀ x ∈ xs, x = -1) ∨ LineFreeK xs := by
  induction xs with
  | nil =>
    exact Or.inl (fun _ h => nomatch h)
  | cons x tl ih =>
    have hx : IsSign x := hs x (List.Mem.head _)
    rcases ih (fun y hy => hs y (List.Mem.tail _ hy)) with h1 | hm1 | hlf
    · rcases hx with rfl | rfl
      · left; intro y hy
        rcases List.mem_cons.mp hy with rfl | hytl
        · rfl
        · exact h1 y hytl
      · cases tl with
        | nil =>
          right; left; intro y hy
          rcases List.mem_cons.mp hy with rfl | hnil
          · rfl
          · nomatch hnil
        | cons z zs =>
          right; right
          have hz : z = 1 := h1 z (List.Mem.head _)
          exact ⟨⟨z, List.Mem.tail _ (List.Mem.head _), hz⟩, ⟨-1, List.Mem.head _, rfl⟩⟩
    · rcases hx with rfl | rfl
      · cases tl with
        | nil =>
          left; intro y hy
          rcases List.mem_cons.mp hy with rfl | hnil
          · rfl
          · nomatch hnil
        | cons z zs =>
          right; right
          have hz : z = -1 := hm1 z (List.Mem.head _)
          exact ⟨⟨1, List.Mem.head _, rfl⟩, ⟨z, List.Mem.tail _ (List.Mem.head _), hz⟩⟩
      · right; left; intro y hy
        rcases List.mem_cons.mp hy with rfl | hytl
        · rfl
        · exact hm1 y hytl
    · right; right
      rcases hlf with ⟨⟨a, ha, ha1⟩, ⟨b, hb, hb1⟩⟩
      exact ⟨⟨a, List.Mem.tail _ ha, ha1⟩, ⟨b, List.Mem.tail _ hb, hb1⟩⟩

/-- **Theorem 1.1 (`general_k_lineFree_iff_evenSym_zero`)**:
    For EVERY uniformity `k ∈ ℕ` and EVERY sign list `xs ∈ {-1, +1}^k`,
    `xs` is non-monochromatic (`LineFreeK xs`) if and only if its even elementary symmetric sum
    `∑_{j=0}^{⌊k/2⌋} e_{2j}(xs)` equals `0`! -/
theorem general_k_lineFree_iff_evenSym_zero (xs : List Int) (hs : AllSigns xs) :
    LineFreeK xs ↔ evenSym xs = 0 := by
  have hsum := prodPlus_add_prodMinus xs
  constructor
  · intro ⟨h1, hm1⟩
    rw [prodPlus_eq_zero_of_mem_neg_one xs hm1, prodMinus_eq_zero_of_mem_one xs h1] at hsum
    have h0 : (2 : Int) * evenSym xs = 0 := Eq.trans hsum.symm rfl
    rcases Int.mul_eq_zero.mp h0 with h2 | hev
    · cases h2
    · exact hev
  · intro hev
    rw [hev] at hsum
    rcases allSigns_trichotomy xs hs with hall1 | hallm1 | hlf
    · have hp := prodPlus_ge_one_of_all_one xs hall1
      have hm := prodMinus_nonneg xs hs
      have h1 : 1 + 0 ≤ prodPlus xs + prodMinus xs := Int.add_le_add hp hm
      rw [hsum] at h1
      exact absurd h1 (by decide)
    · have hp := prodPlus_nonneg xs hs
      have hm := prodMinus_ge_one_of_all_neg_one xs hallm1
      have h1 : 0 + 1 ≤ prodPlus xs + prodMinus xs := Int.add_le_add hp hm
      rw [hsum] at h1
      exact absurd h1 (by decide)
    · exact hlf

/-- **Theorem 1.2 (`odd_k3_deterministic_corr_vs_even_k4_parity_duality`)**:
    Specializing Theorem 1.1 to `k = 3` and `k = 4` exposes the exact odd-vs-even dichotomy:
    1. At `k = 3`, `LineFreeK [x0, x1, x2] ↔ x0*x1 + x0*x2 + x1*x2 = -1` (deterministic degree-2
       correlation `-1` with zero balanced-vs-skewed slack!).
    2. At `k = 4`, `evenSym [x0, x1, x2, x3] = 1 + pairCorr4 + quadProd4` (coupling degree-2
       correlation to multiplicative `F_2` parity `x0*x1*x2*x3`). -/
theorem odd_k3_deterministic_corr_vs_even_k4_parity_duality
    (x0 x1 x2 x3 : Int)
    (h0 : IsSign x0) (h1 : IsSign x1) (h2 : IsSign x2) (h3 : IsSign x3) :
    (LineFreeK [x0, x1, x2] ↔ x0 * x1 + x0 * x2 + x1 * x2 = -1) ∧
    (evenSym [x0, x1, x2, x3] =
      1 + (x0 * x1 + x0 * x2 + x0 * x3 + x1 * x2 + x1 * x3 + x2 * x3) +
      x0 * x1 * x2 * x3) := by
  constructor
  · have hall : AllSigns [x0, x1, x2] := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact h0
      · rcases List.mem_cons.mp hx1 with rfl | hx2
        · exact h1
        · rcases List.mem_cons.mp hx2 with rfl | hnil
          · exact h2
          · nomatch hnil
    have hiff := general_k_lineFree_iff_evenSym_zero [x0, x1, x2] hall
    have hev3 : evenSym [x0, x1, x2] = 1 + (x0 * x1 + x0 * x2 + x1 * x2) := by
      simp only [evenSym, evenOddSym, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one, Int.mul_add]
      omega
    rw [hev3] at hiff
    constructor
    · intro hlf; have := hiff.mp hlf; omega
    · intro heq; exact hiff.mpr (by omega)
  · rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> decide

/-- Finite Boolean XOR sum `⨁_{i=0}^{n-1} g i`. -/
def bxorSum : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, g => xor (bxorSum k g) (g k)

theorem bxorSum_congr (n : Nat) (g₁ g₂ : Nat → Bool) (h : ∀ i, i < n → g₁ i = g₂ i) :
    bxorSum n g₁ = bxorSum n g₂ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [bxorSum, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem bxorSum_xor (n : Nat) (g₁ g₂ : Nat → Bool) :
    bxorSum n (fun i => xor (g₁ i) (g₂ i)) = xor (bxorSum n g₁) (bxorSum n g₂) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [bxorSum, ih]
    cases bxorSum k g₁ <;> cases bxorSum k g₂ <;> cases g₁ k <;> cases g₂ k <;> rfl

theorem bxorSum_true_odd (m : Nat) : bxorSum (2 * m + 1) (fun _ => true) = true := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [h2]
    change xor (xor (bxorSum (2 * k + 1) (fun _ => true)) true) true = true
    rw [ih]
    rfl

private theorem bxorSum_sym_grid (n : Nat) (g : Nat → Nat → Bool)
    (hsym : ∀ i j, i < n → j < n → g i j = g j i) :
    bxorSum n (fun i => bxorSum n (fun j => g i j)) = bxorSum n (fun i => g i i) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hdiag := ih (fun i j hi hj => hsym i j (by omega) (by omega))
    have hcross : bxorSum k (fun i => g i k) = bxorSum k (fun j => g k j) :=
      bxorSum_congr k _ _ (fun i hi => hsym i k (by omega) (by omega))
    simp only [bxorSum]
    rw [bxorSum_xor, hdiag, hcross]
    cases bxorSum k (fun i => g i i) <;> cases bxorSum k (fun j => g k j) <;> cases g k k <;> rfl

/-- Symmetric unordered pair vertex `(min i j, max i j)` representing `e_i + e_j ∈ T_2^(2m)`. -/
def symPairNat (i j : Nat) : Nat × Nat :=
  if i ≤ j then (i, j) else (j, i)

theorem symPairNat_comm (i j : Nat) : symPairNat i j = symPairNat j i := by
  unfold symPairNat
  by_cases h1 : i ≤ j
  · by_cases h2 : j ≤ i
    · have hij : i = j := by omega
      subst hij; simp
    · simp [h1, h2]
  · have h2 : j ≤ i := by omega
    simp [h1, h2]

/-- `F_2` even-parity indicator for a `2m`-uniform hyperedge defined by `k ↦ e k`. -/
def f2EdgeEvenNat (n : Nat) (z : Nat × Nat → Bool) (edge : Nat → Nat × Nat) : Nat :=
  if bxorSum n (fun j => z (edge j)) = false then 1 else 0

/-- The `(2m + 1)` corners of `T_2^(2m)`: index `0` is the scale-2 corner `(2 e_j)`,
    and index `i + 1` (`0 ≤ i < 2m`) is the `i`-th scale-1 corner `(e_i + e_j)`. -/
def t2StarCorner (cIdx j : Nat) : Nat × Nat :=
  match cIdx with
  | 0 => symPairNat j j
  | i + 1 => symPairNat i j

/-- Integer sum `∑_{i=0}^{n-1} g i` over `Nat`. -/
def nsum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, g => nsum k g + g k

private theorem nsum_eq_zero_imp (n : Nat) (g : Nat → Nat) (hz : nsum n g = 0) :
    ∀ i, i < n → g i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [nsum] at hz
    intro i hi
    by_cases hik : i < k
    · exact ih (by omega) i hik
    · have heq : i = k := by omega
      subst heq; omega

/-- **Theorem 1.3 (`T2_even_alphabet_star_f2_sound`)**:
    For EVERY even alphabet size `2 * m` (`m ≥ 1`) and EVERY Boolean coloring `z : T_2^(2m) → Bool`,
    at least ONE of the `2 * m + 1` corners of `T_2^(2m)` has even `F_2` parity!
    Unifies the graph triangle `K_3` (`m = 1`), the `T_2^(4)` 5-star (`m = 2`), and `T_2^(6)` 7-star (`m = 3`). -/
theorem T2_even_alphabet_star_f2_sound (m : Nat) (z : Nat × Nat → Bool) :
    1 ≤ nsum (2 * m + 1) (fun c => f2EdgeEvenNat (2 * m) z (t2StarCorner c)) := by
  by_cases h0 : nsum (2 * m + 1) (fun c => f2EdgeEvenNat (2 * m) z (t2StarCorner c)) = 0
  · exfalso
    have hall := nsum_eq_zero_imp (2 * m + 1) _ h0
    have htrue : ∀ c, c < 2 * m + 1 →
        bxorSum (2 * m) (fun j => z (t2StarCorner c j)) = true := by
      intro c hc
      have hcz := hall c hc
      unfold f2EdgeEvenNat at hcz
      cases hb : bxorSum (2 * m) (fun j => z (t2StarCorner c j)) with
      | true => rfl
      | false => simp [hb] at hcz
    -- Left side: XOR of (2m + 1) trues = true!
    have hlhs : bxorSum (2 * m + 1) (fun c => bxorSum (2 * m) (fun j => z (t2StarCorner c j))) = true := by
      rw [bxorSum_congr (2 * m + 1) _ (fun _ => true) htrue, bxorSum_true_odd]
    -- Right side: peel c = 0 (scale-2 corner) + 2m scale-1 corners = D ⊕ D = false!
    have hpeel : ∀ (k : Nat) (h : Nat → Bool),
        bxorSum (k + 1) h = xor (h 0) (bxorSum k (fun i => h (i + 1))) := by
      intro k h
      induction k with
      | zero => simp [bxorSum]
      | succ r ihr =>
        change xor (bxorSum (r + 1) h) (h (r + 1)) =
               xor (h 0) (xor (bxorSum r (fun i => h (i + 1))) (h (r + 1)))
        rw [ihr]
        cases h 0 <;> cases bxorSum r (fun i => h (i + 1)) <;> cases h (r + 1) <;> rfl
    have hrhs : bxorSum (2 * m + 1) (fun c => bxorSum (2 * m) (fun j => z (t2StarCorner c j))) = false := by
      rw [hpeel (2 * m)]
      unfold t2StarCorner
      dsimp only
      have hgrid := bxorSum_sym_grid (2 * m) (fun i j => z (symPairNat i j))
        (fun i j _ _ => congrArg z (symPairNat_comm i j))
      rw [hgrid]
      cases bxorSum (2 * m) (fun i => z (symPairNat i i)) <;> rfl
    rw [hlhs] at hrhs
    cases hrhs
  · omega

-- =============================================================================
-- SECTION 2: `2`-TO-`1` ALPHABET FOLDING & PARAMETRIC FROBENIUS-CAYLEY-HAMILTON `FC_{4,s}`
-- =============================================================================

private theorem bxorSum_paired_cancel (m : Nat) (h : Nat → Bool)
    (hpair : ∀ y, y < m → h (2 * y) = h (2 * y + 1)) :
    bxorSum (2 * m) h = false := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
    rw [h2]
    simp only [bxorSum]
    rw [ih (fun y hy => hpair y (by omega)), hpair k (by omega)]
    cases h (2 * k + 1) <;> rfl

/-- Evaluate a combinatorial root `coord : Fin d → Option (Fin (2 * m))` at letter `t : Fin (2 * m)`. -/
def evalRootEven {m d : Nat} (coord : Fin d → Option (Fin (2 * m))) (t : Fin (2 * m)) :
    Fin d → Fin (2 * m) :=
  fun r => match coord r with | none => t | some a => a

/-- Canonical `2`-to-`1` alphabet pairing `[2m] ↠ [m]` (`i ↦ i / 2`). -/
def pairFold {m : Nat} (i : Fin (2 * m)) : Fin m :=
  ⟨i.val / 2, by omega⟩

/-- Coordinatewise `2`-to-`1` word folding `[2m]^d ↠ [m]^d`. -/
def foldWord {m d : Nat} (w : Fin d → Fin (2 * m)) : Fin d → Fin m :=
  fun r => pairFold (w r)

/-- **Theorem 2.1 (`alphabet_two_to_one_folding_annihilates_cube_lines`)**:
    For EVERY `m, d ∈ ℕ`, EVERY combinatorial root `coord` on `[2m]^d`, and EVERY Boolean function
    `F : [m]^d → Bool`, the `2`-to-`1` pullback `w ↦ F (foldWord w)` has XOR sum `false` along
    the `2m`-point combinatorial line of `coord`! -/
theorem alphabet_two_to_one_folding_annihilates_cube_lines {m d : Nat}
    (coord : Fin d → Option (Fin (2 * m))) (F : (Fin d → Fin m) → Bool) :
    bxorSum (2 * m) (fun t =>
      if ht : t < 2 * m then F (foldWord (evalRootEven coord ⟨t, ht⟩)) else false) = false := by
  apply bxorSum_paired_cancel m
  intro y hy
  have h1 : 2 * y < 2 * m := by omega
  have h2 : 2 * y + 1 < 2 * m := by omega
  simp only [h1, h2, ↓reduceDIte]
  congr 1
  funext r
  unfold foldWord evalRootEven pairFold
  cases coord r with
  | some a => rfl
  | none =>
    dsimp only
    apply Fin.ext
    dsimp only
    omega

/-- Simplex lattice point `(u₀, u₁, u₂, u₃) ∈ ℕ^4`. -/
abbrev SimplexPt := Nat × Nat × Nat × Nat

def ptSum (u : SimplexPt) : Nat := u.1 + u.2.1 + u.2.2.1 + u.2.2.2

def simplexCorner (k : Nat) (b : SimplexPt) : Line4 SimplexPt :=
  ((b.1 + k, b.2.1, b.2.2.1, b.2.2.2),
   (b.1, b.2.1 + k, b.2.2.1, b.2.2.2),
   (b.1, b.2.1, b.2.2.1 + k, b.2.2.2),
   (b.1, b.2.1, b.2.2.1, b.2.2.2 + k))

/-- Static 38-vertex abstract representation of the 19-corner Frobenius–Cayley–Hamilton cycle `FC_{4, s}`!
    Each of the 38 vertices (`Fin 38`) appears with exact degree `2` across the 19 lines. -/
def fc4Vtx (s : Nat) (i : Fin 38) : SimplexPt :=
  match i.val with
  -- 0..3: outer corners 2s * e_i
  | 0  => (2 * s, 0, 0, 0)
  | 1  => (0, 2 * s, 0, 0)
  | 2  => (0, 0, 2 * s, 0)
  | 3  => (0, 0, 0, 2 * s)
  -- 4..9: midpoints s*e_i + s*e_j
  | 4  => (s, s, 0, 0)
  | 5  => (s, 0, s, 0)
  | 6  => (s, 0, 0, s)
  | 7  => (0, s, s, 0)
  | 8  => (0, s, 0, s)
  | 9  => (0, 0, s, s)
  -- 10..21: (2s-1)*e_i + e_j (12 ordered pairs i ≠ j)
  | 10 => (2 * s - 1, 1, 0, 0)
  | 11 => (2 * s - 1, 0, 1, 0)
  | 12 => (2 * s - 1, 0, 0, 1)
  | 13 => (1, 2 * s - 1, 0, 0)
  | 14 => (0, 2 * s - 1, 1, 0)
  | 15 => (0, 2 * s - 1, 0, 1)
  | 16 => (1, 0, 2 * s - 1, 0)
  | 17 => (0, 1, 2 * s - 1, 0)
  | 18 => (0, 0, 2 * s - 1, 1)
  | 19 => (1, 0, 0, 2 * s - 1)
  | 20 => (0, 1, 0, 2 * s - 1)
  | 21 => (0, 0, 1, 2 * s - 1)
  -- 22..33: (2s-2)*e_i + e_j + e_k (12 triples: 4 choices of i × 3 choices of {j,k})
  | 22 => (2 * s - 2, 1, 1, 0)
  | 23 => (2 * s - 2, 1, 0, 1)
  | 24 => (2 * s - 2, 0, 1, 1)
  | 25 => (1, 2 * s - 2, 1, 0)
  | 26 => (1, 2 * s - 2, 0, 1)
  | 27 => (0, 2 * s - 2, 1, 1)
  | 28 => (1, 1, 2 * s - 2, 0)
  | 29 => (1, 0, 2 * s - 2, 1)
  | 30 => (0, 1, 2 * s - 2, 1)
  | 31 => (1, 1, 0, 2 * s - 2)
  | 32 => (1, 0, 1, 2 * s - 2)
  | 33 => (0, 1, 1, 2 * s - 2)
  -- 34..37: (2s-3)*e_i + ∑_{j≠i} e_j (4 points)
  | 34 => (2 * s - 3, 1, 1, 1)
  | 35 => (1, 2 * s - 3, 1, 1)
  | 36 => (1, 1, 2 * s - 3, 1)
  | 37 => (1, 1, 1, 2 * s - 3)
  | _  => (0, 0, 0, 0)

private abbrev f38 (n : Nat) (h : n < 38 := by decide) : Fin 38 := ⟨n, h⟩

/-- The `s`-independent abstract 19-line cycle on `Fin 38`. -/
def fc4AbstractLines : List (Line4 (Fin 38)) :=
  [ -- 4 scale-s corners (p_s * p_s):
    (f38 0, f38 4, f38 5, f38 6),
    (f38 4, f38 1, f38 7, f38 8),
    (f38 5, f38 7, f38 2, f38 9),
    (f38 6, f38 8, f38 9, f38 3),
    -- 4 scale-(2s-1) corners (σ_1 * p_{2s-1}):
    (f38 0, f38 13, f38 16, f38 19),
    (f38 10, f38 1, f38 17, f38 20),
    (f38 11, f38 14, f38 2, f38 21),
    (f38 12, f38 15, f38 18, f38 3),
    -- 6 scale-(2s-2) corners (σ_2 * p_{2s-2}):
    (f38 10, f38 13, f38 28, f38 31),
    (f38 11, f38 25, f38 16, f38 32),
    (f38 12, f38 26, f38 29, f38 19),
    (f38 22, f38 14, f38 17, f38 33),
    (f38 23, f38 15, f38 30, f38 20),
    (f38 24, f38 27, f38 18, f38 21),
    -- 4 scale-(2s-3) corners (σ_3 * p_{2s-3}):
    (f38 22, f38 25, f38 28, f38 37),
    (f38 23, f38 26, f38 36, f38 31),
    (f38 24, f38 35, f38 29, f38 32),
    (f38 34, f38 27, f38 30, f38 33),
    -- 1 scale-(2s-4) corner (σ_4 * p_{2s-4}):
    (f38 34, f38 35, f38 36, f38 37) ]

/-- Explicit geometric `(scale, base)` corners of `FC_{4, s}` on `T_{2s}^(4),[2s-1]`. -/
def fc4Corners (s : Nat) : List (Nat × SimplexPt) :=
  [ (s, (s, 0, 0, 0)), (s, (0, s, 0, 0)), (s, (0, 0, s, 0)), (s, (0, 0, 0, s)),
    (2 * s - 1, (1, 0, 0, 0)), (2 * s - 1, (0, 1, 0, 0)),
    (2 * s - 1, (0, 0, 1, 0)), (2 * s - 1, (0, 0, 0, 1)),
    (2 * s - 2, (1, 1, 0, 0)), (2 * s - 2, (1, 0, 1, 0)), (2 * s - 2, (1, 0, 0, 1)),
    (2 * s - 2, (0, 1, 1, 0)), (2 * s - 2, (0, 1, 0, 1)), (2 * s - 2, (0, 0, 1, 1)),
    (2 * s - 3, (1, 1, 1, 0)), (2 * s - 3, (1, 1, 0, 1)),
    (2 * s - 3, (1, 0, 1, 1)), (2 * s - 3, (0, 1, 1, 1)),
    (2 * s - 4, (1, 1, 1, 1)) ]

def fc4Lines (s : Nat) : List (Line4 SimplexPt) :=
  (fc4Corners s).map (fun p => simplexCorner p.1 p.2)

private theorem fc4Abstract_sound :
    IsOddF2CohomologyCycle fc4AbstractLines ∧
    (ForcingRule.ofOddF2Cycle fc4AbstractLines).F2Sound ∧
    (ForcingRule.ofOddF2Cycle fc4AbstractLines).Sound :=
  checkOddF2Cycle_sound fc4AbstractLines (by decide)

private theorem fc4Lines_eq_map (s : Nat) (hs : 3 ≤ s) :
    fc4Lines s = fc4AbstractLines.map (Line4.map (fc4Vtx s)) := by
  have e1 : s + s = 2 * s := by omega
  have e2 : 1 + (2 * s - 1) = 2 * s := by omega
  have e3 : 1 + (2 * s - 2) = 2 * s - 1 := by omega
  have e4 : 1 + (2 * s - 3) = 2 * s - 2 := by omega
  have e5 : 1 + (2 * s - 4) = 2 * s - 3 := by omega
  unfold fc4Lines fc4Corners fc4AbstractLines
  simp only [List.map_cons, List.map_nil, simplexCorner, Line4.map, fc4Vtx, f38,
    Nat.zero_add, e1, e2, e3, e4, e5]

/-- **Theorem 2.2 (`frobenius_cayley_hamilton_4_all_s_sound`)**:
    For EVERY `s ≥ 3`, the closed-form 19-corner Frobenius–Cayley–Hamilton family `FC_{4, s}` on
    `T_{2s}^(4),[2s-1]` has odd length `19`, maximum scale `2 * s - 1`, span `2 * s`, and is
    unconditionally both `F2Sound` and `Sound`! -/
theorem frobenius_cayley_hamilton_4_all_s_sound (s : Nat) (hs : 3 ≤ s) :
    (fc4Lines s).length = 19 ∧
    (∀ p ∈ fc4Corners s, 1 ≤ p.1 ∧ p.1 ≤ 2 * s - 1 ∧ ptSum p.2 + p.1 = 2 * s) ∧
    (ForcingRule.ofOddF2Cycle (fc4Lines s)).F2Sound ∧
    (ForcingRule.ofOddF2Cycle (fc4Lines s)).Sound := by
  have hmap_rule : ForcingRule.ofOddF2Cycle (fc4Lines s) =
      (ForcingRule.ofOddF2Cycle fc4AbstractLines).map (fc4Vtx s) := by
    unfold ForcingRule.ofOddF2Cycle ForcingRule.map
    rw [fc4Lines_eq_map s hs]
    simp only [List.map_map, List.map_nil]
    rfl
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro p hp
    unfold fc4Corners at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by omega, by omega, by unfold ptSum; dsimp only; omega⟩
  · rw [hmap_rule]
    exact ForcingRule.map_f2Sound (fc4Vtx s) _ fc4Abstract_sound.2.1
  · rw [hmap_rule]
    exact ForcingRule.map_sound (fc4Vtx s) _ fc4Abstract_sound.2.2

-- =============================================================================
-- SECTION 3: 4-LAYER HIERARCHY (`Layer 2A ⊊ Layer 2B`): DUAL-FANO `AG(3, 2)`
-- =============================================================================

private abbrev f8 (n : Nat) (h : n < 8 := by decide) : Fin 8 := ⟨n, h⟩

/-- The 7 non-origin affine hyperplanes `H_u = {x ∈ F_2^3 : ⟨u, x⟩ = 1}` of `AG(3, 2)` (4-uniform!). -/
def fanoAG32Lines : List (Line4 (Fin 8)) :=
  [ (f8 1, f8 3, f8 5, f8 7),
    (f8 2, f8 3, f8 6, f8 7),
    (f8 1, f8 2, f8 5, f8 6),
    (f8 4, f8 5, f8 6, f8 7),
    (f8 1, f8 3, f8 4, f8 6),
    (f8 2, f8 3, f8 4, f8 5),
    (f8 1, f8 2, f8 4, f8 7) ]

/-- Layer-2B Dual-Fano Simplex-Code rule on `Fin 8`: 7 unit-weight lines, `0` catalysts, `bound = 3` (`3/7`). -/
def fanoAG32Rule : ForcingRule (Fin 8) where
  weightedLines := fanoAG32Lines.map (fun L => (L, 1))
  catalystLines := []
  bound := 3

/-- Helper universal quantifier over `Bool` (fast kernel reduction, zero `Classical.choice`). -/
def forAllBool (p : Bool → Bool) : Bool := p false && p true

theorem forAllBool_spec (p : Bool → Bool) (h : forAllBool p = true) (b : Bool) : p b = true := by
  unfold forAllBool at h
  simp only [Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private def fnOf8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (i : Fin 8) : Bool :=
  match i.val with
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
  | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7 | _ => false

private def checkFanoAll256 : Bool :=
  forAllBool fun b0 => forAllBool fun b1 => forAllBool fun b2 => forAllBool fun b3 =>
  forAllBool fun b4 => forAllBool fun b5 => forAllBool fun b6 => forAllBool fun b7 =>
    decide (3 ≤ fanoAG32Rule.evalF2 (fnOf8 b0 b1 b2 b3 b4 b5 b6 b7))

private theorem checkFanoAll256_ok : checkFanoAll256 = true := by decide

/-- **Theorem 3.1 (`fano_AG32_f2Sound_and_sound_bound_3`)**:
    On the 8-vertex, 7-edge 4-uniform affine-hyperplane hypergraph `AG(3, 2)` (realizing the
    `[7, 3, 4]_2` binary Simplex Code / Seymour's dual Fano clutter `F_7*`), `fanoAG32Rule` is
    both `F2Sound` and `Sound` with threshold `3` out of `7` (forced density `3/7 = 9/21`)! -/
theorem fano_AG32_f2Sound_and_sound_bound_3 :
    fanoAG32Rule.F2Sound ∧ fanoAG32Rule.Sound := by
  have hf2 : fanoAG32Rule.F2Sound := by
    intro z
    have h0 := forAllBool_spec _ checkFanoAll256_ok (z (f8 0))
    have h1 := forAllBool_spec _ h0 (z (f8 1))
    have h2 := forAllBool_spec _ h1 (z (f8 2))
    have h3 := forAllBool_spec _ h2 (z (f8 3))
    have h4 := forAllBool_spec _ h3 (z (f8 4))
    have h5 := forAllBool_spec _ h4 (z (f8 5))
    have h6 := forAllBool_spec _ h5 (z (f8 6))
    have h7 := forAllBool_spec _ h6 (z (f8 7))
    have hge : 3 ≤ fanoAG32Rule.evalF2
        (fnOf8 (z (f8 0)) (z (f8 1)) (z (f8 2)) (z (f8 3))
               (z (f8 4)) (z (f8 5)) (z (f8 6)) (z (f8 7))) :=
      of_decide_eq_true h7
    have hfn : fnOf8 (z (f8 0)) (z (f8 1)) (z (f8 2)) (z (f8 3))
                     (z (f8 4)) (z (f8 5)) (z (f8 6)) (z (f8 7)) = z := by
      funext i
      rcases i with ⟨v, hv⟩
      match v with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
      | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl
      | _ + 8 => omega
    rw [hfn] at hge
    exact hge
  exact ⟨hf2, ForcingRule.f2Sound_implies_sound fanoAG32Rule hf2⟩

private def selectSub7 (s0 s1 s2 s3 s4 s5 s6 : Bool) : List (Line4 (Fin 8)) :=
  (if s0 then [(f8 1, f8 3, f8 5, f8 7)] else []) ++
  (if s1 then [(f8 2, f8 3, f8 6, f8 7)] else []) ++
  (if s2 then [(f8 1, f8 2, f8 5, f8 6)] else []) ++
  (if s3 then [(f8 4, f8 5, f8 6, f8 7)] else []) ++
  (if s4 then [(f8 1, f8 3, f8 4, f8 6)] else []) ++
  (if s5 then [(f8 2, f8 3, f8 4, f8 5)] else []) ++
  (if s6 then [(f8 1, f8 2, f8 4, f8 7)] else [])

private def checkFanoOddCyclesGe3 : Bool :=
  forAllBool fun s0 => forAllBool fun s1 => forAllBool fun s2 => forAllBool fun s3 =>
  forAllBool fun s4 => forAllBool fun s5 => forAllBool fun s6 =>
    let sub := selectSub7 s0 s1 s2 s3 s4 s5 s6
    !(checkOddF2Cycle sub) || decide (3 ≤ sub.length)

private theorem checkFanoOddCyclesGe3_ok : checkFanoOddCyclesGe3 = true := by decide

/-- **Theorem 3.2 (`fano_AG32_every_odd_cycle_len_ge_3`, Strict `Layer 2A ⊊ Layer 2B` Separation)**:
    Every subset `C_sub` of the 7 lines of `AG(3, 2)` that forms an odd `F_2`-cohomology cycle
    (`checkOddF2Cycle C_sub = true`) has length `≥ 3` (forcing density `≤ 1/3 = 7/21`, capping the
    entire Layer-2A odd-cycle LP packing on the 7 lines at `7/3 < 3`), strictly separated from the
    Layer-2B `F2Sound` bound `3` (`3/7 = 9/21`) of Theorem 3.1! -/
theorem fano_AG32_every_odd_cycle_len_ge_3
    (s0 s1 s2 s3 s4 s5 s6 : Bool)
    (hcyc : checkOddF2Cycle (selectSub7 s0 s1 s2 s3 s4 s5 s6) = true) :
    3 ≤ (selectSub7 s0 s1 s2 s3 s4 s5 s6).length := by
  have h := forAllBool_spec _ checkFanoOddCyclesGe3_ok s0
  have h := forAllBool_spec _ h s1
  have h := forAllBool_spec _ h s2
  have h := forAllBool_spec _ h s3
  have h := forAllBool_spec _ h s4
  have h := forAllBool_spec _ h s5
  have h := forAllBool_spec _ h s6
  dsimp only at h
  rw [hcyc] at h
  exact of_decide_eq_true (by simpa using h)

-- =============================================================================
-- SECTION 4: EXACT `3N` NEWTON-KOSZUL-GRÖBNER KERNEL & DYADIC CATALYST `K=7 → K=8`
-- =============================================================================

/-- `F_2` XOR across the 4 endpoints of simplex corner `C(k, b)`. -/
def cornerXor (z : SimplexPt → Bool) (k : Nat) (b : SimplexPt) : Bool :=
  xor (xor (xor (z (b.1 + k, b.2.1, b.2.2.1, b.2.2.2))
                (z (b.1, b.2.1 + k, b.2.2.1, b.2.2.2)))
           (z (b.1, b.2.1, b.2.2.1 + k, b.2.2.2)))
      (z (b.1, b.2.1, b.2.2.1, b.2.2.2 + k))

/-- General 3-pair-folding coloring `g1(u0 + u1) ⊕ g2(u0 + u2) ⊕ g3(u0 + u3)` on `T_N^(4)`. -/
def pairFoldColoring (g1 g2 g3 : Nat → Bool) (u : SimplexPt) : Bool :=
  xor (xor (g1 (u.1 + u.2.1)) (g2 (u.1 + u.2.2.1))) (g3 (u.1 + u.2.2.2))

private theorem xor4_pairs_zero (a1 b1 a2 b2 a3 b3 : Bool) :
    xor (xor (xor (xor (xor a1 a2) a3) (xor (xor a1 b2) b3))
             (xor (xor b1 a2) b3))
        (xor (xor b1 b2) a3) = false := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> rfl

/-- **Theorem 4.1A (`pairFoldColoring_annihilates_all_corners`)**:
    Every 3-pair-folding coloring `g1(u0+u1) ⊕ g2(u0+u2) ⊕ g3(u0+u3)` annihilates EVERY simplex
    corner `C(k, b)` at EVERY scale `k ∈ ℕ`! -/
theorem pairFoldColoring_annihilates_all_corners (g1 g2 g3 : Nat → Bool)
    (k : Nat) (b : SimplexPt) :
    cornerXor (pairFoldColoring g1 g2 g3) k b = false := by
  unfold cornerXor pairFoldColoring
  dsimp only
  have e1 : b.1 + k + b.2.1 = b.1 + (b.2.1 + k) := by omega
  have e2 : b.1 + k + b.2.2.1 = b.1 + (b.2.2.1 + k) := by omega
  have e3 : b.1 + k + b.2.2.2 = b.1 + (b.2.2.2 + k) := by omega
  rw [← e1, ← e2, ← e3]
  exact xor4_pairs_zero _ _ _ _ _ _

/-- Closed-form 1D recursive Gröbner staircase interpolant `recG3J z N j = g3(N - j)`. -/
def recG3J (z : SimplexPt → Bool) (N : Nat) : Nat → Bool
  | 0 => z (0, 0, 0, N)
  | j + 1 =>
    xor (xor (xor (recG3J z N j) (z (0, 0, j, N - j))) (z (0, 1, j, N - 1 - j)))
        (xor (z (0, 1, 0, N - 1)) (z (0, 0, 1, N - 1)))

private theorem xor_cancel_pair (x y : Bool) : xor (xor x y) y = x := by
  cases x <;> cases y <;> rfl

private theorem xor_cancel_left (x y : Bool) : xor x (xor x y) = y := by
  cases x <;> cases y <;> rfl

private theorem mk_xor_pair {a b : Bool} (ha : a = false) (hb : b = false) :
    xor a b = false := by
  rw [ha, hb]; rfl

private theorem xor_8corners_hexagon
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 h0 h1 h2 h3 h4 h5 : Bool)
    (c0 : xor (xor (xor a0 a10) a11) a12 = false)
    (c1 : xor (xor (xor a0 a1) a2) a3 = false)
    (c2 : xor (xor (xor a4 a10) h0) h2 = false)
    (c3 : xor (xor (xor a5 h1) a11) h4 = false)
    (c4 : xor (xor (xor a6 h3) h5) a12 = false)
    (c5 : xor (xor (xor a1 a4) a7) a8 = false)
    (c6 : xor (xor (xor a2 a7) a5) a9 = false)
    (c7 : xor (xor (xor a3 a8) a9) a6 = false) :
    h0 = xor (xor (xor (xor h1 h2) h3) h4) h5 := by
  have p01 : xor (xor (xor a10 a11) a12) (xor (xor a1 a2) a3) = false := by
    have h := mk_xor_pair c0 c1
    revert h; cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
    cases a10 <;> cases a11 <;> cases a12 <;> decide
  have p56 : xor (xor (xor a1 a2) (xor a4 a5)) (xor a8 a9) = false := by
    have h := mk_xor_pair c5 c6
    revert h; cases a1 <;> cases a2 <;> cases a4 <;> cases a5 <;>
    cases a7 <;> cases a8 <;> cases a9 <;> decide
  have p567 : xor (xor (xor a1 a2) a3) (xor (xor a4 a5) a6) = false := by
    have h := mk_xor_pair p56 c7
    revert h; cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;>
    cases a5 <;> cases a6 <;> cases a8 <;> cases a9 <;> decide
  have p23 : xor (xor (xor a4 a5) (xor a10 a11)) (xor (xor (xor h0 h1) h2) h4) = false := by
    have h := mk_xor_pair c2 c3
    revert h; cases a4 <;> cases a5 <;> cases a10 <;> cases a11 <;>
    cases h0 <;> cases h1 <;> cases h2 <;> cases h4 <;> decide
  have p234 : xor (xor (xor (xor a4 a5) a6) (xor (xor a10 a11) a12))
      (xor (xor (xor (xor (xor h0 h1) h2) h4) h3) h5) = false := by
    have h := mk_xor_pair p23 c4
    generalize (xor a4 a5) = A at h ⊢
    generalize (xor a10 a11) = B at h ⊢
    generalize (xor (xor (xor h0 h1) h2) h4) = H1 at h ⊢
    revert h
    cases A <;> cases B <;> cases a6 <;> cases a12 <;> cases H1 <;> cases h3 <;> cases h5 <;> decide
  have hhex : xor (xor (xor (xor (xor h0 h1) h2) h4) h3) h5 = false := by
    generalize (xor (xor a10 a11) a12) = X at p01 p234
    generalize (xor (xor a1 a2) a3) = Y at p01 p567
    generalize (xor (xor a4 a5) a6) = Z at p567 p234
    generalize (xor (xor (xor (xor (xor h0 h1) h2) h4) h3) h5) = H at p234 ⊢
    revert p01 p567 p234
    cases X <;> cases Y <;> cases Z <;> cases H <;> decide
  revert hhex
  cases h0 <;> cases h1 <;> cases h2 <;> cases h3 <;> cases h4 <;> cases h5 <;> decide

private theorem cornerXor_xor (z₁ z₂ : SimplexPt → Bool) (k : Nat) (b : SimplexPt) :
    cornerXor (fun u => xor (z₁ u) (z₂ u)) k b = xor (cornerXor z₁ k b) (cornerXor z₂ k b) := by
  unfold cornerXor
  dsimp only
  cases z₁ (b.1 + k, b.2.1, b.2.2.1, b.2.2.2) <;> cases z₂ (b.1 + k, b.2.1, b.2.2.1, b.2.2.2) <;>
  cases z₁ (b.1, b.2.1 + k, b.2.2.1, b.2.2.2) <;> cases z₂ (b.1, b.2.1 + k, b.2.2.1, b.2.2.2) <;>
  cases z₁ (b.1, b.2.1, b.2.2.1 + k, b.2.2.2) <;> cases z₂ (b.1, b.2.1, b.2.2.1 + k, b.2.2.2) <;>
  cases z₁ (b.1, b.2.1, b.2.2.1, b.2.2.2 + k) <;> cases z₂ (b.1, b.2.1, b.2.2.1, b.2.2.2 + k) <;> rfl

/-- **Theorem 4.1B (`simplex4_f2_kernel_characterization_all_N`, Exact `3N` Newton–Koszul–Gröbner Theorem)**:
    For EVERY `N ≥ 1` and EVERY Boolean coloring `z : T_N^(4) → Bool` annihilating all scale-1 and
    scale-3 corners, there exist explicit normalized functions `g1, g2, g3 : Nat → Bool`
    (`g1 0 = false`, `g2 0 = false`, `g2 1 = false` — `3N` free parameters!) such that
    `z u = g1(u0 + u1) ⊕ g2(u0 + u2) ⊕ g3(u0 + u3)` on ALL of `T_N^(4)`, and consequently `z`
    annihilates EVERY corner of `T_N^(4)` across all scales `1 ≤ k ≤ N`! -/
theorem simplex4_f2_kernel_characterization_all_N (N : Nat) (hN : 1 ≤ N)
    (z : SimplexPt → Bool)
    (hk1 : ∀ b : SimplexPt, ptSum b + 1 = N → cornerXor z 1 b = false)
    (hk3 : ∀ b : SimplexPt, ptSum b + 3 = N → cornerXor z 3 b = false) :
    ∃ g1 g2 g3 : Nat → Bool,
      g1 0 = false ∧ g2 0 = false ∧ g2 1 = false ∧
      (∀ u : SimplexPt, ptSum u = N → z u = pairFoldColoring g1 g2 g3 u) ∧
      (∀ (k : Nat) (b : SimplexPt), ptSum b + k = N → cornerXor z k b = false) := by
  let g3 : Nat → Bool := fun m => recG3J z N (N - m)
  let g2 : Nat → Bool := fun t => xor (z (0, 0, t, N - t)) (g3 (N - t))
  let g1 : Nat → Bool := fun t => xor (z (0, t, 0, N - t)) (g3 (N - t))
  have hg3N : g3 N = z (0, 0, 0, N) := by
    dsimp [g3]; have h0 : N - N = 0 := by omega
    rw [h0]; rfl
  have hg1_0 : g1 0 = false := by
    dsimp [g1]; rw [hg3N]; cases z (0, 0, 0, N) <;> rfl
  have hg2_0 : g2 0 = false := by
    dsimp [g2]; rw [hg3N]; cases z (0, 0, 0, N) <;> rfl
  have hg3_Nm1 : g3 (N - 1) = z (0, 0, 1, N - 1) := by
    dsimp [g3]
    have h1 : N - (N - 1) = 1 := by omega
    rw [h1]
    simp only [recG3J, Nat.sub_zero]
    cases z (0, 0, 0, N) <;> cases z (0, 1, 0, N - 1) <;> cases z (0, 0, 1, N - 1) <;> rfl
  have hg2_1 : g2 1 = false := by
    dsimp [g2]; rw [hg3_Nm1]; cases z (0, 0, 1, N - 1) <;> rfl
  have hg1_1 : g1 1 = xor (z (0, 1, 0, N - 1)) (z (0, 0, 1, N - 1)) := by
    dsimp [g1]; rw [hg3_Nm1]
  let d : SimplexPt → Bool := fun u => xor (z u) (pairFoldColoring g1 g2 g3 u)
  have hd_k1 : ∀ b : SimplexPt, ptSum b + 1 = N → cornerXor d 1 b = false := by
    intro b hb
    dsimp [d]
    rw [cornerXor_xor, hk1 b hb, pairFoldColoring_annihilates_all_corners]; rfl
  have hd_k3 : ∀ b : SimplexPt, ptSum b + 3 = N → cornerXor d 3 b = false := by
    intro b hb
    dsimp [d]
    rw [cornerXor_xor, hk3 b hb, pairFoldColoring_annihilates_all_corners]; rfl
  -- Staircase 1: `u0 = 0, u1 = 0`
  have hd_u1_0 : ∀ t, t ≤ N → d (0, 0, t, N - t) = false := by
    intro t ht
    dsimp [d, pairFoldColoring, g2]
    simp only [Nat.zero_add, hg1_0, Bool.false_xor]
    cases z (0, 0, t, N - t) <;> cases g3 (N - t) <;> rfl
  -- Staircase 2: `u0 = 0, u2 = 0`
  have hd_u2_0 : ∀ t, t ≤ N → d (0, t, 0, N - t) = false := by
    intro t ht
    dsimp [d, pairFoldColoring, g1]
    simp only [Nat.zero_add, hg2_0, Bool.xor_false]
    cases z (0, t, 0, N - t) <;> cases g3 (N - t) <;> rfl
  -- Staircase 3: `u0 = 0, u1 = 1`
  have hd_u1_1 : ∀ t, t + 1 ≤ N → d (0, 1, t, N - 1 - t) = false := by
    intro t ht
    dsimp [d, pairFoldColoring]
    simp only [Nat.zero_add, hg1_1]
    have hstep : g3 (N - 1 - t) =
        xor (xor (xor (g3 (N - t)) (z (0, 0, t, N - t))) (z (0, 1, t, N - 1 - t)))
            (xor (z (0, 1, 0, N - 1)) (z (0, 0, 1, N - 1))) := by
      dsimp [g3]
      have he1 : N - (N - 1 - t) = t + 1 := by omega
      have he2 : N - (N - t) = t := by omega
      rw [he1, he2]; rfl
    rw [hstep]
    dsimp [g2]
    generalize z (0, 1, t, N - 1 - t) = Z1
    generalize z (0, 0, t, N - t) = Z0
    generalize g3 (N - t) = G3
    generalize xor (z (0, 1, 0, N - 1)) (z (0, 0, 1, N - 1)) = G11
    cases Z1 <;> cases Z0 <;> cases G3 <;> cases G11 <;> rfl
  -- 8-corner hexagon recurrence on face `u0 = 0`:
  have hhex : ∀ b1 b2 b3, b1 + b2 + b3 + 3 = N →
      d (0, b1 + 2, b2 + 1, b3) =
      xor (xor (xor (xor (d (0, b1 + 1, b2 + 2, b3))
                         (d (0, b1 + 2, b2, b3 + 1)))
                    (d (0, b1 + 1, b2, b3 + 2)))
               (d (0, b1, b2 + 2, b3 + 1)))
          (d (0, b1, b2 + 1, b3 + 2)) := by
    intro b1 b2 b3 hb
    have c0 := hd_k3 (0, b1, b2, b3) (by unfold ptSum; dsimp only; omega)
    have c1 := hd_k1 (2, b1, b2, b3) (by unfold ptSum; dsimp only; omega)
    have c2 := hd_k1 (0, b1 + 2, b2, b3) (by unfold ptSum; dsimp only; omega)
    have c3 := hd_k1 (0, b1, b2 + 2, b3) (by unfold ptSum; dsimp only; omega)
    have c4 := hd_k1 (0, b1, b2, b3 + 2) (by unfold ptSum; dsimp only; omega)
    have c5 := hd_k1 (1, b1 + 1, b2, b3) (by unfold ptSum; dsimp only; omega)
    have c6 := hd_k1 (1, b1, b2 + 1, b3) (by unfold ptSum; dsimp only; omega)
    have c7 := hd_k1 (1, b1, b2, b3 + 1) (by unfold ptSum; dsimp only; omega)
    unfold cornerXor at c0 c1 c2 c3 c4 c5 c6 c7
    dsimp only at c0 c1 c2 c3 c4 c5 c6 c7
    have s1 : b1 + 2 + 1 = b1 + 3 := by omega
    have s2 : b2 + 2 + 1 = b2 + 3 := by omega
    have s3 : b3 + 2 + 1 = b3 + 3 := by omega
    have s4 : b1 + 1 + 1 = b1 + 2 := by omega
    have s5 : b2 + 1 + 1 = b2 + 2 := by omega
    have s6 : b3 + 1 + 1 = b3 + 2 := by omega
    rw [s1] at c2; rw [s2] at c3; rw [s3] at c4
    rw [s4] at c5; rw [s5] at c6; rw [s6] at c7
    exact xor_8corners_hexagon _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c0 c1 c2 c3 c4 c5 c6 c7
  -- Face `u0 = 0` vanishes identically by strong induction on `u1`, then induction on `u2`:
  have hd_face0 : ∀ u1 u2, u1 + u2 ≤ N → d (0, u1, u2, N - u1 - u2) = false := by
    suffices ∀ m u1 u2, u1 ≤ m → u1 + u2 ≤ N → d (0, u1, u2, N - u1 - u2) = false by
      intro u1 u2 hle; exact this u1 u1 u2 (Nat.le_refl u1) hle
    intro m
    induction m with
    | zero =>
      intro u1 u2 hu1 hle
      have h0 : u1 = 0 := by omega
      subst h0
      simpa using hd_u1_0 u2 (by omega)
    | succ k ih =>
      intro u1 u2 hu1 hle
      by_cases hlt : u1 ≤ k
      · exact ih u1 u2 hlt hle
      · have hu1_eq : u1 = k + 1 := by omega
        subst hu1_eq
        cases k with
        | zero =>
          simpa using hd_u1_1 u2 (by omega)
        | succ r =>
          -- `u1 = r + 2`, induct on `u2`:
          induction u2 with
          | zero =>
            have hs : N - (r + 2) - 0 = N - (r + 2) := by omega
            rw [hs]; exact hd_u2_0 (r + 2) (by omega)
          | succ q ihq =>
            have hstep := hhex r q (N - (r + 2) - (q + 1)) (by omega)
            have e0 : N - (r + 2) - (q + 1) = N - (r + 1) - (q + 2) := by omega
            have e1 : N - (r + 2) - (q + 1) + 1 = N - (r + 2) - q := by omega
            have e2 : N - (r + 2) - (q + 1) + 2 = N - (r + 1) - q := by omega
            have e3 : N - (r + 2) - (q + 1) + 1 = N - r - (q + 2) := by omega
            have e4 : N - (r + 2) - (q + 1) + 2 = N - r - (q + 1) := by omega
            have z1 : d (0, r + 1, q + 2, N - (r + 2) - (q + 1)) = false := by
              rw [e0]; exact ih (r + 1) (q + 2) (by omega) (by omega)
            have z2 : d (0, r + 2, q, N - (r + 2) - (q + 1) + 1) = false := by
              rw [e1]; exact ihq (by omega)
            have z3 : d (0, r + 1, q, N - (r + 2) - (q + 1) + 2) = false := by
              rw [e2]; exact ih (r + 1) q (by omega) (by omega)
            have z4 : d (0, r, q + 2, N - (r + 2) - (q + 1) + 1) = false := by
              rw [e3]; exact ih r (q + 2) (by omega) (by omega)
            have z5 : d (0, r, q + 1, N - (r + 2) - (q + 1) + 2) = false := by
              rw [e4]; exact ih r (q + 1) (by omega) (by omega)
            rw [hstep, z1, z2, z3, z4, z5]; rfl
  -- Full simplex `T_N^(4)` vanishes by induction on `u0` via scale-1 corner:
  have hd_all : ∀ u0 u1 u2 u3, u0 + u1 + u2 + u3 = N → d (u0, u1, u2, u3) = false := by
    intro u0
    induction u0 with
    | zero =>
      intro u1 u2 u3 hsum
      have hu3 : u3 = N - u1 - u2 := by omega
      rw [hu3]; exact hd_face0 u1 u2 (by omega)
    | succ a ih =>
      intro u1 u2 u3 hsum
      have hc := hd_k1 (a, u1, u2, u3) (by unfold ptSum; dsimp only; omega)
      unfold cornerXor at hc; dsimp only at hc
      rw [ih (u1 + 1) u2 u3 (by omega), ih u1 (u2 + 1) u3 (by omega), ih u1 u2 (u3 + 1) (by omega)] at hc
      simpa using hc
  have hz_eq : ∀ u : SimplexPt, ptSum u = N → z u = pairFoldColoring g1 g2 g3 u := by
    intro u hu
    rcases u with ⟨u0, u1, u2, u3⟩
    have hdu := hd_all u0 u1 u2 u3 hu
    dsimp [d] at hdu
    revert hdu
    cases z (u0, u1, u2, u3) <;> cases pairFoldColoring g1 g2 g3 (u0, u1, u2, u3) <;> decide
  refine ⟨g1, g2, g3, hg1_0, hg2_0, hg2_1, hz_eq, ?_⟩
  intro k b hb
  unfold cornerXor
  have s0 : ptSum (b.1 + k, b.2.1, b.2.2.1, b.2.2.2) = N := by unfold ptSum at *; dsimp only at *; omega
  have s1 : ptSum (b.1, b.2.1 + k, b.2.2.1, b.2.2.2) = N := by unfold ptSum at *; dsimp only at *; omega
  have s2 : ptSum (b.1, b.2.1, b.2.2.1 + k, b.2.2.2) = N := by unfold ptSum at *; dsimp only at *; omega
  have s3 : ptSum (b.1, b.2.1, b.2.2.1, b.2.2.2 + k) = N := by unfold ptSum at *; dsimp only at *; omega
  rw [hz_eq _ s0, hz_eq _ s1, hz_eq _ s2, hz_eq _ s3]
  exact pairFoldColoring_annihilates_all_corners g1 g2 g3 k b

/-- Closed-form 3-bit dyadic odd-polarization coloring on `T_N^(4)` (for ALL `N`). -/
def zDyad (u : SimplexPt) : Bool :=
  xor (xor (decide (u.1 % 2 = 1)) (decide (((u.1 + u.2.1) / 2) % 2 = 1)))
      (decide (((u.1 + u.2.2.1) / 4) % 2 = 1))

def fDyad (u : SimplexPt) : Int := boolToSign (zDyad u)

private def zDyadMod8 (a0 a1 a2 : Nat) : Bool :=
  xor (xor (decide (a0 % 2 = 1)) (decide (((a0 + a1) % 8 / 2) % 2 = 1)))
      (decide (((a0 + a2) % 8 / 4) % 2 = 1))

private theorem zDyad_eq_mod8 (u : SimplexPt) :
    zDyad u = zDyadMod8 (u.1 % 8) (u.2.1 % 8) (u.2.2.1 % 8) := by
  unfold zDyad zDyadMod8
  have h1 : u.1 % 2 = (u.1 % 8) % 2 := by omega
  have h2 : ((u.1 + u.2.1) / 2) % 2 = ((u.1 % 8 + u.2.1 % 8) % 8 / 2) % 2 := by omega
  have h3 : ((u.1 + u.2.2.1) / 4) % 2 = ((u.1 % 8 + u.2.2.1 % 8) % 8 / 4) % 2 := by omega
  rw [h1, h2, h3]

private def checkDyadResidues : Bool :=
  (List.range 8).all fun r0 =>
  (List.range 8).all fun r1 =>
  (List.range 8).all fun r2 =>
  (List.range 7).all fun ki =>
    let k := ki + 1
    let c0 := boolToSign (zDyadMod8 ((r0 + k) % 8) r1 r2)
    let c1 := boolToSign (zDyadMod8 r0 ((r1 + k) % 8) r2)
    let c2 := boolToSign (zDyadMod8 r0 r1 ((r2 + k) % 8))
    let c3 := boolToSign (zDyadMod8 r0 r1 r2)
    let s := c0 + c1 + c2 + c3
    decide (s ≠ 4) && decide (s ≠ -4) &&
    (if k % 2 == 1 then decide (s ≠ 0) else decide (s = 0))

private theorem checkDyadResidues_ok : checkDyadResidues = true := by decide

/-- **Theorem 4.2 (`dyadic_three_bit_odd_polarization_K7_all_N`)**:
    For EVERY `N ∈ ℕ`, EVERY scale `1 ≤ k ≤ 7`, and EVERY base `b : SimplexPt`, the explicit
    3-bit dyadic coloring `fDyad` is line-free on `C(k, b)`, has `lineBal = 0` on EVERY odd scale
    `k ∈ {1, 3, 5, 7}`, and has `lineBal = 1` on EVERY even scale `k ∈ {2, 4, 6}`! -/
theorem dyadic_three_bit_odd_polarization_K7_all_N (k : Nat) (b : SimplexPt)
    (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    LineFree4 fDyad (simplexCorner k b) ∧
    (k % 2 = 1 → lineBal fDyad (simplexCorner k b) = 0) ∧
    (k % 2 = 0 → lineBal fDyad (simplexCorner k b) = 1) := by
  have h0 := List.all_eq_true.mp checkDyadResidues_ok (b.1 % 8) (List.mem_range.mpr (by omega))
  have h1 := List.all_eq_true.mp h0 (b.2.1 % 8) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (b.2.2.1 % 8) (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 (k - 1) (List.mem_range.mpr (by omega))
  have hk_eq : k - 1 + 1 = k := by omega
  dsimp only at h3
  rw [hk_eq] at h3
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  have hm0 : (b.1 + k) % 8 = (b.1 % 8 + k) % 8 := by omega
  have hm1 : (b.2.1 + k) % 8 = (b.2.1 % 8 + k) % 8 := by omega
  have hm2 : (b.2.2.1 + k) % 8 = (b.2.2.1 % 8 + k) % 8 := by omega
  have hsum_eq : lineSum4 fDyad (simplexCorner k b) =
      boolToSign (zDyadMod8 ((b.1 % 8 + k) % 8) (b.2.1 % 8) (b.2.2.1 % 8)) +
      boolToSign (zDyadMod8 (b.1 % 8) ((b.2.1 % 8 + k) % 8) (b.2.2.1 % 8)) +
      boolToSign (zDyadMod8 (b.1 % 8) (b.2.1 % 8) ((b.2.2.1 % 8 + k) % 8)) +
      boolToSign (zDyadMod8 (b.1 % 8) (b.2.1 % 8) (b.2.2.1 % 8)) := by
    unfold lineSum4 simplexCorner fDyad
    dsimp only
    rw [zDyad_eq_mod8, zDyad_eq_mod8, zDyad_eq_mod8, zDyad_eq_mod8]
    dsimp only
    rw [hm0, hm1, hm2]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hsum_eq]; exact h3.1.1
  · rw [hsum_eq]; exact h3.1.2
  · intro hodd
    have hpar := h3.2
    have hbeq : (k % 2 == 1) = true := beq_iff_eq.mpr hodd
    rw [hbeq] at hpar
    have hne : lineSum4 fDyad (simplexCorner k b) ≠ 0 := by
      rw [hsum_eq]; exact of_decide_eq_true hpar
    unfold lineBal
    split
    · exact absurd ‹_› hne
    · rfl
  · intro heven
    have hpar := h3.2
    have hbeq : (k % 2 == 1) = false := beq_eq_false_iff_ne.mpr (by omega)
    rw [hbeq] at hpar
    have heq : lineSum4 fDyad (simplexCorner k b) = 0 := by
      rw [hsum_eq]; exact of_decide_eq_true hpar
    unfold lineBal
    split
    · rfl
    · exact absurd heq ‹_›

/-- All scale-`k` corners of `T_N^(4)`. -/
def simplexScaleCorners (N k : Nat) : List (Line4 SimplexPt) :=
  let rem := N - k
  (List.range (rem + 1)).flatMap fun a =>
    (List.range (rem + 1 - a)).flatMap fun b =>
      (List.range (rem + 1 - a - b)).map fun c =>
        simplexCorner k (a, b, c, rem - a - b - c)

private theorem mem_simplexScaleCorners (N k : Nat) (b : SimplexPt) (h : ptSum b + k = N) :
    simplexCorner k b ∈ simplexScaleCorners N k := by
  unfold simplexScaleCorners
  rcases b with ⟨a, b1, c, d⟩
  unfold ptSum at h; dsimp only at h
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b1, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_map.mpr
  refine ⟨c, List.mem_range.mpr (by omega), ?_⟩
  have hd : N - k - a - b1 - c = d := by omega
  rw [hd]

/-- The 18 inclusion-minimal even-base dyadic `{2, 4, 8}` zero-weight catalyst corners on `T_8^(4)`. -/
def dyadicT8CatalystsSpec : List (Nat × SimplexPt) :=
  [ (2, (0, 0, 4, 2)), (2, (0, 0, 6, 0)), (2, (0, 4, 0, 2)), (2, (0, 6, 0, 0)),
    (2, (2, 0, 2, 2)), (2, (2, 0, 4, 0)), (2, (2, 2, 0, 2)), (2, (2, 4, 0, 0)),
    (2, (4, 0, 0, 2)), (2, (6, 0, 0, 0)),
    (4, (0, 0, 2, 2)), (4, (0, 2, 0, 2)), (4, (0, 2, 2, 0)), (4, (2, 0, 0, 2)),
    (4, (2, 0, 2, 0)), (4, (2, 2, 0, 0)), (4, (4, 0, 0, 0)),
    (8, (0, 0, 0, 0)) ]

/-- Pure odd-scale Layer-3 catalyst rule on `T_8^(4)`:
    weight `1` ONLY on scale-1 & scale-3 corners, weight `0` on the 18 dyadic `{2, 4, 8}` catalysts,
    threshold `bound = 1`! -/
def dyadicT8OddScaleRule : ForcingRule SimplexPt where
  weightedLines := (simplexScaleCorners 8 1 ++ simplexScaleCorners 8 3).map (fun L => (L, 1))
  catalystLines := dyadicT8CatalystsSpec.map (fun p => simplexCorner p.1 p.2)
  bound := 1

private def getG4 (b1 b2 b3 b4 : Bool) : Nat → Bool
  | 0 => false | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4

private def dyadicCatalystTriples : List (Nat × Nat × Nat × Nat) :=
  [ (1, 0, 2, 1), (1, 0, 3, 0), (1, 2, 0, 1), (1, 3, 0, 0),
    (1, 1, 2, 2), (1, 1, 3, 1), (1, 2, 1, 2), (1, 3, 1, 1),
    (1, 2, 2, 3), (1, 3, 3, 3),
    (2, 0, 1, 1), (2, 1, 0, 1), (2, 1, 1, 0), (2, 1, 1, 2),
    (2, 1, 2, 1), (2, 2, 1, 1), (2, 2, 2, 2),
    (4, 0, 0, 0) ]

private def checkDyadic12BitTrap : Bool :=
  forAllBool fun a1 => forAllBool fun a2 => forAllBool fun a3 => forAllBool fun a4 =>
  forAllBool fun b1 => forAllBool fun b2 => forAllBool fun b3 => forAllBool fun b4 =>
  forAllBool fun c1 => forAllBool fun c2 => forAllBool fun c3 => forAllBool fun c4 =>
    let h1 := getG4 a1 a2 a3 a4
    let h2 := getG4 b1 b2 b3 b4
    let h3 := getG4 c1 c2 c3 c4
    dyadicCatalystTriples.any fun (s, A, B, C) =>
      let d1 := xor (h1 (A + s)) (h1 A)
      let d2 := xor (h2 (B + s)) (h2 B)
      let d3 := xor (h3 (C + s)) (h3 C)
      (d1 == d2) && (d2 == d3)

private theorem checkDyadic12BitTrap_ok : checkDyadic12BitTrap = true := by decide

private theorem even_catalyst_mono_of_equal_deltas
    (g1 g2 g3 : Nat → Bool) (s c0 c1 c2 c3 : Nat)
    (h12 : xor (g1 (2 * (c0 + c1 + s))) (g1 (2 * (c0 + c1))) =
           xor (g2 (2 * (c0 + c2 + s))) (g2 (2 * (c0 + c2))))
    (h23 : xor (g2 (2 * (c0 + c2 + s))) (g2 (2 * (c0 + c2))) =
           xor (g3 (2 * (c0 + c3 + s))) (g3 (2 * (c0 + c3)))) :
    let z : SimplexPt → Bool := fun u => xor (decide (u.1 % 2 = 1)) (pairFoldColoring g1 g2 g3 u)
    let L := simplexCorner (2 * s) (2 * c0, 2 * c1, 2 * c2, 2 * c3)
    z L.1 = z L.2.1 ∧ z L.2.1 = z L.2.2.1 ∧ z L.2.2.1 = z L.2.2.2 := by
  intro z L
  have hm0 : (2 * c0 + 2 * s) % 2 = 0 := by omega
  have hm1 : (2 * c0) % 2 = 0 := by omega
  have eA : 2 * c0 + 2 * s + 2 * c1 = 2 * (c0 + c1 + s) := by omega
  have eA' : 2 * c0 + (2 * c1 + 2 * s) = 2 * (c0 + c1 + s) := by omega
  have eA0 : 2 * c0 + 2 * c1 = 2 * (c0 + c1) := by omega
  have eB : 2 * c0 + 2 * s + 2 * c2 = 2 * (c0 + c2 + s) := by omega
  have eB' : 2 * c0 + (2 * c2 + 2 * s) = 2 * (c0 + c2 + s) := by omega
  have eB0 : 2 * c0 + 2 * c2 = 2 * (c0 + c2) := by omega
  have eC : 2 * c0 + 2 * s + 2 * c3 = 2 * (c0 + c3 + s) := by omega
  have eC' : 2 * c0 + (2 * c3 + 2 * s) = 2 * (c0 + c3 + s) := by omega
  have eC0 : 2 * c0 + 2 * c3 = 2 * (c0 + c3) := by omega
  dsimp only [z, L, simplexCorner, pairFoldColoring]
  rw [hm0, hm1, eA, eA', eA0, eB, eB', eB0, eC, eC', eC0]
  have hd0 : decide (0 = 1) = false := rfl
  rw [hd0]
  simp only [Bool.false_xor]
  revert h12 h23
  cases g1 (2 * (c0 + c1 + s)) <;> cases g1 (2 * (c0 + c1)) <;>
  cases g2 (2 * (c0 + c2 + s)) <;> cases g2 (2 * (c0 + c2)) <;>
  cases g3 (2 * (c0 + c3 + s)) <;> cases g3 (2 * (c0 + c3)) <;> decide

private theorem evalWeighted_unit_zero_imp {V : Type} (f : V → Int) :
    ∀ (ls : List (Line4 V)),
      evalWeighted f (ls.map (fun L => (L, 1))) = 0 →
      ∀ L ∈ ls, lineBal f L = 0
  | [], _, _, hm => nomatch hm
  | L0 :: rest, hz, L, hm => by
    simp only [List.map_cons, evalWeighted, Nat.one_mul] at hz
    rcases List.mem_cons.mp hm with rfl | hrest
    · omega
    · exact evalWeighted_unit_zero_imp f rest (by omega) L hrest

private theorem mem_of_getElem? {α : Type} : ∀ (l : List α) (n : Nat) (x : α), l[n]? = some x → x ∈ l
  | [], _, _, h => nomatch h
  | a :: _, 0, x, h => by injection h with h; subst h; exact List.Mem.head _
  | _ :: xs, n + 1, x, h => List.Mem.tail _ (mem_of_getElem? xs n x h)

private theorem evalWeightedF2_unit_zero_of_all {V : Type} (z : V → Bool) :
    ∀ (ls : List (Line4 V)),
      (∀ L ∈ ls, f2LineEven z L = 0) →
      evalWeightedF2 z (ls.map (fun L => (L, 1))) = 0
  | [], _ => rfl
  | L0 :: rest, hall => by
    simp only [List.map_cons, evalWeightedF2, Nat.one_mul,
      hall L0 (List.Mem.head _),
      evalWeightedF2_unit_zero_of_all z rest (fun L hL => hall L (List.Mem.tail _ hL))]

private theorem f2LineEven_simplexCorner (z : SimplexPt → Bool) (k : Nat) (b : SimplexPt) :
    f2LineEven z (simplexCorner k b) = if cornerXor z k b = false then 1 else 0 := rfl

private theorem cornerXor_zOdd_of_odd_scale (k : Nat) (hk : k % 2 = 1) (b : SimplexPt) :
    cornerXor (fun u => decide (u.1 % 2 = 1)) k b = true := by
  unfold cornerXor
  dsimp only
  have hm : (b.1 + k) % 2 = 1 - b.1 % 2 := by omega
  rw [hm]
  cases hbm : b.1 % 2 with
  | zero => decide
  | succ r =>
    have hr : r = 0 := by omega
    subst hr; decide

private theorem f2LineEven_zOdd_of_odd_scale (k : Nat) (hk : k % 2 = 1) (b : SimplexPt) :
    f2LineEven (fun u => decide (u.1 % 2 = 1)) (simplexCorner k b) = 0 := by
  rw [f2LineEven_simplexCorner, cornerXor_zOdd_of_odd_scale k hk b]
  rfl

private theorem simplexScaleCorners_mem_form (N k : Nat) (L : Line4 SimplexPt)
    (hL : L ∈ simplexScaleCorners N k) :
    ∃ b : SimplexPt, L = simplexCorner k b := by
  unfold simplexScaleCorners at hL
  rcases List.mem_flatMap.mp hL with ⟨a, _, ha⟩
  rcases List.mem_flatMap.mp ha with ⟨b, _, hb⟩
  rcases List.mem_map.mp hb with ⟨c, _, rfl⟩
  exact ⟨(a, b, c, N - k - a - b - c), rfl⟩

private theorem checkZOddZero :
    dyadicT8OddScaleRule.evalF2 (fun u => decide (u.1 % 2 = 1)) = 0 := by
  unfold ForcingRule.evalF2 dyadicT8OddScaleRule
  dsimp only
  apply evalWeightedF2_unit_zero_of_all
  intro L hL
  rcases List.mem_append.mp hL with h1 | h3
  · rcases simplexScaleCorners_mem_form 8 1 L h1 with ⟨b, rfl⟩
    exact f2LineEven_zOdd_of_odd_scale 1 rfl b
  · rcases simplexScaleCorners_mem_form 8 3 L h3 with ⟨b, rfl⟩
    exact f2LineEven_zOdd_of_odd_scale 3 rfl b

/-- **Theorem 4.3 (`pure_odd_scale_dyadic_catalyst_T8_strictly_non_parity`)**:
    Breaking the Layer-2 Odd-Scale Polarization Barrier on `T_8^(4)`:
    `dyadicT8OddScaleRule` (weighting ONLY odd scales `{1, 3}`, using ONLY the 18 minimal even-base
    dyadic `{2, 4, 8}` corners as zero-weight catalysts, threshold `bound = 1`) is `StrictlyNonParity`
    (`Sound ∧ ¬ F2Sound`), proving `B_1(f) + B_3(f) ≥ 1` on every `[1..8]`-corner-free coloring of `T_8^(4)`! -/
theorem pure_odd_scale_dyadic_catalyst_T8_strictly_non_parity :
    dyadicT8OddScaleRule.StrictlyNonParity := by
  constructor
  · apply ForcingRule.catalyst_monochromatic_trap_sound
    intro f hf hwl hlt
    have hev0 : evalWeighted f ((simplexScaleCorners 8 1 ++ simplexScaleCorners 8 3).map (fun L => (L, 1))) = 0 := by
      unfold ForcingRule.eval dyadicT8OddScaleRule at hlt
      dsimp only at hlt
      omega
    have hbal0 := evalWeighted_unit_zero_imp f _ hev0
    let zf : SimplexPt → Bool := fun u => signToBool (f u)
    have hzf_eq : ∀ u, boolToSign (zf u) = f u := fun u => boolToSign_signToBool (hf u)
    let z' : SimplexPt → Bool := fun u => xor (zf u) (decide (u.1 % 2 = 1))
    -- Every scale-1 and scale-3 corner of T_8^(4) has `cornerXor z' k b = false`:
    have hz_xor_odd : ∀ k, (k = 1 ∨ k = 3) → ∀ b : SimplexPt, ptSum b + k = 8 →
        cornerXor z' k b = false := by
      intro k hk b hb
      have hmem : simplexCorner k b ∈ simplexScaleCorners 8 1 ++ simplexScaleCorners 8 3 := by
        rcases hk with rfl | rfl
        · exact List.mem_append_left _ (mem_simplexScaleCorners 8 1 b hb)
        · exact List.mem_append_right _ (mem_simplexScaleCorners 8 3 b hb)
      have hlf : LineFree4 f (simplexCorner k b) := by
        have hmemw : (simplexCorner k b, 1) ∈ dyadicT8OddScaleRule.weightedLines :=
          List.mem_map.mpr ⟨simplexCorner k b, hmem, rfl⟩
        exact hwl (simplexCorner k b, 1) hmemw
      have hbal : lineBal f (simplexCorner k b) = 0 := hbal0 (simplexCorner k b) hmem
      have hf2e : f2LineEven zf (simplexCorner k b) = 0 := by
        have h1 := lineFree_lineBal_eq_f2LineEven f (simplexCorner k b)
          (hf _) (hf _) (hf _) (hf _) hlf
        rw [← h1]; exact hbal
      have hzf_true : cornerXor zf k b = true := by
        rw [f2LineEven_simplexCorner] at hf2e
        cases hx : cornerXor zf k b with
        | true => rfl
        | false => rw [hx] at hf2e; cases hf2e
      have hodd_true : cornerXor (fun u => decide (u.1 % 2 = 1)) k b = true :=
        cornerXor_zOdd_of_odd_scale k (by rcases hk with rfl | rfl <;> rfl) b
      dsimp [z']
      rw [cornerXor_xor, hzf_true, hodd_true]; rfl
    rcases simplex4_f2_kernel_characterization_all_N 8 (by decide) z'
      (hz_xor_odd 1 (Or.inl rfl)) (hz_xor_odd 3 (Or.inr rfl)) with
      ⟨g1, g2, g3, _, _, _, hz'_eq, _⟩
    -- Extract the 12 even-index normalized bits `h_i(r) = g_i(2*r) ⊕ g_i(0)` for `r = 1..4`:
    let h1 : Nat → Bool := fun r => xor (g1 (2 * r)) (g1 0)
    let h2 : Nat → Bool := fun r => xor (g2 (2 * r)) (g2 0)
    let h3 : Nat → Bool := fun r => xor (g3 (2 * r)) (g3 0)
    have htrap := checkDyadic12BitTrap_ok
    have htrap := forAllBool_spec _ htrap (h1 1)
    have htrap := forAllBool_spec _ htrap (h1 2)
    have htrap := forAllBool_spec _ htrap (h1 3)
    have htrap := forAllBool_spec _ htrap (h1 4)
    have htrap := forAllBool_spec _ htrap (h2 1)
    have htrap := forAllBool_spec _ htrap (h2 2)
    have htrap := forAllBool_spec _ htrap (h2 3)
    have htrap := forAllBool_spec _ htrap (h2 4)
    have htrap := forAllBool_spec _ htrap (h3 1)
    have htrap := forAllBool_spec _ htrap (h3 2)
    have htrap := forAllBool_spec _ htrap (h3 3)
    have htrap := forAllBool_spec _ htrap (h3 4)
    have hmatch_g : ∀ (gi : Nat → Bool) (r : Nat), r ≤ 4 →
        getG4 (xor (gi 2) (gi 0)) (xor (gi 4) (gi 0)) (xor (gi 6) (gi 0)) (xor (gi 8) (gi 0)) r =
        xor (gi (2 * r)) (gi 0) := by
      intro gi r hr
      match r with
      | 0 => simp [getG4]
      | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl
      | _ + 5 => omega
    have hdelta_eq : ∀ (gi : Nat → Bool) (A s : Nat), A + s ≤ 4 →
        xor (getG4 (xor (gi 2) (gi 0)) (xor (gi 4) (gi 0)) (xor (gi 6) (gi 0)) (xor (gi 8) (gi 0)) (A + s))
            (getG4 (xor (gi 2) (gi 0)) (xor (gi 4) (gi 0)) (xor (gi 6) (gi 0)) (xor (gi 8) (gi 0)) A) =
        xor (gi (2 * (A + s))) (gi (2 * A)) := by
      intro gi A s hAs
      rw [hmatch_g gi (A + s) hAs, hmatch_g gi A (by omega)]
      cases gi (2 * (A + s)) <;> cases gi (2 * A) <;> cases gi 0 <;> rfl
    -- Helper to close any of the 18 explicit catalyst cases:
    have close_cat : ∀ (s c0 c1 c2 c3 : Nat),
        c0 + c1 + c2 + c3 + s = 4 →
        simplexCorner (2 * s) (2 * c0, 2 * c1, 2 * c2, 2 * c3) ∈ dyadicT8OddScaleRule.catalystLines →
        ((xor (getG4 (h1 1) (h1 2) (h1 3) (h1 4) (c0 + c1 + s)) (getG4 (h1 1) (h1 2) (h1 3) (h1 4) (c0 + c1)) ==
          xor (getG4 (h2 1) (h2 2) (h2 3) (h2 4) (c0 + c2 + s)) (getG4 (h2 1) (h2 2) (h2 3) (h2 4) (c0 + c2))) &&
         (xor (getG4 (h2 1) (h2 2) (h2 3) (h2 4) (c0 + c2 + s)) (getG4 (h2 1) (h2 2) (h2 3) (h2 4) (c0 + c2)) ==
          xor (getG4 (h3 1) (h3 2) (h3 3) (h3 4) (c0 + c3 + s)) (getG4 (h3 1) (h3 2) (h3 3) (h3 4) (c0 + c3)))) = true →
        ∃ M ∈ dyadicT8OddScaleRule.catalystLines,
          f M.1 = f M.2.1 ∧ f M.2.1 = f M.2.2.1 ∧ f M.2.2.1 = f M.2.2.2 := by
      intro s c0 c1 c2 c3 hsum hmem hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨hd12, hd23⟩
      dsimp [h1, h2, h3] at hd12 hd23
      rw [hdelta_eq g1 (c0 + c1) s (by omega), hdelta_eq g2 (c0 + c2) s (by omega)] at hd12
      rw [hdelta_eq g2 (c0 + c2) s (by omega), hdelta_eq g3 (c0 + c3) s (by omega)] at hd23
      have hmono := even_catalyst_mono_of_equal_deltas g1 g2 g3 s c0 c1 c2 c3 hd12 hd23
      let M := simplexCorner (2 * s) (2 * c0, 2 * c1, 2 * c2, 2 * c3)
      have hz_is : ∀ u, ptSum u = 8 →
          zf u = xor (decide (u.1 % 2 = 1)) (pairFoldColoring g1 g2 g3 u) := by
        intro u hu
        have hzu := hz'_eq u hu
        dsimp [z'] at hzu
        revert hzu
        cases zf u <;> cases decide (u.1 % 2 = 1) <;> cases pairFoldColoring g1 g2 g3 u <;> decide
      have hf_eq : ∀ u, ptSum u = 8 →
          f u = boolToSign (xor (decide (u.1 % 2 = 1)) (pairFoldColoring g1 g2 g3 u)) := by
        intro u hu; rw [← hzf_eq u, hz_is u hu]
      refine ⟨M, hmem, ?_, ?_, ?_⟩
      · rw [hf_eq M.1 (by unfold M simplexCorner ptSum; dsimp only; omega),
            hf_eq M.2.1 (by unfold M simplexCorner ptSum; dsimp only; omega)]
        exact congrArg boolToSign hmono.1
      · rw [hf_eq M.2.1 (by unfold M simplexCorner ptSum; dsimp only; omega),
            hf_eq M.2.2.1 (by unfold M simplexCorner ptSum; dsimp only; omega)]
        exact congrArg boolToSign hmono.2.1
      · rw [hf_eq M.2.2.1 (by unfold M simplexCorner ptSum; dsimp only; omega),
            hf_eq M.2.2.2 (by unfold M simplexCorner ptSum; dsimp only; omega)]
        exact congrArg boolToSign hmono.2.2
    -- Unpack which of the 18 triples fired in `htrap`:
    dsimp only [dyadicCatalystTriples] at htrap
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at htrap
    rcases htrap with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact close_cat 1 0 0 2 1 (by decide) (List.mem_map.mpr ⟨(2, (0,0,4,2)), mem_of_getElem? dyadicT8CatalystsSpec 0 _ rfl, rfl⟩) h
    · exact close_cat 1 0 0 3 0 (by decide) (List.mem_map.mpr ⟨(2, (0,0,6,0)), mem_of_getElem? dyadicT8CatalystsSpec 1 _ rfl, rfl⟩) h
    · exact close_cat 1 0 2 0 1 (by decide) (List.mem_map.mpr ⟨(2, (0,4,0,2)), mem_of_getElem? dyadicT8CatalystsSpec 2 _ rfl, rfl⟩) h
    · exact close_cat 1 0 3 0 0 (by decide) (List.mem_map.mpr ⟨(2, (0,6,0,0)), mem_of_getElem? dyadicT8CatalystsSpec 3 _ rfl, rfl⟩) h
    · exact close_cat 1 1 0 1 1 (by decide) (List.mem_map.mpr ⟨(2, (2,0,2,2)), mem_of_getElem? dyadicT8CatalystsSpec 4 _ rfl, rfl⟩) h
    · exact close_cat 1 1 0 2 0 (by decide) (List.mem_map.mpr ⟨(2, (2,0,4,0)), mem_of_getElem? dyadicT8CatalystsSpec 5 _ rfl, rfl⟩) h
    · exact close_cat 1 1 1 0 1 (by decide) (List.mem_map.mpr ⟨(2, (2,2,0,2)), mem_of_getElem? dyadicT8CatalystsSpec 6 _ rfl, rfl⟩) h
    · exact close_cat 1 1 2 0 0 (by decide) (List.mem_map.mpr ⟨(2, (2,4,0,0)), mem_of_getElem? dyadicT8CatalystsSpec 7 _ rfl, rfl⟩) h
    · exact close_cat 1 2 0 0 1 (by decide) (List.mem_map.mpr ⟨(2, (4,0,0,2)), mem_of_getElem? dyadicT8CatalystsSpec 8 _ rfl, rfl⟩) h
    · exact close_cat 1 3 0 0 0 (by decide) (List.mem_map.mpr ⟨(2, (6,0,0,0)), mem_of_getElem? dyadicT8CatalystsSpec 9 _ rfl, rfl⟩) h
    · exact close_cat 2 0 0 1 1 (by decide) (List.mem_map.mpr ⟨(4, (0,0,2,2)), mem_of_getElem? dyadicT8CatalystsSpec 10 _ rfl, rfl⟩) h
    · exact close_cat 2 0 1 0 1 (by decide) (List.mem_map.mpr ⟨(4, (0,2,0,2)), mem_of_getElem? dyadicT8CatalystsSpec 11 _ rfl, rfl⟩) h
    · exact close_cat 2 0 1 1 0 (by decide) (List.mem_map.mpr ⟨(4, (0,2,2,0)), mem_of_getElem? dyadicT8CatalystsSpec 12 _ rfl, rfl⟩) h
    · exact close_cat 2 1 0 0 1 (by decide) (List.mem_map.mpr ⟨(4, (2,0,0,2)), mem_of_getElem? dyadicT8CatalystsSpec 13 _ rfl, rfl⟩) h
    · exact close_cat 2 1 0 1 0 (by decide) (List.mem_map.mpr ⟨(4, (2,0,2,0)), mem_of_getElem? dyadicT8CatalystsSpec 14 _ rfl, rfl⟩) h
    · exact close_cat 2 1 1 0 0 (by decide) (List.mem_map.mpr ⟨(4, (2,2,0,0)), mem_of_getElem? dyadicT8CatalystsSpec 15 _ rfl, rfl⟩) h
    · exact close_cat 2 2 0 0 0 (by decide) (List.mem_map.mpr ⟨(4, (4,0,0,0)), mem_of_getElem? dyadicT8CatalystsSpec 16 _ rfl, rfl⟩) h
    · exact close_cat 4 0 0 0 0 (by decide) (List.mem_map.mpr ⟨(8, (0,0,0,0)), mem_of_getElem? dyadicT8CatalystsSpec 17 _ rfl, rfl⟩) h
  · intro hf2
    have hge := hf2 (fun u => decide (u.1 % 2 = 1))
    rw [checkZOddZero] at hge
    dsimp [dyadicT8OddScaleRule] at hge
    omega

-- =============================================================================
-- SECTION 5: MULTI-COLOR `HJ(3, 3)` POTTS RAINBOW DUALITY & `CHJ_sym(3, 3) > 7`
-- =============================================================================

/-- Ordered 3-point hyperedge (for `HJ(3, 3)` and `T_N^(3)`). -/
abbrev Line3 (V : Type) := V × V × V

/-- Exact integer 3-color Potts inner product: `2` if equal, `-1` if distinct. -/
def pottsPair3 (a b : Fin 3) : Int := if a = b then 2 else -1

/-- Total pairwise 3-color Potts correlation along a 3-line. -/
def pottsCorr3 {V : Type} (c : V → Fin 3) (L : Line3 V) : Int :=
  pottsPair3 (c L.1) (c L.2.1) + pottsPair3 (c L.1) (c L.2.2) + pottsPair3 (c L.2.1) (c L.2.2)

/-- Non-monochromatic 3-line under a 3-coloring `c`. -/
def LineFree3 {V : Type} (c : V → Fin 3) (L : Line3 V) : Prop :=
  ¬ (c L.1 = c L.2.1 ∧ c L.2.1 = c L.2.2)

/-- Rainbow `(1, 1, 1)` indicator `e_L^{rainbow}(c) ∈ {0, 1}`. -/
def rainbowInd3 {V : Type} (c : V → Fin 3) (L : Line3 V) : Nat :=
  if c L.1 ≠ c L.2.1 ∧ c L.1 ≠ c L.2.2 ∧ c L.2.1 ≠ c L.2.2 then 1 else 0

/-- Monochromatic `(3, 0, 0)` indicator `m_L(c) ∈ {0, 1}`. -/
def monoInd3 {V : Type} (c : V → Fin 3) (L : Line3 V) : Nat :=
  if c L.1 = c L.2.1 ∧ c L.2.1 = c L.2.2 then 1 else 0

/-- `F_3` zero-sum indicator `e_L^{F_3}(c) = 1[c(L_0) + c(L_1) + c(L_2) ≡ 0 (mod 3)]`. -/
def f3LineZero {V : Type} (c : V → Fin 3) (L : Line3 V) : Nat :=
  if ((c L.1).val + (c L.2.1).val + (c L.2.2).val) % 3 = 0 then 1 else 0

private theorem fin3_cases (P : Fin 3 → Prop)
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) :
    ∀ x : Fin 3, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨_ + 3, h⟩ => absurd h (by omega)

/-- **Theorem 5.1 (`hj33_potts_rainbow_duality_and_f3_obstruction`)**:
    Exact isomorphism between `HJ(4, 2)` over `F_2` and `HJ(3, 3)` over `F_3`:
    1. On every line-free 3-line `L`, `pottsCorr3 c L = -3 * rainbowInd3 c L`
       (zero correlation on `(2, 1, 0)` skewed lines, `-3` on `(1, 1, 1)` rainbow lines!).
    2. For EVERY unrestricted 3-coloring `c : V → Fin 3`, `f3LineZero c L = rainbowInd3 c L + monoInd3 c L`. -/
theorem hj33_potts_rainbow_duality_and_f3_obstruction {V : Type} (c : V → Fin 3) (L : Line3 V) :
    (LineFree3 c L → pottsCorr3 c L = -3 * (rainbowInd3 c L : Int)) ∧
    f3LineZero c L = rainbowInd3 c L + monoInd3 c L := by
  have h : ∀ a b d : Fin 3,
      (¬ (a = b ∧ b = d) →
        pottsPair3 a b + pottsPair3 a d + pottsPair3 b d =
        -3 * ((if a ≠ b ∧ a ≠ d ∧ b ≠ d then 1 else 0 : Nat) : Int)) ∧
      (if (a.val + b.val + d.val) % 3 = 0 then 1 else 0) =
      (if a ≠ b ∧ a ≠ d ∧ b ≠ d then 1 else 0) + (if a = b ∧ b = d then 1 else 0) := by
    intro a b d
    revert d; apply fin3_cases <;> (revert b; apply fin3_cases <;> (revert a; apply fin3_cases <;> decide))
  exact h (c L.1) (c L.2.1) (c L.2.2)

abbrev SimplexPt3 := Nat × Nat × Nat

def simplexCorner3 (k : Nat) (b : SimplexPt3) : Line3 SimplexPt3 :=
  ((b.1 + k, b.2.1, b.2.2), (b.1, b.2.1 + k, b.2.2), (b.1, b.2.1, b.2.2 + k))

/-- **Theorem 5.2 (`f3_simplex3_affine_gauge_invariance`)**:
    Adding any 2-parameter `F_3` affine kernel element `α + β * (u_1 + 2 * u_2) (mod 3)` preserves
    `f3LineZero` identically on EVERY corner `C(k, b)` of `T_N^(3)` (certifying `corank_F3(T_N^(3)) ≥ 2`
    and justifying the `T_8^(3)` gauge fix `c(4,2,2) = c(3,2,3) = 0`)! -/
theorem f3_simplex3_affine_gauge_invariance (c : SimplexPt3 → Fin 3) (α β k : Nat) (b : SimplexPt3) :
    let c' : SimplexPt3 → Fin 3 := fun u => ⟨((c u).val + α + β * (u.2.1 + 2 * u.2.2)) % 3, by omega⟩
    f3LineZero c' (simplexCorner3 k b) = f3LineZero c (simplexCorner3 k b) := by
  intro c'
  unfold f3LineZero simplexCorner3
  dsimp only [c']
  have hmod :
      (((c (b.1 + k, b.2.1, b.2.2)).val + α + β * (b.2.1 + 2 * b.2.2)) % 3 +
       ((c (b.1, b.2.1 + k, b.2.2)).val + α + β * (b.2.1 + k + 2 * b.2.2)) % 3 +
       ((c (b.1, b.2.1, b.2.2 + k)).val + α + β * (b.2.1 + 2 * (b.2.2 + k))) % 3) % 3 =
      ((c (b.1 + k, b.2.1, b.2.2)).val +
       (c (b.1, b.2.1 + k, b.2.2)).val +
       (c (b.1, b.2.1, b.2.2 + k)).val) % 3 := by
    have h1 : β * (b.2.1 + k + 2 * b.2.2) = β * (b.2.1 + 2 * b.2.2) + β * k := by
      have : b.2.1 + k + 2 * b.2.2 = (b.2.1 + 2 * b.2.2) + k := by omega
      rw [this, Nat.mul_add]
    have h2 : β * (b.2.1 + 2 * (b.2.2 + k)) = β * (b.2.1 + 2 * b.2.2) + 2 * (β * k) := by
      have : b.2.1 + 2 * (b.2.2 + k) = (b.2.1 + 2 * b.2.2) + 2 * k := by omega
      rw [this, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm β 2, Nat.mul_assoc]
    rw [h1, h2]
    omega
  rw [hmod]

private def listGetD {α : Type} (dflt : α) : List α → Nat → α
  | [], _ => dflt
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetD dflt xs n

/-- Explicit 36-trit nowhere-zero `F_3`-coboundary witness on `T_7^(3)`. -/
def t7Witness2D : List (List Nat) :=
  [ [0, 1, 0, 1, 0, 1, 0, 1],
    [1, 0, 0, 1, 0, 0, 1],
    [1, 2, 1, 0, 2, 0],
    [1, 1, 1, 0, 0],
    [2, 2, 1, 2],
    [0, 1, 1],
    [1, 0],
    [0] ]

def cT7Witness (u : SimplexPt3) : Fin 3 :=
  let v := listGetD 0 (listGetD [] t7Witness2D u.1) u.2.1
  ⟨v % 3, by omega⟩

def allT7Corners3 : List (Line3 SimplexPt3) :=
  (List.range 7).flatMap fun ki =>
    let k := ki + 1
    let rem := 7 - k
    (List.range (rem + 1)).flatMap fun a =>
      (List.range (rem + 1 - a)).map fun b =>
        simplexCorner3 k (a, b, rem - a - b)

/-- **Theorem 5.3 (`chj_sym_33_gt_7_witness`)**:
    Pure-kernel verification that `cT7Witness` avoids BOTH monochromatic and rainbow corners
    across all `84` corners of `T_7^(3)` (`f3LineZero = 0` everywhere), proving `CHJ_sym(3, 3) > 7`! -/
theorem chj_sym_33_gt_7_witness :
    allT7Corners3.length = 84 ∧
    (∀ L ∈ allT7Corners3, f3LineZero cT7Witness L = 0 ∧ LineFree3 cT7Witness L ∧ rainbowInd3 cT7Witness L = 0) := by
  have hall : allT7Corners3.all (fun L => decide (f3LineZero cT7Witness L = 0)) = true := by decide
  refine ⟨by decide, ?_⟩
  intro L hL
  have hz : f3LineZero cT7Witness L = 0 := of_decide_eq_true (List.all_eq_true.mp hall L hL)
  have hobs := (hj33_potts_rainbow_duality_and_f3_obstruction cT7Witness L).2
  rw [hz] at hobs
  have hrb : rainbowInd3 cT7Witness L = 0 := by omega
  have hmn : monoInd3 cT7Witness L = 0 := by omega
  have hlf : LineFree3 cT7Witness L := by
    intro hmono
    unfold monoInd3 at hmn
    simp [hmono] at hmn
  exact ⟨hz, hlf, hrb⟩

-- =============================================================================
-- SECTION 6: ASYMPTOTIC ZERO-SLACK SATURATION OF ODD-WINDOW SOS AT `K = 10` (MOD 11)
-- =============================================================================

/-- Mod-11 linear automaton table (`colMod11`, `[1..10]`-line-free on `[4]^n` for all `n`). -/
def colMod11Table : List Bool :=
  [false, true, true, true, false, true, false, false, true, false, false]

private def mod11Sign (r : Nat) : Int :=
  boolToSign (listGetD false colMod11Table (r % 11))

private def mod11WindowSum (b d : Nat) : Int :=
  ((List.range 11).map (fun j => mod11Sign (b + j * d))).sum

private def mod11ScaleBalCount (k : Nat) : Nat :=
  (List.range 11).countP fun b =>
    let s := mod11Sign b + mod11Sign (b + k) + mod11Sign (b + 2 * k) + mod11Sign (b + 3 * k)
    decide (s = 0)

private def mod11ScaleAllLineFree (k : Nat) : Bool :=
  (List.range 11).all fun b =>
    let s := mod11Sign b + mod11Sign (b + k) + mod11Sign (b + 2 * k) + mod11Sign (b + 3 * k)
    decide (s ≠ 4) && decide (s ≠ -4)

/-- **Theorem 6.1 (`mod11_saturates_odd_window_11_unit_squares`)**:
    Asymptotic sharpness of the Extended Odd-Window Integer Parity SOS bound (`odd_window_simplex_upper_bound`)
    at the Mod-11 lower-bound floor `K = 10` (`q = [1^11]`, `L = 10`, `Q_0 = 11`):
    1. Every scale `k ∈ {1, ..., 10}` is 100% line-free and has EXACT balanced count `3 / 11`.
    2. Every 11-point window along every step `d ∈ {1, ..., 10}` and start `b ∈ {0, ..., 10}` has
       exact unit square `S^2 = 1` (zero excess over `S^2 ≥ 1`).
    3. Exact zero-slack SOS equality: `1 + (4/6) * ∑_{k=1}^{10} (11 - k) * (3/11) = 11 = Q_0`
       (cleared denominator: `66 + 4 * ∑_{k=1}^{10} (11 - k) * 3 = 6 * 11 * 11 = 726`). -/
theorem mod11_saturates_odd_window_11_unit_squares :
    ((List.range 10).all (fun ki =>
      let k := ki + 1
      mod11ScaleAllLineFree k && decide (mod11ScaleBalCount k = 3)) = true) ∧
    ((List.range 11).all (fun b =>
      (List.range 10).all (fun di =>
        let S := mod11WindowSum b (di + 1)
        decide (S * S = 1))) = true) ∧
    (66 + 4 * ((List.range 10).map (fun ki => (10 - ki) * 3)).sum = 6 * 11 * 11) := by
  refine ⟨by decide, by decide, by decide⟩

end HJ42.GeneralAndAnalogues
