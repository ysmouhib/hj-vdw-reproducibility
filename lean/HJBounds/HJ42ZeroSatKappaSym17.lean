import HJBounds.HJ42ForcingRules

/-!
# HJ42ZeroSatKappaSym17.lean

Pure-kernel (`Init`-only, zero `sorry`, zero `native_decide`, zero `Classical.choice`,
zero floating point, zero SAT solver, zero custom axioms) Lean 4.35.0 end-to-end combinatorial
proof of the **Zero-SAT `F_2`-Cohomology Breakthrough for `HJ_sym(4, 2)`**:

- **`kappa_sym_42_le_17_zero_sat`**:
    `∃ N₀ : Nat, ∀ N ≥ N₀, ∀ f : SimplexPt → Int, IsGlobalSignColoring f → ¬ SimplexBracketCornerFree 18 N f`
    (witnessed at `N₀ = 2033`, upgrading the pure-kernel Zero-SAT ceiling from `κ_sym(4, 2) ≤ 19` to `≤ 17`!).
- **`hj_sym_bracket_18_le_2033_zero_sat`**:
    For ALL `N ≥ 2033`, NO `[1..18]`-corner-free `±1` coloring exists on `T_N^(4)` (and NO
    `letterCount`-symmetric `[1..18]`-line-free coloring exists on `[4]^N`).
- **`hj_sym_bracket_19_le_1190_zero_sat`**:
    For ALL `N ≥ 1190`, NO `[1..19]`-corner-free `±1` coloring exists on `T_N^(4)` (or symmetric on `[4]^N`).
- **`hj_sym_bracket_20_le_284_zero_sat`**:
    For ALL `N ≥ 284`, NO `[1..20]`-corner-free `±1` coloring exists on `T_N^(4)` (or symmetric on `[4]^N`).

Unlike certificate checkers that stop at verifying a Boolean arithmetic predicate, this module
proves **the complete combinatorial contradiction `False` directly on `T_N^(4)` and `[4]^N`** via:
  1. `checkOddF2Cycle_sound` (`HJ42ForcingRules.lean`) certifying all 15 odd `F_2`-cohomology cycles,
  2. `ForcingRule.map_sound` + nested-simplex shift monotonicity (`cycle_dilation_simplex_lower_bound`),
  3. Exact 6-direction `S_4`-transposition simplex double-counting (`total6DirCorr_eq_neg_two_balCount`),
  4. Extended Discrete Odd-Window Integer Parity Sum-of-Squares (`odd_window_simplex_upper_bound`),
  5. Symbolic cubic polynomial positivity `A_3 δ^3 + A_2 δ^2 + A_1 δ + A_0 ≥ A_0 > 0` for all `N = N₀ + δ`.
-/

namespace HJ42.ZeroSatKappaSym17

open HJ42.ForcingRules

-- =============================================================================
-- SECTION 1: FINITE INTEGER SUMS (`isum`), TRIANGLE BIJECTIONS, & `tet6`
-- =============================================================================

/-- Integer sum `∑_{i=0}^{n-1} g i`. -/
def isum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, g => isum k g + g k

theorem isum_congr (n : Nat) (g₁ g₂ : Nat → Int) (h : ∀ i, i < n → g₁ i = g₂ i) :
    isum n g₁ = isum n g₂ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [isum, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem isum_zero (n : Nat) : isum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [isum, ih]

theorem isum_eq_zero (n : Nat) (g : Nat → Int) (h : ∀ i, i < n → g i = 0) :
    isum n g = 0 :=
  Eq.trans (isum_congr n g (fun _ => 0) h) (isum_zero n)

theorem isum_const (n : Nat) (c : Int) : isum n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [isum]
  | succ k ih =>
    simp only [isum, ih]
    have hc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hc, Int.add_mul, Int.one_mul]

theorem isum_add (n : Nat) (f g : Nat → Int) :
    isum n (fun i => f i + g i) = isum n f + isum n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [isum, ih]; omega

theorem isum_sub (n : Nat) (f g : Nat → Int) :
    isum n (fun i => f i - g i) = isum n f - isum n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [isum, ih]; omega

theorem isum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    isum n (fun i => c * f i) = c * isum n f := by
  induction n with
  | zero => simp [isum]
  | succ k ih => simp only [isum, ih, Int.mul_add]

theorem isum_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    isum n (fun i => f i * c) = isum n f * c := by
  induction n with
  | zero => simp [isum]
  | succ k ih => simp only [isum, ih, Int.add_mul]

theorem isum_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ isum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [isum]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

theorem isum_le (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) :
    isum n f ≤ isum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [isum]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

theorem isum_comm (n m : Nat) (f : Nat → Nat → Int) :
    isum n (fun i => isum m (fun j => f i j)) = isum m (fun j => isum n (fun i => f i j)) := by
  induction n with
  | zero => simpa [isum] using (isum_zero m).symm
  | succ k ih => simp only [isum, ih, ← isum_add]

theorem isum_split (A B : Nat) (g : Nat → Int) :
    isum (A + B) g = isum A g + isum B (fun i => g (A + i)) := by
  induction B with
  | zero => simp [isum]
  | succ b ih =>
    have hab : A + (b + 1) = (A + b) + 1 := by omega
    rw [hab]
    simp only [isum, ih]
    omega

theorem isum_peel_zero (n : Nat) (g : Nat → Int) :
    isum (n + 1) g = g 0 + isum n (fun i => g (i + 1)) := by
  have h := isum_split 1 n g
  have h1 : 1 + n = n + 1 := by omega
  have h0 : isum 1 g = g 0 := by simp [isum]
  have h2 : isum n (fun i => g (1 + i)) = isum n (fun i => g (i + 1)) := by
    apply isum_congr; intro i _; congr 1; omega
  rw [h1, h0, h2] at h
  exact h

theorem isum_rev (M : Nat) (g : Nat → Int) :
    isum M (fun t => g (M - 1 - t)) = isum M g := by
  induction M with
  | zero => rfl
  | succ q ih =>
    rw [isum_peel_zero q (fun t => g (q + 1 - 1 - t))]
    have h0 : q + 1 - 1 - 0 = q := by omega
    have hrest : (fun t => g (q + 1 - 1 - (t + 1))) = (fun t => g (q - 1 - t)) := by
      funext t; congr 1; omega
    rw [h0, hrest, ih]
    simp only [isum]
    omega

/-- Nonnegative shifted sub-sum monotonicity:
    if `0 ≤ h y` for all `y` and `A + sh ≤ B`, then `∑_{x=0}^A h(x + sh) ≤ ∑_{y=0}^B h(y)`. -/
theorem isum_shift_le_of_nonneg (A B sh : Nat) (h : Nat → Int)
    (hnn : ∀ y, 0 ≤ h y) (hle : A + sh ≤ B) :
    isum (A + 1) (fun x => h (x + sh)) ≤ isum (B + 1) h := by
  have hdecomp : B + 1 = sh + ((A + 1) + (B - sh - A)) := by omega
  rw [hdecomp, isum_split sh, isum_split (A + 1)]
  have h1 : 0 ≤ isum sh h := isum_nonneg sh h (fun y _ => hnn y)
  have h3 : 0 ≤ isum (B - sh - A) (fun i => h (sh + (A + 1 + i))) :=
    isum_nonneg _ _ (fun i _ => hnn _)
  have h2 : isum (A + 1) (fun i => h (sh + i)) = isum (A + 1) (fun x => h (x + sh)) := by
    apply isum_congr; intro x _; congr 1; omega
  rw [h2]
  omega

/-- Diagonal-to-triangle reindexing identity:
    `∑_{r=0}^M ∑_{t=0}^r Φ(r, r - t, t) = ∑_{a=0}^M ∑_{b=0}^{M - a} Φ(a + b, a, b)`. -/
theorem isum_diag_to_triangle (M : Nat) (Φ : Nat → Nat → Nat → Int) :
    isum (M + 1) (fun r => isum (r + 1) (fun t => Φ r (r - t) t)) =
    isum (M + 1) (fun a => isum (M - a + 1) (fun b => Φ (a + b) a b)) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    have hlhs : isum (m + 2) (fun r => isum (r + 1) (fun t => Φ r (r - t) t)) =
        isum (m + 1) (fun r => isum (r + 1) (fun t => Φ r (r - t) t)) +
        isum (m + 2) (fun t => Φ (m + 1) (m + 1 - t) t) := rfl
    have hrev := isum_rev (m + 2) (fun a => Φ (m + 1) a (m + 1 - a))
    have htop_rev : isum (m + 2) (fun t => Φ (m + 1) (m + 1 - t) t) =
        isum (m + 1) (fun a => Φ (a + (m + 1 - a)) a (m + 1 - a)) + Φ (m + 1) (m + 1) 0 := by
      have h1 : isum (m + 2) (fun t => Φ (m + 1) (m + 1 - t) t) =
          isum (m + 2) (fun a => Φ (m + 1) a (m + 1 - a)) := by
        rw [← hrev]
        apply isum_congr; intro t ht
        have e1 : m + 2 - 1 - t = m + 1 - t := by omega
        have e2 : m + 1 - (m + 1 - t) = t := by omega
        rw [e1, e2]
      rw [h1]
      change isum (m + 1) (fun a => Φ (m + 1) a (m + 1 - a)) +
          Φ (m + 1) (m + 1) (m + 1 - (m + 1)) = _
      have hsub : m + 1 - (m + 1) = 0 := by omega
      rw [hsub]
      congr 1
      apply isum_congr; intro a ha
      have e3 : m + 1 = a + (m + 1 - a) := by omega
      rw [← e3]
    have hrhs : isum (m + 2) (fun a => isum (m + 1 - a + 1) (fun b => Φ (a + b) a b)) =
        isum (m + 1) (fun a => isum (m - a + 1) (fun b => Φ (a + b) a b)) +
        isum (m + 1) (fun a => Φ (a + (m + 1 - a)) a (m + 1 - a)) +
        Φ (m + 1) (m + 1) 0 := by
      change isum (m + 1) (fun a => isum (m + 1 - a + 1) (fun b => Φ (a + b) a b)) +
          isum (m + 1 - (m + 1) + 1) (fun b => Φ ((m + 1) + b) (m + 1) b) = _
      have hsub0 : m + 1 - (m + 1) = 0 := by omega
      rw [hsub0]
      change isum (m + 1) (fun a => isum (m + 1 - a + 1) (fun b => Φ (a + b) a b)) +
          (0 + Φ ((m + 1) + 0) (m + 1) 0) = _
      simp only [Nat.add_zero, Int.zero_add]
      have hinner : isum (m + 1) (fun a => isum (m + 1 - a + 1) (fun b => Φ (a + b) a b)) =
          isum (m + 1) (fun a => isum (m - a + 1) (fun b => Φ (a + b) a b) +
            Φ (a + (m + 1 - a)) a (m + 1 - a)) := by
        apply isum_congr; intro a ha
        have he : m + 1 - a + 1 = (m - a + 1) + 1 := by omega
        have hb : m - a + 1 = m + 1 - a := by omega
        rw [he]
        change isum (m - a + 1) (fun b => Φ (a + b) a b) +
            Φ (a + (m - a + 1)) a (m - a + 1) = _
        rw [hb]
      rw [hinner, isum_add]
    rw [hlhs, ih, htop_rev, hrhs]
    omega

/-- Triangle sum symmetry: `∑_{a=0}^M ∑_{b=0}^{M-a} F(a, b) = ∑_{b=0}^M ∑_{a=0}^{M-b} F(a, b)`. -/
theorem isum_triangle_swap (M : Nat) (F : Nat → Nat → Int) :
    isum (M + 1) (fun a => isum (M - a + 1) (fun b => F a b)) =
    isum (M + 1) (fun b => isum (M - b + 1) (fun a => F a b)) := by
  rw [← isum_diag_to_triangle M (fun _ a b => F a b),
      ← isum_diag_to_triangle M (fun _ b a => F a b)]
  apply isum_congr; intro r _
  rw [← isum_rev (r + 1) (fun t => F t (r - t))]
  apply isum_congr; intro t ht
  have e1 : r + 1 - 1 - t = r - t := by omega
  have e2 : r - (r - t) = t := by omega
  rw [e1, e2]

/-- Six times the tetrahedral binomial coefficient: `tet6 M = (M + 3)(M + 2)(M + 1) = 6 * C(M + 3, 3)`. -/
def tet6 (M : Int) : Int :=
  (M + 3) * (M + 2) * (M + 1)

private theorem two_mul_sum_one_to (n : Nat) :
    2 * isum n (fun m => ((m + 1 : Nat) : Int)) = (n : Int) * ((n : Int) + 1) := by
  induction n with
  | zero => simp [isum]
  | succ k ih =>
    simp only [isum, Int.mul_add]
    rw [ih]
    have hc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hc]
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega

/-- **Exact Tetrahedral Fiber Identity (`six_mul_chain_fiber_sum`)**:
    `6 * ∑_{m=0}^M (M - m + 1) * (m + 1) = (M + 3)(M + 2)(M + 1) = tet6 M`. -/
theorem six_mul_chain_fiber_sum (M : Nat) :
    6 * isum (M + 1) (fun m => ((M - m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int)) =
    tet6 (M : Int) := by
  induction M with
  | zero => rfl
  | succ k ih =>
    have hsplit : isum (k + 2) (fun m => ((k + 1 - m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int)) =
        isum (k + 1) (fun m => ((k - m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int) + ((m + 1 : Nat) : Int)) +
        ((k + 2 : Nat) : Int) := by
      change isum (k + 1) (fun m => ((k + 1 - m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int)) +
          ((k + 1 - (k + 1) + 1 : Nat) : Int) * (((k + 1) + 1 : Nat) : Int) = _
      have htop : ((k + 1 - (k + 1) + 1 : Nat) : Int) = 1 := by omega
      rw [htop, Int.one_mul]
      congr 1
      apply isum_congr; intro m hm
      have he : ((k + 1 - m + 1 : Nat) : Int) = ((k - m + 1 : Nat) : Int) + 1 := by omega
      rw [he, Int.add_mul, Int.one_mul]
    rw [hsplit, isum_add, Int.mul_add, Int.mul_add, ih]
    have h6 : 6 * isum (k + 1) (fun m => ((m + 1 : Nat) : Int)) =
        3 * (((k + 1 : Nat) : Int) * (((k + 1 : Nat) : Int) + 1)) := by
      have h2 := two_mul_sum_one_to (k + 1)
      have h62 : (6 : Int) * isum (k + 1) (fun m => ((m + 1 : Nat) : Int)) =
          3 * (2 * isum (k + 1) (fun m => ((m + 1 : Nat) : Int))) := by
        rw [← Int.mul_assoc]; rfl
      rw [h62, h2]
    rw [h6]
    unfold tet6
    have hc1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    have hc2 : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by omega
    rw [hc1, hc2]
    simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
    omega

-- =============================================================================
-- SECTION 2: DISCRETE 4-SIMPLEX `T_N^(4)`, `S_4` SYMMETRY, & 6-DIRECTION IDENTITY
-- =============================================================================

/-- Simplex lattice point `(u₀, u₁, u₂, u₃) ∈ ℕ^4`. -/
abbrev SimplexPt := Nat × Nat × Nat × Nat

def ptSum (u : SimplexPt) : Nat := u.1 + u.2.1 + u.2.2.1 + u.2.2.2

def ptAdd (w u : SimplexPt) : SimplexPt :=
  (w.1 + u.1, w.2.1 + u.2.1, w.2.2.1 + u.2.2.1, w.2.2.2 + u.2.2.2)

def ptScale (d : Nat) (u : SimplexPt) : SimplexPt :=
  (d * u.1, d * u.2.1, d * u.2.2.1, d * u.2.2.2)

def affMap (w : SimplexPt) (d : Nat) (u : SimplexPt) : SimplexPt :=
  ptAdd w (ptScale d u)

/-- Simplex corner `(k, b)` of scale `k ≥ 1` and base `b`. -/
def simplexCorner (k : Nat) (b : SimplexPt) : Line4 SimplexPt :=
  ((b.1 + k, b.2.1, b.2.2.1, b.2.2.2),
   (b.1, b.2.1 + k, b.2.2.1, b.2.2.2),
   (b.1, b.2.1, b.2.2.1 + k, b.2.2.2),
   (b.1, b.2.1, b.2.2.1, b.2.2.2 + k))

theorem map_affMap_simplexCorner (w : SimplexPt) (d s : Nat) (u : SimplexPt) :
    Line4.map (affMap w d) (simplexCorner s u) = simplexCorner (s * d) (affMap w d u) := by
  unfold Line4.map simplexCorner affMap ptAdd ptScale
  dsimp only
  have hmul : d * s = s * d := Nat.mul_comm d s
  simp only [Nat.mul_add, hmul, Nat.add_assoc]

/-- `[1..K]`-corner-freeness of a coloring `f : SimplexPt → Int` on `T_N^(4)`. -/
def SimplexBracketCornerFree (K N : Nat) (f : SimplexPt → Int) : Prop :=
  ∀ (k : Nat) (b : SimplexPt), 1 ≤ k → k ≤ K → ptSum b + k = N →
    LineFree4 f (simplexCorner k b)

/-- Summation over all `C(M + 3, 3)` points of `T_M^(4)`. -/
def sumSimplex (M : Nat) (g : SimplexPt → Int) : Int :=
  isum (M + 1) (fun a =>
    isum (M - a + 1) (fun b =>
      isum (M - a - b + 1) (fun c =>
        g (a, b, c, M - a - b - c))))

theorem sumSimplex_congr (M : Nat) (g₁ g₂ : SimplexPt → Int)
    (h : ∀ u, ptSum u = M → g₁ u = g₂ u) :
    sumSimplex M g₁ = sumSimplex M g₂ := by
  unfold sumSimplex
  apply isum_congr; intro a ha
  apply isum_congr; intro b hb
  apply isum_congr; intro c hc
  apply h
  unfold ptSum; dsimp only; omega

theorem sumSimplex_add (M : Nat) (g₁ g₂ : SimplexPt → Int) :
    sumSimplex M (fun u => g₁ u + g₂ u) = sumSimplex M g₁ + sumSimplex M g₂ := by
  unfold sumSimplex
  simp only [isum_add]

theorem sumSimplex_mul_left (M : Nat) (c : Int) (g : SimplexPt → Int) :
    sumSimplex M (fun u => c * g u) = c * sumSimplex M g := by
  unfold sumSimplex
  simp only [isum_mul_left]

theorem sumSimplex_nonneg (M : Nat) (g : SimplexPt → Int)
    (h : ∀ u, ptSum u = M → 0 ≤ g u) :
    0 ≤ sumSimplex M g := by
  unfold sumSimplex
  apply isum_nonneg; intro a ha
  apply isum_nonneg; intro b hb
  apply isum_nonneg; intro c hc
  apply h; unfold ptSum; dsimp only; omega

theorem sumSimplex_le (M : Nat) (g₁ g₂ : SimplexPt → Int)
    (h : ∀ u, ptSum u = M → g₁ u ≤ g₂ u) :
    sumSimplex M g₁ ≤ sumSimplex M g₂ := by
  unfold sumSimplex
  apply isum_le; intro a ha
  apply isum_le; intro b hb
  apply isum_le; intro c hc
  apply h; unfold ptSum; dsimp only; omega

theorem sumSimplex_const_six (M : Nat) :
    sumSimplex M (fun _ => 6) = tet6 (M : Int) := by
  unfold sumSimplex
  have h1 : isum (M + 1) (fun a => isum (M - a + 1) (fun b => isum (M - a - b + 1) (fun _ => (6 : Int)))) =
      isum (M + 1) (fun a => isum (M - a + 1) (fun b => ((M - (a + b) + 1 : Nat) : Int) * 6)) := by
    apply isum_congr; intro a ha
    apply isum_congr; intro b hb
    rw [isum_const]
    have he : M - a - b + 1 = M - (a + b) + 1 := by omega
    rw [he]
  rw [h1, ← isum_diag_to_triangle M (fun r _ _ => ((M - r + 1 : Nat) : Int) * 6)]
  have h2 : isum (M + 1) (fun r => isum (r + 1) (fun _ => ((M - r + 1 : Nat) : Int) * 6)) =
      6 * isum (M + 1) (fun r => ((M - r + 1 : Nat) : Int) * ((r + 1 : Nat) : Int)) := by
    rw [← isum_mul_left]
    apply isum_congr; intro r _
    rw [isum_const]
    have hc : ((r + 1 : Nat) : Int) * (((M - r + 1 : Nat) : Int) * 6) =
        6 * (((M - r + 1 : Nat) : Int) * ((r + 1 : Nat) : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm _ 6]
      congr 1
      exact Int.mul_comm _ _
    exact hc
  rw [h2, six_mul_chain_fiber_sum]

/-- Three adjacent `S_4` transposition symmetries of `sumSimplex`. -/
def swap01 (u : SimplexPt) : SimplexPt := (u.2.1, u.1, u.2.2.1, u.2.2.2)
def swap12 (u : SimplexPt) : SimplexPt := (u.1, u.2.2.1, u.2.1, u.2.2.2)
def swap23 (u : SimplexPt) : SimplexPt := (u.1, u.2.1, u.2.2.2, u.2.2.1)

theorem sumSimplex_swap01 (M : Nat) (g : SimplexPt → Int) :
    sumSimplex M (fun u => g (swap01 u)) = sumSimplex M g := by
  unfold sumSimplex swap01
  dsimp only
  rw [isum_triangle_swap M (fun a b => isum (M - a - b + 1) (fun c => g (b, a, c, M - a - b - c)))]
  apply isum_congr; intro b hb
  apply isum_congr; intro a ha
  have he : M - a - b = M - b - a := by omega
  rw [he]

theorem sumSimplex_swap12 (M : Nat) (g : SimplexPt → Int) :
    sumSimplex M (fun u => g (swap12 u)) = sumSimplex M g := by
  unfold sumSimplex swap12
  dsimp only
  apply isum_congr; intro a ha
  rw [isum_triangle_swap (M - a) (fun b c => g (a, c, b, M - a - b - c))]
  apply isum_congr; intro c hc
  apply isum_congr; intro b hb
  have he : M - a - b - c = M - a - c - b := by omega
  rw [he]

theorem sumSimplex_swap23 (M : Nat) (g : SimplexPt → Int) :
    sumSimplex M (fun u => g (swap23 u)) = sumSimplex M g := by
  unfold sumSimplex swap23
  dsimp only
  apply isum_congr; intro a ha
  apply isum_congr; intro b hb
  rw [← isum_rev (M - a - b + 1) (fun c => g (a, b, c, M - a - b - c))]
  apply isum_congr; intro c hc
  have e1 : M - a - b + 1 - 1 - c = M - a - b - c := by omega
  have e2 : M - a - b - (M - a - b - c) = c := by omega
  rw [e1, e2]

/-- Exact total count of `(2, 2)`-balanced scale-`k` corners on `T_N^(4)`. -/
def balCount (f : SimplexPt → Int) (N k : Nat) : Int :=
  sumSimplex (N - k) (fun b => (lineBal f (simplexCorner k b) : Int))

theorem balCount_nonneg (f : SimplexPt → Int) (N k : Nat) : 0 ≤ balCount f N k :=
  sumSimplex_nonneg (N - k) _ (fun _ _ => by omega)

/-- The 6 coordinate-pair 1D chain embeddings into `T_N^(4)` (`0 ≤ t ≤ m ≤ N`, `0 ≤ p₁ ≤ N - m`). -/
def chainPt (dir : Fin 6) (N m p₁ t : Nat) : SimplexPt :=
  let p₂ := N - m - p₁
  match dir.val with
  | 0 => (m - t, t, p₁, p₂)
  | 1 => (m - t, p₁, t, p₂)
  | 2 => (m - t, p₁, p₂, t)
  | 3 => (p₁, m - t, t, p₂)
  | 4 => (p₁, m - t, p₂, t)
  | _ => (p₁, p₂, m - t, t)

theorem chainPt_ptSum (dir : Fin 6) (N m p₁ t : Nat)
    (hm : m ≤ N) (hp₁ : p₁ ≤ N - m) (ht : t ≤ m) :
    ptSum (chainPt dir N m p₁ t) = N := by
  rcases dir with ⟨d, hd⟩
  match d with
  | 0 => change (m - t) + t + p₁ + (N - m - p₁) = N; omega
  | 1 => change (m - t) + p₁ + t + (N - m - p₁) = N; omega
  | 2 => change (m - t) + p₁ + (N - m - p₁) + t = N; omega
  | 3 => change p₁ + (m - t) + t + (N - m - p₁) = N; omega
  | 4 => change p₁ + (m - t) + (N - m - p₁) + t = N; omega
  | 5 => change p₁ + (N - m - p₁) + (m - t) + t = N; omega
  | _ + 6 => omega

/-- Step-`k` 1D correlation sum along a single direction `dir`. -/
def dirCorr (dir : Fin 6) (f : SimplexPt → Int) (N k : Nat) : Int :=
  isum (N + 1) (fun m =>
    isum (N - m + 1) (fun p₁ =>
      if k ≤ m then
        isum (m - k + 1) (fun t =>
          f (chainPt dir N m p₁ t) * f (chainPt dir N m p₁ (t + k)))
      else 0))

/-- Fundamental Direction-01 Fiber Identity:
    summing step-`k` pairs along direction `{0, 1}` equals `∑_{b ∈ T_{N-k}} f(C_0) * f(C_1)`. -/
theorem dir01_corr_eq_corner01 (f : SimplexPt → Int) (N k : Nat) (hkN : k ≤ N) :
    dirCorr ⟨0, by decide⟩ f N k =
    sumSimplex (N - k) (fun b =>
      f (b.1 + k, b.2.1, b.2.2.1, b.2.2.2) * f (b.1, b.2.1 + k, b.2.2.1, b.2.2.2)) := by
  unfold dirCorr
  have hN : N + 1 = k + (N - k + 1) := by omega
  rw [hN, isum_split k (N - k + 1)]
  have hhead : isum k (fun m => isum (N - m + 1) (fun p₁ =>
      if k ≤ m then isum (m - k + 1) (fun t =>
        f (chainPt ⟨0, by decide⟩ N m p₁ t) * f (chainPt ⟨0, by decide⟩ N m p₁ (t + k)))
      else 0)) = 0 := by
    rw [← isum_zero k]
    apply isum_congr; intro m hm
    have hnot : ¬ (k ≤ m) := by omega
    simp [hnot, isum_zero]
  rw [hhead, Int.zero_add]
  let M := N - k
  have htail : isum (M + 1) (fun r => isum (N - (k + r) + 1) (fun p₁ =>
      if k ≤ k + r then isum (k + r - k + 1) (fun t =>
        f (chainPt ⟨0, by decide⟩ N (k + r) p₁ t) *
        f (chainPt ⟨0, by decide⟩ N (k + r) p₁ (t + k)))
      else 0)) =
      isum (M + 1) (fun r => isum (r + 1) (fun t =>
        isum (M - r + 1) (fun c =>
          f ((r - t) + k, t, c, M - r - c) * f (r - t, t + k, c, M - r - c)))) := by
    apply isum_congr; intro r hr
    have hkr : k ≤ k + r := by omega
    have hsub1 : N - (k + r) = M - r := by omega
    have hsub2 : k + r - k = r := by omega
    simp only [hkr, ↓reduceIte, hsub1, hsub2]
    rw [isum_comm]
    apply isum_congr; intro t ht
    apply isum_congr; intro c hc
    change f (k + r - t, t, c, N - (k + r) - c) *
        f (k + r - (t + k), t + k, c, N - (k + r) - c) = _
    have e1 : k + r - t = (r - t) + k := by omega
    have e2 : k + r - (t + k) = r - t := by omega
    have e3 : N - (k + r) - c = M - r - c := by omega
    rw [e1, e2, e3]
  rw [htail, isum_diag_to_triangle M
      (fun r a b => isum (M - r + 1) (fun c => f (a + k, b, c, M - r - c) * f (a, b + k, c, M - r - c)))]
  unfold sumSimplex
  apply isum_congr; intro a ha
  apply isum_congr; intro b hb
  have he : M - (a + b) = M - a - b := by omega
  rw [he]

/-- Total step-`k` correlation across all 6 directions of `T_N^(4)`. -/
def total6DirCorr (f : SimplexPt → Int) (N k : Nat) : Int :=
  dirCorr ⟨0, by decide⟩ f N k + dirCorr ⟨1, by decide⟩ f N k +
  dirCorr ⟨2, by decide⟩ f N k + dirCorr ⟨3, by decide⟩ f N k +
  dirCorr ⟨4, by decide⟩ f N k + dirCorr ⟨5, by decide⟩ f N k

/-- **Theorem 2.1 (`total6DirCorr_eq_neg_two_balCount`, Exact 6-Direction Simplex Double-Counting)**:
    For every `[1..K]`-corner-free global sign coloring `f` on `T_N^(4)` and every scale `1 ≤ k ≤ K`
    with `k ≤ N`, summing `f(u) * f(v)` over all step-`k` pairs along all 6 simplex directions equals
    `-2 * balCount f N k` (with ZERO boundary error and ZERO TV approximation!). -/
theorem total6DirCorr_eq_neg_two_balCount (K N k : Nat) (f : SimplexPt → Int)
    (hf : IsGlobalSignColoring f) (hcf : SimplexBracketCornerFree K N f)
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (hkN : k ≤ N) :
    total6DirCorr f N k = -2 * balCount f N k := by
  have d0 := dir01_corr_eq_corner01 f N k hkN
  -- Direction 1 (`02`) = `dir01` applied to `f ∘ swap12`:
  have d1 : dirCorr ⟨1, by decide⟩ f N k =
      sumSimplex (N - k) (fun b =>
        f (b.1 + k, b.2.1, b.2.2.1, b.2.2.2) * f (b.1, b.2.1, b.2.2.1 + k, b.2.2.2)) := by
    have h := dir01_corr_eq_corner01 (fun u => f (swap12 u)) N k hkN
    have hl : dirCorr ⟨0, by decide⟩ (fun u => f (swap12 u)) N k = dirCorr ⟨1, by decide⟩ f N k := rfl
    rw [hl] at h; rw [h, ← sumSimplex_swap12 (N - k)]
    rfl
  -- Direction 2 (`03`) = `dir01` applied to `u ↦ f (u.1, u.2.2.1, u.2.2.2, u.2.1)` (`swap23 ∘ swap12`):
  have d2 : dirCorr ⟨2, by decide⟩ f N k =
      sumSimplex (N - k) (fun b =>
        f (b.1 + k, b.2.1, b.2.2.1, b.2.2.2) * f (b.1, b.2.1, b.2.2.1, b.2.2.2 + k)) := by
    have h := dir01_corr_eq_corner01 (fun u => f (swap23 (swap12 u))) N k hkN
    have hl : dirCorr ⟨0, by decide⟩ (fun u => f (swap23 (swap12 u))) N k = dirCorr ⟨2, by decide⟩ f N k := rfl
    rw [hl] at h; rw [h, ← sumSimplex_swap12 (N - k), ← sumSimplex_swap23 (N - k)]
    rfl
  -- Direction 3 (`12`) = `dir01` applied to `u ↦ f (u.2.2.1, u.1, u.2.1, u.2.2.2)` (`swap01 ∘ swap12`):
  have d3 : dirCorr ⟨3, by decide⟩ f N k =
      sumSimplex (N - k) (fun b =>
        f (b.1, b.2.1 + k, b.2.2.1, b.2.2.2) * f (b.1, b.2.1, b.2.2.1 + k, b.2.2.2)) := by
    have h := dir01_corr_eq_corner01 (fun u => f (swap01 (swap12 u))) N k hkN
    have hl : dirCorr ⟨0, by decide⟩ (fun u => f (swap01 (swap12 u))) N k = dirCorr ⟨3, by decide⟩ f N k := rfl
    rw [hl] at h; rw [h, ← sumSimplex_swap12 (N - k), ← sumSimplex_swap01 (N - k)]
    rfl
  -- Direction 4 (`13`) = `dir01` applied to `u ↦ f (u.2.2.1, u.1, u.2.2.2, u.2.1)` (`swap23 ∘ swap01 ∘ swap12`):
  have d4 : dirCorr ⟨4, by decide⟩ f N k =
      sumSimplex (N - k) (fun b =>
        f (b.1, b.2.1 + k, b.2.2.1, b.2.2.2) * f (b.1, b.2.1, b.2.2.1, b.2.2.2 + k)) := by
    have h := dir01_corr_eq_corner01 (fun u => f (swap23 (swap01 (swap12 u)))) N k hkN
    have hl : dirCorr ⟨0, by decide⟩ (fun u => f (swap23 (swap01 (swap12 u)))) N k = dirCorr ⟨4, by decide⟩ f N k := rfl
    rw [hl] at h; rw [h, ← sumSimplex_swap12 (N - k), ← sumSimplex_swap01 (N - k), ← sumSimplex_swap23 (N - k)]
    rfl
  -- Direction 5 (`23`) = `dir01` applied to `u ↦ f (u.2.2.1, u.2.2.2, u.1, u.2.1)`:
  have d5 : dirCorr ⟨5, by decide⟩ f N k =
      sumSimplex (N - k) (fun b =>
        f (b.1, b.2.1, b.2.2.1 + k, b.2.2.2) * f (b.1, b.2.1, b.2.2.1, b.2.2.2 + k)) := by
    have h := dir01_corr_eq_corner01 (fun u => f (swap12 (swap23 (swap01 (swap12 u))))) N k hkN
    have hl : dirCorr ⟨0, by decide⟩ (fun u => f (swap12 (swap23 (swap01 (swap12 u))))) N k = dirCorr ⟨5, by decide⟩ f N k := rfl
    rw [hl] at h
    rw [h, ← sumSimplex_swap12 (N - k), ← sumSimplex_swap01 (N - k),
        ← sumSimplex_swap23 (N - k), ← sumSimplex_swap12 (N - k)]
    rfl
  unfold total6DirCorr balCount
  rw [d0, d1, d2, d3, d4, d5,
      ← sumSimplex_add, ← sumSimplex_add, ← sumSimplex_add, ← sumSimplex_add, ← sumSimplex_add,
      ← sumSimplex_mul_left]
  apply sumSimplex_congr
  intro b hb
  have hsumN : ptSum b + k = N := by omega
  have hlf : LineFree4 f (simplexCorner k b) := hcf k b hk1 hkK hsumN
  have hdual := (line_free_balance_duality f (simplexCorner k b)
    (hf _) (hf _) (hf _) (hf _) hlf).1
  have hpair : pairCorr4 f (simplexCorner k b) =
      f (b.1 + k, b.2.1, b.2.2.1, b.2.2.2) * f (b.1, b.2.1 + k, b.2.2.1, b.2.2.2) +
      f (b.1 + k, b.2.1, b.2.2.1, b.2.2.2) * f (b.1, b.2.1, b.2.2.1 + k, b.2.2.2) +
      f (b.1 + k, b.2.1, b.2.2.1, b.2.2.2) * f (b.1, b.2.1, b.2.2.1, b.2.2.2 + k) +
      f (b.1, b.2.1 + k, b.2.2.1, b.2.2.2) * f (b.1, b.2.1, b.2.2.1 + k, b.2.2.2) +
      f (b.1, b.2.1 + k, b.2.2.1, b.2.2.2) * f (b.1, b.2.1, b.2.2.1, b.2.2.2 + k) +
      f (b.1, b.2.1, b.2.2.1 + k, b.2.2.2) * f (b.1, b.2.1, b.2.2.1, b.2.2.2 + k) := rfl
  rw [hpair] at hdual
  omega

-- =============================================================================
-- SECTION 3: EXTENDED DISCRETE ODD-WINDOW INTEGER PARITY SOS UPPER BOUND
-- =============================================================================

/-- Pure recursive list indexing with default `0`. -/
def qAt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => qAt xs n

def qSq (q : List Int) (L : Nat) : Int :=
  isum (L + 1) (fun j => qAt q j * qAt q j)

def qAutoCorr (q : List Int) (L k : Nat) : Int :=
  if k ≤ L then isum (L + 1 - k) (fun j => qAt q j * qAt q (j + k)) else 0

/-- Zero-padded 1D spin chain shifted by `+L` (nested `if` avoids any compound `Prop` decidability). -/
def padSpin (L m : Nat) (x : Nat → Int) (u : Nat) : Int :=
  if L ≤ u then if u ≤ L + m then x (u - L) else 0 else 0

private theorem sq_isum_decomp (M : Nat) (a : Nat → Int) :
    isum M a * isum M a =
    isum M (fun j => a j * a j) +
    2 * isum M (fun k => if k = 0 then 0 else isum (M - k) (fun j => a j * a (j + k))) := by
  induction M with
  | zero => rfl
  | succ n ih =>
    have h_step : isum (n + 1) (fun k => if k = 0 then 0 else isum (n + 1 - k) (fun j => a j * a (j + k))) =
        isum n (fun k => if k = 0 then 0 else isum (n - k) (fun j => a j * a (j + k))) +
        isum n (fun j => a j * a n) := by
      have h_split : ∀ s ≤ n,
          isum (s + 1) (fun k => if k = 0 then 0 else isum (n + 1 - k) (fun j => a j * a (j + k))) =
          isum (s + 1) (fun k => if k = 0 then 0 else isum (n - k) (fun j => a j * a (j + k))) +
          isum s (fun t => a (n - 1 - t) * a n) := by
        intro s hs
        induction s with
        | zero => simp [isum]
        | succ r ihr =>
          have h1 := ihr (by omega)
          simp only [isum] at h1 ⊢
          have hsub : n + 1 - (r + 1) = (n - (r + 1)) + 1 := by omega
          have hidx : n - (r + 1) + (r + 1) = n := by omega
          have hidx2 : n - 1 - r = n - (r + 1) := by omega
          have hne0 : r + 1 ≠ 0 := by omega
          simp only [hne0, ↓reduceIte, hsub, isum, hidx, hidx2]
          omega
      have hm := h_split n (Nat.le_refl n)
      rw [isum_rev n (fun j => a j * a n)] at hm
      simp only [isum] at hm
      have hz : (if n = 0 then (0 : Int) else isum (n - n) (fun j => a j * a (j + n))) = 0 := by
        by_cases hn : n = 0 <;> simp [hn, isum]
      rw [hz, Int.add_zero] at hm
      exact hm
    rw [h_step, isum_mul_right n (a n) a]
    simp only [isum]
    have hexp : (isum n a + a n) * (isum n a + a n) =
        isum n a * isum n a + a n * a n + 2 * (isum n a * a n) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (a n) (isum n a)]
      omega
    rw [hexp, ih]
    omega

private theorem padSpin_window_corr (L m j k : Nat) (x : Nat → Int) (hjk : j + k ≤ L) :
    isum (m + L + 1) (fun r => padSpin L m x (r + j) * padSpin L m x (r + j + k)) =
    if k ≤ m then isum (m + 1 - k) (fun i => x i * x (i + k)) else 0 := by
  by_cases hkm : k ≤ m
  · simp only [hkm, ↓reduceIte]
    have hN : m + L + 1 = (L - j) + ((m + 1 - k) + (j + k)) := by omega
    rw [hN, isum_split, isum_split]
    have h1 : isum (L - j) (fun r => padSpin L m x (r + j) * padSpin L m x (r + j + k)) = 0 := by
      apply isum_eq_zero; intro r hr
      unfold padSpin
      have hn : ¬ (L ≤ r + j) := by omega
      simp [hn]
    have h3 : isum (j + k) (fun t =>
        padSpin L m x ((L - j) + ((m + 1 - k) + t) + j) *
        padSpin L m x ((L - j) + ((m + 1 - k) + t) + j + k)) = 0 := by
      apply isum_eq_zero; intro t ht
      unfold padSpin
      have hlo : L ≤ (L - j) + ((m + 1 - k) + t) + j + k := by omega
      have hhi : ¬ ((L - j) + ((m + 1 - k) + t) + j + k ≤ L + m) := by omega
      simp [hlo, hhi]
    have h2 : isum (m + 1 - k) (fun i =>
        padSpin L m x (L - j + i + j) * padSpin L m x (L - j + i + j + k)) =
        isum (m + 1 - k) (fun i => x i * x (i + k)) := by
      apply isum_congr; intro i hi
      unfold padSpin
      have ha1 : L ≤ L - j + i + j := by omega
      have ha2 : L - j + i + j ≤ L + m := by omega
      have hb1 : L ≤ L - j + i + j + k := by omega
      have hb2 : L - j + i + j + k ≤ L + m := by omega
      have hc : L - j + i + j - L = i := by omega
      have hd : L - j + i + j + k - L = i + k := by omega
      simp [ha1, ha2, hb1, hb2, hc, hd]
    rw [h1, h2, h3]; omega
  · simp only [hkm, ↓reduceIte]
    apply isum_eq_zero; intro r hr
    unfold padSpin
    by_cases h1 : L ≤ r + j
    · by_cases h2 : r + j ≤ L + m
      · have h3 : L ≤ r + j + k := by omega
        have h4 : ¬ (r + j + k ≤ L + m) := by omega
        simp [h1, h2, h3, h4]
      · simp [h1, h2]
    · simp [h1]

private theorem int_sq_nonneg (s : Int) : 0 ≤ s * s := by
  by_cases hs : 0 ≤ s
  · exact Int.mul_nonneg hs hs
  · have hns : 0 ≤ -s := by omega
    have hm := Int.mul_nonneg hns hns
    rw [Int.neg_mul_neg] at hm
    exact hm

private theorem odd_int_sq_ge_one (s : Int) (hodd : s % 2 ≠ 0) : 1 ≤ s * s := by
  have h0 : s ≠ 0 := by omega
  have hnn := int_sq_nonneg s
  by_cases hp : 1 ≤ s
  · exact Int.mul_le_mul hp hp (by omega) (by omega)
  · have hn : 1 ≤ -s := by omega
    have hm := Int.mul_le_mul hn hn (by omega) (by omega)
    rw [Int.neg_mul_neg] at hm
    exact hm

private theorem sign_weighted_sum_parity (L : Nat) (q : List Int) (y : Nat → Int)
    (hy : ∀ j, j < L + 1 → IsSign (y j)) :
    (isum (L + 1) (fun j => qAt q j * y j) - isum (L + 1) (qAt q)) % 2 = 0 := by
  rw [← isum_sub]
  have haux : ∀ n, n ≤ L + 1 → (isum n (fun j => qAt q j * y j - qAt q j)) % 2 = 0 := by
    intro n hn
    induction n with
    | zero => rfl
    | succ s ih =>
      simp only [isum]
      have ihs := ih (by omega)
      rcases hy s (by omega) with hs | hs
      · rw [hs, Int.mul_one]; omega
      · have h2 : qAt q s * (-1) - qAt q s = -2 * qAt q s := by omega
        rw [hs, h2]; omega
  exact haux (L + 1) (Nat.le_refl _)

/-- **Theorem 3.1 (`fejer_riesz_odd_window_1d`, Extended Discrete Odd-Window Integer Parity Lemma)**:
    For ANY integer window `q : List Int` of degree `L ≤ K` whose sum `∑_{j=0}^L q_j` is ODD, and
    ANY 1D spin chain `x : Nat → Int` of length `m` (`IsSign (x i)` for `0 ≤ i ≤ m`):
      `(if L ≤ m then m + 1 - L else 0)
         ≤ qSq(q, L) * (m + 1) + 2 * ∑_{k=1}^K qAutoCorr(q, L, k) * ∑_{i=0}^{m-k} x_i x_{i+k}`! -/
theorem fejer_riesz_odd_window_1d (K L m : Nat) (q : List Int) (x : Nat → Int)
    (hLK : L ≤ K)
    (hodd : isum (L + 1) (qAt q) % 2 ≠ 0)
    (hx : ∀ i, i ≤ m → IsSign (x i)) :
    (if L ≤ m then ((m + 1 - L : Nat) : Int) else 0) ≤
    qSq q L * ((m + 1 : Nat) : Int) +
    2 * isum K (fun ki =>
      let k := ki + 1
      qAutoCorr q L k * (if k ≤ m then isum (m + 1 - k) (fun i => x i * x (i + k)) else 0)) := by
  let S : Nat → Int := fun r => isum (L + 1) (fun j => qAt q j * padSpin L m x (r + j))
  -- Step 1: Lower bound `∑_{r=0}^{m+L} (S r)^2` by interior odd-parity count!
  have hlow : (if L ≤ m then ((m + 1 - L : Nat) : Int) else 0) ≤
      isum (m + L + 1) (fun r => S r * S r) := by
    by_cases hLm : L ≤ m
    · simp only [hLm, ↓reduceIte]
      have hdecomp : m + L + 1 = L + ((m + 1 - L) + L) := by omega
      rw [hdecomp, isum_split L, isum_split (m + 1 - L)]
      have h1 : 0 ≤ isum L (fun r => S r * S r) := isum_nonneg _ _ (fun r _ => int_sq_nonneg _)
      have h3 : 0 ≤ isum L (fun i => S (L + (m + 1 - L + i)) * S (L + (m + 1 - L + i))) :=
        isum_nonneg _ _ (fun i _ => int_sq_nonneg _)
      have h2 : ((m + 1 - L : Nat) : Int) ≤
          isum (m + 1 - L) (fun i => S (L + i) * S (L + i)) := by
        have hones : ((m + 1 - L : Nat) : Int) = isum (m + 1 - L) (fun _ => 1) := by
          rw [isum_const, Int.mul_one]
        rw [hones]
        apply isum_le; intro i hi
        have hSr : S (L + i) = isum (L + 1) (fun j => qAt q j * x (i + j)) := by
          apply isum_congr; intro j hj
          unfold padSpin
          have hb1 : L ≤ L + i + j := by omega
          have hb2 : L + i + j ≤ L + m := by omega
          have hsub : L + i + j - L = i + j := by omega
          simp [hb1, hb2, hsub]
        have hpar := sign_weighted_sum_parity L q (fun j => x (i + j))
          (fun j hj => hx (i + j) (by omega))
        rw [← hSr] at hpar
        have hSodd : S (L + i) % 2 ≠ 0 := by omega
        exact odd_int_sq_ge_one (S (L + i)) hSodd
      omega
    · simp only [hLm, ↓reduceIte]
      exact isum_nonneg _ _ (fun r _ => int_sq_nonneg _)
  -- Step 2: Exact Sum-of-Squares algebraic expansion!
  have hexpand : isum (m + L + 1) (fun r => S r * S r) =
      qSq q L * ((m + 1 : Nat) : Int) +
      2 * isum L (fun ki =>
        let k := ki + 1
        qAutoCorr q L k * (if k ≤ m then isum (m + 1 - k) (fun i => x i * x (i + k)) else 0)) := by
    have hstep1 : isum (m + L + 1) (fun r => S r * S r) =
        isum (m + L + 1) (fun r =>
          isum (L + 1) (fun j => (qAt q j * padSpin L m x (r + j)) * (qAt q j * padSpin L m x (r + j))) +
          2 * isum (L + 1) (fun k => if k = 0 then 0 else
            isum (L + 1 - k) (fun j =>
              (qAt q j * padSpin L m x (r + j)) * (qAt q (j + k) * padSpin L m x (r + j + k))))) := by
      apply isum_congr; intro r _
      have hd := sq_isum_decomp (L + 1) (fun j => qAt q j * padSpin L m x (r + j))
      simpa only [Nat.add_assoc] using hd
    rw [hstep1, isum_add, isum_mul_left]
    -- Diagonal term:
    have hdiag : isum (m + L + 1) (fun r =>
        isum (L + 1) (fun j => (qAt q j * padSpin L m x (r + j)) * (qAt q j * padSpin L m x (r + j)))) =
        qSq q L * ((m + 1 : Nat) : Int) := by
      rw [isum_comm]
      unfold qSq
      rw [← isum_mul_right]
      apply isum_congr; intro j hj
      have hre : isum (m + L + 1) (fun r =>
          (qAt q j * padSpin L m x (r + j)) * (qAt q j * padSpin L m x (r + j))) =
          (qAt q j * qAt q j) *
          isum (m + L + 1) (fun r => padSpin L m x (r + j) * padSpin L m x (r + j + 0)) := by
        rw [← isum_mul_left]
        apply isum_congr; intro r _
        simp only [Nat.add_zero]
        rw [← Int.mul_assoc, Int.mul_assoc (qAt q j) (padSpin L m x (r + j)) (qAt q j),
            Int.mul_comm (padSpin L m x (r + j)) (qAt q j), ← Int.mul_assoc, Int.mul_assoc]
      rw [hre, padSpin_window_corr L m j 0 x (by omega)]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
      have hsq1 : isum (m + 1) (fun i => x i * x i) = ((m + 1 : Nat) : Int) := by
        rw [← Int.mul_one ((m + 1 : Nat) : Int), ← isum_const (m + 1) 1]
        apply isum_congr; intro i hi
        exact (hx i (by omega)).mul_self
      rw [hsq1]
    -- Off-diagonal term:
    have hoff : isum (m + L + 1) (fun r =>
        isum (L + 1) (fun k => if k = 0 then 0 else
          isum (L + 1 - k) (fun j =>
            (qAt q j * padSpin L m x (r + j)) * (qAt q (j + k) * padSpin L m x (r + j + k))))) =
        isum L (fun ki =>
          let k := ki + 1
          qAutoCorr q L k * (if k ≤ m then isum (m + 1 - k) (fun i => x i * x (i + k)) else 0)) := by
      rw [isum_comm, isum_peel_zero L]
      simp only [↓reduceIte, isum_zero, Int.zero_add]
      apply isum_congr; intro ki hki
      have hne0 : ki + 1 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      rw [isum_comm]
      unfold qAutoCorr
      have hkL : ki + 1 ≤ L := by omega
      simp only [hkL, ↓reduceIte]
      rw [← isum_mul_right]
      apply isum_congr; intro j hj
      have hre : isum (m + L + 1) (fun r =>
          (qAt q j * padSpin L m x (r + j)) *
          (qAt q (j + (ki + 1)) * padSpin L m x (r + j + (ki + 1)))) =
          (qAt q j * qAt q (j + (ki + 1))) *
          isum (m + L + 1) (fun r => padSpin L m x (r + j) * padSpin L m x (r + j + (ki + 1))) := by
        rw [← isum_mul_left]
        apply isum_congr; intro r _
        rw [← Int.mul_assoc, Int.mul_assoc (qAt q j) (padSpin L m x (r + j)) (qAt q (j + (ki + 1))),
            Int.mul_comm (padSpin L m x (r + j)) (qAt q (j + (ki + 1))), ← Int.mul_assoc, Int.mul_assoc]
      rw [hre, padSpin_window_corr L m j (ki + 1) x (by omega)]
    rw [hdiag, hoff]
  -- Pad `isum L` to `isum K` (`qAutoCorr q L k = 0` for `k > L`):
  have hpadK : isum K (fun ki =>
      let k := ki + 1
      qAutoCorr q L k * (if k ≤ m then isum (m + 1 - k) (fun i => x i * x (i + k)) else 0)) =
      isum L (fun ki =>
        let k := ki + 1
        qAutoCorr q L k * (if k ≤ m then isum (m + 1 - k) (fun i => x i * x (i + k)) else 0)) := by
    have hKL : K = L + (K - L) := by omega
    rw [hKL, isum_split L (K - L)]
    have htail0 : isum (K - L) (fun i =>
        let k := L + i + 1
        qAutoCorr q L k * (if k ≤ m then isum (m + 1 - k) (fun t => x t * x (t + k)) else 0)) = 0 := by
      rw [← isum_zero (K - L)]
      apply isum_congr; intro i _
      unfold qAutoCorr
      have hgt : ¬ (L + i + 1 ≤ L) := by omega
      simp [hgt]
    dsimp only at htail0 ⊢
    rw [htail0, Int.add_zero]
  rw [hpadK, ← hexpand]
  exact hlow

/-- Summing `fejer_riesz_odd_window_1d` across a single direction `dir` on `T_N^(4)`. -/
private theorem single_dir_odd_window_ineq (dir : Fin 6) (K L N : Nat)
    (q : List Int) (f : SimplexPt → Int)
    (hf : IsGlobalSignColoring f)
    (hLK : L ≤ K) (hLN : L ≤ N)
    (hodd : isum (L + 1) (qAt q) % 2 ≠ 0) :
    isum (N - L + 1) (fun u => ((N - L - u + 1 : Nat) : Int) * ((u + 1 : Nat) : Int)) ≤
    qSq q L * isum (N + 1) (fun m => ((N - m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int)) +
    2 * isum K (fun ki => qAutoCorr q L (ki + 1) * dirCorr dir f N (ki + 1)) := by
  have hsum : isum (N + 1) (fun m => isum (N - m + 1) (fun _ =>
      if L ≤ m then ((m + 1 - L : Nat) : Int) else 0)) ≤
      isum (N + 1) (fun m => isum (N - m + 1) (fun p₁ =>
        qSq q L * ((m + 1 : Nat) : Int) +
        2 * isum K (fun ki =>
          let k := ki + 1
          qAutoCorr q L k *
            (if k ≤ m then isum (m + 1 - k) (fun t =>
              f (chainPt dir N m p₁ t) * f (chainPt dir N m p₁ (t + k))) else 0)))) := by
    apply isum_le; intro m hm
    apply isum_le; intro p₁ hp₁
    have h1d := fejer_riesz_odd_window_1d K L m q (fun t => f (chainPt dir N m p₁ t))
      hLK hodd (fun t _ => hf _)
    exact h1d
  -- Evaluate LHS of `hsum`:
  have hlhs : isum (N + 1) (fun m => isum (N - m + 1) (fun _ =>
      if L ≤ m then ((m + 1 - L : Nat) : Int) else 0)) =
      isum (N - L + 1) (fun u => ((N - L - u + 1 : Nat) : Int) * ((u + 1 : Nat) : Int)) := by
    have hNL : N + 1 = L + (N - L + 1) := by omega
    rw [hNL, isum_split L (N - L + 1)]
    have h0 : isum L (fun m => isum (N - m + 1) (fun _ =>
        if L ≤ m then ((m + 1 - L : Nat) : Int) else 0)) = 0 := by
      rw [← isum_zero L]
      apply isum_congr; intro m hm
      have hn : ¬ (L ≤ m) := by omega
      simp [hn, isum_zero]
    rw [h0, Int.zero_add]
    apply isum_congr; intro u hu
    have hLu : L ≤ L + u := by omega
    have hs1 : N - (L + u) + 1 = N - L - u + 1 := by omega
    have hs2 : L + u + 1 - L = u + 1 := by omega
    simp only [hLu, ↓reduceIte, hs1, hs2, isum_const]
  -- Evaluate RHS of `hsum`:
  have hrhs : isum (N + 1) (fun m => isum (N - m + 1) (fun p₁ =>
      qSq q L * ((m + 1 : Nat) : Int) +
      2 * isum K (fun ki =>
        let k := ki + 1
        qAutoCorr q L k *
          (if k ≤ m then isum (m + 1 - k) (fun t =>
            f (chainPt dir N m p₁ t) * f (chainPt dir N m p₁ (t + k))) else 0)))) =
      qSq q L * isum (N + 1) (fun m => ((N - m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int)) +
      2 * isum K (fun ki => qAutoCorr q L (ki + 1) * dirCorr dir f N (ki + 1)) := by
    have hsplit1 : isum (N + 1) (fun m => isum (N - m + 1) (fun p₁ =>
        qSq q L * ((m + 1 : Nat) : Int) +
        2 * isum K (fun ki =>
          let k := ki + 1
          qAutoCorr q L k *
            (if k ≤ m then isum (m + 1 - k) (fun t =>
              f (chainPt dir N m p₁ t) * f (chainPt dir N m p₁ (t + k))) else 0)))) =
        isum (N + 1) (fun m => isum (N - m + 1) (fun _ => qSq q L * ((m + 1 : Nat) : Int))) +
        2 * isum (N + 1) (fun m => isum (N - m + 1) (fun p₁ =>
          isum K (fun ki =>
            let k := ki + 1
            qAutoCorr q L k *
              (if k ≤ m then isum (m + 1 - k) (fun t =>
                f (chainPt dir N m p₁ t) * f (chainPt dir N m p₁ (t + k))) else 0)))) := by
      simp only [isum_add, isum_mul_left]
    rw [hsplit1]
    congr 1
    · rw [← isum_mul_left]
      apply isum_congr; intro m _
      rw [isum_const]
      rw [← Int.mul_assoc, Int.mul_comm ((N - m + 1 : Nat) : Int) (qSq q L), Int.mul_assoc]
    · congr 1
      have hcomm1 : isum (N + 1) (fun m => isum (N - m + 1) (fun p₁ =>
          isum K (fun ki =>
            let k := ki + 1
            qAutoCorr q L k *
              (if k ≤ m then isum (m + 1 - k) (fun t =>
                f (chainPt dir N m p₁ t) * f (chainPt dir N m p₁ (t + k))) else 0)))) =
          isum K (fun ki => isum (N + 1) (fun m => isum (N - m + 1) (fun p₁ =>
            let k := ki + 1
            qAutoCorr q L k *
              (if k ≤ m then isum (m + 1 - k) (fun t =>
                f (chainPt dir N m p₁ t) * f (chainPt dir N m p₁ (t + k))) else 0)))) := by
        calc _ = isum (N + 1) (fun m => isum K (fun ki => isum (N - m + 1) (fun p₁ => _))) := by
              apply isum_congr; intro m _; exact isum_comm (N - m + 1) K _
          _ = _ := isum_comm (N + 1) K _
      rw [hcomm1]
      apply isum_congr; intro ki _
      unfold dirCorr
      simp only [isum_mul_left]
      congr 1
      apply isum_congr; intro m _
      apply isum_congr; intro p₁ _
      by_cases hkm : ki + 1 ≤ m
      · have he : m + 1 - (ki + 1) = m - (ki + 1) + 1 := by omega
        simp [hkm, he]
      · simp [hkm]
  rw [hlhs, hrhs] at hsum
  exact hsum

/-- **Theorem 3.2 (`odd_window_simplex_upper_bound`, Master Odd-Window Simplex Upper Bound)**:
    For every `[1..K]`-corner-free global sign coloring `f` on `T_N^(4)` (`K ≤ N`) and every
    odd-sum integer window `q : List Int` of degree `L ≤ K`:
      `tet6(N - L) + 4 * ∑_{k=1}^K qAutoCorr(q, L, k) * balCount(f, N, k) ≤ qSq(q, L) * tet6(N)`. -/
theorem odd_window_simplex_upper_bound (K L N : Nat) (q : List Int) (f : SimplexPt → Int)
    (hf : IsGlobalSignColoring f) (hcf : SimplexBracketCornerFree K N f)
    (hLK : L ≤ K) (hKN : K ≤ N)
    (hodd : isum (L + 1) (qAt q) % 2 ≠ 0) :
    tet6 ((N - L : Nat) : Int) +
      4 * isum K (fun ki => qAutoCorr q L (ki + 1) * balCount f N (ki + 1)) ≤
    qSq q L * tet6 (N : Int) := by
  have hLN : L ≤ N := Nat.le_trans hLK hKN
  have i0 := single_dir_odd_window_ineq ⟨0, by decide⟩ K L N q f hf hLK hLN hodd
  have i1 := single_dir_odd_window_ineq ⟨1, by decide⟩ K L N q f hf hLK hLN hodd
  have i2 := single_dir_odd_window_ineq ⟨2, by decide⟩ K L N q f hf hLK hLN hodd
  have i3 := single_dir_odd_window_ineq ⟨3, by decide⟩ K L N q f hf hLK hLN hodd
  have i4 := single_dir_odd_window_ineq ⟨4, by decide⟩ K L N q f hf hLK hLN hodd
  have i5 := single_dir_odd_window_ineq ⟨5, by decide⟩ K L N q f hf hLK hLN hodd
  let F_L := isum (N - L + 1) (fun u => ((N - L - u + 1 : Nat) : Int) * ((u + 1 : Nat) : Int))
  let F_N := isum (N + 1) (fun m => ((N - m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int))
  have h6L : 6 * F_L = tet6 ((N - L : Nat) : Int) := six_mul_chain_fiber_sum (N - L)
  have h6N : 6 * F_N = tet6 (N : Int) := six_mul_chain_fiber_sum N
  have hsum6 : 6 * F_L ≤
      qSq q L * (6 * F_N) +
      2 * (isum K (fun ki => qAutoCorr q L (ki + 1) * dirCorr ⟨0, by decide⟩ f N (ki + 1)) +
           isum K (fun ki => qAutoCorr q L (ki + 1) * dirCorr ⟨1, by decide⟩ f N (ki + 1)) +
           isum K (fun ki => qAutoCorr q L (ki + 1) * dirCorr ⟨2, by decide⟩ f N (ki + 1)) +
           isum K (fun ki => qAutoCorr q L (ki + 1) * dirCorr ⟨3, by decide⟩ f N (ki + 1)) +
           isum K (fun ki => qAutoCorr q L (ki + 1) * dirCorr ⟨4, by decide⟩ f N (ki + 1)) +
           isum K (fun ki => qAutoCorr q L (ki + 1) * dirCorr ⟨5, by decide⟩ f N (ki + 1))) := by
    have hq6 : qSq q L * (6 * F_N) =
        qSq q L * F_N + qSq q L * F_N + qSq q L * F_N +
        qSq q L * F_N + qSq q L * F_N + qSq q L * F_N := by
      have : (6 : Int) * F_N = F_N + F_N + F_N + F_N + F_N + F_N := by omega
      rw [this]
      simp only [Int.mul_add]
    rw [hq6]
    dsimp only [F_L, F_N] at *
    omega
  have hcomb :
      isum K (fun ki => qAutoCorr q L (ki + 1) * dirCorr ⟨0, by decide⟩ f N (ki + 1)) +
      isum K (fun ki => qAutoCorr q L (ki + 1) * dirCorr ⟨1, by decide⟩ f N (ki + 1)) +
      isum K (fun ki => qAutoCorr q L (ki + 1) * dirCorr ⟨2, by decide⟩ f N (ki + 1)) +
      isum K (fun ki => qAutoCorr q L (ki + 1) * dirCorr ⟨3, by decide⟩ f N (ki + 1)) +
      isum K (fun ki => qAutoCorr q L (ki + 1) * dirCorr ⟨4, by decide⟩ f N (ki + 1)) +
      isum K (fun ki => qAutoCorr q L (ki + 1) * dirCorr ⟨5, by decide⟩ f N (ki + 1)) =
      -2 * isum K (fun ki => qAutoCorr q L (ki + 1) * balCount f N (ki + 1)) := by
    rw [← isum_add, ← isum_add, ← isum_add, ← isum_add, ← isum_add, ← isum_mul_left]
    apply isum_congr; intro ki hki
    have h6c := total6DirCorr_eq_neg_two_balCount K N (ki + 1) f hf hcf
      (by omega) (by omega) (by omega)
    unfold total6DirCorr at h6c
    have hdist : qAutoCorr q L (ki + 1) * dirCorr ⟨0, by decide⟩ f N (ki + 1) +
        qAutoCorr q L (ki + 1) * dirCorr ⟨1, by decide⟩ f N (ki + 1) +
        qAutoCorr q L (ki + 1) * dirCorr ⟨2, by decide⟩ f N (ki + 1) +
        qAutoCorr q L (ki + 1) * dirCorr ⟨3, by decide⟩ f N (ki + 1) +
        qAutoCorr q L (ki + 1) * dirCorr ⟨4, by decide⟩ f N (ki + 1) +
        qAutoCorr q L (ki + 1) * dirCorr ⟨5, by decide⟩ f N (ki + 1) =
        qAutoCorr q L (ki + 1) *
          (dirCorr ⟨0, by decide⟩ f N (ki + 1) + dirCorr ⟨1, by decide⟩ f N (ki + 1) +
           dirCorr ⟨2, by decide⟩ f N (ki + 1) + dirCorr ⟨3, by decide⟩ f N (ki + 1) +
           dirCorr ⟨4, by decide⟩ f N (ki + 1) + dirCorr ⟨5, by decide⟩ f N (ki + 1)) := by
      simp only [Int.mul_add]
    rw [hdist, h6c]
    rw [← Int.mul_assoc, Int.mul_comm (qAutoCorr q L (ki + 1)) (-2), Int.mul_assoc]
  rw [h6L, h6N, hcomb] at hsum6
  omega

-- =============================================================================
-- SECTION 4: ODD `F_2`-COHOMOLOGY DILATION & TRANSLATION INJECTION LOWER BOUND
-- =============================================================================

/-- Specification of an odd `F_2`-cohomology corner cycle on `T_{mSpan}^(4)`. -/
structure SimplexCycleSpec where
  mSpan : Nat
  maxScale : Nat
  corners : List (Nat × SimplexPt)

def SimplexCycleSpec.toLines (spec : SimplexCycleSpec) : List (Line4 SimplexPt) :=
  spec.corners.map (fun p => simplexCorner p.1 p.2)

/-- Pure-kernel validator for `SimplexCycleSpec` (odd length, 100% even vertex degrees, valid corners). -/
def checkSimplexCycle (spec : SimplexCycleSpec) : Bool :=
  spec.corners.all (fun p =>
    decide (1 ≤ p.1) && decide (p.1 ≤ spec.maxScale) && decide (ptSum p.2 + p.1 = spec.mSpan)) &&
  checkOddF2Cycle spec.toLines

/-- Count how many corners `(s, u) ∈ cs` dilate to scale `s * d = k`. -/
def countScaleInList (d k : Nat) : List (Nat × SimplexPt) → Int
  | [] => 0
  | (s, _) :: rest => (if s * d = k then 1 else 0) + countScaleInList d k rest

def countDilatedScale (spec : SimplexCycleSpec) (d k : Nat) : Int :=
  countScaleInList d k spec.corners

/-- Nested-simplex affine shift bound:
    when `M₁ + d * ptSum u = M₂` and `g ≥ 0`,
    `sumSimplex M₁ (fun w => g (affMap w d u)) ≤ sumSimplex M₂ g`. -/
theorem sumSimplex_affMap_le (M₁ M₂ d : Nat) (u : SimplexPt) (g : SimplexPt → Int)
    (hM : M₁ + d * ptSum u = M₂)
    (hnn : ∀ b, 0 ≤ g b) :
    sumSimplex M₁ (fun w => g (affMap w d u)) ≤ sumSimplex M₂ g := by
  unfold sumSimplex
  unfold ptSum at hM
  have hstep_c : ∀ a b, a + b ≤ M₁ →
      isum (M₁ - a - b + 1) (fun c => g (affMap (a, b, c, M₁ - a - b - c) d u)) ≤
      isum (M₂ - (a + d * u.1) - (b + d * u.2.1) + 1)
        (fun c' => g (a + d * u.1, b + d * u.2.1, c', M₂ - (a + d * u.1) - (b + d * u.2.1) - c')) := by
    intro a b hab
    have hcongr : isum (M₁ - a - b + 1) (fun c => g (affMap (a, b, c, M₁ - a - b - c) d u)) =
        isum (M₁ - a - b + 1) (fun c =>
          let c' := c + d * u.2.2.1
          g (a + d * u.1, b + d * u.2.1, c', M₂ - (a + d * u.1) - (b + d * u.2.1) - c')) := by
      apply isum_congr; intro c hc
      unfold affMap ptAdd ptScale; dsimp only
      have hd4 : (M₁ - a - b - c) + d * u.2.2.2 =
          M₂ - (a + d * u.1) - (b + d * u.2.1) - (c + d * u.2.2.1) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at hM
        omega
      rw [hd4]
    rw [hcongr]
    apply isum_shift_le_of_nonneg (M₁ - a - b) (M₂ - (a + d * u.1) - (b + d * u.2.1)) (d * u.2.2.1)
    · intro c'; exact hnn _
    · rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at hM; omega
  have hstep_b : ∀ a, a ≤ M₁ →
      isum (M₁ - a + 1) (fun b =>
        isum (M₁ - a - b + 1) (fun c => g (affMap (a, b, c, M₁ - a - b - c) d u))) ≤
      isum (M₂ - (a + d * u.1) + 1) (fun b' =>
        isum (M₂ - (a + d * u.1) - b' + 1)
          (fun c' => g (a + d * u.1, b', c', M₂ - (a + d * u.1) - b' - c'))) := by
    intro a ha
    have hle1 : isum (M₁ - a + 1) (fun b =>
        isum (M₁ - a - b + 1) (fun c => g (affMap (a, b, c, M₁ - a - b - c) d u))) ≤
        isum (M₁ - a + 1) (fun b =>
          isum (M₂ - (a + d * u.1) - (b + d * u.2.1) + 1)
            (fun c' => g (a + d * u.1, b + d * u.2.1, c', M₂ - (a + d * u.1) - (b + d * u.2.1) - c'))) := by
      apply isum_le; intro b hb
      exact hstep_c a b (by omega)
    have hle2 : isum (M₁ - a + 1) (fun b =>
        isum (M₂ - (a + d * u.1) - (b + d * u.2.1) + 1)
          (fun c' => g (a + d * u.1, b + d * u.2.1, c', M₂ - (a + d * u.1) - (b + d * u.2.1) - c'))) ≤
        isum (M₂ - (a + d * u.1) + 1) (fun b' =>
          isum (M₂ - (a + d * u.1) - b' + 1)
            (fun c' => g (a + d * u.1, b', c', M₂ - (a + d * u.1) - b' - c'))) := by
      apply isum_shift_le_of_nonneg (M₁ - a) (M₂ - (a + d * u.1)) (d * u.2.1)
      · intro b'; exact isum_nonneg _ _ (fun _ _ => hnn _)
      · rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at hM; omega
    exact Int.le_trans hle1 hle2
  have hle_a1 : isum (M₁ + 1) (fun a =>
      isum (M₁ - a + 1) (fun b =>
        isum (M₁ - a - b + 1) (fun c => g (affMap (a, b, c, M₁ - a - b - c) d u)))) ≤
      isum (M₁ + 1) (fun a =>
        isum (M₂ - (a + d * u.1) + 1) (fun b' =>
          isum (M₂ - (a + d * u.1) - b' + 1)
            (fun c' => g (a + d * u.1, b', c', M₂ - (a + d * u.1) - b' - c')))) := by
    apply isum_le; intro a ha; exact hstep_b a (by omega)
  have hle_a2 : isum (M₁ + 1) (fun a =>
      isum (M₂ - (a + d * u.1) + 1) (fun b' =>
        isum (M₂ - (a + d * u.1) - b' + 1)
          (fun c' => g (a + d * u.1, b', c', M₂ - (a + d * u.1) - b' - c')))) ≤
      isum (M₂ + 1) (fun a' =>
        isum (M₂ - a' + 1) (fun b' =>
          isum (M₂ - a' - b' + 1)
            (fun c' => g (a', b', c', M₂ - a' - b' - c')))) := by
    apply isum_shift_le_of_nonneg M₁ M₂ (d * u.1)
    · intro a'; exact isum_nonneg _ _ (fun _ _ => isum_nonneg _ _ (fun _ _ => hnn _))
    · rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at hM; omega
  exact Int.le_trans hle_a1 hle_a2

/-- Pointwise dilated corner balance sum at shift `w`. -/
def evalCornersAt (f : SimplexPt → Int) (d : Nat) (w : SimplexPt) :
    List (Nat × SimplexPt) → Int
  | [] => 0
  | (s, u) :: rest =>
    (lineBal f (simplexCorner (s * d) (affMap w d u)) : Int) + evalCornersAt f d w rest

private theorem eval_mapped_cycle_eq (f : SimplexPt → Int) (d : Nat) (w : SimplexPt) :
    ∀ (cs : List (Nat × SimplexPt)),
      ((evalWeighted f
        ((cs.map (fun p => (simplexCorner p.1 p.2, 1))).map
          (fun q => (Line4.map (affMap w d) q.1, q.2))) : Nat) : Int) =
      evalCornersAt f d w cs
  | [] => rfl
  | (s, u) :: rest => by
    simp only [List.map_cons, evalWeighted, Nat.one_mul, map_affMap_simplexCorner, evalCornersAt]
    rw [← eval_mapped_cycle_eq f d w rest]
    omega

private theorem isum_delta_indicator (K k₀ : Nat) (V : Nat → Int)
    (hk1 : 1 ≤ k₀) (hkK : k₀ ≤ K) :
    V k₀ = isum K (fun ki => (if k₀ = ki + 1 then 1 else 0) * V (ki + 1)) := by
  have hK : K = (k₀ - 1) + (1 + (K - k₀)) := by omega
  rw [hK, isum_split (k₀ - 1), isum_split 1]
  have h1 : isum (k₀ - 1) (fun ki => (if k₀ = ki + 1 then 1 else 0) * V (ki + 1)) = 0 := by
    apply isum_eq_zero; intro ki hki
    have hne : k₀ ≠ ki + 1 := by omega
    simp [hne]
  have h3 : isum (K - k₀) (fun i =>
      (if k₀ = (k₀ - 1) + (1 + i) + 1 then 1 else 0) * V ((k₀ - 1) + (1 + i) + 1)) = 0 := by
    apply isum_eq_zero; intro i hi
    have hne : k₀ ≠ (k₀ - 1) + (1 + i) + 1 := by omega
    simp [hne]
  have h2 : isum 1 (fun i => (if k₀ = (k₀ - 1) + i + 1 then 1 else 0) * V ((k₀ - 1) + i + 1)) = V k₀ := by
    simp only [isum, Nat.add_zero, Int.zero_add]
    have heq : (k₀ - 1) + 1 = k₀ := by omega
    simp [heq]
  rw [h1, h2, h3]; omega

private theorem sumSimplex_evalCorners_le (f : SimplexPt → Int) (K N M₁ d : Nat) :
    ∀ (cs : List (Nat × SimplexPt)),
      (∀ p ∈ cs, 1 ≤ p.1 * d ∧ p.1 * d ≤ K ∧ M₁ + d * ptSum p.2 = N - p.1 * d) →
      sumSimplex M₁ (fun w => evalCornersAt f d w cs) ≤
      isum K (fun ki => countScaleInList d (ki + 1) cs * balCount f N (ki + 1))
  | [], _ => by
    have hz1 : sumSimplex M₁ (fun w => evalCornersAt f d w []) = 0 := by
      unfold sumSimplex evalCornersAt
      simp only [isum_zero]
    have hz2 : isum K (fun ki => countScaleInList d (ki + 1) [] * balCount f N (ki + 1)) = 0 := by
      apply isum_eq_zero; intro ki _; simp [countScaleInList]
    rw [hz1, hz2]
    exact Int.le_refl 0
  | (s, u) :: rest, hcs => by
    rcases hcs (s, u) (List.Mem.head _) with ⟨hs1, hsK, hM_su⟩
    have ih := sumSimplex_evalCorners_le f K N M₁ d rest
      (fun p hp => hcs p (List.Mem.tail _ hp))
    have hsplit : sumSimplex M₁ (fun w => evalCornersAt f d w ((s, u) :: rest)) =
        sumSimplex M₁ (fun w => (lineBal f (simplexCorner (s * d) (affMap w d u)) : Int)) +
        sumSimplex M₁ (fun w => evalCornersAt f d w rest) := by
      simpa [evalCornersAt] using sumSimplex_add M₁
        (fun w => (lineBal f (simplexCorner (s * d) (affMap w d u)) : Int))
        (fun w => evalCornersAt f d w rest)
    have hhead : sumSimplex M₁ (fun w => (lineBal f (simplexCorner (s * d) (affMap w d u)) : Int)) ≤
        balCount f N (s * d) :=
      sumSimplex_affMap_le M₁ (N - s * d) d u
        (fun b => (lineBal f (simplexCorner (s * d) b) : Int)) hM_su (fun _ => by omega)
    rw [isum_delta_indicator K (s * d) (balCount f N) hs1 hsK] at hhead
    have hrhs : isum K (fun ki => countScaleInList d (ki + 1) ((s, u) :: rest) * balCount f N (ki + 1)) =
        isum K (fun ki => (if s * d = ki + 1 then 1 else 0) * balCount f N (ki + 1)) +
        isum K (fun ki => countScaleInList d (ki + 1) rest * balCount f N (ki + 1)) := by
      rw [← isum_add]
      apply isum_congr; intro ki _
      simp only [countScaleInList, Int.add_mul]
    rw [hsplit, hrhs]
    exact Int.add_le_add hhead ih

/-- **Theorem 4.1 (`cycle_dilation_simplex_lower_bound`, Zero-SAT Odd-Cycle Dilation Lower Bound)**:
    For every verified `spec : SimplexCycleSpec` (`checkSimplexCycle spec = true`), every dilation
    `d ≥ 1` with `spec.maxScale * d ≤ K` and `spec.mSpan * d ≤ N`, and every `[1..K]`-corner-free
    global sign coloring `f` on `T_N^(4)`:
      `tet6(N - spec.mSpan * d) ≤ 6 * ∑_{k=1}^K countDilatedScale(spec, d, k) * balCount(f, N, k)`. -/
theorem cycle_dilation_simplex_lower_bound (K N d : Nat) (spec : SimplexCycleSpec)
    (f : SimplexPt → Int)
    (hf : IsGlobalSignColoring f) (hcf : SimplexBracketCornerFree K N f)
    (hspec : checkSimplexCycle spec = true)
    (hd1 : 1 ≤ d) (hmaxK : spec.maxScale * d ≤ K) (hmN : spec.mSpan * d ≤ N) :
    tet6 ((N - spec.mSpan * d : Nat) : Int) ≤
    6 * isum K (fun ki => countDilatedScale spec d (ki + 1) * balCount f N (ki + 1)) := by
  unfold checkSimplexCycle at hspec
  simp only [Bool.and_eq_true] at hspec
  rcases hspec with ⟨hall_c, hcycle_ok⟩
  have hrule_sound : (ForcingRule.ofOddF2Cycle spec.toLines).Sound :=
    (checkOddF2Cycle_sound spec.toLines hcycle_ok).2.2
  have hcorners_prop : ∀ p ∈ spec.corners,
      1 ≤ p.1 ∧ p.1 ≤ spec.maxScale ∧ ptSum p.2 + p.1 = spec.mSpan := by
    intro p hp
    have h := List.all_eq_true.mp hall_c p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  let M₁ := N - spec.mSpan * d
  -- Pointwise at each shift `w` with `ptSum w = M₁`, mapped rule forces `evalCornersAt f d w ≥ 1`:
  have hpt : ∀ w : SimplexPt, ptSum w = M₁ → 6 ≤ 6 * evalCornersAt f d w spec.corners := by
    intro w hw
    have hmapped := ForcingRule.map_sound (affMap w d) (ForcingRule.ofOddF2Cycle spec.toLines) hrule_sound
    have hlf_req : LineFreeOn ((ForcingRule.ofOddF2Cycle spec.toLines).map (affMap w d)).requiredLines f := by
      intro L hL
      unfold ForcingRule.ofOddF2Cycle ForcingRule.map ForcingRule.requiredLines SimplexCycleSpec.toLines at hL
      dsimp only at hL
      simp only [List.map_nil, List.append_nil] at hL
      rcases List.mem_map.mp hL with ⟨q1, hq1, rfl⟩
      rcases List.mem_map.mp hq1 with ⟨q, hq, rfl⟩
      rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
      rcases List.mem_map.mp hq0 with ⟨p, hp, rfl⟩
      rcases hcorners_prop p hp with ⟨hs1, hsmax, hsum_m⟩
      dsimp only
      rw [map_affMap_simplexCorner]
      apply hcf (p.1 * d) (affMap w d p.2)
      · exact Nat.mul_le_mul hs1 hd1
      · exact Nat.le_trans (Nat.mul_le_mul_right d hsmax) hmaxK
      · unfold affMap ptAdd ptScale ptSum at *
        dsimp only at *
        have hdist : d * p.2.1 + d * p.2.2.1 + d * p.2.2.2.1 + d * p.2.2.2.2 + p.1 * d =
            (p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2 + p.1) * d := by
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
          simp only [Nat.mul_comm d]
        rw [hsum_m] at hdist
        omega
    have hev_ge : ((ForcingRule.ofOddF2Cycle spec.toLines).map (affMap w d)).eval f ≥ 1 :=
      hmapped f hf hlf_req
    unfold ForcingRule.eval ForcingRule.map ForcingRule.ofOddF2Cycle SimplexCycleSpec.toLines at hev_ge
    dsimp only at hev_ge
    have heq := eval_mapped_cycle_eq f d w spec.corners
    simp only [List.map_map] at hev_ge heq
    have hev_int : (1 : Int) ≤
        ((evalWeighted f
          (spec.corners.map
            ((fun q => (Line4.map (affMap w d) q.1, q.2)) ∘
             fun p => (simplexCorner p.1 p.2, 1))) : Nat) : Int) := by
      have h1 : 1 ≤ evalWeighted f
          (spec.corners.map
            (((fun p => (Line4.map (affMap w d) p.1, p.2)) ∘ fun L => (L, 1)) ∘
             fun p => simplexCorner p.1 p.2)) := hev_ge
      have hfn : (((fun p : Line4 SimplexPt × Nat => (Line4.map (affMap w d) p.1, p.2)) ∘
                    fun L => (L, 1)) ∘
                  fun p : Nat × SimplexPt => simplexCorner p.1 p.2) =
                 ((fun q : Line4 SimplexPt × Nat => (Line4.map (affMap w d) q.1, q.2)) ∘
                  fun p : Nat × SimplexPt => (simplexCorner p.1 p.2, 1)) := rfl
      rw [hfn] at h1
      omega
    rw [heq] at hev_int
    omega
  have hlow1 : tet6 (M₁ : Int) ≤ 6 * sumSimplex M₁ (fun w => evalCornersAt f d w spec.corners) := by
    rw [← sumSimplex_const_six M₁, ← sumSimplex_mul_left]
    exact sumSimplex_le M₁ _ _ hpt
  have hup1 : sumSimplex M₁ (fun w => evalCornersAt f d w spec.corners) ≤
      isum K (fun ki => countDilatedScale spec d (ki + 1) * balCount f N (ki + 1)) := by
    unfold countDilatedScale
    apply sumSimplex_evalCorners_le f K N M₁ d spec.corners
    intro p hp
    rcases hcorners_prop p hp with ⟨hs1, hsmax, hsum_m⟩
    refine ⟨Nat.mul_le_mul hs1 hd1,
            Nat.le_trans (Nat.mul_le_mul_right d hsmax) hmaxK, ?_⟩
    have hm_eq : d * ptSum p.2 + p.1 * d = spec.mSpan * d := by
      rw [← hsum_m, Nat.add_mul, Nat.mul_comm d]
    omega
  have hup6 := Int.mul_le_mul_of_nonneg_left hup1 (by decide : (0 : Int) ≤ 6)
  exact Int.le_trans hlow1 hup6

-- =============================================================================
-- SECTION 5: CUBIC POLYNOMIAL POSITIVITY & ZERO-SAT BRACKET CONTRADICTION ENGINE
-- =============================================================================

/-- Cubic polynomial `c₀ + c₁ x + c₂ x^2 + c₃ x^3` over `Int`. -/
abbrev Poly3 := Int × Int × Int × Int

def evalCubic (p : Poly3) (x : Int) : Int :=
  p.1 + p.2.1 * x + p.2.2.1 * (x * x) + p.2.2.2 * (x * x * x)

def polyZero : Poly3 := (0, 0, 0, 0)

def polyAdd (a b : Poly3) : Poly3 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

def polySub (a b : Poly3) : Poly3 :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2)

def polyScale (c : Int) (p : Poly3) : Poly3 :=
  (c * p.1, c * p.2.1, c * p.2.2.1, c * p.2.2.2)

theorem evalCubic_zero (x : Int) : evalCubic polyZero x = 0 := by
  unfold evalCubic polyZero; dsimp only; omega

theorem evalCubic_add (a b : Poly3) (x : Int) :
    evalCubic (polyAdd a b) x = evalCubic a x + evalCubic b x := by
  unfold evalCubic polyAdd; dsimp only
  simp only [Int.add_mul]
  omega

theorem evalCubic_sub (a b : Poly3) (x : Int) :
    evalCubic (polySub a b) x = evalCubic a x - evalCubic b x := by
  unfold evalCubic polySub; dsimp only
  simp only [Int.sub_mul]
  omega

theorem evalCubic_scale (c : Int) (p : Poly3) (x : Int) :
    evalCubic (polyScale c p) x = c * evalCubic p x := by
  unfold evalCubic polyScale; dsimp only
  simp only [Int.mul_add, Int.mul_assoc]

/-- Exact Taylor expansion of `tet6 (M₀ + x) = (M₀ + x + 3)(M₀ + x + 2)(M₀ + x + 1)` in `x`. -/
def tet6ShiftPoly (M₀ : Int) : Poly3 :=
  (tet6 M₀, 3 * (M₀ * M₀) + 12 * M₀ + 11, 3 * M₀ + 6, 1)

private theorem quad_shift (A B x : Int) :
    (A + x) * (B + x) = A * B + (A + B) * x + x * x := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_comm x B]
  omega

private theorem cubic_shift (P Q C x : Int) :
    (P + Q * x + x * x) * (C + x) =
    P * C + (P + Q * C) * x + (Q + C) * (x * x) + 1 * (x * x * x) := by
  simp only [Int.add_mul, Int.mul_add, Int.one_mul]
  have h1 : Q * x * C = (Q * C) * x := by
    rw [Int.mul_assoc, Int.mul_comm x C, ← Int.mul_assoc]
  have h2 : Q * x * x = Q * (x * x) := Int.mul_assoc Q x x
  have h3 : x * x * C = C * (x * x) := Int.mul_comm (x * x) C
  rw [h1, h2, h3]
  omega

theorem tet6_add_eq_evalCubic (M₀ x : Int) :
    tet6 (M₀ + x) = evalCubic (tet6ShiftPoly M₀) x := by
  unfold tet6 evalCubic tet6ShiftPoly
  dsimp only
  have h1 : M₀ + x + 3 = (M₀ + 3) + x := by omega
  have h2 : M₀ + x + 2 = (M₀ + 2) + x := by omega
  have h3 : M₀ + x + 1 = (M₀ + 1) + x := by omega
  rw [h1, h2, h3, quad_shift (M₀ + 3) (M₀ + 2) x,
      cubic_shift ((M₀ + 3) * (M₀ + 2)) ((M₀ + 3) + (M₀ + 2)) (M₀ + 1) x]
  have hc1 : (M₀ + 3) * (M₀ + 2) + ((M₀ + 3) + (M₀ + 2)) * (M₀ + 1) =
      3 * (M₀ * M₀) + 12 * M₀ + 11 := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_one]
    omega
  have hc2 : ((M₀ + 3) + (M₀ + 2)) + (M₀ + 1) = 3 * M₀ + 6 := by omega
  rw [hc1, hc2]
  rfl

theorem evalCubic_pos_of_nonneg (p : Poly3) (x : Int) (hx : 0 ≤ x)
    (h0 : 0 < p.1) (h1 : 0 ≤ p.2.1) (h2 : 0 ≤ p.2.2.1) (h3 : 0 ≤ p.2.2.2) :
    0 < evalCubic p x := by
  unfold evalCubic
  have hx2 : 0 ≤ x * x := Int.mul_nonneg hx hx
  have hx3 : 0 ≤ x * (x * x) := Int.mul_nonneg hx hx2
  have t1 : 0 ≤ p.2.1 * x := Int.mul_nonneg h1 hx
  have t2 : 0 ≤ p.2.2.1 * (x * x) := Int.mul_nonneg h2 hx2
  have t3 : 0 ≤ p.2.2.2 * (x * x * x) := by
    rw [Int.mul_assoc x x x]
    exact Int.mul_nonneg h3 hx3
  omega

/-- Aggregated scale weight `P̃_k` across active dilations `(spec, d, cNum, qMw)`
    (using exact precomputed `qMw = mw / |C|` verified by multiplication — zero `Nat.div`!). -/
def sumDilationScaleWeight (denW k : Nat) :
    List (SimplexCycleSpec × Nat × Nat × Nat) → Int
  | [] => 0
  | (spec, d, cNum, qMw) :: rest =>
    ((denW : Int) * (cNum : Int) * (qMw : Int)) *
      countDilatedScale spec d k +
    sumDilationScaleWeight denW k rest

/-- Aggregated `LHS_int(N)` across active dilations. -/
def evalDilationLhs (denW N : Nat) :
    List (SimplexCycleSpec × Nat × Nat × Nat) → Int
  | [] => 0
  | (spec, d, cNum, qMw) :: rest =>
    (2 * (denW : Int) * (cNum : Int) * (qMw : Int)) *
      tet6 ((N - spec.mSpan * d : Nat) : Int) +
    evalDilationLhs denW N rest

/-- Symbolic cubic polynomial for `evalDilationLhs denW (N₀ + δ)` as a function of `δ ≥ 0`. -/
def dilationLhsPoly (denW N₀ : Nat) :
    List (SimplexCycleSpec × Nat × Nat × Nat) → Poly3
  | [] => polyZero
  | (spec, d, cNum, qMw) :: rest =>
    polyAdd
      (polyScale (2 * (denW : Int) * (cNum : Int) * (qMw : Int))
        (tet6ShiftPoly ((N₀ - spec.mSpan * d : Nat) : Int)))
      (dilationLhsPoly denW N₀ rest)

/-- Symbolic cubic polynomial for `LHS_int(N₀ + δ) - RHS_int(N₀ + δ)`. -/
def zeroSatGapPoly (N₀ mw denC denW L wNum : Nat)
    (dils : List (SimplexCycleSpec × Nat × Nat × Nat)) (q : List Int) : Poly3 :=
  let lhsP := dilationLhsPoly denW N₀ dils
  let cRhs : Int := 3 * (denC : Int) * (mw : Int) * (wNum : Int)
  let rhsP := polyScale cRhs
    (polySub (polyScale (qSq q L) (tet6ShiftPoly (N₀ : Int)))
             (tet6ShiftPoly ((N₀ - L : Nat) : Int)))
  polySub lhsP rhsP

/-- Complete pure-kernel Boolean verifier for a Zero-SAT `[1..K]` symmetric bracket certificate! -/
def checkZeroSatBracketCert (K N₀ mw denC denW L wNum : Nat)
    (dils : List (SimplexCycleSpec × Nat × Nat × Nat)) (q : List Int) : Bool :=
  let dimsOK := decide (1 ≤ K) && decide (K ≤ N₀) && decide (1 ≤ L) && decide (L ≤ K) &&
                decide (q.length = L + 1) && decide (isum (L + 1) (qAt q) % 2 ≠ 0) &&
                decide (0 < mw) && decide (0 < denC) && decide (0 < denW) && decide (0 < wNum)
  let dilsOK := dils.all (fun (spec, d, cNum, qMw) =>
    checkSimplexCycle spec &&
    decide (1 ≤ d) &&
    decide (spec.maxScale * d ≤ K) &&
    decide (spec.mSpan * d ≤ N₀) &&
    decide (0 < cNum) &&
    decide (qMw * spec.corners.length = mw))
  let domOK := (List.range K).all (fun ki =>
    let k := ki + 1
    let pTilde := sumDilationScaleWeight denW k dils
    let rTilde := (denC : Int) * (mw : Int) * (wNum : Int) * qAutoCorr q L k
    decide (pTilde ≤ rTilde))
  let gp := zeroSatGapPoly N₀ mw denC denW L wNum dils q
  let polyOK := decide (0 < gp.1) && decide (0 ≤ gp.2.1) &&
                decide (0 ≤ gp.2.2.1) && decide (0 ≤ gp.2.2.2)
  dimsOK && dilsOK && domOK && polyOK

private theorem dilationLhs_le_twelve_bal (K N denW : Nat)
    (f : SimplexPt → Int) (hf : IsGlobalSignColoring f) (hcf : SimplexBracketCornerFree K N f) :
    ∀ (dils : List (SimplexCycleSpec × Nat × Nat × Nat)),
      (∀ ad ∈ dils, checkSimplexCycle ad.1 = true ∧ 1 ≤ ad.2.1 ∧
        ad.1.maxScale * ad.2.1 ≤ K ∧ ad.1.mSpan * ad.2.1 ≤ N) →
      evalDilationLhs denW N dils ≤
      12 * isum K (fun ki => sumDilationScaleWeight denW (ki + 1) dils * balCount f N (ki + 1))
  | [], _ => by
    simp only [evalDilationLhs, sumDilationScaleWeight, Int.zero_mul, isum_zero, Int.mul_zero]
    exact Int.le_refl 0
  | (spec, d, cNum, qMw) :: rest, hdils => by
    rcases hdils (spec, d, cNum, qMw) (List.Mem.head _) with ⟨hcyc, hd1, hmaxK, hmN⟩
    have ih := dilationLhs_le_twelve_bal K N denW f hf hcf rest
      (fun ad had => hdils ad (List.Mem.tail _ had))
    have hlow := cycle_dilation_simplex_lower_bound K N d spec f hf hcf hcyc hd1 hmaxK hmN
    let W : Int := (denW : Int) * (cNum : Int) * (qMw : Int)
    have hW_nn : 0 ≤ 2 * W := by
      dsimp [W]
      apply Int.mul_nonneg (by decide)
      apply Int.mul_nonneg
      · apply Int.mul_nonneg (by omega) (by omega)
      · omega
    have hhead := Int.mul_le_mul_of_nonneg_left hlow hW_nn
    have h12 : (2 * W) * (6 * isum K (fun ki => countDilatedScale spec d (ki + 1) * balCount f N (ki + 1))) =
        12 * isum K (fun ki => (W * countDilatedScale spec d (ki + 1)) * balCount f N (ki + 1)) := by
      have hc : (2 * W) * (6 * isum K (fun ki => countDilatedScale spec d (ki + 1) * balCount f N (ki + 1))) =
          12 * (W * isum K (fun ki => countDilatedScale spec d (ki + 1) * balCount f N (ki + 1))) := by
        rw [← Int.mul_assoc, Int.mul_assoc 2 W 6, Int.mul_comm W 6, ← Int.mul_assoc, Int.mul_assoc]
        rfl
      rw [hc, ← isum_mul_left]
      congr 1
      apply isum_congr; intro ki _
      dsimp [W]; simp only [Int.mul_assoc]
    rw [h12] at hhead
    have h2W : 2 * W = 2 * (denW : Int) * (cNum : Int) * (qMw : Int) := by
      dsimp [W]; simp only [Int.mul_assoc]
    rw [h2W] at hhead
    simp only [evalDilationLhs]
    have hrhs : 12 * isum K (fun ki =>
        sumDilationScaleWeight denW (ki + 1) ((spec, d, cNum, qMw) :: rest) * balCount f N (ki + 1)) =
        12 * isum K (fun ki => (W * countDilatedScale spec d (ki + 1)) * balCount f N (ki + 1)) +
        12 * isum K (fun ki => sumDilationScaleWeight denW (ki + 1) rest * balCount f N (ki + 1)) := by
      rw [← Int.mul_add, ← isum_add]
      congr 1
      apply isum_congr; intro ki _
      simp only [sumDilationScaleWeight, Int.add_mul]
      rfl
    rw [hrhs]
    exact Int.add_le_add hhead ih

private theorem evalDilationLhs_eq_poly (denW N₀ δ : Nat) :
    ∀ (dils : List (SimplexCycleSpec × Nat × Nat × Nat)),
      (∀ ad ∈ dils, ad.1.mSpan * ad.2.1 ≤ N₀) →
      evalDilationLhs denW (N₀ + δ) dils =
      evalCubic (dilationLhsPoly denW N₀ dils) (δ : Int)
  | [], _ => by simp [evalDilationLhs, dilationLhsPoly, evalCubic_zero]
  | (spec, d, cNum, qMw) :: rest, hle => by
    have hm := hle (spec, d, cNum, qMw) (List.Mem.head _)
    dsimp only at hm
    have ih := evalDilationLhs_eq_poly denW N₀ δ rest (fun ad had => hle ad (List.Mem.tail _ had))
    simp only [evalDilationLhs, dilationLhsPoly, evalCubic_add, evalCubic_scale, ← ih]
    have hsub : ((N₀ + δ - spec.mSpan * d : Nat) : Int) =
        ((N₀ - spec.mSpan * d : Nat) : Int) + (δ : Int) := by omega
    rw [hsub, tet6_add_eq_evalCubic]

/-- **Theorem 5.1 (`zero_sat_bracket_unsat_ge`, Master Zero-SAT Simplex Contradiction Engine)**:
    Whenever `checkZeroSatBracketCert K N₀ mw denC denW L wNum dils q = true`, then for EVERY
    `N ≥ N₀` and EVERY global sign coloring `f : SimplexPt → Int`, `f` CANNOT be `[1..K]`-corner-free
    on `T_N^(4)`! -/
theorem zero_sat_bracket_unsat_ge (K N₀ mw denC denW L wNum : Nat)
    (dils : List (SimplexCycleSpec × Nat × Nat × Nat)) (q : List Int)
    (hcert : checkZeroSatBracketCert K N₀ mw denC denW L wNum dils q = true) :
    ∀ (N : Nat), N₀ ≤ N →
      ∀ (f : SimplexPt → Int), IsGlobalSignColoring f → ¬ SimplexBracketCornerFree K N f := by
  unfold checkZeroSatBracketCert at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨hdims, hdils_b⟩, hdom_b⟩, hpoly_b⟩
  simp only [decide_eq_true_eq] at hdims hpoly_b
  rcases hpoly_b with ⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩
  rcases hdims with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hK1, hKN₀⟩, hL1⟩, hLK⟩, hqlen⟩, hqodd⟩, hmw⟩, hdenC⟩, hdenW⟩, hwNum⟩
  intro N hN₀ f hf hcf
  let δ : Nat := N - N₀
  have hN_eq : N = N₀ + δ := by omega
  have hKN : K ≤ N := by omega
  have hdils_prop : ∀ ad ∈ dils, checkSimplexCycle ad.1 = true ∧ 1 ≤ ad.2.1 ∧
      ad.1.maxScale * ad.2.1 ≤ K ∧ ad.1.mSpan * ad.2.1 ≤ N := by
    intro ad had
    have h := List.all_eq_true.mp hdils_b ad had
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, Nat.le_trans h.1.1.2 hN₀⟩
  have hdils_N₀ : ∀ ad ∈ dils, ad.1.mSpan * ad.2.1 ≤ N₀ := by
    intro ad had
    have h := List.all_eq_true.mp hdils_b ad had
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  -- 1. Lower bound from dilated odd `F_2`-cohomology cycles:
  have hLhs_le := dilationLhs_le_twelve_bal K N denW f hf hcf dils hdils_prop
  -- 2. Scale domination `P̃_k ≤ R̃_k` (`balCount ≥ 0`):
  let cR : Int := (denC : Int) * (mw : Int) * (wNum : Int)
  have hDom_le : 12 * isum K (fun ki => sumDilationScaleWeight denW (ki + 1) dils * balCount f N (ki + 1)) ≤
      12 * isum K (fun ki => (cR * qAutoCorr q L (ki + 1)) * balCount f N (ki + 1)) := by
    apply Int.mul_le_mul_of_nonneg_left _ (by decide)
    apply isum_le; intro ki hki
    have hdom_k := List.all_eq_true.mp hdom_b ki (List.mem_range.mpr hki)
    simp only [decide_eq_true_eq] at hdom_k
    exact Int.mul_le_mul_of_nonneg_right hdom_k (balCount_nonneg f N (ki + 1))
  -- 3. Upper bound from Extended Odd-Window SOS:
  have hSos := odd_window_simplex_upper_bound K L N q f hf hcf hLK hKN hqodd
  have hcR_nn : 0 ≤ 3 * cR := by
    dsimp [cR]
    apply Int.mul_nonneg (by decide)
    apply Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hSos_scaled := Int.mul_le_mul_of_nonneg_left hSos hcR_nn
  have hRhs_le : 12 * isum K (fun ki => (cR * qAutoCorr q L (ki + 1)) * balCount f N (ki + 1)) ≤
      (3 * cR) * (qSq q L * tet6 (N : Int) - tet6 ((N - L : Nat) : Int)) := by
    have h12 : 12 * isum K (fun ki => (cR * qAutoCorr q L (ki + 1)) * balCount f N (ki + 1)) =
        (3 * cR) * (4 * isum K (fun ki => qAutoCorr q L (ki + 1) * balCount f N (ki + 1))) := by
      have hpull : isum K (fun ki => (cR * qAutoCorr q L (ki + 1)) * balCount f N (ki + 1)) =
          cR * isum K (fun ki => qAutoCorr q L (ki + 1) * balCount f N (ki + 1)) := by
        rw [← isum_mul_left]
        apply isum_congr; intro ki _
        rw [Int.mul_assoc]
      have hc12 : (12 : Int) * (cR * isum K (fun ki => qAutoCorr q L (ki + 1) * balCount f N (ki + 1))) =
          (3 * cR) * (4 * isum K (fun ki => qAutoCorr q L (ki + 1) * balCount f N (ki + 1))) := by
        have h34 : (3 * cR) * 4 = 12 * cR := by
          rw [Int.mul_comm (3 * cR) 4, ← Int.mul_assoc]; rfl
        rw [← Int.mul_assoc (3 * cR) 4, h34]
        dsimp [cR]; simp only [Int.mul_assoc]
      rw [hpull, hc12]
    rw [h12]
    rw [Int.mul_add] at hSos_scaled
    rw [Int.mul_sub]
    omega
  have hChain_le : evalDilationLhs denW N dils ≤
      (3 * cR) * (qSq q L * tet6 (N : Int) - tet6 ((N - L : Nat) : Int)) :=
    Int.le_trans (Int.le_trans hLhs_le hDom_le) hRhs_le
  -- 4. Strict polynomial positivity `LHS(N₀ + δ) - RHS(N₀ + δ) > 0`:
  have hGap_eq : evalDilationLhs denW N dils -
      (3 * cR) * (qSq q L * tet6 (N : Int) - tet6 ((N - L : Nat) : Int)) =
      evalCubic (zeroSatGapPoly N₀ mw denC denW L wNum dils q) (δ : Int) := by
    rw [hN_eq]
    unfold zeroSatGapPoly
    dsimp only
    rw [evalCubic_sub, ← evalDilationLhs_eq_poly denW N₀ δ dils hdils_N₀,
        evalCubic_scale, evalCubic_sub, evalCubic_scale]
    have hcastN : ((N₀ + δ : Nat) : Int) = (N₀ : Int) + (δ : Int) := by omega
    have hLN₀ : L ≤ N₀ := Nat.le_trans hLK hKN₀
    have hcastNL : ((N₀ + δ - L : Nat) : Int) = ((N₀ - L : Nat) : Int) + (δ : Int) := by omega
    rw [hcastN, hcastNL, tet6_add_eq_evalCubic, tet6_add_eq_evalCubic]
    dsimp [cR]; simp only [Int.mul_assoc]
  have hGap_pos : 0 < evalCubic (zeroSatGapPoly N₀ mw denC denW L wNum dils q) (δ : Int) :=
    evalCubic_pos_of_nonneg _ (δ : Int) (by omega) hp0 hp1 hp2 hp3
  omega

-- =============================================================================
-- SYMMETRIC CUBE LIFT ON `[4]^N` (`Word4 N := Fin N → Fin 4`)
-- =============================================================================

abbrev Word4 (N : Nat) := Fin N → Fin 4

structure Root4 (N : Nat) where
  coord : Fin N → Option (Fin 4)
  hasWild : ∃ i : Fin N, coord i = none

def Root4.eval {N : Nat} (τ : Root4 N) (x : Fin 4) : Word4 N :=
  fun i => match τ.coord i with | none => x | some a => a

def Root4.scale {N : Nat} (τ : Root4 N) : Nat :=
  (List.finRange N).countP (fun i => (τ.coord i).isNone)

abbrev fin4_0 : Fin 4 := ⟨0, by decide⟩
abbrev fin4_1 : Fin 4 := ⟨1, by decide⟩
abbrev fin4_2 : Fin 4 := ⟨2, by decide⟩
abbrev fin4_3 : Fin 4 := ⟨3, by decide⟩

def Root4.toLine4 {N : Nat} (τ : Root4 N) : Line4 (Word4 N) :=
  (τ.eval fin4_0, τ.eval fin4_1, τ.eval fin4_2, τ.eval fin4_3)

/-- Letter-count projection `Word4 N → T_N^(4)`. -/
def letterCount4 {N : Nat} (w : Word4 N) : SimplexPt :=
  ( (List.finRange N).countP (fun i => decide (w i = fin4_0)),
    (List.finRange N).countP (fun i => decide (w i = fin4_1)),
    (List.finRange N).countP (fun i => decide (w i = fin4_2)),
    (List.finRange N).countP (fun i => decide (w i = fin4_3)) )

def rootBasePt4 {N : Nat} (τ : Root4 N) : SimplexPt :=
  ( (List.finRange N).countP (fun i => decide (τ.coord i = some fin4_0)),
    (List.finRange N).countP (fun i => decide (τ.coord i = some fin4_1)),
    (List.finRange N).countP (fun i => decide (τ.coord i = some fin4_2)),
    (List.finRange N).countP (fun i => decide (τ.coord i = some fin4_3)) )

private theorem countP_eval_letter {N : Nat} (τ : Root4 N) (x a : Fin 4) :
    ∀ (xs : List (Fin N)),
      xs.countP (fun i => decide (τ.eval x i = a)) =
      xs.countP (fun i => decide (τ.coord i = some a)) +
      (if x = a then xs.countP (fun i => (τ.coord i).isNone) else 0)
  | [] => by simp
  | i :: rest => by
    simp only [List.countP_cons]
    rw [countP_eval_letter τ x a rest]
    unfold Root4.eval
    cases hci : τ.coord i with
    | none =>
      by_cases hxa : x = a <;> simp [hxa] <;> omega
    | some c =>
      by_cases hca : c = a <;> by_cases hxa : x = a <;> simp [hca, hxa] <;> omega

private theorem rootBasePt4_sum_add_scale {N : Nat} (τ : Root4 N) :
    ptSum (rootBasePt4 τ) + τ.scale = N := by
  unfold ptSum rootBasePt4 Root4.scale
  dsimp only
  suffices ∀ (xs : List (Fin N)),
      xs.countP (fun i => decide (τ.coord i = some fin4_0)) +
      xs.countP (fun i => decide (τ.coord i = some fin4_1)) +
      xs.countP (fun i => decide (τ.coord i = some fin4_2)) +
      xs.countP (fun i => decide (τ.coord i = some fin4_3)) +
      xs.countP (fun i => (τ.coord i).isNone) = xs.length by
    simpa [List.length_finRange] using this (List.finRange N)
  intro xs
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.countP_cons, List.length_cons]
    cases h : τ.coord i with
    | none =>
      have c0 : decide ((none : Option (Fin 4)) = some fin4_0) = false := rfl
      have c1 : decide ((none : Option (Fin 4)) = some fin4_1) = false := rfl
      have c2 : decide ((none : Option (Fin 4)) = some fin4_2) = false := rfl
      have c3 : decide ((none : Option (Fin 4)) = some fin4_3) = false := rfl
      have cn : (none : Option (Fin 4)).isNone = true := rfl
      rw [c0, c1, c2, c3, cn]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    | some a =>
      rcases a with ⟨v, hv⟩
      match v with
      | 0 =>
        have e : (⟨0, hv⟩ : Fin 4) = fin4_0 := rfl
        rw [e]
        have c0 : decide (some fin4_0 = some fin4_0) = true := rfl
        have c1 : decide (some fin4_0 = some fin4_1) = false := rfl
        have c2 : decide (some fin4_0 = some fin4_2) = false := rfl
        have c3 : decide (some fin4_0 = some fin4_3) = false := rfl
        have cn : (some fin4_0).isNone = false := rfl
        rw [c0, c1, c2, c3, cn]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      | 1 =>
        have e : (⟨1, hv⟩ : Fin 4) = fin4_1 := rfl
        rw [e]
        have c0 : decide (some fin4_1 = some fin4_0) = false := rfl
        have c1 : decide (some fin4_1 = some fin4_1) = true := rfl
        have c2 : decide (some fin4_1 = some fin4_2) = false := rfl
        have c3 : decide (some fin4_1 = some fin4_3) = false := rfl
        have cn : (some fin4_1).isNone = false := rfl
        rw [c0, c1, c2, c3, cn]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      | 2 =>
        have e : (⟨2, hv⟩ : Fin 4) = fin4_2 := rfl
        rw [e]
        have c0 : decide (some fin4_2 = some fin4_0) = false := rfl
        have c1 : decide (some fin4_2 = some fin4_1) = false := rfl
        have c2 : decide (some fin4_2 = some fin4_2) = true := rfl
        have c3 : decide (some fin4_2 = some fin4_3) = false := rfl
        have cn : (some fin4_2).isNone = false := rfl
        rw [c0, c1, c2, c3, cn]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      | 3 =>
        have e : (⟨3, hv⟩ : Fin 4) = fin4_3 := rfl
        rw [e]
        have c0 : decide (some fin4_3 = some fin4_0) = false := rfl
        have c1 : decide (some fin4_3 = some fin4_1) = false := rfl
        have c2 : decide (some fin4_3 = some fin4_2) = false := rfl
        have c3 : decide (some fin4_3 = some fin4_3) = true := rfl
        have cn : (some fin4_3).isNone = false := rfl
        rw [c0, c1, c2, c3, cn]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      | _ + 4 => omega

/-- Explicit lift of any simplex corner `(k, b)` on `T_N^(4)` to a scale-`k` `Root4 N` on `[4]^N`. -/
def cornerToRoot4 {N : Nat} (k : Nat) (b : SimplexPt) (hk : 1 ≤ k) (hsum : ptSum b + k = N) :
    Root4 N where
  coord := fun i =>
    if i.val < k then none
    else if i.val < k + b.1 then some fin4_0
    else if i.val < k + b.1 + b.2.1 then some fin4_1
    else if i.val < k + b.1 + b.2.1 + b.2.2.1 then some fin4_2
    else some fin4_3
  hasWild := ⟨⟨0, by unfold ptSum at hsum; omega⟩, by
    have h0k : (0 : Nat) < k := by omega
    simp [h0k]⟩

private theorem map_val_finRange (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange, List.length_range]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    rfl

private theorem countP_interval {N : Nat} (lo hi : Nat) (hhi : hi ≤ N) (hlo : lo ≤ hi) :
    (List.finRange N).countP (fun i => decide (lo ≤ i.val) && decide (i.val < hi)) = hi - lo := by
  suffices ∀ (m : Nat), (List.range m).countP (fun j => decide (lo ≤ j) && decide (j < hi)) =
      (if m ≤ hi then m else hi) - (if m ≤ lo then m else lo) by
    have hmap : (List.finRange N).countP (fun i => decide (lo ≤ i.val) && decide (i.val < hi)) =
        ((List.finRange N).map Fin.val).countP (fun j => decide (lo ≤ j) && decide (j < hi)) := by
      rw [List.countP_map]; rfl
    rw [hmap, map_val_finRange, this N]
    by_cases h1 : N ≤ hi <;> by_cases h2 : N ≤ lo <;>
    simp only [h1, h2, ↓reduceIte] <;> omega
  intro m
  induction m with
  | zero =>
    have h0hi : 0 ≤ hi := Nat.zero_le hi
    have h0lo : 0 ≤ lo := Nat.zero_le lo
    simp only [List.range_zero, List.countP_nil, h0hi, h0lo, ↓reduceIte]
  | succ r ih =>
    rw [List.range_succ, List.countP_append, ih]
    simp only [List.countP_cons, List.countP_nil]
    by_cases hlo_r : lo ≤ r <;> by_cases hr_hi : r < hi <;>
    by_cases hm_hi : r + 1 ≤ hi <;> by_cases hm_lo : r + 1 ≤ lo <;>
    by_cases hr_hi2 : r ≤ hi <;> by_cases hr_lo2 : r ≤ lo <;>
    simp only [hlo_r, hr_hi, hm_hi, hm_lo, hr_hi2, hr_lo2,
      decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] <;> omega

theorem cornerToRoot4_scale_and_base {N : Nat} (k : Nat) (b : SimplexPt)
    (hk : 1 ≤ k) (hsum : ptSum b + k = N) :
    (cornerToRoot4 k b hk hsum).scale = k ∧
    rootBasePt4 (cornerToRoot4 k b hk hsum) = b := by
  unfold ptSum at hsum
  have hsc : (cornerToRoot4 k b hk hsum).scale = k := by
    unfold Root4.scale cornerToRoot4
    have hp : (fun i : Fin N =>
        (if i.val < k then (none : Option (Fin 4))
         else if i.val < k + b.1 then some fin4_0
         else if i.val < k + b.1 + b.2.1 then some fin4_1
         else if i.val < k + b.1 + b.2.1 + b.2.2.1 then some fin4_2
         else some fin4_3).isNone) =
        (fun i : Fin N => decide (0 ≤ i.val) && decide (i.val < k)) := by
      funext i
      by_cases h0 : i.val < k
      · simp [h0]
      · simp only [h0, ↓reduceIte, Nat.zero_le, decide_true, decide_false, Bool.and_false]
        by_cases h1 : i.val < k + b.1
        · simp [h1]
        · by_cases h2 : i.val < k + b.1 + b.2.1
          · simp [h1, h2]
          · by_cases h3 : i.val < k + b.1 + b.2.1 + b.2.2.1 <;> simp [h1, h2, h3]
    rw [hp, countP_interval 0 k (by omega) (by omega)]
    omega
  have hb0 : (List.finRange N).countP (fun i =>
      decide ((cornerToRoot4 k b hk hsum).coord i = some fin4_0)) = b.1 := by
    have hp : (fun i : Fin N => decide ((cornerToRoot4 k b hk hsum).coord i = some fin4_0)) =
        (fun i : Fin N => decide (k ≤ i.val) && decide (i.val < k + b.1)) := by
      funext i; unfold cornerToRoot4; dsimp only
      by_cases h0 : i.val < k
      · have hn : ¬ (k ≤ i.val) := by omega
        simp [h0, hn]
      · have hge : k ≤ i.val := by omega
        by_cases h1 : i.val < k + b.1
        · simp [h0, h1, hge]
        · simp only [h0, h1, ↓reduceIte, hge, decide_true, decide_false, Bool.and_false]
          by_cases h2 : i.val < k + b.1 + b.2.1
          · simp [h2, fin4_0, fin4_1]
          · by_cases h3 : i.val < k + b.1 + b.2.1 + b.2.2.1 <;>
            simp [h2, h3, fin4_0, fin4_2, fin4_3]
    rw [hp, countP_interval k (k + b.1) (by omega) (by omega)]; omega
  have hb1 : (List.finRange N).countP (fun i =>
      decide ((cornerToRoot4 k b hk hsum).coord i = some fin4_1)) = b.2.1 := by
    have hp : (fun i : Fin N => decide ((cornerToRoot4 k b hk hsum).coord i = some fin4_1)) =
        (fun i : Fin N => decide (k + b.1 ≤ i.val) && decide (i.val < k + b.1 + b.2.1)) := by
      funext i; unfold cornerToRoot4; dsimp only
      by_cases h0 : i.val < k
      · have hn : ¬ (k + b.1 ≤ i.val) := by omega
        simp [h0, hn]
      · by_cases h1 : i.val < k + b.1
        · have hn : ¬ (k + b.1 ≤ i.val) := by omega
          simp [h0, h1, hn, fin4_0, fin4_1]
        · have hge : k + b.1 ≤ i.val := by omega
          by_cases h2 : i.val < k + b.1 + b.2.1
          · simp [h0, h1, h2, hge, fin4_1]
          · simp only [h0, h1, h2, ↓reduceIte, hge, decide_true, decide_false, Bool.and_false]
            by_cases h3 : i.val < k + b.1 + b.2.1 + b.2.2.1 <;>
            simp [h3, fin4_1, fin4_2, fin4_3]
    rw [hp, countP_interval (k + b.1) (k + b.1 + b.2.1) (by omega) (by omega)]; omega
  have hb2 : (List.finRange N).countP (fun i =>
      decide ((cornerToRoot4 k b hk hsum).coord i = some fin4_2)) = b.2.2.1 := by
    have hp : (fun i : Fin N => decide ((cornerToRoot4 k b hk hsum).coord i = some fin4_2)) =
        (fun i : Fin N => decide (k + b.1 + b.2.1 ≤ i.val) && decide (i.val < k + b.1 + b.2.1 + b.2.2.1)) := by
      funext i; unfold cornerToRoot4; dsimp only
      by_cases h0 : i.val < k
      · have hn : ¬ (k + b.1 + b.2.1 ≤ i.val) := by omega
        simp [h0, hn]
      · by_cases h1 : i.val < k + b.1
        · have hn : ¬ (k + b.1 + b.2.1 ≤ i.val) := by omega
          simp [h0, h1, hn, fin4_0, fin4_2]
        · by_cases h2 : i.val < k + b.1 + b.2.1
          · have hn : ¬ (k + b.1 + b.2.1 ≤ i.val) := by omega
            simp [h0, h1, h2, hn, fin4_1, fin4_2]
          · have hge : k + b.1 + b.2.1 ≤ i.val := by omega
            by_cases h3 : i.val < k + b.1 + b.2.1 + b.2.2.1 <;>
            simp [h0, h1, h2, h3, hge, fin4_2, fin4_3]
    rw [hp, countP_interval (k + b.1 + b.2.1) (k + b.1 + b.2.1 + b.2.2.1) (by omega) (by omega)]; omega
  have hb3 : (List.finRange N).countP (fun i =>
      decide ((cornerToRoot4 k b hk hsum).coord i = some fin4_3)) = b.2.2.2 := by
    have htot := rootBasePt4_sum_add_scale (cornerToRoot4 k b hk hsum)
    unfold ptSum rootBasePt4 at htot
    dsimp only at htot
    rw [hb0, hb1, hb2, hsc] at htot
    omega
  refine ⟨hsc, ?_⟩
  unfold rootBasePt4
  rw [hb0, hb1, hb2, hb3]

/-- Symmetric cube `[1..K]`-line-freeness contradicts `SimplexBracketCornerFree` UNSAT! -/
theorem symmetric_cube_to_simplex_cornerFree {K N : Nat}
    (c : Word4 N → Int) (f : SimplexPt → Int)
    (hsym : ∀ w : Word4 N, c w = f (letterCount4 w))
    (hlf : ∀ τ : Root4 N, τ.scale ≤ K → LineFree4 c τ.toLine4) :
    SimplexBracketCornerFree K N f := by
  intro k b hk1 hkK hsum
  let τ := cornerToRoot4 k b hk1 hsum
  rcases cornerToRoot4_scale_and_base k b hk1 hsum with ⟨hsc, hbase⟩
  have hτ_lf : LineFree4 c τ.toLine4 := hlf τ (hsc ▸ hkK)
  have hev0 : letterCount4 (τ.eval fin4_0) = (b.1 + k, b.2.1, b.2.2.1, b.2.2.2) := by
    unfold letterCount4
    rw [countP_eval_letter, countP_eval_letter, countP_eval_letter, countP_eval_letter]
    have e0 : (rootBasePt4 τ).1 = b.1 := by rw [hbase]
    have e1 : (rootBasePt4 τ).2.1 = b.2.1 := by rw [hbase]
    have e2 : (rootBasePt4 τ).2.2.1 = b.2.2.1 := by rw [hbase]
    have e3 : (rootBasePt4 τ).2.2.2 = b.2.2.2 := by rw [hbase]
    unfold rootBasePt4 at e0 e1 e2 e3; dsimp only at e0 e1 e2 e3
    unfold Root4.scale at hsc
    rw [e0, e1, e2, e3, hsc]; simp [fin4_0, fin4_1, fin4_2, fin4_3]
  have hev1 : letterCount4 (τ.eval fin4_1) = (b.1, b.2.1 + k, b.2.2.1, b.2.2.2) := by
    unfold letterCount4
    rw [countP_eval_letter, countP_eval_letter, countP_eval_letter, countP_eval_letter]
    have e0 : (rootBasePt4 τ).1 = b.1 := by rw [hbase]
    have e1 : (rootBasePt4 τ).2.1 = b.2.1 := by rw [hbase]
    have e2 : (rootBasePt4 τ).2.2.1 = b.2.2.1 := by rw [hbase]
    have e3 : (rootBasePt4 τ).2.2.2 = b.2.2.2 := by rw [hbase]
    unfold rootBasePt4 at e0 e1 e2 e3; dsimp only at e0 e1 e2 e3
    unfold Root4.scale at hsc
    rw [e0, e1, e2, e3, hsc]; simp [fin4_0, fin4_1, fin4_2, fin4_3]
  have hev2 : letterCount4 (τ.eval fin4_2) = (b.1, b.2.1, b.2.2.1 + k, b.2.2.2) := by
    unfold letterCount4
    rw [countP_eval_letter, countP_eval_letter, countP_eval_letter, countP_eval_letter]
    have e0 : (rootBasePt4 τ).1 = b.1 := by rw [hbase]
    have e1 : (rootBasePt4 τ).2.1 = b.2.1 := by rw [hbase]
    have e2 : (rootBasePt4 τ).2.2.1 = b.2.2.1 := by rw [hbase]
    have e3 : (rootBasePt4 τ).2.2.2 = b.2.2.2 := by rw [hbase]
    unfold rootBasePt4 at e0 e1 e2 e3; dsimp only at e0 e1 e2 e3
    unfold Root4.scale at hsc
    rw [e0, e1, e2, e3, hsc]; simp [fin4_0, fin4_1, fin4_2, fin4_3]
  have hev3 : letterCount4 (τ.eval fin4_3) = (b.1, b.2.1, b.2.2.1, b.2.2.2 + k) := by
    unfold letterCount4
    rw [countP_eval_letter, countP_eval_letter, countP_eval_letter, countP_eval_letter]
    have e0 : (rootBasePt4 τ).1 = b.1 := by rw [hbase]
    have e1 : (rootBasePt4 τ).2.1 = b.2.1 := by rw [hbase]
    have e2 : (rootBasePt4 τ).2.2.1 = b.2.2.1 := by rw [hbase]
    have e3 : (rootBasePt4 τ).2.2.2 = b.2.2.2 := by rw [hbase]
    unfold rootBasePt4 at e0 e1 e2 e3; dsimp only at e0 e1 e2 e3
    unfold Root4.scale at hsc
    rw [e0, e1, e2, e3, hsc]; simp [fin4_0, fin4_1, fin4_2, fin4_3]
  unfold LineFree4 lineSum4 Root4.toLine4 at hτ_lf
  dsimp only at hτ_lf
  rw [hsym, hsym, hsym, hsym, hev0, hev1, hev2, hev3] at hτ_lf
  exact hτ_lf

-- =============================================================================
-- SECTION 6: THE 15 EXPLICIT ODD `F_2`-COHOMOLOGY CYCLES & HEADLINE THEOREMS
-- =============================================================================

def f2Cycle_0 : SimplexCycleSpec where -- T2_5star (m=2, max_k=2, len=5)
  mSpan := 2
  maxScale := 2
  corners := [(2, (0, 0, 0, 0)), (1, (1, 0, 0, 0)), (1, (0, 1, 0, 0)), (1, (0, 0, 1, 0)), (1, (0, 0, 0, 1))]

def f2Cycle_1 : SimplexCycleSpec where -- F2Cycle_52_T17_L19 (m=17, max_k=17, len=19)
  mSpan := 17
  maxScale := 17
  corners := [(17, (0, 0, 0, 0)), (15, (0, 0, 2, 0)), (15, (0, 2, 0, 0)), (15, (2, 0, 0, 0)), (14, (0, 0, 0, 3)), (13, (0, 2, 2, 0)), (13, (2, 0, 2, 0)), (13, (2, 2, 0, 0)), (12, (0, 0, 2, 3)), (12, (0, 2, 0, 3)), (12, (2, 0, 0, 3)), (11, (2, 2, 2, 0)), (10, (0, 2, 2, 3)), (10, (2, 0, 2, 3)), (10, (2, 2, 0, 3)), (4, (2, 2, 2, 7)), (4, (2, 2, 6, 3)), (4, (2, 6, 2, 3)), (4, (6, 2, 2, 3))]

def f2Cycle_2 : SimplexCycleSpec where -- F2Cycle_180_T18_L19 (m=18, max_k=17, len=19)
  mSpan := 18
  maxScale := 17
  corners := [(17, (0, 0, 0, 1)), (17, (0, 0, 1, 0)), (17, (0, 1, 0, 0)), (17, (1, 0, 0, 0)), (16, (0, 0, 1, 1)), (16, (0, 1, 0, 1)), (16, (0, 1, 1, 0)), (16, (1, 0, 0, 1)), (16, (1, 0, 1, 0)), (16, (1, 1, 0, 0)), (15, (0, 1, 1, 1)), (15, (1, 0, 1, 1)), (15, (1, 1, 0, 1)), (15, (1, 1, 1, 0)), (14, (1, 1, 1, 1)), (9, (0, 0, 0, 9)), (9, (0, 0, 9, 0)), (9, (0, 9, 0, 0)), (9, (9, 0, 0, 0))]

def f2Cycle_3 : SimplexCycleSpec where -- F2Cycle_184_T18_L19 (m=18, max_k=17, len=19)
  mSpan := 18
  maxScale := 17
  corners := [(16, (1, 0, 1, 0)), (9, (0, 0, 0, 9)), (14, (0, 0, 1, 3)), (9, (9, 0, 0, 0)), (14, (0, 4, 0, 0)), (17, (0, 0, 1, 0)), (14, (1, 0, 0, 3)), (13, (1, 4, 0, 0)), (10, (1, 4, 0, 3)), (9, (1, 4, 1, 3)), (12, (1, 4, 1, 0)), (11, (0, 4, 0, 3)), (9, (0, 9, 0, 0)), (13, (0, 4, 1, 0)), (13, (1, 0, 1, 3)), (10, (0, 4, 1, 3)), (15, (0, 0, 0, 3)), (17, (1, 0, 0, 0)), (9, (0, 0, 9, 0))]

def f2Cycle_4 : SimplexCycleSpec where -- F2Cycle_231_T18_L19 (m=18, max_k=17, len=19)
  mSpan := 18
  maxScale := 17
  corners := [(13, (1, 4, 0, 0)), (13, (0, 4, 0, 1)), (13, (1, 0, 3, 1)), (14, (1, 0, 3, 0)), (10, (1, 4, 3, 0)), (10, (0, 4, 3, 1)), (9, (0, 9, 0, 0)), (15, (0, 0, 3, 0)), (12, (1, 4, 0, 1)), (16, (1, 0, 0, 1)), (14, (0, 0, 3, 1)), (14, (0, 4, 0, 0)), (11, (0, 4, 3, 0)), (9, (0, 0, 0, 9)), (9, (0, 0, 9, 0)), (9, (9, 0, 0, 0)), (17, (1, 0, 0, 0)), (17, (0, 0, 0, 1)), (9, (1, 4, 3, 1))]

def f2Cycle_5 : SimplexCycleSpec where -- F2Cycle_274_T18_L19 (m=18, max_k=15, len=19)
  mSpan := 18
  maxScale := 15
  corners := [(12, (3, 3, 0, 0)), (9, (0, 3, 3, 3)), (12, (3, 0, 0, 3)), (9, (0, 9, 0, 0)), (15, (0, 0, 3, 0)), (12, (0, 3, 3, 0)), (15, (0, 3, 0, 0)), (9, (3, 3, 3, 0)), (12, (3, 0, 3, 0)), (9, (0, 0, 0, 9)), (9, (0, 0, 9, 0)), (9, (9, 0, 0, 0)), (15, (3, 0, 0, 0)), (15, (0, 0, 0, 3)), (12, (0, 3, 0, 3)), (9, (3, 3, 0, 3)), (12, (0, 0, 3, 3)), (9, (3, 0, 3, 3)), (6, (3, 3, 3, 3))]

def f2Cycle_6 : SimplexCycleSpec where -- F2Cycle_11619_T18_L81 (m=18, max_k=17, len=81)
  mSpan := 18
  maxScale := 17
  corners := [(10, (2, 2, 2, 2)), (15, (1, 0, 2, 0)), (17, (1, 0, 0, 0)), (11, (3, 1, 0, 3)), (15, (1, 0, 0, 2)), (11, (1, 1, 2, 3)), (11, (0, 4, 2, 1)), (17, (0, 0, 1, 0)), (15, (0, 1, 2, 0)), (11, (2, 2, 2, 1)), (11, (2, 4, 1, 0)), (11, (2, 1, 2, 2)), (11, (1, 0, 3, 3)), (11, (3, 1, 2, 1)), (11, (0, 4, 1, 2)), (11, (0, 1, 3, 3)), (11, (1, 1, 3, 2)), (11, (2, 1, 3, 1)), (11, (1, 4, 2, 0)), (11, (3, 1, 1, 2)), (17, (0, 1, 0, 0)), (11, (2, 2, 1, 2)), (10, (1, 4, 2, 1)), (10, (2, 4, 1, 1)), (11, (2, 4, 0, 1)), (15, (2, 1, 0, 0)), (17, (0, 0, 0, 1)), (15, (0, 0, 1, 2)), (11, (2, 1, 1, 3)), (15, (2, 0, 1, 0)), (15, (2, 0, 0, 1)), (11, (1, 4, 0, 2)), (15, (0, 1, 0, 2)), (11, (1, 2, 2, 2)), (10, (1, 4, 1, 2)), (15, (0, 0, 2, 1)), (11, (3, 1, 3, 0)), (11, (3, 0, 3, 1)), (11, (3, 0, 1, 3)), (10, (3, 1, 1, 3)), (10, (1, 1, 3, 3)), (10, (3, 1, 3, 1)), (11, (1, 4, 1, 1)), (12, (3, 0, 3, 0)), (12, (2, 0, 3, 1)), (12, (1, 0, 2, 3)), (12, (0, 4, 0, 2)), (12, (2, 1, 1, 2)), (12, (0, 1, 3, 2)), (12, (2, 2, 1, 1)), (12, (3, 0, 2, 1)), (12, (1, 0, 3, 2)), (12, (3, 0, 0, 3)), (12, (1, 2, 1, 2)), (12, (1, 1, 2, 2)), (12, (2, 1, 3, 0)), (12, (3, 0, 1, 2)), (12, (0, 1, 2, 3)), (12, (2, 1, 0, 3)), (12, (2, 4, 0, 0)), (12, (2, 1, 2, 1)), (12, (1, 2, 2, 1)), (12, (0, 4, 2, 0)), (12, (0, 0, 3, 3)), (12, (2, 0, 1, 3)), (12, (3, 1, 0, 2)), (12, (3, 1, 2, 0)), (13, (0, 4, 1, 0)), (13, (0, 0, 3, 2)), (13, (0, 0, 2, 3)), (13, (2, 0, 0, 3)), (13, (2, 0, 3, 0)), (13, (3, 0, 0, 2)), (13, (3, 0, 2, 0)), (13, (1, 2, 1, 1)), (13, (0, 4, 0, 1)), (13, (1, 4, 0, 0)), (9, (0, 9, 0, 0)), (9, (9, 0, 0, 0)), (9, (0, 0, 0, 9)), (9, (0, 0, 9, 0))]

def f2Cycle_7 : SimplexCycleSpec where -- F2Cycle_15659_T18_L93 (m=18, max_k=17, len=93)
  mSpan := 18
  maxScale := 17
  corners := [(11, (2, 3, 0, 2)), (10, (3, 2, 2, 1)), (17, (0, 0, 1, 0)), (11, (3, 1, 1, 2)), (11, (0, 3, 2, 2)), (15, (0, 0, 1, 2)), (11, (4, 1, 2, 0)), (11, (1, 1, 3, 2)), (11, (3, 2, 0, 2)), (11, (0, 1, 3, 3)), (11, (3, 2, 2, 0)), (10, (1, 1, 3, 3)), (15, (0, 2, 1, 0)), (17, (0, 0, 0, 1)), (11, (3, 3, 1, 0)), (10, (4, 1, 2, 1)), (11, (2, 2, 1, 2)), (10, (3, 3, 1, 1)), (11, (1, 2, 3, 1)), (11, (2, 3, 2, 0)), (11, (1, 3, 0, 3)), (15, (1, 2, 0, 0)), (11, (2, 2, 2, 1)), (10, (1, 3, 3, 1)), (11, (4, 1, 0, 2)), (10, (4, 1, 1, 2)), (15, (1, 0, 0, 2)), (11, (4, 0, 1, 2)), (10, (2, 3, 2, 1)), (11, (3, 1, 2, 1)), (17, (1, 0, 0, 0)), (10, (1, 3, 1, 3)), (10, (1, 3, 2, 2)), (10, (3, 2, 1, 2)), (11, (1, 0, 3, 3)), (15, (1, 0, 2, 0)), (11, (1, 1, 2, 3)), (15, (0, 0, 2, 1)), (11, (0, 3, 1, 3)), (11, (4, 0, 2, 1)), (11, (3, 2, 1, 1)), (10, (2, 3, 1, 2)), (11, (3, 3, 0, 1)), (11, (1, 3, 3, 0)), (15, (0, 2, 0, 1)), (11, (1, 2, 1, 3)), (15, (0, 3, 0, 0)), (11, (0, 3, 3, 1)), (12, (0, 0, 3, 3)), (12, (0, 3, 3, 0)), (12, (3, 3, 0, 0)), (12, (2, 2, 2, 0)), (12, (1, 2, 0, 3)), (12, (4, 0, 0, 2)), (12, (2, 3, 1, 0)), (12, (0, 1, 2, 3)), (12, (0, 3, 0, 3)), (12, (4, 0, 2, 0)), (12, (4, 1, 1, 0)), (12, (2, 2, 0, 2)), (12, (0, 2, 1, 3)), (12, (1, 3, 1, 1)), (12, (0, 1, 3, 2)), (12, (1, 0, 3, 2)), (12, (3, 1, 0, 2)), (12, (1, 3, 2, 0)), (12, (0, 3, 1, 2)), (12, (4, 1, 0, 1)), (12, (1, 1, 2, 2)), (12, (0, 3, 2, 1)), (12, (3, 1, 2, 0)), (12, (0, 2, 3, 1)), (12, (2, 3, 0, 1)), (12, (1, 2, 3, 0)), (12, (1, 0, 2, 3)), (12, (1, 3, 0, 2)), (13, (4, 0, 1, 0)), (13, (0, 2, 0, 3)), (13, (0, 0, 3, 2)), (13, (2, 2, 0, 1)), (13, (2, 2, 1, 0)), (13, (1, 2, 1, 1)), (13, (4, 0, 0, 1)), (13, (3, 1, 1, 0)), (13, (3, 2, 0, 0)), (13, (0, 2, 3, 0)), (13, (0, 1, 2, 2)), (13, (0, 0, 2, 3)), (13, (3, 1, 0, 1)), (9, (0, 0, 9, 0)), (9, (9, 0, 0, 0)), (9, (0, 0, 0, 9)), (9, (0, 9, 0, 0))]

def f2Cycle_8 : SimplexCycleSpec where -- F2Cycle_6273_T18_L99 (m=18, max_k=17, len=99)
  mSpan := 18
  maxScale := 17
  corners := [(11, (2, 1, 1, 3)), (13, (1, 2, 1, 1)), (11, (0, 5, 1, 1)), (15, (1, 1, 1, 0)), (11, (1, 5, 1, 0)), (13, (2, 0, 2, 1)), (15, (1, 1, 0, 1)), (13, (3, 2, 0, 0)), (13, (3, 1, 1, 0)), (11, (0, 3, 2, 2)), (13, (1, 0, 3, 1)), (10, (1, 5, 1, 1)), (15, (0, 1, 0, 2)), (10, (3, 1, 3, 1)), (11, (2, 3, 0, 2)), (11, (2, 2, 2, 1)), (10, (2, 2, 2, 2)), (15, (0, 1, 2, 0)), (13, (0, 2, 3, 0)), (11, (0, 1, 3, 3)), (15, (1, 0, 1, 1)), (13, (2, 2, 0, 1)), (13, (2, 3, 0, 0)), (13, (1, 1, 3, 0)), (10, (2, 3, 1, 2)), (11, (1, 2, 2, 2)), (13, (3, 1, 0, 1)), (11, (2, 1, 2, 2)), (10, (2, 1, 2, 3)), (15, (1, 2, 0, 0)), (13, (0, 1, 2, 2)), (11, (3, 1, 3, 0)), (13, (1, 1, 2, 1)), (11, (1, 3, 2, 1)), (13, (0, 1, 1, 3)), (10, (1, 1, 3, 3)), (11, (1, 3, 1, 2)), (11, (1, 0, 3, 3)), (13, (3, 0, 1, 1)), (15, (3, 0, 0, 0)), (15, (2, 1, 0, 0)), (13, (2, 1, 2, 0)), (10, (1, 3, 2, 2)), (11, (1, 1, 2, 3)), (15, (0, 0, 2, 1)), (11, (0, 2, 2, 3)), (10, (1, 2, 2, 3)), (13, (0, 3, 0, 2)), (11, (2, 0, 2, 3)), (11, (3, 0, 1, 3)), (11, (2, 2, 0, 3)), (15, (2, 0, 0, 1)), (13, (2, 1, 0, 2)), (11, (2, 2, 1, 2)), (11, (2, 3, 2, 0)), (13, (0, 0, 2, 3)), (15, (0, 3, 0, 0)), (13, (0, 1, 3, 1)), (10, (2, 2, 1, 3)), (13, (1, 1, 0, 3)), (13, (2, 0, 0, 3)), (13, (0, 2, 2, 1)), (11, (3, 2, 1, 1)), (15, (0, 0, 3, 0)), (17, (0, 0, 0, 1)), (13, (0, 5, 0, 0)), (11, (1, 5, 0, 1)), (13, (0, 3, 2, 0)), (11, (3, 0, 3, 1)), (10, (3, 1, 1, 3)), (17, (0, 1, 0, 0)), (15, (0, 2, 1, 0)), (11, (1, 2, 3, 1)), (13, (1, 0, 1, 3)), (13, (2, 1, 1, 1)), (11, (2, 3, 1, 1)), (15, (0, 1, 1, 1)), (10, (2, 3, 2, 1)), (11, (3, 1, 0, 3)), (12, (2, 1, 2, 1)), (12, (3, 0, 3, 0)), (12, (1, 5, 0, 0)), (12, (1, 2, 0, 3)), (12, (3, 2, 1, 0)), (12, (1, 1, 1, 3)), (12, (0, 5, 0, 1)), (12, (3, 0, 0, 3)), (12, (1, 2, 1, 2)), (12, (0, 5, 1, 0)), (12, (0, 2, 3, 1)), (12, (1, 3, 1, 1)), (12, (1, 2, 3, 0)), (12, (3, 2, 0, 1)), (12, (0, 2, 1, 3)), (12, (0, 0, 3, 3)), (9, (9, 0, 0, 0)), (9, (0, 0, 0, 9)), (9, (0, 9, 0, 0)), (9, (0, 0, 9, 0))]

def f2Cycle_9 : SimplexCycleSpec where -- F2Cycle_2869_T18_L107 (m=18, max_k=17, len=107)
  mSpan := 18
  maxScale := 17
  corners := [(17, (1, 0, 0, 0)), (13, (0, 0, 0, 5)), (13, (0, 0, 1, 4)), (13, (0, 0, 2, 3)), (13, (0, 0, 3, 2)), (13, (0, 0, 4, 1)), (13, (0, 0, 5, 0)), (13, (0, 1, 0, 4)), (13, (0, 1, 1, 3)), (13, (0, 1, 2, 2)), (13, (0, 1, 3, 1)), (13, (0, 1, 4, 0)), (13, (0, 2, 0, 3)), (13, (0, 2, 1, 2)), (13, (0, 2, 2, 1)), (13, (0, 2, 3, 0)), (13, (0, 3, 0, 2)), (13, (0, 3, 1, 1)), (13, (0, 3, 2, 0)), (13, (0, 4, 0, 1)), (13, (0, 4, 1, 0)), (13, (0, 5, 0, 0)), (12, (0, 0, 1, 5)), (12, (0, 0, 2, 4)), (12, (0, 0, 3, 3)), (12, (0, 0, 4, 2)), (12, (0, 0, 5, 1)), (12, (0, 1, 0, 5)), (12, (0, 1, 5, 0)), (12, (0, 2, 0, 4)), (12, (0, 2, 4, 0)), (12, (0, 3, 0, 3)), (12, (0, 3, 3, 0)), (12, (0, 4, 0, 2)), (12, (0, 4, 2, 0)), (12, (0, 5, 0, 1)), (12, (0, 5, 1, 0)), (12, (1, 0, 0, 5)), (12, (1, 0, 1, 4)), (12, (1, 0, 2, 3)), (12, (1, 0, 3, 2)), (12, (1, 0, 4, 1)), (12, (1, 0, 5, 0)), (12, (1, 1, 0, 4)), (12, (1, 1, 1, 3)), (12, (1, 1, 2, 2)), (12, (1, 1, 3, 1)), (12, (1, 1, 4, 0)), (12, (1, 2, 0, 3)), (12, (1, 2, 1, 2)), (12, (1, 2, 2, 1)), (12, (1, 2, 3, 0)), (12, (1, 3, 0, 2)), (12, (1, 3, 1, 1)), (12, (1, 3, 2, 0)), (12, (1, 4, 0, 1)), (12, (1, 4, 1, 0)), (12, (1, 5, 0, 0)), (11, (0, 1, 1, 5)), (11, (0, 1, 2, 4)), (11, (0, 1, 3, 3)), (11, (0, 1, 4, 2)), (11, (0, 1, 5, 1)), (11, (0, 2, 1, 4)), (11, (0, 2, 2, 3)), (11, (0, 2, 3, 2)), (11, (0, 2, 4, 1)), (11, (0, 3, 1, 3)), (11, (0, 3, 2, 2)), (11, (0, 3, 3, 1)), (11, (0, 4, 1, 2)), (11, (0, 4, 2, 1)), (11, (0, 5, 1, 1)), (11, (1, 0, 1, 5)), (11, (1, 0, 2, 4)), (11, (1, 0, 3, 3)), (11, (1, 0, 4, 2)), (11, (1, 0, 5, 1)), (11, (1, 1, 0, 5)), (11, (1, 1, 5, 0)), (11, (1, 2, 0, 4)), (11, (1, 2, 4, 0)), (11, (1, 3, 0, 3)), (11, (1, 3, 3, 0)), (11, (1, 4, 0, 2)), (11, (1, 4, 2, 0)), (11, (1, 5, 0, 1)), (11, (1, 5, 1, 0)), (10, (1, 1, 1, 5)), (10, (1, 1, 2, 4)), (10, (1, 1, 3, 3)), (10, (1, 1, 4, 2)), (10, (1, 1, 5, 1)), (10, (1, 2, 1, 4)), (10, (1, 2, 2, 3)), (10, (1, 2, 3, 2)), (10, (1, 2, 4, 1)), (10, (1, 3, 1, 3)), (10, (1, 3, 2, 2)), (10, (1, 3, 3, 1)), (10, (1, 4, 1, 2)), (10, (1, 4, 2, 1)), (10, (1, 5, 1, 1)), (9, (0, 0, 0, 9)), (9, (0, 0, 9, 0)), (9, (0, 9, 0, 0)), (9, (9, 0, 0, 0))]

def f2Cycle_10 : SimplexCycleSpec where -- F2Cycle_345_T19_L19 (m=19, max_k=17, len=19)
  mSpan := 19
  maxScale := 17
  corners := [(11, (0, 2, 1, 5)), (9, (0, 1, 0, 9)), (15, (2, 2, 0, 0)), (16, (0, 2, 1, 0)), (15, (2, 1, 1, 0)), (9, (9, 1, 0, 0)), (13, (0, 1, 0, 5)), (17, (0, 2, 0, 0)), (12, (0, 2, 0, 5)), (9, (0, 1, 9, 0)), (9, (0, 10, 0, 0)), (16, (2, 1, 0, 0)), (10, (2, 2, 0, 5)), (17, (0, 1, 1, 0)), (12, (0, 1, 1, 5)), (14, (2, 2, 1, 0)), (10, (2, 1, 1, 5)), (11, (2, 1, 0, 5)), (9, (2, 2, 1, 5))]

def f2Cycle_11 : SimplexCycleSpec where -- F2Cycle_24491_T19_L73 (m=19, max_k=17, len=73)
  mSpan := 19
  maxScale := 17
  corners := [(11, (4, 3, 0, 1)), (11, (2, 3, 1, 2)), (10, (4, 3, 1, 1)), (11, (4, 0, 1, 3)), (15, (1, 0, 0, 3)), (15, (3, 1, 0, 0)), (15, (2, 1, 0, 1)), (11, (4, 3, 1, 0)), (10, (2, 3, 3, 1)), (15, (1, 1, 1, 1)), (10, (3, 3, 2, 1)), (15, (2, 1, 1, 0)), (15, (2, 0, 1, 1)), (10, (4, 1, 3, 1)), (15, (4, 0, 0, 0)), (11, (2, 3, 3, 0)), (10, (3, 3, 1, 2)), (11, (2, 3, 0, 3)), (11, (4, 1, 0, 3)), (10, (2, 3, 2, 2)), (10, (2, 1, 3, 3)), (17, (1, 1, 0, 0)), (15, (1, 1, 2, 0)), (11, (1, 1, 3, 3)), (11, (3, 3, 0, 2)), (11, (1, 3, 2, 2)), (11, (1, 3, 1, 3)), (10, (4, 1, 1, 3)), (11, (2, 3, 2, 1)), (11, (2, 0, 3, 3)), (10, (2, 3, 1, 3)), (15, (1, 0, 3, 0)), (11, (4, 1, 3, 0)), (15, (1, 1, 0, 2)), (11, (1, 3, 3, 1)), (11, (3, 3, 2, 0)), (11, (4, 0, 3, 1)), (11, (3, 3, 1, 1)), (13, (2, 0, 3, 1)), (13, (1, 3, 2, 0)), (13, (2, 1, 3, 0)), (13, (2, 0, 1, 3)), (13, (2, 1, 2, 1)), (13, (2, 3, 1, 0)), (13, (3, 1, 0, 2)), (13, (2, 1, 0, 3)), (13, (2, 3, 0, 1)), (13, (1, 3, 1, 1)), (13, (2, 1, 1, 2)), (13, (4, 0, 1, 1)), (13, (1, 1, 1, 3)), (13, (3, 1, 1, 1)), (13, (3, 3, 0, 0)), (13, (1, 1, 3, 1)), (13, (4, 1, 0, 1)), (13, (1, 3, 0, 2)), (13, (4, 1, 1, 0)), (13, (1, 1, 2, 2)), (13, (3, 1, 2, 0)), (12, (1, 3, 3, 0)), (12, (4, 0, 3, 0)), (12, (3, 1, 1, 2)), (12, (4, 0, 0, 3)), (12, (1, 0, 3, 3)), (12, (2, 1, 2, 2)), (12, (2, 3, 1, 1)), (12, (4, 3, 0, 0)), (12, (1, 3, 0, 3)), (12, (3, 1, 2, 1)), (9, (1, 0, 0, 9)), (9, (10, 0, 0, 0)), (9, (1, 9, 0, 0)), (9, (1, 0, 9, 0))]

def f2Cycle_12 : SimplexCycleSpec where -- F2Cycle_23747_T20_L27 (m=20, max_k=19, len=27)
  mSpan := 20
  maxScale := 19
  corners := [(16, (0, 0, 3, 1)), (16, (3, 0, 0, 1)), (16, (0, 3, 0, 1)), (13, (1, 3, 2, 1)), (13, (0, 3, 3, 1)), (13, (1, 3, 3, 0)), (15, (3, 0, 2, 0)), (12, (3, 3, 2, 0)), (14, (3, 0, 2, 1)), (14, (3, 3, 0, 0)), (16, (1, 0, 3, 0)), (14, (0, 3, 3, 0)), (14, (1, 3, 2, 0)), (15, (1, 0, 3, 1)), (11, (3, 3, 2, 1)), (17, (3, 0, 0, 0)), (13, (3, 3, 0, 1)), (17, (1, 0, 2, 0)), (19, (0, 0, 0, 1)), (12, (1, 3, 3, 1)), (16, (1, 0, 2, 1)), (17, (0, 0, 3, 0)), (17, (0, 3, 0, 0)), (10, (0, 0, 10, 0)), (10, (10, 0, 0, 0)), (10, (0, 0, 0, 10)), (10, (0, 10, 0, 0))]

def f2Cycle_13 : SimplexCycleSpec where -- F2Cycle_33214_T20_L43 (m=20, max_k=17, len=43)
  mSpan := 20
  maxScale := 17
  corners := [(13, (3, 1, 0, 3)), (17, (3, 0, 0, 0)), (11, (4, 3, 1, 1)), (11, (4, 3, 0, 2)), (10, (4, 3, 1, 2)), (14, (1, 1, 3, 1)), (12, (3, 1, 3, 1)), (15, (1, 1, 0, 3)), (12, (1, 3, 3, 1)), (10, (3, 3, 3, 1)), (17, (0, 0, 3, 0)), (13, (4, 1, 0, 2)), (14, (4, 1, 0, 1)), (14, (3, 0, 3, 0)), (11, (0, 3, 3, 3)), (14, (3, 3, 0, 0)), (14, (3, 0, 0, 3)), (17, (0, 3, 0, 0)), (13, (1, 3, 0, 3)), (10, (0, 0, 0, 10)), (10, (0, 0, 10, 0)), (12, (1, 1, 3, 3)), (11, (3, 3, 1, 2)), (14, (0, 3, 3, 0)), (14, (3, 1, 1, 1)), (10, (10, 0, 0, 0)), (12, (4, 1, 1, 2)), (13, (4, 1, 1, 1)), (12, (3, 3, 0, 2)), (14, (3, 1, 0, 2)), (12, (4, 3, 0, 1)), (12, (3, 3, 1, 1)), (14, (0, 3, 0, 3)), (15, (1, 3, 0, 1)), (17, (0, 0, 0, 3)), (13, (3, 1, 1, 2)), (17, (1, 1, 0, 1)), (10, (0, 10, 0, 0)), (10, (3, 1, 3, 3)), (11, (3, 0, 3, 3)), (10, (1, 3, 3, 3)), (11, (3, 3, 3, 0)), (14, (0, 0, 3, 3))]

def f2Cycle_14 : SimplexCycleSpec where -- F2Cycle_37979_T20_L101 (m=20, max_k=19, len=101)
  mSpan := 20
  maxScale := 19
  corners := [(11, (1, 4, 2, 2)), (12, (4, 3, 0, 1)), (13, (0, 2, 0, 5)), (15, (0, 1, 2, 2)), (17, (0, 0, 1, 2)), (13, (1, 0, 5, 1)), (15, (0, 2, 2, 1)), (11, (1, 2, 1, 5)), (13, (0, 0, 2, 5)), (12, (1, 2, 2, 3)), (12, (1, 1, 5, 1)), (15, (0, 0, 4, 1)), (13, (1, 5, 1, 0)), (13, (0, 1, 1, 5)), (19, (0, 0, 1, 0)), (13, (1, 1, 4, 1)), (14, (1, 0, 0, 5)), (13, (1, 5, 0, 1)), (12, (0, 1, 4, 3)), (12, (3, 3, 2, 0)), (14, (1, 5, 0, 0)), (11, (4, 1, 2, 2)), (12, (1, 4, 2, 1)), (14, (0, 4, 1, 1)), (14, (0, 5, 0, 1)), (15, (4, 0, 1, 0)), (12, (1, 1, 1, 5)), (15, (1, 2, 2, 0)), (14, (4, 2, 0, 0)), (12, (1, 0, 5, 2)), (13, (4, 2, 0, 1)), (12, (1, 0, 4, 3)), (11, (3, 3, 1, 2)), (15, (1, 3, 0, 1)), (13, (1, 2, 1, 3)), (12, (1, 4, 1, 2)), (12, (4, 2, 2, 0)), (15, (3, 0, 2, 0)), (15, (0, 5, 0, 0)), (13, (3, 0, 2, 2)), (13, (0, 5, 1, 1)), (12, (0, 2, 1, 5)), (14, (1, 3, 0, 2)), (13, (0, 0, 5, 2)), (12, (4, 3, 1, 0)), (17, (1, 2, 0, 0)), (13, (0, 4, 1, 2)), (13, (3, 1, 2, 1)), (13, (1, 3, 1, 2)), (17, (3, 0, 0, 0)), (12, (0, 1, 5, 2)), (13, (0, 2, 2, 3)), (13, (0, 0, 4, 3)), (12, (4, 1, 1, 2)), (12, (3, 3, 1, 1)), (13, (1, 4, 1, 1)), (15, (3, 0, 0, 2)), (12, (0, 1, 2, 5)), (11, (1, 1, 4, 3)), (14, (3, 3, 0, 0)), (12, (0, 4, 2, 2)), (11, (1, 1, 5, 2)), (17, (1, 0, 0, 2)), (14, (0, 5, 1, 0)), (14, (0, 2, 1, 3)), (12, (4, 1, 2, 1)), (13, (3, 1, 1, 2)), (14, (1, 1, 1, 3)), (13, (0, 1, 5, 1)), (11, (4, 3, 1, 1)), (11, (3, 3, 2, 1)), (12, (3, 3, 0, 2)), (12, (1, 2, 0, 5)), (15, (0, 0, 0, 5)), (11, (1, 1, 2, 5)), (13, (1, 3, 2, 1)), (12, (3, 1, 2, 2)), (13, (4, 1, 1, 1)), (14, (1, 3, 2, 0)), (14, (1, 0, 2, 3)), (12, (1, 0, 2, 5)), (14, (0, 0, 5, 1)), (15, (0, 1, 1, 3)), (12, (1, 5, 1, 1)), (11, (4, 2, 2, 1)), (14, (3, 1, 1, 1)), (12, (4, 0, 2, 2)), (13, (4, 3, 0, 0)), (14, (1, 1, 2, 2)), (14, (4, 0, 2, 0)), (15, (0, 0, 2, 3)), (17, (0, 2, 0, 1)), (13, (0, 4, 2, 1)), (14, (1, 0, 4, 1)), (15, (1, 3, 1, 0)), (14, (0, 1, 4, 1)), (13, (4, 0, 1, 2)), (10, (0, 10, 0, 0)), (10, (0, 0, 10, 0)), (10, (0, 0, 0, 10)), (10, (10, 0, 0, 0))]

-- Certificate K = 18: N₀ = 2033, mw = 31196385, DEN_C = 1000000000, DEN_W = 1000000000
def activeDilations_K18 : List (SimplexCycleSpec × Nat × Nat × Nat) :=
  [(f2Cycle_0, 1, 136118265, 6239277), (f2Cycle_0, 2, 94526572, 6239277), (f2Cycle_0, 3, 120994013, 6239277),
   (f2Cycle_0, 4, 89800244, 6239277), (f2Cycle_0, 5, 105869761, 6239277), (f2Cycle_0, 6, 66276824, 6239277),
   (f2Cycle_0, 7, 90745509, 6239277), (f2Cycle_0, 8, 60733323, 6239277), (f2Cycle_0, 9, 30248503, 6239277),
   (f2Cycle_2, 1, 6602959, 1641915), (f2Cycle_4, 1, 74428555, 1641915), (f2Cycle_5, 1, 27091083, 1641915),
   (f2Cycle_9, 1, 901249, 291555), (f2Cycle_8, 1, 89523456, 315115), (f2Cycle_7, 1, 6139684, 335445)]

def windowQ_K18 : List Int := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

-- Certificate K = 19: N₀ = 1190, mw = 561735, DEN_C = 1000000000, DEN_W = 1000000000
def activeDilations_K19 : List (SimplexCycleSpec × Nat × Nat × Nat) :=
  [(f2Cycle_0, 1, 130055558, 112347), (f2Cycle_0, 2, 91348547, 112347), (f2Cycle_0, 3, 117669315, 112347),
   (f2Cycle_0, 4, 75391478, 112347), (f2Cycle_0, 5, 105283071, 112347), (f2Cycle_0, 6, 69672621, 112347),
   (f2Cycle_0, 7, 92896827, 112347), (f2Cycle_0, 8, 67855836, 112347), (f2Cycle_0, 9, 49544975, 112347),
   (f2Cycle_1, 1, 50340798, 29565), (f2Cycle_3, 1, 40847661, 29565), (f2Cycle_10, 1, 38920984, 29565),
   (f2Cycle_6, 1, 11885244, 6935), (f2Cycle_11, 1, 58287085, 7695)]

def windowQ_K19 : List Int := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]

-- Certificate K = 20: N₀ = 284, mw = 586305, DEN_C = 1000000000, DEN_W = 1000000000
def activeDilations_K20 : List (SimplexCycleSpec × Nat × Nat × Nat) :=
  [(f2Cycle_0, 1, 135023551, 117261), (f2Cycle_0, 2, 94516486, 117261), (f2Cycle_0, 3, 121521196, 117261),
   (f2Cycle_0, 4, 91140897, 117261), (f2Cycle_0, 5, 108018841, 117261), (f2Cycle_0, 6, 70887364, 117261),
   (f2Cycle_0, 7, 94516486, 117261), (f2Cycle_0, 8, 64980084, 117261), (f2Cycle_0, 9, 81014131, 117261),
   (f2Cycle_0, 10, 27004710, 117261), (f2Cycle_12, 1, 75646945, 21715), (f2Cycle_13, 1, 24452246, 13635),
   (f2Cycle_14, 1, 11277063, 5805)]

def windowQ_K20 : List Int := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

set_option maxRecDepth 200000 in
/-- **HEADLINE THEOREM 6.1 (`hj_sym_bracket_18_le_2033_zero_sat`)**:
    100% Zero-SAT, Pure-Kernel proof of `HJ_sym^[18](4, 2) ≤ 2,033`:
    For EVERY `N ≥ 2033`, NO `[1..18]`-corner-free global sign coloring exists on `T_N^(4)`! -/
theorem hj_sym_bracket_18_le_2033_zero_sat :
    ∀ (N : Nat), 2033 ≤ N →
      ∀ (f : SimplexPt → Int), IsGlobalSignColoring f → ¬ SimplexBracketCornerFree 18 N f :=
  zero_sat_bracket_unsat_ge 18 2033 31196385 1000000000 1000000000 18 6049701
    activeDilations_K18 windowQ_K18 (by decide)

/-- **HEADLINE THEOREM 6.2 (`kappa_sym_42_le_17_zero_sat`)**:
    100% Zero-SAT, Pure-Kernel proof of `κ_sym(4, 2) ≤ 17` (both on `T_N^(4)` and on symmetric
    colorings of `[4]^N` for all `N ≥ 2033`), upgrading the pure-kernel Zero-SAT baseline from `19` to `17`! -/
theorem kappa_sym_42_le_17_zero_sat :
    (∃ N₀ : Nat, ∀ N ≥ N₀,
      ∀ f : SimplexPt → Int, IsGlobalSignColoring f → ¬ SimplexBracketCornerFree 18 N f) ∧
    (∀ N ≥ 2033, ∀ (c : Word4 N → Int) (f : SimplexPt → Int),
      IsGlobalSignColoring f → (∀ w, c w = f (letterCount4 w)) →
      ¬ (∀ τ : Root4 N, τ.scale ≤ 18 → LineFree4 c τ.toLine4)) := by
  refine ⟨⟨2033, hj_sym_bracket_18_le_2033_zero_sat⟩, ?_⟩
  intro N hN c f hf hsym hlf
  exact hj_sym_bracket_18_le_2033_zero_sat N hN f hf
    (symmetric_cube_to_simplex_cornerFree c f hsym hlf)

set_option maxRecDepth 200000 in
/-- **HEADLINE THEOREM 6.3 (`hj_sym_bracket_19_le_1190_zero_sat`)**:
    100% Zero-SAT, Pure-Kernel proof of `HJ_sym^[19](4, 2) ≤ 1,190` (for all `N ≥ 1190`). -/
theorem hj_sym_bracket_19_le_1190_zero_sat :
    ∀ (N : Nat), 1190 ≤ N →
      ∀ (f : SimplexPt → Int), IsGlobalSignColoring f → ¬ SimplexBracketCornerFree 19 N f :=
  zero_sat_bracket_unsat_ge 19 1190 561735 1000000000 1000000000 19 4954498
    activeDilations_K19 windowQ_K19 (by decide)

set_option maxRecDepth 200000 in
/-- **HEADLINE THEOREM 6.4 (`hj_sym_bracket_20_le_284_zero_sat`)**:
    100% Zero-SAT, Pure-Kernel proof of `HJ_sym^[20](4, 2) ≤ 284` (for all `N ≥ 284`). -/
theorem hj_sym_bracket_20_le_284_zero_sat :
    ∀ (N : Nat), 284 ≤ N →
      ∀ (f : SimplexPt → Int), IsGlobalSignColoring f → ¬ SimplexBracketCornerFree 20 N f :=
  zero_sat_bracket_unsat_ge 20 284 586305 1000000000 1000000000 20 5400943
    activeDilations_K20 windowQ_K20 (by decide)

end HJ42.ZeroSatKappaSym17
