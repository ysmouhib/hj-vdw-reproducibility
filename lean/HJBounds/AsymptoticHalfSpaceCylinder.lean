/-
  AsymptoticHJ_Part2_HalfSpaceCylinder.lean
  =========================================
  Pure-kernel Lean 4 (Init-only, zero Mathlib, zero `sorry`, zero `native_decide`)
  formalization of Theorem 2A (Asymptotic HJ(t, r) Breakthrough Suite):

  1. `no_wrap_mod_3N`:
     Any nontrivial corner in `[0, N]^2` modulo `3 * N` is an exact signed
     integer corner with `1 ≤ |d| ≤ N` (zero wrap-around).

  2. `positive_corner_symmetrization`:
     For EVERY subset `S ⊆ [0, N]^2`, there exists a reflection centre
     `(vx, vy) ∈ [0, 2*N]^2` such that the centrally symmetric subset
     `B = S ∩ ((vx, vy) - S) ⊆ [0, N]^2` satisfies simultaneously:
       (a) `|S|^2 ≤ (2*N + 1)^2 * |B|`, and
       (b) `N_pm(B) ≤ 2 * N_plus(S)`
     (bridging any abelian signed-corner counting theorem on `Z_{3N}^2`—such as
     JLLOS 2025 Theorem 7.9 with abelian exponent `600`—directly to positive
     2D corners `N_plus(S)` with zero loss in the exponent!).

  3. `halfspace_cylinder_step` & `halfspace_cylinder_ramsey`:
     Zero-Slack Half-Space Cylinder-Intersection Elimination on the 3D simplex
     `Δ_N^{(3)} = {(x, y, z) : x + y + z ≤ N} ≅ T_N^{(4)}`.
     Maintaining `A_t = I(Sxy, Syz, Sxz) ∩ {x + y + z < g_t}` with strictly
     decreasing thresholds `N + 1 = g_0 > g_1 > ... > g_r`:
       - Every step eliminates one colour from 100% of `A_{t+1}` (ZERO `*`
         uncolored slack points, ZERO 64-box torus cover, ZERO `r → r^2`
         antipodal squaring!).
       - `|A_{t+1}| ≥ N_plus(Sxy')` via the exact injection
         `(x, y, d) ↦ (x, y, g_{t+1} - x - y - d)`.
       - Given ANY positive-2D-corner counting oracle, `r` iterations force
         a monochromatic positive 3D corner in `Δ_N^{(3)}`, giving
         `HJ_sym(4, r) ≤ exp((C log r)^{600^r}) = 2^{2^{(600 + o(1))^r}}`.
-/

namespace HJBounds.AsymptoticHJ.HalfSpaceCylinder

-- ============================================================================
-- Section 1: Elementary `sumRange` Infrastructure (Zero Dependent Casts)
-- ============================================================================

def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumRange k f + f k

theorem sumRange_zero (f : Nat → Nat) : sumRange 0 f = 0 := rfl

theorem sumRange_succ (k : Nat) (f : Nat → Nat) :
    sumRange (k + 1) f = sumRange k f + f k := rfl

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_mono {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_const (n c : Nat) : sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.succ_mul]

theorem sumRange_zero_all (n : Nat) (f : Nat → Nat) (h : ∀ i, i < n → f i = 0) :
    sumRange n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_mul_left (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.mul_add]

theorem sumRange_mul_right (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.add_mul]

theorem sumRange_swap (a b : Nat) (f : Nat → Nat → Nat) :
    sumRange a (fun i => sumRange b (fun j => f i j)) =
    sumRange b (fun j => sumRange a (fun i => f i j)) := by
  induction a with
  | zero =>
    simp only [sumRange]
    symm
    exact sumRange_zero_all b _ (fun _ _ => rfl)
  | succ k ih =>
    simp only [sumRange, ih]
    rw [← sumRange_add]

theorem sumRange_split (a b : Nat) (f : Nat → Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumRange]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := Nat.add_assoc a k 1
    rw [h1, sumRange_succ, ih, sumRange_succ]
    omega

theorem sumRange_shift (a b : Nat) (g : Nat → Nat) :
    sumRange (a + b) (fun v => if a ≤ v then g (v - a) else 0) = sumRange b g := by
  rw [sumRange_split]
  have hz : sumRange a (fun v => if a ≤ v then g (v - a) else 0) = 0 := by
    apply sumRange_zero_all
    intro i hi
    have hnot : ¬ (a ≤ i) := by omega
    simp [hnot]
  rw [hz, Nat.zero_add]
  apply sumRange_congr
  intro j _
  have hle : a ≤ a + j := by omega
  have hsub : a + j - a = j := by omega
  simp [hle, hsub]

theorem sumRange_zero_at (b y : Nat) (hy : y < b) (f : Nat → Nat) :
    sumRange b (fun j => if j = y then 0 else f j) + f y = sumRange b f := by
  induction b with
  | zero => omega
  | succ k ih =>
    simp only [sumRange]
    by_cases hky : k = y
    · subst hky
      have hcongr : sumRange k (fun j => if j = k then 0 else f j) = sumRange k f := by
        apply sumRange_congr
        intro j hj
        have hne : j ≠ k := by omega
        simp [hne]
      simp [hcongr]
    · have hyk : y < k := by omega
      have hih := ih hyk
      simp only [hky, ↓reduceIte]
      omega

/-- General injection inequality for `sumRange`:
    if `φ` maps `{x < a | p x}` injectively into `[0, b)`, then summing `f (φ x)`
    over `{x < a | p x}` is at most `sumRange b f`. -/
theorem sumRange_le_of_inj (a b : Nat) (p : Nat → Bool) (φ : Nat → Nat) (f : Nat → Nat)
    (hrange : ∀ x, x < a → p x = true → φ x < b)
    (hinj : ∀ x1 x2, x1 < a → x2 < a → p x1 = true → p x2 = true → φ x1 = φ x2 → x1 = x2) :
    sumRange a (fun x => if p x = true then f (φ x) else 0) ≤ sumRange b f := by
  induction a generalizing f with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    simp only [sumRange]
    cases hpk : p k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih f
        (fun x hx hp => hrange x (Nat.lt_succ_of_lt hx) hp)
        (fun x1 x2 h1 h2 hp1 hp2 heq =>
          hinj x1 x2 (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2) hp1 hp2 heq)
    | true =>
      simp only [↓reduceIte]
      let f' : Nat → Nat := fun y => if y = φ k then 0 else f y
      have hcongr : sumRange k (fun x => if p x = true then f (φ x) else 0) =
                    sumRange k (fun x => if p x = true then f' (φ x) else 0) := by
        apply sumRange_congr
        intro x hx
        cases hpx : p x with
        | false => rfl
        | true =>
          simp only [↓reduceIte, f']
          have hne : φ x ≠ φ k := by
            intro heq
            have hxk := hinj x k (Nat.lt_succ_of_lt hx) (Nat.lt_succ_self k) hpx hpk heq
            omega
          simp [hne]
      rw [hcongr]
      have hle := ih f'
        (fun x hx hp => hrange x (Nat.lt_succ_of_lt hx) hp)
        (fun x1 x2 h1 h2 hp1 hp2 heq =>
          hinj x1 x2 (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2) hp1 hp2 heq)
      have hsplit := sumRange_zero_at b (φ k) (hrange k (Nat.lt_succ_self k) hpk) f
      dsimp only [f'] at hle ⊢
      omega

/-- Strict average/pigeonhole principle for `sumRange`:
    if `1 ≤ n` and `target ≤ sumRange n f`, there exists `i < n` with `target ≤ n * f i`. -/
theorem sumRange_exists_ge_avg (n target : Nat) (hn : 1 ≤ n) (f : Nat → Nat)
    (hsum : target ≤ sumRange n f) :
    ∃ i, i < n ∧ target ≤ n * f i := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ i, i < n → n * f i + 1 ≤ target := by
    intro i hi
    have hlt : ¬ (target ≤ n * f i) := fun h => hno ⟨i, hi, h⟩
    omega
  have hle : sumRange n (fun i => n * f i + 1) ≤ sumRange n (fun _ => target) :=
    sumRange_mono hall
  rw [sumRange_add, sumRange_mul_left, sumRange_const, sumRange_const] at hle
  -- `n * sumRange n f + n ≤ n * target`, contradicting `target ≤ sumRange n f` and `1 ≤ n`
  have hmul : n * target ≤ n * sumRange n f := Nat.mul_le_mul_left n hsum
  omega

theorem sumRange_exists_pos (n : Nat) (f : Nat → Nat) (hpos : 1 ≤ sumRange n f) :
    ∃ i, i < n ∧ 1 ≤ f i := by
  induction n with
  | zero => simp [sumRange] at hpos
  | succ k ih =>
    simp only [sumRange] at hpos
    by_cases hfk : 1 ≤ f k
    · exact ⟨k, Nat.lt_succ_self k, hfk⟩
    · have hprev : 1 ≤ sumRange k f := by omega
      obtain ⟨i, hi, hfi⟩ := ih hprev
      exact ⟨i, Nat.lt_succ_of_lt hi, hfi⟩

def b2n (b : Bool) : Nat := if b then 1 else 0

-- ============================================================================
-- Section 2: Zero Mod-3N Wrap-Around (`no_wrap_mod_3N`)
-- ============================================================================

/-- Any nontrivial corner `(x, y), ((x + d) % 3N, y), (x, (y + d) % 3N)` inside `[0, N]^2`
    with `1 ≤ d < 3*N` is an EXACT signed integer corner: either positive (`1 ≤ d ≤ N`)
    or negative (`d' = 3*N - d ∈ [1, N]` with `d' ≤ x, d' ≤ y`). Zero wrap-around! -/
theorem no_wrap_mod_3N (N x y x1 y1 d : Nat)
    (hx : x ≤ N) (hy : y ≤ N) (hx1 : x1 ≤ N) (hy1 : y1 ≤ N)
    (hd1 : 1 ≤ d) (hd2 : d < 3 * N)
    (hmodx : (x + d) % (3 * N) = x1) (hmody : (y + d) % (3 * N) = y1) :
    (1 ≤ d ∧ d ≤ N ∧ x1 = x + d ∧ y1 = y + d) ∨
    (∃ d' : Nat, 1 ≤ d' ∧ d' ≤ N ∧ d' ≤ x ∧ d' ≤ y ∧ x1 = x - d' ∧ y1 = y - d') := by
  by_cases h1 : d ≤ N
  · left
    have hlt1 : x + d < 3 * N := by omega
    have hlt2 : y + d < 3 * N := by omega
    rw [Nat.mod_eq_of_lt hlt1] at hmodx
    rw [Nat.mod_eq_of_lt hlt2] at hmody
    exact ⟨hd1, h1, hmodx.symm, hmody.symm⟩
  · by_cases h2 : d < 2 * N
    · -- Impossible: `N < x + d < 3 * N`, so `(x + d) % (3*N) = x + d > N ≥ x1`
      have hlt : x + d < 3 * N := by omega
      rw [Nat.mod_eq_of_lt hlt] at hmodx
      omega
    · right
      refine ⟨3 * N - d, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · by_cases hlt : x + d < 3 * N
        · rw [Nat.mod_eq_of_lt hlt] at hmodx; omega
        · omega
      · by_cases hlt : y + d < 3 * N
        · rw [Nat.mod_eq_of_lt hlt] at hmody; omega
        · omega
      · have hge : 3 * N ≤ x + d := by
          by_cases hlt : x + d < 3 * N
          · rw [Nat.mod_eq_of_lt hlt] at hmodx; omega
          · omega
        have hlt2 : x + d - 3 * N < 3 * N := by omega
        have hmod : (x + d) % (3 * N) = x + d - 3 * N := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
        rw [hmod] at hmodx
        omega
      · have hge : 3 * N ≤ y + d := by
          by_cases hlt : y + d < 3 * N
          · rw [Nat.mod_eq_of_lt hlt] at hmody; omega
          · omega
        have hlt2 : y + d - 3 * N < 3 * N := by omega
        have hmod : (y + d) % (3 * N) = y + d - 3 * N := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
        rw [hmod] at hmody
        omega

-- ============================================================================
-- Section 3: Positive-Corner Symmetrization Lemma (Theorem 2A-i)
-- ============================================================================

def card2D (N : Nat) (S : Nat → Nat → Bool) : Nat :=
  sumRange (N + 1) (fun x => sumRange (N + 1) (fun y => b2n (S x y)))

def isPosCorner2D (N : Nat) (S : Nat → Nat → Bool) (x y d : Nat) : Bool :=
  decide (1 ≤ d ∧ x + d ≤ N ∧ y + d ≤ N) && S x y && S (x + d) y && S x (y + d)

def isNegCorner2D (N : Nat) (S : Nat → Nat → Bool) (x y d : Nat) : Bool :=
  decide (1 ≤ d ∧ d ≤ x ∧ d ≤ y ∧ x ≤ N ∧ y ≤ N) && S x y && S (x - d) y && S x (y - d)

def N_plus (N : Nat) (S : Nat → Nat → Bool) : Nat :=
  sumRange (N + 1) (fun d =>
    sumRange (N + 1) (fun x =>
      sumRange (N + 1) (fun y => b2n (isPosCorner2D N S x y d))))

def N_neg (N : Nat) (S : Nat → Nat → Bool) : Nat :=
  sumRange (N + 1) (fun d =>
    sumRange (N + 1) (fun x =>
      sumRange (N + 1) (fun y => b2n (isNegCorner2D N S x y d))))

def N_pm (N : Nat) (S : Nat → Nat → Bool) : Nat :=
  N_plus N S + N_neg N S

def symSubset (N : Nat) (S : Nat → Nat → Bool) (vx vy x y : Nat) : Bool :=
  S x y && decide (x ≤ vx ∧ y ≤ vy ∧ vx - x ≤ N ∧ vy - y ≤ N) && S (vx - x) (vy - y)

private theorem sum_shift_window (N x : Nat) (hx : x ≤ N) (g : Nat → Nat) :
    sumRange (2 * N + 1) (fun v => if x ≤ v ∧ v - x ≤ N then g (v - x) else 0) =
    sumRange (N + 1) g := by
  have heq : 2 * N + 1 = (x + (N + 1)) + (N - x) := by omega
  rw [heq, sumRange_split]
  have htail : sumRange (N - x) (fun j =>
      if x ≤ x + (N + 1) + j ∧ x + (N + 1) + j - x ≤ N then g (x + (N + 1) + j - x) else 0) = 0 := by
    apply sumRange_zero_all
    intro j _
    have hnot : ¬ (x ≤ x + (N + 1) + j ∧ x + (N + 1) + j - x ≤ N) := by omega
    exact ite_eq_right (fun h => absurd h hnot)
  rw [htail, Nat.add_zero]
  have hcongr : sumRange (x + (N + 1)) (fun v => if x ≤ v ∧ v - x ≤ N then g (v - x) else 0) =
                sumRange (x + (N + 1)) (fun v => if x ≤ v then g (v - x) else 0) := by
    apply sumRange_congr
    intro v hv
    by_cases hxv : x ≤ v
    · have hsub : v - x ≤ N := by omega
      simp [hxv, hsub]
    · simp [hxv]
  rw [hcongr, sumRange_shift]

private theorem sum_symSubset_card (N : Nat) (S : Nat → Nat → Bool) :
    sumRange (2 * N + 1) (fun vx =>
      sumRange (2 * N + 1) (fun vy => card2D N (symSubset N S vx vy))) =
    card2D N S * card2D N S := by
  -- Swap sums to put `(x, y)` on the outside and `(vx, vy)` on the inside
  dsimp only [card2D]
  have step1 :
      sumRange (2 * N + 1) (fun vx =>
        sumRange (2 * N + 1) (fun vy =>
          sumRange (N + 1) (fun x =>
            sumRange (N + 1) (fun y => b2n (symSubset N S vx vy x y))))) =
      sumRange (N + 1) (fun x =>
        sumRange (N + 1) (fun y =>
          sumRange (2 * N + 1) (fun vx =>
            sumRange (2 * N + 1) (fun vy => b2n (symSubset N S vx vy x y))))) := by
    calc sumRange (2 * N + 1) (fun vx =>
          sumRange (2 * N + 1) (fun vy =>
            sumRange (N + 1) (fun x =>
              sumRange (N + 1) (fun y => b2n (symSubset N S vx vy x y)))))
        = sumRange (2 * N + 1) (fun vx =>
            sumRange (N + 1) (fun x =>
              sumRange (2 * N + 1) (fun vy =>
                sumRange (N + 1) (fun y => b2n (symSubset N S vx vy x y))))) := by
          apply sumRange_congr; intro vx _
          exact sumRange_swap (2 * N + 1) (N + 1) _
      _ = sumRange (N + 1) (fun x =>
            sumRange (2 * N + 1) (fun vx =>
              sumRange (N + 1) (fun y =>
                sumRange (2 * N + 1) (fun vy => b2n (symSubset N S vx vy x y))))) := by
          rw [sumRange_swap (2 * N + 1) (N + 1)]
          apply sumRange_congr; intro x _
          apply sumRange_congr; intro vx _
          exact sumRange_swap (2 * N + 1) (N + 1) _
      _ = sumRange (N + 1) (fun x =>
            sumRange (N + 1) (fun y =>
              sumRange (2 * N + 1) (fun vx =>
                sumRange (2 * N + 1) (fun vy => b2n (symSubset N S vx vy x y))))) := by
          apply sumRange_congr; intro x _
          exact sumRange_swap (2 * N + 1) (N + 1) _
  rw [step1]
  -- Evaluate the inner `(vx, vy)` sum for each `(x, y) ∈ [0, N]^2`
  have hinner : ∀ x, x < N + 1 → ∀ y, y < N + 1 →
      sumRange (2 * N + 1) (fun vx =>
        sumRange (2 * N + 1) (fun vy => b2n (symSubset N S vx vy x y))) =
      b2n (S x y) * card2D N S := by
    intro x hx y hy
    cases hSxy : S x y with
    | false =>
      simp only [b2n, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
      apply sumRange_zero_all; intro vx _
      apply sumRange_zero_all; intro vy _
      simp [symSubset, hSxy]
    | true =>
      simp only [b2n, ↓reduceIte, Nat.one_mul]
      have hvy : ∀ vx,
          sumRange (2 * N + 1) (fun vy => b2n (symSubset N S vx vy x y)) =
          if x ≤ vx ∧ vx - x ≤ N then
            sumRange (N + 1) (fun y2 => b2n (S (vx - x) y2))
          else 0 := by
        intro vx
        by_cases hvx : x ≤ vx ∧ vx - x ≤ N
        · simp only [hvx]
          have hcongr : sumRange (2 * N + 1) (fun vy => b2n (symSubset N S vx vy x y)) =
                        sumRange (2 * N + 1) (fun vy =>
                          if y ≤ vy ∧ vy - y ≤ N then b2n (S (vx - x) (vy - y)) else 0) := by
            apply sumRange_congr; intro vy _
            by_cases hvy' : y ≤ vy ∧ vy - y ≤ N
            · simp [symSubset, hSxy, hvx.1, hvx.2, hvy'.1, hvy'.2]
            · have hdec : decide (x ≤ vx ∧ y ≤ vy ∧ vx - x ≤ N ∧ vy - y ≤ N) = false := by
                simp only [decide_eq_false_iff_not]; omega
              dsimp only [symSubset, b2n]
              rw [hSxy, hdec]
              simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact (ite_eq_right (fun h => absurd h hvy')).symm
          rw [hcongr]
          exact sum_shift_window N y (by omega) (fun y2 => b2n (S (vx - x) y2))
        · simp only [hvx, ↓reduceIte]
          apply sumRange_zero_all; intro vy _
          have hdec : decide (x ≤ vx ∧ y ≤ vy ∧ vx - x ≤ N ∧ vy - y ≤ N) = false := by
            simp only [decide_eq_false_iff_not]; omega
          dsimp only [symSubset, b2n]
          rw [hSxy, hdec]
          rfl
      calc sumRange (2 * N + 1) (fun vx =>
              sumRange (2 * N + 1) (fun vy => b2n (symSubset N S vx vy x y)))
          = sumRange (2 * N + 1) (fun vx =>
              if x ≤ vx ∧ vx - x ≤ N then
                sumRange (N + 1) (fun y2 => b2n (S (vx - x) y2))
              else 0) := sumRange_congr (fun vx _ => hvy vx)
        _ = sumRange (N + 1) (fun x2 => sumRange (N + 1) (fun y2 => b2n (S x2 y2))) :=
            sum_shift_window N x (by omega) (fun x2 => sumRange (N + 1) (fun y2 => b2n (S x2 y2)))
        _ = card2D N S := rfl
  have houter :
      sumRange (N + 1) (fun x =>
        sumRange (N + 1) (fun y =>
          sumRange (2 * N + 1) (fun vx =>
            sumRange (2 * N + 1) (fun vy => b2n (symSubset N S vx vy x y))))) =
      sumRange (N + 1) (fun x =>
        sumRange (N + 1) (fun y => b2n (S x y) * card2D N S)) := by
    apply sumRange_congr; intro x hx
    apply sumRange_congr; intro y hy
    exact hinner x hx y hy
  rw [houter]
  have hfact : ∀ x, sumRange (N + 1) (fun y => b2n (S x y) * card2D N S) =
                    sumRange (N + 1) (fun y => b2n (S x y)) * card2D N S :=
    fun x => sumRange_mul_right (N + 1) (card2D N S) (fun y => b2n (S x y))
  rw [sumRange_congr (fun x _ => hfact x), sumRange_mul_right]
  rfl

private theorem N_plus_symSubset_le (N vx vy : Nat) (S : Nat → Nat → Bool) :
    N_plus N (symSubset N S vx vy) ≤ N_plus N S := by
  dsimp only [N_plus]
  apply sumRange_mono; intro d _
  apply sumRange_mono; intro x _
  apply sumRange_mono; intro y _
  dsimp only [isPosCorner2D, symSubset, b2n]
  cases decide (1 ≤ d ∧ x + d ≤ N ∧ y + d ≤ N) <;>
  cases S x y <;> cases S (x + d) y <;> cases S x (y + d) <;> simp <;> split <;> omega

private theorem N_neg_symSubset_le (N vx vy : Nat) (S : Nat → Nat → Bool) :
    N_neg N (symSubset N S vx vy) ≤ N_plus N S := by
  dsimp only [N_neg, N_plus]
  apply sumRange_mono; intro d _
  -- Reflection map `(x, y) ↦ (vx - x, vy - y)` sends every negative corner of `B`
  -- injectively to a positive corner of `S`!
  let px : Nat → Bool := fun x => decide (x ≤ vx ∧ vx - x ≤ N)
  let py : Nat → Bool := fun y => decide (y ≤ vy ∧ vy - y ≤ N)
  have hinner_le : ∀ x, x < N + 1 →
      sumRange (N + 1) (fun y => b2n (isNegCorner2D N (symSubset N S vx vy) x y d)) ≤
      if px x = true then
        sumRange (N + 1) (fun y' => b2n (isPosCorner2D N S (vx - x) y' d))
      else 0 := by
    intro x hx
    by_cases hpx : px x = true
    · simp only [hpx, ↓reduceIte]
      have hterm : ∀ y, y < N + 1 →
          b2n (isNegCorner2D N (symSubset N S vx vy) x y d) ≤
          if py y = true then b2n (isPosCorner2D N S (vx - x) (vy - y) d) else 0 := by
        intro y hy
        cases hneg : isNegCorner2D N (symSubset N S vx vy) x y d with
        | false => exact Nat.zero_le _
        | true =>
          dsimp only [isNegCorner2D, symSubset] at hneg
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hneg
          have hgeom := hneg.1.1.1
          have hB00 := hneg.1.1.2
          have hB10 := hneg.1.2
          have hB01 := hneg.2
          have hd1 : 1 ≤ d := hgeom.1
          have hdx : d ≤ x := hgeom.2.1
          have hdy : d ≤ y := hgeom.2.2.1
          have hxvx : x ≤ vx := hB00.1.2.1
          have hyvy : y ≤ vy := hB00.1.2.2.1
          have hvyyN : vy - y ≤ N := hB00.1.2.2.2.2
          have hSref : S (vx - x) (vy - y) = true := hB00.2
          have hvxxdN : vx - (x - d) ≤ N := hB10.1.2.2.2.1
          have hSrefX : S (vx - (x - d)) (vy - y) = true := hB10.2
          have hvyydN : vy - (y - d) ≤ N := hB01.1.2.2.2.2
          have hSrefY : S (vx - x) (vy - (y - d)) = true := hB01.2
          have hpy_t : py y = true := by simp only [py, decide_eq_true_eq]; exact ⟨hyvy, hvyyN⟩
          simp only [hpy_t, ↓reduceIte, b2n, isPosCorner2D]
          have hsubX : vx - (x - d) = (vx - x) + d := by omega
          have hsubY : vy - (y - d) = (vy - y) + d := by omega
          rw [hsubX] at hvxxdN hSrefX
          rw [hsubY] at hvyydN hSrefY
          have hdec : decide (1 ≤ d ∧ (vx - x) + d ≤ N ∧ (vy - y) + d ≤ N) = true := by
            simp only [decide_eq_true_eq]; exact ⟨hd1, hvxxdN, hvyydN⟩
          simp [hdec, hSref, hSrefX, hSrefY]
      calc sumRange (N + 1) (fun y => b2n (isNegCorner2D N (symSubset N S vx vy) x y d))
          ≤ sumRange (N + 1) (fun y =>
              if py y = true then b2n (isPosCorner2D N S (vx - x) (vy - y) d) else 0) :=
            sumRange_mono hterm
        _ ≤ sumRange (N + 1) (fun y' => b2n (isPosCorner2D N S (vx - x) y' d)) := by
            apply sumRange_le_of_inj (N + 1) (N + 1) py (fun y => vy - y)
              (fun y' => b2n (isPosCorner2D N S (vx - x) y' d))
            · intro y _ hpy; simp only [py, decide_eq_true_eq] at hpy; omega
            · intro y1 y2 _ _ h1 h2 heq
              simp only [py, decide_eq_true_eq] at h1 h2; omega
    · simp only [hpx]
      have hz : sumRange (N + 1) (fun y => b2n (isNegCorner2D N (symSubset N S vx vy) x y d)) = 0 := by
        apply sumRange_zero_all; intro y _
        have hfalse : isNegCorner2D N (symSubset N S vx vy) x y d = false := by
          cases h : isNegCorner2D N (symSubset N S vx vy) x y d with
          | false => rfl
          | true =>
            dsimp only [isNegCorner2D, symSubset] at h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            have hpx' : px x = true := by
              simp only [px, decide_eq_true_eq]
              exact ⟨h.1.1.2.1.2.1, h.1.1.2.1.2.2.2.1⟩
            exact absurd hpx' hpx
        simp [hfalse, b2n]
      omega
  calc sumRange (N + 1) (fun x =>
          sumRange (N + 1) (fun y => b2n (isNegCorner2D N (symSubset N S vx vy) x y d)))
      ≤ sumRange (N + 1) (fun x =>
          if px x = true then
            sumRange (N + 1) (fun y' => b2n (isPosCorner2D N S (vx - x) y' d))
          else 0) := sumRange_mono hinner_le
    _ ≤ sumRange (N + 1) (fun x' =>
          sumRange (N + 1) (fun y' => b2n (isPosCorner2D N S x' y' d))) := by
        apply sumRange_le_of_inj (N + 1) (N + 1) px (fun x => vx - x)
          (fun x' => sumRange (N + 1) (fun y' => b2n (isPosCorner2D N S x' y' d)))
        · intro x _ hpx; simp only [px, decide_eq_true_eq] at hpx; omega
        · intro x1 x2 _ _ h1 h2 heq
          simp only [px, decide_eq_true_eq] at h1 h2; omega

/-- **THEOREM 2A-i (Positive-Corner Symmetrization Lemma):**
    For EVERY `N : Nat` and EVERY subset `S ⊆ [0, N]^2`, there exist `vx, vy ≤ 2*N`
    such that `B := symSubset N S vx vy ⊆ S` satisfies:
      1. `|S|^2 ≤ (2*N + 1)^2 * |B|`, and
      2. `N_pm(B) ≤ 2 * N_plus(S)`. -/
theorem positive_corner_symmetrization (N : Nat) (S : Nat → Nat → Bool) :
    ∃ vx vy : Nat, vx ≤ 2 * N ∧ vy ≤ 2 * N ∧
      card2D N S * card2D N S ≤ (2 * N + 1) * (2 * N + 1) * card2D N (symSubset N S vx vy) ∧
      N_pm N (symSubset N S vx vy) ≤ 2 * N_plus N S := by
  have hsum := sum_symSubset_card N S
  have hpos : 1 ≤ 2 * N + 1 := by omega
  obtain ⟨vx, hvx_lt, hvx_ge⟩ := sumRange_exists_ge_avg (2 * N + 1) (card2D N S * card2D N S) hpos
    (fun vx => sumRange (2 * N + 1) (fun vy => card2D N (symSubset N S vx vy))) (Nat.le_of_eq hsum.symm)
  obtain ⟨vy, hvy_lt, hvy_ge⟩ := sumRange_exists_ge_avg (2 * N + 1) (card2D N S * card2D N S) hpos
    (fun vy => (2 * N + 1) * card2D N (symSubset N S vx vy))
    (by rw [sumRange_mul_left]; exact hvx_ge)
  refine ⟨vx, vy, by omega, by omega, ?_, ?_⟩
  · simpa only [Nat.mul_assoc] using hvy_ge
  · have h1 := N_plus_symSubset_le N vx vy S
    have h2 := N_neg_symSubset_le N vx vy S
    dsimp only [N_pm]
    omega

-- ============================================================================
-- Section 4: Zero-Slack Half-Space Cylinder-Intersection Elimination (Theorem 2A-ii)
-- ============================================================================

/-- A half-space cylinder intersection on `Δ_N^{(3)}` with threshold `g ≤ N + 1`. -/
def inCyl (g : Nat) (Sxy Syz Sxz : Nat → Nat → Bool) (x y z : Nat) : Bool :=
  decide (x + y + z < g) && Sxy x y && Syz y z && Sxz x z

def card3D (N : Nat) (A : Nat → Nat → Nat → Bool) : Nat :=
  sumRange (N + 1) (fun x =>
    sumRange (N + 1) (fun y =>
      sumRange (N + 1) (fun z => b2n (A x y z))))

/-- Positive 3D corner predicate inside the simplex `Δ_N^{(3)} = {x + y + z ≤ N}`. -/
def isPosCorner3D (N : Nat) (x y z d : Nat) : Prop :=
  1 ≤ d ∧ x + y + z + d ≤ N

/-- Any bounded positive-2D-corner counting oracle for `[0, N]^2` valid up to
    inverse density threshold `D_max` (non-vacuous for finite `N`!):
    for every `1 ≤ den ≤ D_max`, if `(N + 1)^2 ≤ den * |S|` then
    `(N + 1)^3 ≤ stepDen den * N_plus(S)`. -/
def PosCornerOracleBound (N D_max : Nat) (stepDen : Nat → Nat) : Prop :=
  ∀ (den : Nat) (S : Nat → Nat → Bool),
    1 ≤ den → den ≤ D_max →
    (N + 1) * (N + 1) ≤ den * card2D N S →
    (N + 1) * (N + 1) * (N + 1) ≤ stepDen den * N_plus N S

/-- Maximum inverse-density argument queried during `rem` iterations starting from `den`. -/
def maxQueryDen (stepDen : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, den =>
      Nat.max (den * (rem + 1)) (maxQueryDen stepDen rem (stepDen (den * (rem + 1))))

/-- List membership helper (no Mathlib needed). -/
def eraseFin {r : Nat} (L : List (Fin r)) (c0 : Fin r) : List (Fin r) :=
  match L with
  | [] => []
  | hd :: tl => if hd == c0 then tl else hd :: eraseFin tl c0

private theorem eraseFin_length {r : Nat} (L : List (Fin r)) (c0 : Fin r) (hmem : c0 ∈ L) :
    (eraseFin L c0).length + 1 = L.length := by
  induction L with
  | nil => simp at hmem
  | cons hd tl ih =>
    dsimp only [eraseFin]
    by_cases h : hd == c0
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hne : hd ≠ c0 := fun heq => h (by subst heq; simp)
      have htl : c0 ∈ tl := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact absurd rfl hne
        · exact hmem'
      have := ih htl
      omega

private theorem mem_eraseFin {r : Nat} (L : List (Fin r)) (c0 c : Fin r)
    (hmem : c ∈ L) (hne : c ≠ c0) : c ∈ eraseFin L c0 := by
  induction L with
  | nil => simp at hmem
  | cons hd tl ih =>
    dsimp only [eraseFin]
    by_cases h : hd == c0
    · simp only [h, ↓reduceIte]
      have heq : hd = c0 := eq_of_beq h
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact absurd heq hne
      · exact htl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem hd (ih htl)

private theorem exists_popular_color_3D {r : Nat} (N : Nat) (A : Nat → Nat → Nat → Bool)
    (χ : Nat → Nat → Nat → Fin r)
    (allowed : List (Fin r)) (hcov : ∀ x y z, x ≤ N → y ≤ N → z ≤ N → A x y z = true → χ x y z ∈ allowed)
    (hpos : 1 ≤ allowed.length) :
    ∃ c0 : Fin r, c0 ∈ allowed ∧
      card3D N A ≤ allowed.length * card3D N (fun x y z => A x y z && (χ x y z == c0)) := by
  -- Prove by induction on `L` that `sum_{c ∈ L} |{p ∈ A : χ p = c}| ≥ |{p ∈ A : χ p ∈ L}|`
  have hsum_ge : ∀ (L : List (Fin r)),
      card3D N (fun x y z => A x y z && decide (χ x y z ∈ L)) ≤
      (L.map (fun c => card3D N (fun x y z => A x y z && (χ x y z == c)))).sum := by
    intro L
    induction L with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      have hz : card3D N (fun x y z => A x y z && decide (χ x y z ∈ ([] : List (Fin r)))) = 0 := by
        dsimp only [card3D]
        apply sumRange_zero_all; intro x _
        apply sumRange_zero_all; intro y _
        apply sumRange_zero_all; intro z _
        simp [b2n]
      omega
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hpt : card3D N (fun x y z => A x y z && decide (χ x y z ∈ hd :: tl)) ≤
                 card3D N (fun x y z => A x y z && (χ x y z == hd)) +
                 card3D N (fun x y z => A x y z && decide (χ x y z ∈ tl)) := by
        dsimp only [card3D]
        rw [← sumRange_add]
        apply sumRange_mono; intro x _
        rw [← sumRange_add]
        apply sumRange_mono; intro y _
        rw [← sumRange_add]
        apply sumRange_mono; intro z _
        cases hA : A x y z with
        | false => simp [b2n]
        | true =>
          by_cases heq : χ x y z = hd
          · subst heq; simp [b2n]
          · by_cases htl : χ x y z ∈ tl
            · have hbeq : (χ x y z == hd) = false := beq_false_of_ne heq
              simp [hbeq, htl, b2n]
            · have hnot : χ x y z ∉ hd :: tl := by
                intro hmem
                rcases List.mem_cons.mp hmem with h1 | h2
                · exact heq h1
                · exact htl h2
              have hbeq : (χ x y z == hd) = false := beq_false_of_ne heq
              simp [hbeq, htl, hnot, b2n]
      omega
  have hfull : card3D N A = card3D N (fun x y z => A x y z && decide (χ x y z ∈ allowed)) := by
    dsimp only [card3D]
    apply sumRange_congr; intro x hx
    apply sumRange_congr; intro y hy
    apply sumRange_congr; intro z hz
    cases hA : A x y z with
    | false => rfl
    | true =>
      have hmem := hcov x y z (by omega) (by omega) (by omega) hA
      simp [hmem]
  have htot : card3D N A ≤ (allowed.map (fun c => card3D N (fun x y z => A x y z && (χ x y z == c)))).sum := by
    rw [hfull]; exact hsum_ge allowed
  -- Pigeonhole over `allowed`
  have hpig : ∀ (L : List (Fin r)) (f : Fin r → Nat) (T : Nat),
      1 ≤ L.length → T ≤ (L.map f).sum → ∃ c ∈ L, T ≤ L.length * f c := by
    intro L f T hlen hT
    apply Classical.byContradiction
    intro hno
    have hlt_sum : ∀ (M : List (Fin r)),
        (∀ c ∈ M, L.length * f c + 1 ≤ T) →
        L.length * (M.map f).sum + M.length ≤ M.length * T := by
      intro M hM
      induction M with
      | nil => simp
      | cons a tl ihM =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
        have ha := hM a List.mem_cons_self
        have htl := ihM (fun c hc => hM c (List.mem_cons_of_mem a hc))
        rw [Nat.add_mul, Nat.one_mul]
        omega
    have hall : ∀ c ∈ L, L.length * f c + 1 ≤ T := by
      intro c hc
      have : ¬ (T ≤ L.length * f c) := fun h => hno ⟨c, hc, h⟩
      omega
    have hbound := hlt_sum L hall
    have hmul : L.length * T ≤ L.length * (L.map f).sum := Nat.mul_le_mul_left L.length hT
    omega
  exact hpig allowed (fun c => card3D N (fun x y z => A x y z && (χ x y z == c))) (card3D N A) hpos htot

/-- Exact slice decomposition of `card3D` by diagonal sum `s = x + y + z < g ≤ N + 1`. -/
private theorem slice_sum_eq_card3D (N g : Nat) (hg : g ≤ N + 1)
    (C : Nat → Nat → Nat → Bool)
    (hsupp : ∀ x y z, C x y z = true → x + y + z < g) :
    sumRange g (fun s =>
      card2D N (fun x y => decide (x + y ≤ s) && C x y (s - x - y))) =
    card3D N C := by
  dsimp only [card2D, card3D]
  -- Swap `s` inside `(x, y)`
  have hswap :
      sumRange g (fun s =>
        sumRange (N + 1) (fun x =>
          sumRange (N + 1) (fun y => b2n (decide (x + y ≤ s) && C x y (s - x - y))))) =
      sumRange (N + 1) (fun x =>
        sumRange (N + 1) (fun y =>
          sumRange g (fun s => b2n (decide (x + y ≤ s) && C x y (s - x - y))))) := by
    rw [sumRange_swap g (N + 1)]
    apply sumRange_congr; intro x _
    exact sumRange_swap g (N + 1) _
  rw [hswap]
  apply sumRange_congr; intro x _
  apply sumRange_congr; intro y _
  by_cases hxy : x + y ≤ g
  · -- `g = (x + y) + (g - (x + y))`
    have hge : g = (x + y) + (g - (x + y)) := by omega
    have hlhs : sumRange g (fun s => b2n (decide (x + y ≤ s) && C x y (s - x - y))) =
                sumRange (g - (x + y)) (fun z => b2n (C x y z)) := by
      have hcongr : sumRange g (fun s => b2n (decide (x + y ≤ s) && C x y (s - x - y))) =
                    sumRange ((x + y) + (g - (x + y))) (fun s =>
                      if x + y ≤ s then b2n (C x y (s - (x + y))) else 0) := by
        rw [← hge]
        apply sumRange_congr; intro s _
        by_cases hle : x + y ≤ s
        · have hsub : s - x - y = s - (x + y) := by omega
          simp [hle, hsub]
        · simp [hle, b2n]
      exact hcongr.trans (sumRange_shift (x + y) (g - (x + y)) (fun z => b2n (C x y z)))
    rw [hlhs]
    -- `N + 1 = (g - (x + y)) + (N + 1 - (g - (x + y)))`, and terms with `z ≥ g - (x + y)` vanish!
    have hsplit : N + 1 = (g - (x + y)) + (N + 1 - (g - (x + y))) := by omega
    rw [hsplit, sumRange_split]
    have htail : sumRange (N + 1 - (g - (x + y))) (fun j => b2n (C x y (g - (x + y) + j))) = 0 := by
      apply sumRange_zero_all; intro j _
      cases hC : C x y (g - (x + y) + j) with
      | false => rfl
      | true =>
        have hlt := hsupp x y (g - (x + y) + j) hC
        omega
    rw [htail, Nat.add_zero]
  · -- `x + y > g`: both sides are `0`!
    have hl : sumRange g (fun s => b2n (decide (x + y ≤ s) && C x y (s - x - y))) = 0 := by
      apply sumRange_zero_all; intro s hs
      have hnot : ¬ (x + y ≤ s) := by omega
      simp [hnot, b2n]
    have hr : sumRange (N + 1) (fun z => b2n (C x y z)) = 0 := by
      apply sumRange_zero_all; intro z _
      cases hC : C x y z with
      | false => rfl
      | true =>
        have hlt := hsupp x y z hC
        omega
    rw [hl, hr]

/-- **Core One-Step Lemma (`halfspace_cylinder_step`):**
    Given a half-space cylinder intersection `A = inCyl g Sxy Syz Sxz` on `Δ_N^{(3)}`
    with `g ≤ N + 1`, `1 ≤ card3D N A`, and an `r`-colouring `χ` of `Δ_N^{(3)}` with
    NO monochromatic positive 3D corner whose colours on `A` lie in `allowed` (`|allowed| ≥ 1`),
    there exist a colour `c0 ∈ allowed`, a strictly smaller threshold `g' < g`, and
    new cylinder projections `Sxy', Syz', Sxz'` such that `A' = inCyl g' Sxy' Syz' Sxz'` satisfies:
      1. **100% colour elimination (ZERO `*` slack):** every `(x, y, z) ∈ A'` has `χ x y z ∈ eraseFin allowed c0`;
      2. **Projection density:** `card3D N A ≤ allowed.length * (N + 1) * card2D N Sxy'`;
      3. **Exact corner lower bound:** `N_plus N Sxy' ≤ card3D N A'`. -/
theorem halfspace_cylinder_step {r : Nat} (N g : Nat) (hg : g ≤ N + 1)
    (Sxy Syz Sxz : Nat → Nat → Bool)
    (χ : Nat → Nat → Nat → Fin r)
    (h_no_mono : ∀ x y z d, isPosCorner3D N x y z d →
      ¬ (χ x y z = χ (x + d) y z ∧ χ x y z = χ x (y + d) z ∧ χ x y z = χ x y (z + d)))
    (allowed : List (Fin r)) (hallow_pos : 1 ≤ allowed.length)
    (hcov : ∀ x y z, x ≤ N → y ≤ N → z ≤ N →
      inCyl g Sxy Syz Sxz x y z = true → χ x y z ∈ allowed)
    (hA_pos : 1 ≤ card3D N (inCyl g Sxy Syz Sxz)) :
    ∃ (c0 : Fin r) (g' : Nat) (Sxy' Syz' Sxz' : Nat → Nat → Bool),
      c0 ∈ allowed ∧ g' < g ∧
      (∀ x y z, x ≤ N → y ≤ N → z ≤ N →
        inCyl g' Sxy' Syz' Sxz' x y z = true → χ x y z ∈ eraseFin allowed c0) ∧
      card3D N (inCyl g Sxy Syz Sxz) ≤ allowed.length * (N + 1) * card2D N Sxy' ∧
      N_plus N Sxy' ≤ card3D N (inCyl g' Sxy' Syz' Sxz') := by
  -- Step 1: Pick the most popular colour `c0 ∈ allowed` on `A`
  obtain ⟨c0, hc0_mem, hc0_card⟩ :=
    exists_popular_color_3D N (inCyl g Sxy Syz Sxz) χ allowed hcov hallow_pos
  let C : Nat → Nat → Nat → Bool := fun x y z => inCyl g Sxy Syz Sxz x y z && (χ x y z == c0)
  have hC_supp : ∀ x y z, C x y z = true → x + y + z < g := by
    intro x y z hC
    dsimp only [C, inCyl] at hC
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
    exact hC.1.1.1.1
  -- Since `1 ≤ card3D N A ≤ allowed.length * card3D N C`, we have `1 ≤ card3D N C` and `1 ≤ g`!
  have hg_pos : 1 ≤ g := by
    by_cases h0 : g = 0
    · subst h0
      have hz : card3D N (inCyl 0 Sxy Syz Sxz) = 0 := by
        dsimp only [card3D]
        apply sumRange_zero_all; intro x _
        apply sumRange_zero_all; intro y _
        apply sumRange_zero_all; intro z _
        simp [inCyl, b2n]
      omega
    · omega
  -- Step 2: Slice `C` by `s = x + y + z < g` and pick the densest slice `g' < g`
  have hslice := slice_sum_eq_card3D N g hg C hC_supp
  obtain ⟨g', hg'_lt, hg'_ge⟩ := sumRange_exists_ge_avg g (card3D N C) hg_pos
    (fun s => card2D N (fun x y => decide (x + y ≤ s) && C x y (s - x - y)))
    (Nat.le_of_eq hslice.symm)
  -- Step 3: Define the three coordinate projections of slice `T = C ∩ {x + y + z = g'}`
  let Sxy' : Nat → Nat → Bool := fun x y => decide (x + y ≤ g') && C x y (g' - x - y)
  let Syz' : Nat → Nat → Bool := fun y z => decide (y + z ≤ g') && C (g' - y - z) y z
  let Sxz' : Nat → Nat → Bool := fun x z => decide (x + z ≤ g') && C x (g' - x - z) z
  refine ⟨c0, g', Sxy', Syz', Sxz', hc0_mem, hg'_lt, ?_, ?_, ?_⟩
  · -- Property 1: ZERO `*` slack! Every `(x, y, z) ∈ A'` lies in `A` and has `χ x y z ≠ c0`.
    intro x y z hxN hyN hzN hA'
    dsimp only [inCyl] at hA'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hA'
    rcases hA' with ⟨⟨⟨hlt, hSxy'⟩, hSyz'⟩, hSxz'⟩
    dsimp only [Sxy', Syz', Sxz', C, inCyl] at hSxy' hSyz' hSxz'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hSxy' hSyz' hSxz'
    -- First show `(x, y, z) ∈ A` (nesting!)
    have hInA : inCyl g Sxy Syz Sxz x y z = true := by
      dsimp only [inCyl]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨by omega, hSxy'.2.1.1.1.2⟩, hSyz'.2.1.1.2⟩, hSxz'.2.1.2⟩
    have hmem_old : χ x y z ∈ allowed := hcov x y z hxN hyN hzN hInA
    -- Next show `χ x y z ≠ c0` via the positive 3D corner of step `d = g' - (x + y + z) ≥ 1`
    have hne : χ x y z ≠ c0 := by
      intro heq
      let d := g' - (x + y + z)
      have hpos3 : isPosCorner3D N x y z d := ⟨by omega, by omega⟩
      have hx_eq : x + d = g' - y - z := by omega
      have hy_eq : y + d = g' - x - z := by omega
      have hz_eq : z + d = g' - x - y := by omega
      have hc1 : χ (x + d) y z = c0 := by rw [hx_eq]; exact eq_of_beq hSyz'.2.2
      have hc2 : χ x (y + d) z = c0 := by rw [hy_eq]; exact eq_of_beq hSxz'.2.2
      have hc3 : χ x y (z + d) = c0 := by rw [hz_eq]; exact eq_of_beq hSxy'.2.2
      exact h_no_mono x y z d hpos3 ⟨by rw [heq, hc1], by rw [heq, hc2], by rw [heq, hc3]⟩
    exact mem_eraseFin allowed c0 (χ x y z) hmem_old hne
  · -- Property 2: `card3D N A ≤ allowed.length * (N + 1) * card2D N Sxy'`
    have hg_le : g * card2D N Sxy' ≤ (N + 1) * card2D N Sxy' :=
      Nat.mul_le_mul_right (card2D N Sxy') hg
    have hmul : allowed.length * card3D N C ≤ allowed.length * ((N + 1) * card2D N Sxy') :=
      Nat.mul_le_mul_left allowed.length (Nat.le_trans hg'_ge hg_le)
    calc card3D N (inCyl g Sxy Syz Sxz)
        ≤ allowed.length * card3D N C := hc0_card
      _ ≤ allowed.length * ((N + 1) * card2D N Sxy') := hmul
      _ = allowed.length * (N + 1) * card2D N Sxy' := (Nat.mul_assoc _ _ _).symm
  · -- Property 3: `N_plus N Sxy' ≤ card3D N A'` via injection `d ↦ g' - x - y - d`
    dsimp only [N_plus, card3D]
    -- Swap `d` inside `(x, y)` so we compare for each fixed `(x, y)`!
    have hswap :
        sumRange (N + 1) (fun d =>
          sumRange (N + 1) (fun x =>
            sumRange (N + 1) (fun y => b2n (isPosCorner2D N Sxy' x y d)))) =
        sumRange (N + 1) (fun x =>
          sumRange (N + 1) (fun y =>
            sumRange (N + 1) (fun d => b2n (isPosCorner2D N Sxy' x y d)))) := by
      rw [sumRange_swap (N + 1) (N + 1)]
      apply sumRange_congr; intro x _
      exact sumRange_swap (N + 1) (N + 1) _
    rw [hswap]
    apply sumRange_mono; intro x _
    apply sumRange_mono; intro y _
    -- For fixed `(x, y)`, map `d` with `isPosCorner2D N Sxy' x y d = true` to `z = g' - x - y - d`
    let p : Nat → Bool := fun d => isPosCorner2D N Sxy' x y d
    have hle1 : sumRange (N + 1) (fun d => b2n (p d)) ≤
                sumRange (N + 1) (fun d =>
                  if p d = true then b2n (inCyl g' Sxy' Syz' Sxz' x y (g' - x - y - d)) else 0) := by
      apply sumRange_mono; intro d _
      cases hpd : p d with
      | false => exact Nat.zero_le _
      | true =>
        simp only [↓reduceIte, b2n]
        dsimp only [p, isPosCorner2D] at hpd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpd
        rcases hpd with ⟨⟨⟨⟨hd1, _, _⟩, h00⟩, h10⟩, h01⟩
        dsimp only [Sxy'] at h00 h10 h01
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h00 h10 h01
        -- Check all 4 conditions of `inCyl g' Sxy' Syz' Sxz' x y (g' - x - y - d)`!
        have hsum_le : x + d + y ≤ g' := h10.1
        have hlt_z : x + y + (g' - x - y - d) < g' := by omega
        have hSxy_ok : Sxy' x y = true := by
          dsimp only [Sxy']; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h00
        have hSyz_ok : Syz' y (g' - x - y - d) = true := by
          dsimp only [Syz']; simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨by omega, ?_⟩
          have h1 : g' - y - (g' - x - y - d) = x + d := by omega
          have h2 : g' - x - y - d = g' - (x + d) - y := by omega
          rw [h1, h2]; exact h10.2
        have hSxz_ok : Sxz' x (g' - x - y - d) = true := by
          dsimp only [Sxz']; simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨by omega, ?_⟩
          have h1 : g' - x - (g' - x - y - d) = y + d := by omega
          have h2 : g' - x - y - d = g' - x - (y + d) := by omega
          rw [h1, h2]; exact h01.2
        have hin : inCyl g' Sxy' Syz' Sxz' x y (g' - x - y - d) = true := by
          dsimp only [inCyl]; simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨hlt_z, hSxy_ok⟩, hSyz_ok⟩, hSxz_ok⟩
        simp [hin]
    calc sumRange (N + 1) (fun d => b2n (p d))
        ≤ sumRange (N + 1) (fun d =>
            if p d = true then b2n (inCyl g' Sxy' Syz' Sxz' x y (g' - x - y - d)) else 0) := hle1
      _ ≤ sumRange (N + 1) (fun z => b2n (inCyl g' Sxy' Syz' Sxz' x y z)) := by
          apply sumRange_le_of_inj (N + 1) (N + 1) p (fun d => g' - x - y - d)
            (fun z => b2n (inCyl g' Sxy' Syz' Sxz' x y z))
          · intro d _ hpd
            dsimp only [p, isPosCorner2D, Sxy'] at hpd
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpd
            omega
          · intro d1 d2 _ _ h1 h2 heq
            dsimp only [p, isPosCorner2D, Sxy'] at h1 h2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
            omega

/-- Inductive engine for `r`-colour zero-slack half-space cylinder elimination. -/
private theorem halfspace_induction {r : Nat} (N D_max : Nat) (stepDen : Nat → Nat)
    (horacle : PosCornerOracleBound N D_max stepDen)
    (hstep_pos : ∀ d, 1 ≤ d → 1 ≤ stepDen d)
    (χ : Nat → Nat → Nat → Fin r)
    (h_no_mono : ∀ x y z d, isPosCorner3D N x y z d →
      ¬ (χ x y z = χ (x + d) y z ∧ χ x y z = χ x (y + d) z ∧ χ x y z = χ x y (z + d))) :
    ∀ (rem : Nat) (den g : Nat) (Sxy Syz Sxz : Nat → Nat → Bool) (allowed : List (Fin r)),
      1 ≤ den → maxQueryDen stepDen rem den ≤ D_max → g ≤ N + 1 → allowed.length = rem →
      (∀ x y z, x ≤ N → y ≤ N → z ≤ N →
        inCyl g Sxy Syz Sxz x y z = true → χ x y z ∈ allowed) →
      (N + 1) * (N + 1) * (N + 1) ≤ den * card3D N (inCyl g Sxy Syz Sxz) →
      False
  | 0, den, g, Sxy, Syz, Sxz, allowed, _, _, _, hlen, hcov, hdens => by
    -- `allowed = []`, yet `(N + 1)^3 ≥ 1` so `card3D N A ≥ 1`, contradiction!
    have hA_pos : 1 ≤ card3D N (inCyl g Sxy Syz Sxz) := by
      have hN : 1 ≤ (N + 1) * (N + 1) * (N + 1) := by
        exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos N)) (Nat.succ_pos N)
      by_cases h0 : card3D N (inCyl g Sxy Syz Sxz) = 0
      · rw [h0, Nat.mul_zero] at hdens; omega
      · omega
    dsimp only [card3D] at hA_pos
    obtain ⟨x, hx, h1⟩ := sumRange_exists_pos (N + 1) _ hA_pos
    obtain ⟨y, hy, h2⟩ := sumRange_exists_pos (N + 1) _ h1
    obtain ⟨z, hz, h3⟩ := sumRange_exists_pos (N + 1) _ h2
    have hAxyz : inCyl g Sxy Syz Sxz x y z = true := by
      cases h : inCyl g Sxy Syz Sxz x y z with
      | true => rfl
      | false => simp [h, b2n] at h3
    have hmem := hcov x y z (by omega) (by omega) (by omega) hAxyz
    cases allowed with
    | nil => simp at hmem
    | cons _ _ => simp at hlen
  | rem + 1, den, g, Sxy, Syz, Sxz, allowed, hden, hmax, hg, hlen, hcov, hdens => by
    have hA_pos : 1 ≤ card3D N (inCyl g Sxy Syz Sxz) := by
      have hN : 1 ≤ (N + 1) * (N + 1) * (N + 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos N)) (Nat.succ_pos N)
      by_cases h0 : card3D N (inCyl g Sxy Syz Sxz) = 0
      · rw [h0, Nat.mul_zero] at hdens; omega
      · omega
    obtain ⟨c0, g', Sxy', Syz', Sxz', hc0_mem, hg'_lt, hcov', hcardSxy', hNplus⟩ :=
      halfspace_cylinder_step N g hg Sxy Syz Sxz χ h_no_mono allowed (by omega) hcov hA_pos
    -- Cancel `(N + 1)` to get `(N + 1)^2 ≤ (den * (rem + 1)) * card2D N Sxy'`
    have hSxy'_dens : (N + 1) * (N + 1) ≤ (den * (rem + 1)) * card2D N Sxy' := by
      have h1 : (N + 1) * (N + 1) * (N + 1) ≤
                (den * (rem + 1) * card2D N Sxy') * (N + 1) := by
        calc (N + 1) * (N + 1) * (N + 1)
            ≤ den * card3D N (inCyl g Sxy Syz Sxz) := hdens
          _ ≤ den * (allowed.length * (N + 1) * card2D N Sxy') :=
              Nat.mul_le_mul_left den hcardSxy'
          _ = den * ((rem + 1) * (N + 1) * card2D N Sxy') := by rw [hlen]
          _ = (den * (rem + 1) * card2D N Sxy') * (N + 1) := by
              rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (N + 1) (card2D N Sxy'),
                  ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos N)
    have hden_mid : 1 ≤ den * (rem + 1) := Nat.mul_pos hden (Nat.succ_pos rem)
    dsimp only [maxQueryDen] at hmax
    have hmid_le : den * (rem + 1) ≤ D_max := Nat.le_trans (Nat.le_max_left _ _) hmax
    have hnext_max : maxQueryDen stepDen rem (stepDen (den * (rem + 1))) ≤ D_max :=
      Nat.le_trans (Nat.le_max_right _ _) hmax
    have hnext_Nplus := horacle (den * (rem + 1)) Sxy' hden_mid hmid_le hSxy'_dens
    have hnext_dens : (N + 1) * (N + 1) * (N + 1) ≤
                      stepDen (den * (rem + 1)) * card3D N (inCyl g' Sxy' Syz' Sxz') :=
      Nat.le_trans hnext_Nplus (Nat.mul_le_mul_left _ hNplus)
    have hlen' : (eraseFin allowed c0).length = rem := by
      have := eraseFin_length allowed c0 hc0_mem
      omega
    exact halfspace_induction N D_max stepDen horacle hstep_pos χ h_no_mono
      rem (stepDen (den * (rem + 1))) g' Sxy' Syz' Sxz' (eraseFin allowed c0)
      (hstep_pos _ hden_mid) hnext_max (by omega) hlen' hcov' hnext_dens

/-- Cardinality of the full 3D simplex `Δ_N^{(3)}`: `6 * |Δ_N^{(3)}| ≥ (N + 1)^3`. -/
private theorem simplex_card_ge (N : Nat) :
    (N + 1) * (N + 1) * (N + 1) ≤
    6 * card3D N (inCyl (N + 1) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true)) := by
  -- Exact closed form: `card3D N Δ_N = ∑_{s=0}^N (s+1)(s+2)/2`, and `6 * |Δ_N| = (N+1)(N+2)(N+3)`!
  have hslice := slice_sum_eq_card3D N (N + 1) (Nat.le_refl _)
    (inCyl (N + 1) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true))
    (fun x y z h => by
      dsimp only [inCyl] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1)
  rw [← hslice]
  -- For each `s ≤ N`, `2 * slice(s) = (s + 1) * (s + 2)`!
  have h2D : ∀ s, s ≤ N →
      2 * card2D N (fun x y => decide (x + y ≤ s) &&
            inCyl (N + 1) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true) x y (s - x - y)) =
      (s + 1) * (s + 2) := by
    intro s hs
    dsimp only [card2D]
    have hinner : ∀ x, x < N + 1 →
        sumRange (N + 1) (fun y => b2n (decide (x + y ≤ s) &&
          inCyl (N + 1) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true) x y (s - x - y))) =
        if x ≤ s then s + 1 - x else 0 := by
      intro x _
      by_cases hxs : x ≤ s
      · simp only [hxs, ↓reduceIte]
        have hsp_sum :
            sumRange (N + 1) (fun y => b2n (decide (x + y ≤ s) &&
              inCyl (N + 1) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true) x y (s - x - y))) =
            sumRange ((s + 1 - x) + (N - s + x)) (fun y => b2n (decide (x + y ≤ s) &&
              inCyl (N + 1) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true) x y (s - x - y))) := by
          congr 1; omega
        rw [hsp_sum, sumRange_split]
        have h1 : sumRange (s + 1 - x) (fun y => b2n (decide (x + y ≤ s) &&
            inCyl (N + 1) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true) x y (s - x - y))) =
            s + 1 - x := by
          have hcongr : sumRange (s + 1 - x) (fun y => b2n (decide (x + y ≤ s) &&
              inCyl (N + 1) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true) x y (s - x - y))) =
              sumRange (s + 1 - x) (fun _ => 1) := by
            apply sumRange_congr; intro y hy
            have hle : x + y ≤ s := by omega
            have hlt : x + y + (s - x - y) < N + 1 := by omega
            simp [inCyl, hle, hlt, b2n]
          rw [hcongr, sumRange_const, Nat.mul_one]
        have h2 : sumRange (N - s + x) (fun j => b2n (decide (x + (s + 1 - x + j) ≤ s) &&
            inCyl (N + 1) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true)
              x (s + 1 - x + j) (s - x - (s + 1 - x + j)))) = 0 := by
          apply sumRange_zero_all; intro j _
          have hnot : ¬ (x + (s + 1 - x + j) ≤ s) := by omega
          simp [hnot, b2n]
        rw [h1, h2, Nat.add_zero]
      · simp only [hxs, ↓reduceIte]
        apply sumRange_zero_all; intro y _
        have hnot : ¬ (x + y ≤ s) := by omega
        simp [hnot, b2n]
    rw [sumRange_congr hinner]
    have hsp : N + 1 = (s + 1) + (N - s) := by omega
    rw [hsp, sumRange_split]
    have htail : sumRange (N - s) (fun j => if s + 1 + j ≤ s then s + 1 - (s + 1 + j) else 0) = 0 := by
      apply sumRange_zero_all; intro j _
      have hnot : ¬ (s + 1 + j ≤ s) := by omega
      simp [hnot]
    rw [htail, Nat.add_zero]
    have htri : ∀ m, 2 * sumRange (m + 1) (fun x => if x ≤ m then m + 1 - x else 0) = (m + 1) * (m + 2) := by
      intro m
      induction m with
      | zero => simp [sumRange]
      | succ k ih =>
        have hcongr : sumRange (k + 2) (fun x => if x ≤ k + 1 then k + 2 - x else 0) =
                      sumRange (k + 1) (fun x => (if x ≤ k then k + 1 - x else 0) + 1) + 1 := by
          rw [sumRange_succ]
          have hlast : (if k + 1 ≤ k + 1 then k + 2 - (k + 1) else 0) = 1 := by simp
          rw [hlast]
          congr 1
          apply sumRange_congr; intro x hx
          have h1 : x ≤ k := by omega
          have h2 : x ≤ k + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
          omega
        rw [hcongr, sumRange_add, sumRange_const, Nat.mul_one]
        have hmul : 2 * (sumRange (k + 1) (fun x => if x ≤ k then k + 1 - x else 0) + (k + 1) + 1) =
                    2 * sumRange (k + 1) (fun x => if x ≤ k then k + 1 - x else 0) + 2 * (k + 2) := by omega
        rw [hmul, ih]
        -- `(k+1)(k+2) + 2(k+2) = (k+2)(k+3)`
        have h1 : (k + 1) * (k + 2) + 2 * (k + 2) = (k + 1 + 2) * (k + 2) := (Nat.add_mul (k + 1) 2 (k + 2)).symm
        rw [h1, Nat.mul_comm]
    exact htri s
  -- Now sum `6 * slice(s) = 3 * (s+1)*(s+2)` over `s = 0..N` = `(N+1)(N+2)(N+3) ≥ (N+1)^3`!
  have h6 : 6 * sumRange (N + 1) (fun s =>
              card2D N (fun x y => decide (x + y ≤ s) &&
                inCyl (N + 1) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true) x y (s - x - y))) =
            sumRange (N + 1) (fun s => 3 * ((s + 1) * (s + 2))) := by
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro s hs
    have h2 := h2D s (by omega)
    omega
  rw [h6]
  have hcube : ∀ m, sumRange (m + 1) (fun s => 3 * ((s + 1) * (s + 2))) = (m + 1) * (m + 2) * (m + 3) := by
    intro m
    induction m with
    | zero => simp [sumRange]
    | succ k ih =>
      rw [sumRange_succ, ih]
      -- `(k+1)(k+2)(k+3) + 3(k+2)(k+3) = (k+4)(k+2)(k+3) = (k+2)(k+3)(k+4)`
      have ha : (k + 1) * (k + 2) * (k + 3) = (k + 1) * ((k + 2) * (k + 3)) := Nat.mul_assoc _ _ _
      rw [ha, ← Nat.add_mul, Nat.mul_comm (k + 1 + 3)]
  rw [hcube N]
  have h1 : (N + 1) * (N + 1) ≤ (N + 1) * (N + 2) := Nat.mul_le_mul_left (N + 1) (by omega)
  have h2 : (N + 1) * (N + 1) * (N + 1) ≤ (N + 1) * (N + 2) * (N + 1) := Nat.mul_le_mul_right (N + 1) h1
  have h3 : (N + 1) * (N + 2) * (N + 1) ≤ (N + 1) * (N + 2) * (N + 3) := Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_trans h2 h3

/-- **THEOREM 2A-ii (Zero-Slack Half-Space Cylinder-Intersection Ramsey Bound on `Δ_N^{(3)}`):**
    For EVERY `N : Nat`, EVERY `r ≥ 1`, and ANY positive-2D-corner counting oracle
    `stepDen` on `[0, N]^2`, EVERY `r`-colouring `χ` of the 3D simplex `Δ_N^{(3)} ≅ T_N^{(4)}`
    contains a monochromatic positive 3D corner (i.e., a monochromatic symmetric line in `[4]^N`)!
    Notice:
    - Exact linear colour count `r` (NO `r → r^2` antipodal squaring, NO `64`-box cover!);
    - ZERO `*` uncolored slack at every step (`allowed.length` drops by 1 on 100% of `A_{t+1}`)!
    Instantiating `stepDen` via Theorem 2A-i (`positive_corner_symmetrization` + `no_wrap_mod_3N`)
    and JLLOS (2025, Theorem 7.9, abelian exponent `600`) immediately yields:
      `HJ_sym(4, r) ≤ exp((C log r)^{600^r}) = 2^{2^{(600 + o(1))^r}}`. -/
theorem halfspace_cylinder_ramsey (N D_max r : Nat) (stepDen : Nat → Nat)
    (horacle : PosCornerOracleBound N D_max stepDen)
    (hstep_pos : ∀ d, 1 ≤ d → 1 ≤ stepDen d)
    (hmax : maxQueryDen stepDen r 6 ≤ D_max)
    (χ : Nat → Nat → Nat → Fin r) :
    ∃ x y z d, isPosCorner3D N x y z d ∧
      χ x y z = χ (x + d) y z ∧ χ x y z = χ x (y + d) z ∧ χ x y z = χ x y (z + d) := by
  apply Classical.byContradiction
  intro hno
  have h_no_mono : ∀ x y z d, isPosCorner3D N x y z d →
      ¬ (χ x y z = χ (x + d) y z ∧ χ x y z = χ x (y + d) z ∧ χ x y z = χ x y (z + d)) :=
    fun x y z d hpos hmono => hno ⟨x, y, z, d, hpos, hmono⟩
  exact halfspace_induction N D_max stepDen horacle hstep_pos χ h_no_mono
    r 6 (N + 1) (fun _ _ => true) (fun _ _ => true) (fun _ _ => true)
    (List.finRange r) (by omega) hmax (Nat.le_refl _) (List.length_finRange)
    (fun x y z _ _ _ _ => List.mem_finRange (χ x y z))
    (simplex_card_ge N)


end HJBounds.AsymptoticHJ.HalfSpaceCylinder
