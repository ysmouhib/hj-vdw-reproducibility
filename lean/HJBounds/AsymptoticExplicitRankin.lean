/-
  AsymptoticHJ_Part4_ExplicitRankin.lean
  ======================================
  Pure-kernel Lean 4 (Init-only, zero Mathlib, zero `sorry`, zero `native_decide`)
  end-to-end formalization of Theorem 4A (Explicit Rankin `k_0`-`PP_m` Colouring):

  1. `signed_base_q_unique`:
     Uniqueness of signed base-`q` expansions with digits strictly in `(-q, q)`.

  2. `fwdDiff_bound_lt`:
     For any sequence `v : Nat → Nat` bounded by `v u < c` (`1 ≤ c`), its `(m + 1)`-th
     forward difference satisfies strictly `-(2^m * c) < Δ^{m+1} v(n) < 2^m * c`.

  3. `fwdDiff_mul_vanish` & `fwdDiff_mul_top`:
     Exact Discrete Leibniz Rule & Top-Order Formula for iterated forward differences:
       - If `Δ^{a+1} f = 0` and `Δ^{b+1} g = 0`, then `Δ^{a+b+1} (f * g) = 0`, and
       - `Δ^{a+b} (f * g)(n) = C(a + b, a) * Δ^a f(n) * Δ^b g(n)`.

  4. `rankin_stage_preserves_pp`:
     One stage of Explicit Rankin colouring (`q = 2^m * c`, split each base-`q` digit
     `w_i = c * s_i + v_i`, record `s_i`, pass `y = ∑ v_i^2`) maps any non-constant
     `k`-`PP_m` (`2*m + 1 ≤ k`) with constant `s`-vector to a **non-constant**
     `k`-`PP_{2m}` with `y_n < d * (c - 1)^2 + 1`.

  5. `rankin_coloring_ap_free`:
     Full multi-stage theorem: for ANY valid `s`-stage parameter list (`m_j = 2^{j-1}`,
     `k_0 = 2^{s-1} + 1`), the explicit `rankinColor` on `[0, N_1)` contains ZERO
     monochromatic nontrivial `k_0`-term arithmetic progressions!
     Combined with `AsymptoticHJ_Part3_TorusLift.lean` (`interval_ap_to_torus` +
     `mixed_radix_torus_lift` + `torus_to_bracket_free`), this yields Theorem 4B:
       `log_2 HJ(t, r) ≥ (t - 1) * 2^{(1/2 - o(1)) (log_2 log_2 r)^2}`
     for all `t ≥ (log_2 r) / (8 log_2 log_2 r)`, in particular the diagonal `t = r`.
-/

namespace HJBounds.AsymptoticHJ.ExplicitRankin

-- ============================================================================
-- Section 1: Elementary `sumNat` and `sumInt` Helpers
-- ============================================================================

def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumNat k f + f k

def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumInt k f + f k

theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumNat_mono {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumNat]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumNat_const (n c : Nat) : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, ih, Nat.succ_mul]

theorem sumNat_coe_int (n : Nat) (f : Nat → Nat) :
    (sumNat n f : Int) = sumInt n (fun i => (f i : Int)) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, sumInt, Int.natCast_add, ih]

theorem sumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumInt, ih]; omega

theorem sumInt_sub (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumInt, ih]; omega

theorem sumInt_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumInt n (fun i => f i * c) = sumInt n f * c := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt, ih, Int.add_mul]

theorem sumInt_zero_all (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → f i = 0) :
    sumInt n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]
    rfl

theorem sumInt_cons (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = f 0 + sumInt n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    change sumInt (k + 1) f + f (k + 1) = f 0 + (sumInt k (fun i => f (i + 1)) + f (k + 1))
    rw [ih]
    omega

theorem sumInt_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumInt n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumInt]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumInt_pos_of_mem (n : Nat) (f : Nat → Int)
    (hnn : ∀ i, i < n → 0 ≤ f i) (i0 : Nat) (hi0 : i0 < n) (hpos : 0 < f i0) :
    0 < sumInt n f := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumInt]
    by_cases heq : i0 = k
    · subst heq
      have h1 := sumInt_nonneg i0 f (fun i hi => hnn i (Nat.lt_succ_of_lt hi))
      omega
    · have h1 := ih (fun i hi => hnn i (Nat.lt_succ_of_lt hi)) (by omega)
      have h2 := hnn k (Nat.lt_succ_self k)
      omega

-- ============================================================================
-- Section 2: Base-`q` Representation & Signed Base-`q` Uniqueness
-- ============================================================================

def digit (q i x : Nat) : Nat := (x / q ^ i) % q

theorem base_q_reconstruct (q d x : Nat) (_hq : 1 ≤ q) (hx : x < q ^ d) :
    sumNat d (fun i => digit q i x * q ^ i) = x := by
  induction d generalizing x with
  | zero =>
    simp only [Nat.pow_zero] at hx
    simp [sumNat]; omega
  | succ k ih =>
    have hcons : ∀ (n : Nat) (f : Nat → Nat),
        sumNat (n + 1) f = f 0 + sumNat n (fun i => f (i + 1)) := by
      intro n f
      induction n with
      | zero => simp [sumNat]
      | succ m ihm =>
        change sumNat (m + 1) f + f (m + 1) = f 0 + (sumNat m (fun i => f (i + 1)) + f (m + 1))
        rw [ihm]; omega
    rw [hcons]
    have h0 : digit q 0 x * q ^ 0 = x % q := by simp [digit]
    rw [h0]
    have hlt_div : x / q < q ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm] at hx
      exact Nat.div_lt_of_lt_mul hx
    have hshift : sumNat k (fun i => digit q (i + 1) x * q ^ (i + 1)) =
                  sumNat k (fun i => digit q i (x / q) * q ^ i) * q := by
      have hmul : ∀ n (g : Nat → Nat), sumNat n (fun i => g i * q) = sumNat n g * q := by
        intro n g
        induction n with
        | zero => simp [sumNat]
        | succ m ihm => simp only [sumNat, ihm, Nat.add_mul]
      rw [← hmul]
      apply sumNat_congr; intro i _
      dsimp only [digit]
      have hdiv : x / q ^ (i + 1) = (x / q) / q ^ i := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
      rw [hdiv, Nat.pow_succ, Nat.mul_assoc]
    rw [hshift, ih (x / q) hlt_div]
    have hmod := Nat.div_add_mod x q
    rw [Nat.mul_comm] at hmod
    omega

/-- **Uniqueness of Signed Base-`q` Expansion (`signed_base_q_unique`):**
    If `q ≥ 2`, every signed digit `w i` satisfies `-(q : Int) < w i < q`, and
    `∑_{i < d} w i * q^i = 0`, then `w i = 0` for EVERY `i < d`. -/
theorem signed_base_q_unique (q d : Nat) (hq : 2 ≤ q) (w : Nat → Int)
    (hbound : ∀ i, i < d → -(q : Int) < w i ∧ w i < (q : Int))
    (hsum : sumInt d (fun i => w i * (q : Int) ^ i) = 0) :
    ∀ i, i < d → w i = 0 := by
  induction d generalizing w with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [sumInt_cons] at hsum
    have hpow0 : (q : Int) ^ 0 = 1 := rfl
    rw [hpow0, Int.mul_one] at hsum
    let Q : Int := sumInt k (fun i => w (i + 1) * (q : Int) ^ i)
    have hfact : sumInt k (fun i => w (i + 1) * (q : Int) ^ (i + 1)) = Q * (q : Int) := by
      dsimp only [Q]
      rw [← sumInt_mul_right]
      apply sumInt_congr; intro i _
      rw [Int.pow_succ, Int.mul_assoc]
    rw [hfact] at hsum
    have hb0 := hbound 0 (Nat.zero_lt_succ k)
    have hQ0 : Q = 0 := by
      have hq_pos : (0 : Int) < (q : Int) := by omega
      by_cases hpos : 1 ≤ Q
      · have hmul : (1 : Int) * (q : Int) ≤ Q * (q : Int) :=
          Int.mul_le_mul_of_nonneg_right hpos (by omega)
        omega
      · by_cases hneg : Q ≤ -1
        · have hmul : Q * (q : Int) ≤ (-1 : Int) * (q : Int) :=
            Int.mul_le_mul_of_nonneg_right hneg (by omega)
          omega
        · omega
    have hw0 : w 0 = 0 := by rw [hQ0] at hsum; omega
    have hrest := ih (fun i => w (i + 1))
      (fun i hi => hbound (i + 1) (Nat.succ_lt_succ hi)) hQ0
    intro i hi
    cases i with
    | zero => exact hw0
    | succ j => exact hrest j (Nat.lt_of_succ_lt_succ hi)

-- ============================================================================
-- Section 3: Forward Difference Operator, Carry-Free Bound, & Discrete Leibniz
-- ============================================================================

def fwdDiff : Nat → (Nat → Int) → (Nat → Int)
  | 0, f, n => f n
  | k + 1, f, n => fwdDiff k f (n + 1) - fwdDiff k f n

theorem fwdDiff_zero (f : Nat → Int) (n : Nat) : fwdDiff 0 f n = f n := rfl

theorem fwdDiff_succ (k : Nat) (f : Nat → Int) (n : Nat) :
    fwdDiff (k + 1) f n = fwdDiff k f (n + 1) - fwdDiff k f n := rfl

theorem fwdDiff_add (k : Nat) (f g : Nat → Int) (n : Nat) :
    fwdDiff k (fun x => f x + g x) n = fwdDiff k f n + fwdDiff k g n := by
  induction k generalizing n with
  | zero => rfl
  | succ m ih => simp only [fwdDiff, ih]; omega

theorem fwdDiff_mul_const_left (k : Nat) (c : Int) (f : Nat → Int) (n : Nat) :
    fwdDiff k (fun x => c * f x) n = c * fwdDiff k f n := by
  induction k generalizing n with
  | zero => rfl
  | succ m ih => simp only [fwdDiff, ih, Int.mul_sub]

theorem fwdDiff_mul_const_right (k : Nat) (f : Nat → Int) (c : Int) (n : Nat) :
    fwdDiff k (fun x => f x * c) n = fwdDiff k f n * c := by
  induction k generalizing n with
  | zero => rfl
  | succ m ih => simp only [fwdDiff, ih, Int.sub_mul]

theorem fwdDiff_const (k : Nat) (c : Int) (n : Nat) (hk : 1 ≤ k) :
    fwdDiff k (fun _ => c) n = 0 := by
  cases k with
  | zero => omega
  | succ m =>
    induction m generalizing n with
    | zero => simp [fwdDiff]
    | succ j ih =>
      change fwdDiff (j + 1) (fun _ => c) (n + 1) - fwdDiff (j + 1) (fun _ => c) n = 0
      rw [ih (n + 1) (by omega), ih n (by omega)]; rfl

theorem fwdDiff_congr (k : Nat) (f g : Nat → Int) (n : Nat)
    (h : ∀ u, u ≤ k → f (n + u) = g (n + u)) :
    fwdDiff k f n = fwdDiff k g n := by
  induction k generalizing n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    simp only [fwdDiff]
    have h1 : fwdDiff m f (n + 1) = fwdDiff m g (n + 1) := by
      apply ih (n + 1); intro u hu
      have heq : n + 1 + u = n + (u + 1) := by omega
      rw [heq]; exact h (u + 1) (by omega)
    have h2 : fwdDiff m f n = fwdDiff m g n :=
      ih n (fun u hu => h u (by omega))
    rw [h1, h2]

theorem fwdDiff_sumInt (k d : Nat) (F : Nat → Nat → Int) (n : Nat) :
    fwdDiff k (fun x => sumInt d (fun i => F i x)) n =
    sumInt d (fun i => fwdDiff k (F i) n) := by
  induction d with
  | zero =>
    have hz : ∀ m x, fwdDiff m (fun _ => (0 : Int)) x = 0 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ j ih => intro x; simp only [fwdDiff, ih]; rfl
    exact hz k n
  | succ j ih =>
    simp only [sumInt]
    rw [fwdDiff_add, ih]

theorem fwdDiff_shift_comm (k : Nat) (f : Nat → Int) (n : Nat) :
    fwdDiff k (fun x => f (x + 1)) n = fwdDiff k f (n + 1) := by
  induction k generalizing n with
  | zero => rfl
  | succ m ih => simp only [fwdDiff, ih]

theorem fwdDiff_succ_inner (k : Nat) (f : Nat → Int) (n : Nat) :
    fwdDiff (k + 1) f n = fwdDiff k (fun x => f (x + 1) - f x) n := by
  induction k generalizing n with
  | zero => rfl
  | succ m ih =>
    change fwdDiff (m + 1) f (n + 1) - fwdDiff (m + 1) f n =
           fwdDiff m (fun x => f (x + 1) - f x) (n + 1) - fwdDiff m (fun x => f (x + 1) - f x) n
    rw [ih (n + 1), ih n]

theorem fwdDiff_const_of_succ_zero (k L : Nat) (f : Nat → Int)
    (hz : ∀ n, n + (k + 1) < L → fwdDiff (k + 1) f n = 0) :
    ∀ n, n + k < L → fwdDiff k f n = fwdDiff k f 0 := by
  intro n hn
  induction n with
  | zero => rfl
  | succ j ih =>
    have hstep := hz j (by omega)
    simp only [fwdDiff] at hstep
    have hprev := ih (by omega)
    omega

theorem fwdDiff_higher_zero (k r L : Nat) (f : Nat → Int) (hkr : k ≤ r)
    (hz : ∀ n, n + k < L → fwdDiff k f n = 0) :
    ∀ n, n + r < L → fwdDiff r f n = 0 := by
  induction r with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact hz
  | succ m ih =>
    by_cases hkm : k ≤ m
    · intro n hn
      simp only [fwdDiff]
      rw [ih hkm (n + 1) (by omega), ih hkm n (by omega)]
      rfl
    · have heq : k = m + 1 := by omega
      subst heq; exact hz

/-- **Carry-Free Forward-Difference Bound (`fwdDiff_bound_lt`):**
    If `1 ≤ c` and `v (n + u) < c` for all `u ≤ m + 1`, then
      `-(2^m * c : Int) < fwdDiff (m + 1) (fun u => (v u : Int)) n < (2^m * c : Int)`. -/
theorem fwdDiff_bound_le (m c : Nat) (hc : 1 ≤ c) (v : Nat → Nat) (n : Nat)
    (hb : ∀ u, u ≤ m + 1 → v (n + u) < c) :
    -((2 ^ m * (c - 1) : Nat) : Int) ≤ fwdDiff (m + 1) (fun u => (v u : Int)) n ∧
    fwdDiff (m + 1) (fun u => (v u : Int)) n ≤ ((2 ^ m * (c - 1) : Nat) : Int) := by
  induction m generalizing n with
  | zero =>
    simp only [fwdDiff, Nat.pow_zero, Nat.one_mul]
    have h0 := hb 0 (by omega)
    have h1 := hb 1 (by omega)
    simp only [Nat.add_zero] at h0
    omega
  | succ j ih =>
    change -((2 ^ (j + 1) * (c - 1) : Nat) : Int) ≤
             fwdDiff (j + 1) (fun u => (v u : Int)) (n + 1) -
             fwdDiff (j + 1) (fun u => (v u : Int)) n ∧
           fwdDiff (j + 1) (fun u => (v u : Int)) (n + 1) -
             fwdDiff (j + 1) (fun u => (v u : Int)) n ≤
             ((2 ^ (j + 1) * (c - 1) : Nat) : Int)
    have hA := ih (n + 1) (fun u hu => by
      have heq : n + 1 + u = n + (u + 1) := by omega
      rw [heq]; exact hb (u + 1) (by omega))
    have hB := ih n (fun u hu => hb u (by omega))
    have hpow : 2 ^ (j + 1) * (c - 1) = 2 ^ j * (c - 1) + 2 ^ j * (c - 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc, Nat.two_mul]
    rw [hpow, Int.natCast_add]
    omega

theorem fwdDiff_bound_lt (m c : Nat) (hc : 1 ≤ c) (v : Nat → Nat) (n : Nat)
    (hb : ∀ u, u ≤ m + 1 → v (n + u) < c) :
    -((2 ^ m * c : Nat) : Int) < fwdDiff (m + 1) (fun u => (v u : Int)) n ∧
    fwdDiff (m + 1) (fun u => (v u : Int)) n < ((2 ^ m * c : Nat) : Int) := by
  have hle := fwdDiff_bound_le m c hc v n hb
  have hpow : 1 ≤ 2 ^ m := Nat.pow_pos (by omega)
  have hgap : 2 ^ m * (c - 1) + 2 ^ m = 2 ^ m * c := by
    have : (c - 1) + 1 = c := by omega
    calc 2 ^ m * (c - 1) + 2 ^ m = 2 ^ m * (c - 1) + 2 ^ m * 1 := by rw [Nat.mul_one]
      _ = 2 ^ m * ((c - 1) + 1) := (Nat.mul_add _ _ _).symm
      _ = 2 ^ m * c := by rw [this]
  omega

/-- Binomial coefficients via Pascal's triangle (pure `Init`, zero Mathlib). -/
def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hgt : ∀ m r, m < r → binom m r = 0 := by
      intro m
      induction m with
      | zero => intro r hr; cases r with | zero => omega | succ _ => rfl
      | succ j ihj =>
        intro r hr
        cases r with
        | zero => omega
        | succ r' =>
          simp only [binom]
          rw [ihj r' (by omega), ihj (r' + 1) (by omega)]
    simp only [binom, ih, hgt k (k + 1) (by omega)]

theorem binom_pos (n k : Nat) (hk : k ≤ n) : 1 ≤ binom n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; exact Nat.le_refl 1
  | succ m ih =>
    cases k with
    | zero => exact Nat.le_refl 1
    | succ j =>
      simp only [binom]
      have h1 := ih j (by omega)
      omega

/-- **Discrete Leibniz Degree-Doubling Vanishing (`fwdDiff_mul_vanish`):**
    If `Δ^{a+1} f = 0` and `Δ^{b+1} g = 0` on `[0, L)`, then `Δ^{a+b+1} (f * g) = 0` on `[0, L)`. -/
theorem fwdDiff_mul_vanish : ∀ (s a b L : Nat) (f g : Nat → Int),
    a + b = s →
    (∀ n, n + (a + 1) < L → fwdDiff (a + 1) f n = 0) →
    (∀ n, n + (b + 1) < L → fwdDiff (b + 1) g n = 0) →
    ∀ n, n + (a + b + 1) < L → fwdDiff (a + b + 1) (fun x => f x * g x) n = 0
  | s, a, b, L, f, g, hs, hf, hg, n, hn => by
    cases a with
    | zero =>
      -- `f` is constant on `[n, n + b + 1]`
      have hfconst : ∀ u, u ≤ b + 1 → f (n + u) = f n := by
        intro u hu
        induction u with
        | zero => simp
        | succ j ih =>
          have hstep := hf (n + j) (by omega)
          simp only [fwdDiff] at hstep
          have heq : n + (j + 1) = n + j + 1 := by omega
          rw [heq]; have := ih (by omega); omega
      have hcongr : fwdDiff (0 + b + 1) (fun x => f x * g x) n =
                    fwdDiff (b + 1) (fun x => f n * g x) n := by
        have h0 : 0 + b + 1 = b + 1 := Nat.zero_add (b + 1)
        rw [h0]
        apply fwdDiff_congr; intro u hu
        rw [hfconst u hu]
      rw [hcongr, fwdDiff_mul_const_left, hg n (by omega), Int.mul_zero]
    | succ a' =>
      cases b with
      | zero =>
        have hgconst : ∀ u, u ≤ a' + 2 → g (n + u) = g n := by
          intro u hu
          induction u with
          | zero => simp
          | succ j ih =>
            have hstep := hg (n + j) (by omega)
            simp only [fwdDiff] at hstep
            have heq : n + (j + 1) = n + j + 1 := by omega
            rw [heq]; have := ih (by omega); omega
        have hcongr : fwdDiff (a' + 1 + 0 + 1) (fun x => f x * g x) n =
                      fwdDiff (a' + 2) (fun x => f x * g n) n := by
          have h0 : a' + 1 + 0 + 1 = a' + 2 := by omega
          rw [h0]
          apply fwdDiff_congr; intro u hu
          rw [hgconst u hu]
        rw [hcongr, fwdDiff_mul_const_right, hf n (by omega), Int.zero_mul]
      | succ b' =>
        cases s with
        | zero => omega
        | succ s' =>
          have hord : a' + 1 + (b' + 1) + 1 = (a' + (b' + 1) + 1) + 1 := by omega
          rw [hord, fwdDiff_succ_inner]
          have hprod : (fun x => f (x + 1) * g (x + 1) - f x * g x) =
                       (fun x => fwdDiff 1 f x * g (x + 1) + f x * fwdDiff 1 g x) := by
            funext x
            simp only [fwdDiff]
            have h1 : (f (x + 1) - f x) * g (x + 1) = f (x + 1) * g (x + 1) - f x * g (x + 1) :=
              Int.sub_mul _ _ _
            have h2 : f x * (g (x + 1) - g x) = f x * g (x + 1) - f x * g x :=
              Int.mul_sub _ _ _
            omega
          rw [hprod, fwdDiff_add]
          have hT1 : fwdDiff (a' + (b' + 1) + 1) (fun x => fwdDiff 1 f x * g (x + 1)) n = 0 := by
            apply fwdDiff_mul_vanish s' a' (b' + 1) (L - 1) (fwdDiff 1 f) (fun x => g (x + 1)) (by omega)
            · intro m hm
              have heq : fwdDiff (a' + 1) (fwdDiff 1 f) m = fwdDiff (a' + 2) f m :=
                (fwdDiff_succ_inner (a' + 1) f m).symm
              rw [heq]; exact hf m (by omega)
            · intro m hm
              rw [fwdDiff_shift_comm]; exact hg (m + 1) (by omega)
            · omega
          have hT2 : fwdDiff (a' + (b' + 1) + 1) (fun x => f x * fwdDiff 1 g x) n = 0 := by
            have hord2 : a' + (b' + 1) + 1 = (a' + 1) + b' + 1 := by omega
            rw [hord2]
            apply fwdDiff_mul_vanish s' (a' + 1) b' (L - 1) f (fwdDiff 1 g) (by omega)
            · intro m hm; exact hf m (by omega)
            · intro m hm
              have heq : fwdDiff (b' + 1) (fwdDiff 1 g) m = fwdDiff (b' + 2) g m :=
                (fwdDiff_succ_inner (b' + 1) g m).symm
              rw [heq]; exact hg m (by omega)
            · omega
          rw [hT1, hT2]; rfl

/-- **Exact Discrete Leibniz Top-Order Formula (`fwdDiff_mul_top`):**
    If `Δ^{a+1} f = 0` and `Δ^{b+1} g = 0` on `[0, L)`, then for every `n` with `n + a + b < L`:
      `Δ^{a+b} (f * g)(n) = C(a + b, a) * Δ^a f(n) * Δ^b g(n)`. -/
theorem fwdDiff_mul_top : ∀ (s a b L : Nat) (f g : Nat → Int),
    a + b = s →
    (∀ n, n + (a + 1) < L → fwdDiff (a + 1) f n = 0) →
    (∀ n, n + (b + 1) < L → fwdDiff (b + 1) g n = 0) →
    ∀ n, n + (a + b) < L →
      fwdDiff (a + b) (fun x => f x * g x) n =
      (binom (a + b) a : Int) * fwdDiff a f n * fwdDiff b g n
  | s, a, b, L, f, g, hs, hf, hg, n, hn => by
    cases a with
    | zero =>
      have hfconst : ∀ u, u ≤ b → f (n + u) = f n := by
        intro u hu
        induction u with
        | zero => simp
        | succ j ih =>
          have hstep := hf (n + j) (by omega)
          simp only [fwdDiff] at hstep
          have heq : n + (j + 1) = n + j + 1 := by omega
          rw [heq]; have := ih (by omega); omega
      have h0 : 0 + b = b := Nat.zero_add b
      rw [h0, binom_zero]
      have hcongr : fwdDiff b (fun x => f x * g x) n = fwdDiff b (fun x => f n * g x) n :=
        fwdDiff_congr b _ _ n (fun u hu => by rw [hfconst u hu])
      rw [hcongr, fwdDiff_mul_const_left]
      simp [fwdDiff]
    | succ a' =>
      cases b with
      | zero =>
        have hgconst : ∀ u, u ≤ a' + 1 → g (n + u) = g n := by
          intro u hu
          induction u with
          | zero => simp
          | succ j ih =>
            have hstep := hg (n + j) (by omega)
            simp only [fwdDiff] at hstep
            have heq : n + (j + 1) = n + j + 1 := by omega
            rw [heq]; have := ih (by omega); omega
        have h0 : a' + 1 + 0 = a' + 1 := Nat.add_zero _
        rw [h0, binom_self]
        have hcongr : fwdDiff (a' + 1) (fun x => f x * g x) n =
                      fwdDiff (a' + 1) (fun x => f x * g n) n :=
          fwdDiff_congr (a' + 1) _ _ n (fun u hu => by rw [hgconst u hu])
        rw [hcongr, fwdDiff_mul_const_right]
        simp [fwdDiff]
      | succ b' =>
        cases s with
        | zero => omega
        | succ s' =>
          have hord : a' + 1 + (b' + 1) = (a' + (b' + 1)) + 1 := by omega
          rw [hord, fwdDiff_succ_inner]
          have hprod : (fun x => f (x + 1) * g (x + 1) - f x * g x) =
                       (fun x => fwdDiff 1 f x * g (x + 1) + f x * fwdDiff 1 g x) := by
            funext x
            simp only [fwdDiff]
            have h1 : (f (x + 1) - f x) * g (x + 1) = f (x + 1) * g (x + 1) - f x * g (x + 1) :=
              Int.sub_mul _ _ _
            have h2 : f x * (g (x + 1) - g x) = f x * g (x + 1) - f x * g x :=
              Int.mul_sub _ _ _
            omega
          rw [hprod, fwdDiff_add]
          have hT1 := fwdDiff_mul_top s' a' (b' + 1) (L - 1) (fwdDiff 1 f) (fun x => g (x + 1)) (by omega)
            (fun m hm => by
              have heq : fwdDiff (a' + 1) (fwdDiff 1 f) m = fwdDiff (a' + 2) f m :=
                (fwdDiff_succ_inner (a' + 1) f m).symm
              rw [heq]; exact hf m (by omega))
            (fun m hm => by rw [fwdDiff_shift_comm]; exact hg (m + 1) (by omega))
            n (by omega)
          have hT2 := fwdDiff_mul_top s' (a' + 1) b' (L - 1) f (fwdDiff 1 g) (by omega)
            (fun m hm => hf m (by omega))
            (fun m hm => by
              have heq : fwdDiff (b' + 1) (fwdDiff 1 g) m = fwdDiff (b' + 2) g m :=
                (fwdDiff_succ_inner (b' + 1) g m).symm
              rw [heq]; exact hg m (by omega))
            n (by omega)
          have hord2 : a' + (b' + 1) = (a' + 1) + b' := by omega
          rw [hT1, hord2, hT2]
          have hf1 : fwdDiff a' (fwdDiff 1 f) n = fwdDiff (a' + 1) f n :=
            (fwdDiff_succ_inner a' f n).symm
          have hg1 : fwdDiff b' (fwdDiff 1 g) n = fwdDiff (b' + 1) g n :=
            (fwdDiff_succ_inner b' g n).symm
          have hgshift : fwdDiff (b' + 1) (fun x => g (x + 1)) n = fwdDiff (b' + 1) g n := by
            rw [fwdDiff_shift_comm]
            have hz := hg n (by omega)
            change fwdDiff (b' + 1) g (n + 1) - fwdDiff (b' + 1) g n = 0 at hz
            omega
          rw [hf1, hg1, hgshift]
          have hpascal : binom ((a' + 1) + b' + 1) (a' + 1) =
                         binom ((a' + 1) + b') a' + binom ((a' + 1) + b') (a' + 1) := rfl
          rw [hpascal, Int.natCast_add, Int.add_mul, Int.add_mul]

-- ============================================================================
-- Section 4: Explicit Rankin Stage & Complete Multi-Stage AP-Free Theorem
-- ============================================================================

structure RankinStage where
  m : Nat   -- degree bound `m_j = 2^{j-1}`
  d : Nat   -- number of base-`q_j` digits
  c : Nat   -- inner modulus (`1 ≤ c`)

def stageQ (st : RankinStage) : Nat := 2 ^ st.m * st.c

def stageSVec (st : RankinStage) (x : Nat) : List Nat :=
  (List.range st.d).map (fun i => digit (stageQ st) i x / st.c)

def stageNextVal (st : RankinStage) (x : Nat) : Nat :=
  sumNat st.d (fun i =>
    let v := digit (stageQ st) i x % st.c
    v * v)

/-- Multi-stage Explicit Rankin Colouring (exact match to `verify_asymptotics_exact.py`). -/
def rankinColor : List RankinStage → Nat → List (List Nat) × Nat
  | [], x => ([], x)
  | st :: rest, x =>
      let res := rankinColor rest (stageNextVal st x)
      (stageSVec st x :: res.1, res.2)

/-- Domain and parameter validity for a cascade of Rankin stages. -/
def ValidStages : Nat → List RankinStage → Nat → Prop
  | _, [], _ => True
  | m, st :: rest, N =>
      st.m = m ∧ 1 ≤ st.m ∧ 1 ≤ st.c ∧ N ≤ (stageQ st) ^ st.d ∧
      ValidStages (2 * m) rest (st.d * (st.c - 1) * (st.c - 1) + 1)

def maxDeg : Nat → List RankinStage → Nat
  | m, [] => m
  | m, _ :: rest => maxDeg (2 * m) rest

theorem maxDeg_ge (m : Nat) (stages : List RankinStage) : m ≤ maxDeg m stages := by
  induction stages generalizing m with
  | nil => exact Nat.le_refl m
  | cons _ rest ih =>
    dsimp only [maxDeg]
    have h := ih (2 * m)
    omega

private theorem stageNextVal_lt (st : RankinStage) (hc : 1 ≤ st.c) (x : Nat) :
    stageNextVal st x < st.d * (st.c - 1) * (st.c - 1) + 1 := by
  dsimp only [stageNextVal]
  have hle : sumNat st.d (fun i => (digit (stageQ st) i x % st.c) * (digit (stageQ st) i x % st.c)) ≤
             sumNat st.d (fun _ => (st.c - 1) * (st.c - 1)) := by
    apply sumNat_mono; intro i _
    have hmod : digit (stageQ st) i x % st.c < st.c := Nat.mod_lt _ (by omega)
    have hle1 : digit (stageQ st) i x % st.c ≤ st.c - 1 := by omega
    exact Nat.mul_le_mul hle1 hle1
  rw [sumNat_const] at hle
  have hassoc : st.d * ((st.c - 1) * (st.c - 1)) = st.d * (st.c - 1) * (st.c - 1) :=
    (Nat.mul_assoc _ _ _).symm
  omega

private theorem list_range_map_eq {α : Type} (n : Nat) (f g : Nat → α)
    (heq : (List.range n).map f = (List.range n).map g) :
    ∀ i, i < n → f i = g i := by
  intro i hi
  have hlen : i < ((List.range n).map f).length := by simp [hi]
  have hget := congrArg (fun L => L[i]?) heq
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some] at hget
  exact Option.some.inj hget

/-- Downward search: if `P 1` holds and `¬ P (m + 1)`, there exists `1 ≤ δ ≤ m`
    such that `P δ` holds and `¬ P (δ + 1)`. -/
private theorem exists_max_below (m : Nat) (hm : 1 ≤ m) (P : Nat → Prop)
    (h1 : P 1) (hhi : ¬ P (m + 1)) :
    ∃ δ, 1 ≤ δ ∧ δ ≤ m ∧ P δ ∧ ¬ P (δ + 1) := by
  induction m with
  | zero => omega
  | succ j ih =>
    by_cases hP : P (j + 1)
    · exact ⟨j + 1, by omega, Nat.le_refl _, hP, hhi⟩
    · cases j with
      | zero => exact absurd h1 hP
      | succ j' =>
        obtain ⟨δ, h1', hle', hPδ, hnot⟩ := ih (by omega) hP
        exact ⟨δ, h1', by omega, hPδ, hnot⟩

/-- **CORE SINGLE-STAGE THEOREM (`rankin_stage_preserves_pp`):**
    Suppose `x : Nat → Nat` is a non-constant `k`-`PP_m` (`1 ≤ m`, `2*m + 1 ≤ k`) inside
    `[0, (stageQ st)^d)` whose stage-`st` quotient vector `stageSVec st (x n)` is CONSTANT
    for all `n < k`. Then `y n := stageNextVal st (x n)` is a **non-constant `k`-`PP_{2m}`**
    satisfying `y n < st.d * (st.c - 1)^2 + 1`! -/
theorem rankin_stage_preserves_pp (st : RankinStage) (k : Nat)
    (hm : 1 ≤ st.m) (hc : 1 ≤ st.c) (hk : 2 * st.m + 1 ≤ k)
    (x : Nat → Nat)
    (hbound : ∀ n, n < k → x n < (stageQ st) ^ st.d)
    (hpp : ∀ n, n + (st.m + 1) < k → fwdDiff (st.m + 1) (fun u => (x u : Int)) n = 0)
    (hnonconst : ∃ n, n < k ∧ x n ≠ x 0)
    (hsame : ∀ n, n < k → stageSVec st (x n) = stageSVec st (x 0)) :
    (∀ n, n < k → stageNextVal st (x n) < st.d * (st.c - 1) * (st.c - 1) + 1) ∧
    (∀ n, n + (2 * st.m + 1) < k →
      fwdDiff (2 * st.m + 1) (fun u => (stageNextVal st (x u) : Int)) n = 0) ∧
    (∃ n, n < k ∧ stageNextVal st (x n) ≠ stageNextVal st (x 0)) := by
  have hpow2 : 2 ≤ 2 ^ st.m := by
    have : 2 ^ 1 ≤ 2 ^ st.m := Nat.pow_le_pow_right (by omega) hm
    simpa using this
  have hq2 : 2 ≤ stageQ st := by
    dsimp only [stageQ]
    calc 2 = 2 * 1 := (Nat.mul_one 2).symm
      _ ≤ 2 ^ st.m * st.c := Nat.mul_le_mul hpow2 hc
  let s0 : Nat → Nat := fun i => digit (stageQ st) i (x 0) / st.c
  let v : Nat → Nat → Nat := fun i n => digit (stageQ st) i (x n) % st.c
  have hs_eq : ∀ n, n < k → ∀ i, i < st.d → digit (stageQ st) i (x n) / st.c = s0 i := by
    intro n hn i hi
    exact list_range_map_eq st.d _ _ (hsame n hn) i hi
  have hdig_split : ∀ n, n < k → ∀ i, i < st.d →
      (digit (stageQ st) i (x n) : Int) = (st.c : Int) * (s0 i : Int) + (v i n : Int) := by
    intro n hn i hi
    have hdiv := Nat.div_add_mod (digit (stageQ st) i (x n)) st.c
    rw [hs_eq n hn i hi] at hdiv
    dsimp only [v]
    omega
  -- Step 1: Carry-free digitwise `PP_m`!
  have hv_pp : ∀ i, i < st.d → ∀ n, n + (st.m + 1) < k →
      fwdDiff (st.m + 1) (fun u => (v i u : Int)) n = 0 := by
    intro i hi n hn
    -- Expand `x u = ∑_{j < d} digit_j(x u) * q^j` on `[n, n + m + 1]`
    have hsum_zero : sumInt st.d (fun j =>
        fwdDiff (st.m + 1) (fun u => (v j u : Int)) n * ((stageQ st : Int) ^ j)) = 0 := by
      have hcongr_x : fwdDiff (st.m + 1) (fun u => (x u : Int)) n =
                      fwdDiff (st.m + 1) (fun u =>
                        sumInt st.d (fun j =>
                          ((st.c : Int) * (s0 j : Int) + (v j u : Int)) * ((stageQ st : Int) ^ j))) n := by
        apply fwdDiff_congr; intro u hu
        have hlt := hbound (n + u) (by omega)
        have hrec := base_q_reconstruct (stageQ st) st.d (x (n + u)) (by omega) hlt
        rw [← hrec, sumNat_coe_int]
        apply sumInt_congr; intro j hj
        rw [Int.natCast_mul, Int.natCast_pow, hdig_split (n + u) (by omega) j hj]
      have h0 := hpp n hn
      rw [hcongr_x, fwdDiff_sumInt] at h0
      rw [← h0]
      apply sumInt_congr; intro j _
      rw [fwdDiff_mul_const_right, fwdDiff_add, fwdDiff_const (st.m + 1) _ n (by omega), Int.zero_add]
    have huniq := signed_base_q_unique (stageQ st) st.d hq2
      (fun j => fwdDiff (st.m + 1) (fun u => (v j u : Int)) n)
      (fun j _ => by
        dsimp only [stageQ]
        exact fwdDiff_bound_lt st.m st.c hc (v j) n (fun u _ => Nat.mod_lt _ (by omega)))
      hsum_zero
    exact huniq i hi
  refine ⟨fun n _ => stageNextVal_lt st hc (x n), ?_, ?_⟩
  · -- Step 2: Degree doubling (`PP_m → PP_{2m}`) via Discrete Leibniz!
    intro n hn
    have hsum_coe : (fun u => (stageNextVal st (x u) : Int)) =
                    (fun u => sumInt st.d (fun i => (v i u : Int) * (v i u : Int))) := by
      funext u
      dsimp only [stageNextVal, v]
      rw [sumNat_coe_int]
      apply sumInt_congr; intro i _
      exact Int.natCast_mul _ _
    rw [hsum_coe, fwdDiff_sumInt]
    apply sumInt_zero_all; intro i hi
    have hord : 2 * st.m + 1 = st.m + st.m + 1 := by omega
    rw [hord]
    exact fwdDiff_mul_vanish (st.m + st.m) st.m st.m k
      (fun u => (v i u : Int)) (fun u => (v i u : Int)) rfl
      (hv_pp i hi) (hv_pp i hi) n (by omega)
  · -- Step 3: Non-constancy preservation via Exact Discrete Leibniz Top-Order Formula!
    -- First find `i0 < d` and `n0 < k` with `v i0 n0 ≠ v i0 0`
    have hv_nonconst : ∃ i0, i0 < st.d ∧ ∃ n0, n0 < k ∧ v i0 n0 ≠ v i0 0 := by
      obtain ⟨n0, hn0, hne⟩ := hnonconst
      apply Classical.byContradiction
      intro hall
      have hsame_v : ∀ i, i < st.d → v i n0 = v i 0 := by
        intro i hi
        apply Classical.byContradiction
        intro hvne
        exact hall ⟨i, hi, n0, hn0, hvne⟩
      have hrec0 := base_q_reconstruct (stageQ st) st.d (x 0) (by omega) (hbound 0 (by omega))
      have hrecn := base_q_reconstruct (stageQ st) st.d (x n0) (by omega) (hbound n0 hn0)
      have heq : x n0 = x 0 := by
        rw [← hrecn, ← hrec0]
        apply sumNat_congr; intro i hi
        have h1 := hdig_split n0 hn0 i hi
        have h2 := hdig_split 0 (by omega) i hi
        have h3 := hsame_v i hi
        have hd_eq : digit (stageQ st) i (x n0) = digit (stageQ st) i (x 0) := by omega
        rw [hd_eq]
      exact hne heq
    -- Define `P δ := ∃ i < d, ∃ n, n + δ < k ∧ fwdDiff δ (v i) n ≠ 0`
    let P : Nat → Prop := fun δ =>
      ∃ i, i < st.d ∧ ∃ n, n + δ < k ∧ fwdDiff δ (fun u => (v i u : Int)) n ≠ 0
    have hP1 : P 1 := by
      obtain ⟨i0, hi0, n0, hn0, hvne⟩ := hv_nonconst
      apply Classical.byContradiction
      intro hno1
      have hzero1 : ∀ n, n + 1 < k → fwdDiff 1 (fun u => (v i0 u : Int)) n = 0 := by
        intro n hn
        apply Classical.byContradiction
        intro hne
        exact hno1 ⟨i0, hi0, n, hn, hne⟩
      have hconst := fwdDiff_const_of_succ_zero 0 k (fun u => (v i0 u : Int)) hzero1 n0 (by omega)
      simp only [fwdDiff] at hconst
      omega
    have hnotPm : ¬ P (st.m + 1) := by
      intro ⟨i, hi, n, hn, hne⟩
      exact hne (hv_pp i hi n hn)
    obtain ⟨δ, hδ1, hδm, ⟨i0, hi0, n0, hn0, hne0⟩, hnotδ1⟩ :=
      exists_max_below st.m hm P hP1 hnotPm
    have hzero_next : ∀ i, i < st.d → ∀ n, n + (δ + 1) < k →
        fwdDiff (δ + 1) (fun u => (v i u : Int)) n = 0 := by
      intro i hi n hn
      apply Classical.byContradiction
      intro hne
      exact hnotδ1 ⟨i, hi, n, hn, hne⟩
    -- Evaluate `fwdDiff (2 * δ) y 0 > 0`!
    have htop_eval : ∀ i, i < st.d →
        fwdDiff (δ + δ) (fun u => (v i u : Int) * (v i u : Int)) 0 =
        (binom (δ + δ) δ : Int) * fwdDiff δ (fun u => (v i u : Int)) 0 *
        fwdDiff δ (fun u => (v i u : Int)) 0 := by
      intro i hi
      exact fwdDiff_mul_top (δ + δ) δ δ k (fun u => (v i u : Int)) (fun u => (v i u : Int))
        rfl (hzero_next i hi) (hzero_next i hi) 0 (by omega)
    have hpos_sum : 0 < fwdDiff (δ + δ) (fun u => (stageNextVal st (x u) : Int)) 0 := by
      have hsum_coe : (fun u => (stageNextVal st (x u) : Int)) =
                      (fun u => sumInt st.d (fun i => (v i u : Int) * (v i u : Int))) := by
        funext u; dsimp only [stageNextVal, v]; rw [sumNat_coe_int]
        apply sumInt_congr; intro i _; exact Int.natCast_mul _ _
      rw [hsum_coe, fwdDiff_sumInt]
      have hbn_pos : (0 : Int) < (binom (δ + δ) δ : Int) := by
        have := binom_pos (δ + δ) δ (by omega); omega
      apply sumInt_pos_of_mem st.d _ _ i0 hi0
      · -- Strict positivity at `i0`
        rw [htop_eval i0 hi0]
        have hc_eq := fwdDiff_const_of_succ_zero δ k (fun u => (v i0 u : Int))
          (hzero_next i0 hi0) n0 hn0
        have hc_ne : fwdDiff δ (fun u => (v i0 u : Int)) 0 ≠ 0 := by rw [← hc_eq]; exact hne0
        have hsq_pos : 0 < fwdDiff δ (fun u => (v i0 u : Int)) 0 *
                           fwdDiff δ (fun u => (v i0 u : Int)) 0 := by
          by_cases hgt : 0 < fwdDiff δ (fun u => (v i0 u : Int)) 0
          · exact Int.mul_pos hgt hgt
          · have hlt : fwdDiff δ (fun u => (v i0 u : Int)) 0 < 0 := by omega
            have hneg : 0 < -fwdDiff δ (fun u => (v i0 u : Int)) 0 := by omega
            have h1 := Int.mul_pos hneg hneg
            rw [Int.neg_mul_neg] at h1
            exact h1
        rw [Int.mul_assoc]
        exact Int.mul_pos hbn_pos hsq_pos
      · -- Non-negativity for every `i < d`
        intro i hi
        rw [htop_eval i hi, Int.mul_assoc]
        have hsq_nn : 0 ≤ fwdDiff δ (fun u => (v i u : Int)) 0 *
                          fwdDiff δ (fun u => (v i u : Int)) 0 := by
          by_cases hge : 0 ≤ fwdDiff δ (fun u => (v i u : Int)) 0
          · exact Int.mul_nonneg hge hge
          · have hneg : 0 ≤ -fwdDiff δ (fun u => (v i u : Int)) 0 := by omega
            have h1 := Int.mul_nonneg hneg hneg
            rw [Int.neg_mul_neg] at h1
            exact h1
        exact Int.mul_nonneg (by omega) hsq_nn
    -- Therefore `stageNextVal st (x •)` cannot be constant on `[0, k)`!
    apply Classical.byContradiction
    intro hconst_y
    have hall_eq : ∀ n, n < k → (stageNextVal st (x n) : Int) = (stageNextVal st (x 0) : Int) := by
      intro n hn
      have hnat : stageNextVal st (x n) = stageNextVal st (x 0) := by
        apply Classical.byContradiction
        intro hne; exact hconst_y ⟨n, hn, hne⟩
      rw [hnat]
    have hzero_y : fwdDiff (δ + δ) (fun u => (stageNextVal st (x u) : Int)) 0 = 0 := by
      have hcongr : fwdDiff (δ + δ) (fun u => (stageNextVal st (x u) : Int)) 0 =
                    fwdDiff (δ + δ) (fun _ => (stageNextVal st (x 0) : Int)) 0 :=
        fwdDiff_congr (δ + δ) _ _ 0 (fun u hu => hall_eq (0 + u) (by omega))
      rw [hcongr, fwdDiff_const (δ + δ) _ 0 (by omega)]
    omega

/-- Multi-stage induction: no non-constant `k`-`PP_m` in `[0, N)` is monochromatic
    under `rankinColor stages` whenever `k ≥ maxDeg m stages + 1`. -/
theorem rankin_cascade_pp_free : ∀ (stages : List RankinStage) (m N k : Nat),
    ValidStages m stages N →
    maxDeg m stages + 1 ≤ k →
    ∀ (x : Nat → Nat),
      (∀ n, n < k → x n < N) →
      (∀ n, n + (m + 1) < k → fwdDiff (m + 1) (fun u => (x u : Int)) n = 0) →
      (∃ n, n < k ∧ x n ≠ x 0) →
      ∃ n, n < k ∧ rankinColor stages (x n) ≠ rankinColor stages (x 0)
  | [], m, N, k, _, _, x, _, _, ⟨n0, hn0, hne⟩ =>
      ⟨n0, hn0, fun heq => hne (congrArg Prod.snd heq)⟩
  | st :: rest, m, N, k, ⟨hstm, hm1, hc1, hNle, hrest⟩, hk, x, hx_lt, hpp, hnonconst => by
      subst hstm
      apply Classical.byContradiction
      intro hmono
      have hcol_eq : ∀ n, n < k → rankinColor (st :: rest) (x n) = rankinColor (st :: rest) (x 0) := by
        intro n hn
        apply Classical.byContradiction
        intro hne; exact hmono ⟨n, hn, hne⟩
      have hs_same : ∀ n, n < k → stageSVec st (x n) = stageSVec st (x 0) := by
        intro n hn
        have h1 := congrArg Prod.fst (hcol_eq n hn)
        simp only [rankinColor] at h1
        exact List.cons.inj h1 |>.1
      have hrest_same : ∀ n, n < k →
          rankinColor rest (stageNextVal st (x n)) = rankinColor rest (stageNextVal st (x 0)) := by
        intro n hn
        have h1 := congrArg Prod.fst (hcol_eq n hn)
        have h2 := congrArg Prod.snd (hcol_eq n hn)
        simp only [rankinColor] at h1 h2
        exact Prod.ext (List.cons.inj h1 |>.2) h2
      have h2m_le : 2 * st.m ≤ maxDeg (2 * st.m) rest := maxDeg_ge (2 * st.m) rest
      have hstage := rankin_stage_preserves_pp st k hm1 hc1 (by dsimp only [maxDeg] at hk; omega)
        x (fun n hn => Nat.lt_of_lt_of_le (hx_lt n hn) hNle) hpp hnonconst hs_same
      obtain ⟨n1, hn1, hne1⟩ := rankin_cascade_pp_free rest (2 * st.m)
        (st.d * (st.c - 1) * (st.c - 1) + 1) k hrest hk
        (fun n => stageNextVal st (x n)) hstage.1 hstage.2.1 hstage.2.2
      exact hne1 (hrest_same n1 hn1)

/-- **THEOREM 4A (End-to-End Explicit Rankin `k_0`-AP-Free Colouring):**
    For EVERY valid `s`-stage cascade `stages` starting at `m = 1` with `k_0 = maxDeg 1 stages + 1`
    (= `2^{s-1} + 1` for `s - 1` stages), NO nontrivial `k_0`-term arithmetic progression
    `a, a + step, ..., a + (k_0 - 1) * step` inside `[0, N_1)` (`1 ≤ step`) is monochromatic
    under `rankinColor stages`! -/
theorem rankin_coloring_ap_free (stages : List RankinStage) (N1 : Nat)
    (hvalid : ValidStages 1 stages N1)
    (a step : Nat) (hstep : 1 ≤ step)
    (hfit : a + maxDeg 1 stages * step < N1) :
    ∃ n, n < maxDeg 1 stages + 1 ∧
      rankinColor stages (a + n * step) ≠ rankinColor stages a := by
  let k0 := maxDeg 1 stages + 1
  have h1 : 1 ≤ maxDeg 1 stages := maxDeg_ge 1 stages
  have hret := rankin_cascade_pp_free stages 1 N1 k0 hvalid (Nat.le_refl k0)
    (fun n => a + n * step)
    (fun n hn => by
      have hmul : n * step ≤ maxDeg 1 stages * step := Nat.mul_le_mul_right step (by omega)
      omega)
    (fun n _ => by
      simp only [fwdDiff]
      have h1 : ((a + (n + 1 + 1) * step : Nat) : Int) = (a : Int) + ((n : Int) + 2) * (step : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
        have h : ((n : Int) + 1 + 1) = (n : Int) + 2 := by omega
        rw [h]
      have h2 : ((a + (n + 1) * step : Nat) : Int) = (a : Int) + ((n : Int) + 1) * (step : Int) := by
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
      have h3 : ((a + n * step : Nat) : Int) = (a : Int) + (n : Int) * (step : Int) := by
        rw [Int.natCast_add, Int.natCast_mul]
      rw [h1, h2, h3]
      have ha : ((n : Int) + 2) * (step : Int) = (n : Int) * (step : Int) + 2 * (step : Int) :=
        Int.add_mul _ _ _
      have hb : ((n : Int) + 1) * (step : Int) = (n : Int) * (step : Int) + 1 * (step : Int) :=
        Int.add_mul _ _ _
      omega)
    ⟨1, by omega, by simp; omega⟩
  obtain ⟨n, hn, hne⟩ := hret
  exact ⟨n, hn, by simpa using hne⟩


end HJBounds.AsymptoticHJ.ExplicitRankin
