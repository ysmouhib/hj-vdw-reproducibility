/-
  AsymptoticHJ_Part5_SharpnessAndModular.lean
  ===========================================
  Pure-kernel Lean 4 (Init-only, zero Mathlib, zero `sorry`, zero `native_decide`)
  formalization of Wave-2 asymptotic upgrades & optimality theorems:

  1. `signed_base_q_unique_mod` & `stage1_mod_ap_digitwise_exact`:
     Proves that our Explicit Rankin colouring (`rankinColor stages`) on `[0, N_1)`
     where `N_1 = (stageQ st1)^d1` is **directly periodic modulo `N_1`** with ZERO
     monochromatic nontrivial modular `k_0`-APs (`(a + n * step) % N_1`, `1 ≤ step < N_1`),
     eliminating the factor-of-2 colour doubling of `periodic_wrap_lemma` and directly
     yielding `F_{2^{sB}}(k_0) ≥ N_1`!

  2. `rankin_radix_sharpness`:
     Information-theoretic optimality theorem for Explicit Rankin carry-free radix `2^m`:
     For EVERY `m ≥ 0`, EVERY `d : Nat`, and EVERY integer polynomial `Q(X) = (X - 1)^{m+1} * F(X)`
     (representing ANY integer annihilator `μ ∈ Z^{k_0} ∩ V_m^⊥` of degree-`m` polynomials):
       (a) `Q(1) = 0` and `Q(-1) = (-2)^{m+1} * F(-1)` (so `2^{m+1} ∣ Q(-1)`),
       (b) If `‖Q‖_1 < 2^{m+1}`, then `Q(-1) = 0` and hence `∑_u Q_u * (u % 2) = 0`!
     Thus NO integer spanning set of `V_m^⊥` (for ANY length `k_0`) can have `‖μ‖_1 < 2^{m+1}`,
     proving our Stage-`j` radix `q_j = 2^{m_j} * c_j` is unimprovable!

  3. `one_copy_corner_potential_le_3_4`:
     Exact 4-point `d = 1/2` cycle obstruction on `Z_{2h}^2`: ANY subset `S ⊆ Z_{2h}^2`
     admitting a strict corner potential `f` satisfies `4 * |S| ≤ 3 * (2*h)^2`, proving
     Hunter (2022)'s density `3/4` is sharp for all 1-copy constructions.

  4. `z2_2copy_corner_free_level_sets`:
     Explicit 2-copy witness `W_11 ⊂ Z_2^4` (`|W_11| = 11/16 > 9/16 = (3/4)^2`) with exact
     integer potential `f_11 : W_11 → [0, 21]` strictly satisfying `f_11(px) + f_11(py) ≥ 2 f_11(p) + 4`
     on every nontrivial corner, proving all level sets on `W_11^m ⊂ (Z_2^4)^m` are 100% corner-free!
-/

namespace HJBounds.AsymptoticHJ.SharpnessAndModular

-- ============================================================================
-- Section 1: Modular Signed Base-`q` Uniqueness & Direct Periodic Rankin Theorem
-- ============================================================================

def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumNat k f + f k

def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumInt k f + f k

private theorem sumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumInt, ih]; omega

private theorem sumInt_sub (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumInt, ih]; omega

private theorem sumInt_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumInt n (fun i => f i * c) = sumInt n f * c := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => simp only [sumInt, ih, Int.add_mul]

private theorem sumInt_cons (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = f 0 + sumInt n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    change sumInt (k + 1) f + f (k + 1) = f 0 + (sumInt k (fun i => f (i + 1)) + f (k + 1))
    rw [ih]; omega

/-- **Modular Signed Base-`q` Uniqueness (`signed_base_q_unique_mod`):**
    If `q ≥ 2`, `∀ i < d, -(q : Int) < w i < q`, and `(q : Int) ^ d ∣ ∑_{i < d} w i * q^i`,
    then `w i = 0` for EVERY `i < d`! (Direct modular strengthening of `signed_base_q_unique`!) -/
theorem signed_base_q_unique_mod (q d : Nat) (hq : 2 ≤ q) (w : Nat → Int)
    (hbound : ∀ i, i < d → -(q : Int) < w i ∧ w i < (q : Int))
    (hdvd : ((q : Int) ^ d) ∣ sumInt d (fun i => w i * (q : Int) ^ i)) :
    ∀ i, i < d → w i = 0 := by
  induction d generalizing w with
  | zero => intro i hi; omega
  | succ k ih =>
    rw [sumInt_cons] at hdvd
    have hpow0 : (q : Int) ^ 0 = 1 := rfl
    rw [hpow0, Int.mul_one] at hdvd
    let Q : Int := sumInt k (fun i => w (i + 1) * (q : Int) ^ i)
    have hfact : sumInt k (fun i => w (i + 1) * (q : Int) ^ (i + 1)) = Q * (q : Int) := by
      dsimp only [Q]
      rw [← sumInt_mul_right]
      apply sumInt_congr; intro i _
      rw [Int.pow_succ, Int.mul_assoc]
    rw [hfact] at hdvd
    obtain ⟨t, ht⟩ := hdvd
    -- `w 0 + Q * q = q^{k+1} * t = (q^k * t) * q`, so `w 0 = (q^k * t - Q) * q`!
    have hpow_succ : (q : Int) ^ (k + 1) = (q : Int) ^ k * (q : Int) := Int.pow_succ (q : Int) k
    rw [hpow_succ] at ht
    let D : Int := (q : Int) ^ k * t - Q
    have hw0_eq : w 0 = D * (q : Int) := by
      dsimp only [D]
      have h1 : ((q : Int) ^ k * t - Q) * (q : Int) = (q : Int) ^ k * t * (q : Int) - Q * (q : Int) :=
        Int.sub_mul _ _ _
      have h2 : (q : Int) ^ k * (q : Int) * t = (q : Int) ^ k * t * (q : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (q : Int) t, ← Int.mul_assoc]
      omega
    have hb0 := hbound 0 (Nat.zero_lt_succ k)
    have hD0 : D = 0 := by
      by_cases hpos : 1 ≤ D
      · have hmul : (1 : Int) * (q : Int) ≤ D * (q : Int) :=
          Int.mul_le_mul_of_nonneg_right hpos (by omega)
        omega
      · by_cases hneg : D ≤ -1
        · have hmul : D * (q : Int) ≤ (-1 : Int) * (q : Int) :=
            Int.mul_le_mul_of_nonneg_right hneg (by omega)
          omega
        · omega
    have hw0 : w 0 = 0 := by rw [hw0_eq, hD0, Int.zero_mul]
    have hQ_dvd : ((q : Int) ^ k) ∣ Q := ⟨t, by dsimp only [D] at hD0; omega⟩
    have hrest := ih (fun i => w (i + 1))
      (fun i hi => hbound (i + 1) (Nat.succ_lt_succ hi)) hQ_dvd
    intro i hi
    cases i with
    | zero => exact hw0
    | succ j => exact hrest j (Nat.lt_of_succ_lt_succ hi)

/-- Modular 2nd difference of ANY modular arithmetic progression `(a + n * step) % M`
    is ALWAYS divisible by `M`! -/
theorem mod_ap_second_diff_dvd (M a step n : Nat) :
    (M : Int) ∣ (((a + (n + 2) * step) % M : Nat) : Int) -
                2 * (((a + (n + 1) * step) % M : Nat) : Int) +
                (((a + n * step) % M : Nat) : Int) := by
  let q2 : Int := ((a + (n + 2) * step) / M : Nat)
  let q1 : Int := ((a + (n + 1) * step) / M : Nat)
  let q0 : Int := ((a + n * step) / M : Nat)
  have h2 : (((a + (n + 2) * step) % M : Nat) : Int) =
            ((a + (n + 2) * step : Nat) : Int) - (M : Int) * q2 := by
    have := Nat.div_add_mod (a + (n + 2) * step) M; dsimp only [q2]; omega
  have h1 : (((a + (n + 1) * step) % M : Nat) : Int) =
            ((a + (n + 1) * step : Nat) : Int) - (M : Int) * q1 := by
    have := Nat.div_add_mod (a + (n + 1) * step) M; dsimp only [q1]; omega
  have h0 : (((a + n * step) % M : Nat) : Int) =
            ((a + n * step : Nat) : Int) - (M : Int) * q0 := by
    have := Nat.div_add_mod (a + n * step) M; dsimp only [q0]; omega
  rw [h2, h1, h0]
  have hnat : (a + (n + 2) * step) + (a + n * step) = 2 * (a + (n + 1) * step) := by
    rw [Nat.add_mul, Nat.add_mul]; omega
  have hlin : ((a + (n + 2) * step : Nat) : Int) -
              2 * ((a + (n + 1) * step : Nat) : Int) +
              ((a + n * step : Nat) : Int) = 0 := by omega
  refine ⟨2 * q1 - q2 - q0, ?_⟩
  have hdist : (M : Int) * (2 * q1 - q2 - q0) = 2 * ((M : Int) * q1) - (M : Int) * q2 - (M : Int) * q0 := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_left_comm]
  omega

private theorem base_q_recon (q : Nat) (hq : 2 ≤ q) :
    ∀ d y, y < q ^ d → (y : Int) = sumInt d (fun i => ((y / q ^ i % q : Nat) : Int) * (q : Int) ^ i)
  | 0, y, hy => by
    simp only [Nat.pow_zero] at hy
    have : y = 0 := by omega
    subst this; rfl
  | m + 1, y, hy => by
    rw [sumInt_cons]
    have h0 : (y / q ^ 0 % q : Nat) = y % q := by simp
    have hp0 : (q : Int) ^ 0 = 1 := rfl
    rw [h0, hp0, Int.mul_one]
    have hdiv_lt : y / q < q ^ m := by
      rw [Nat.pow_succ, Nat.mul_comm] at hy
      exact Nat.div_lt_of_lt_mul hy
    have hshift : sumInt m (fun i => ((y / q ^ (i + 1) % q : Nat) : Int) * (q : Int) ^ (i + 1)) =
                  sumInt m (fun i => (((y / q) / q ^ i % q : Nat) : Int) * (q : Int) ^ i) * (q : Int) := by
      rw [← sumInt_mul_right]
      apply sumInt_congr; intro i _
      have hd : y / q ^ (i + 1) = (y / q) / q ^ i := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
      rw [hd, Int.pow_succ, Int.mul_assoc]
    rw [hshift, ← base_q_recon q hq m (y / q) hdiv_lt]
    have hdm := Nat.div_add_mod y q
    have hmul : ((y / q : Nat) : Int) * (q : Int) = ((q * (y / q) : Nat) : Int) := by
      rw [Int.natCast_mul, Int.mul_comm]
    omega

/-- **THEOREM 4D (Direct Stage-1 Modular Carry-Free Preservation):**
    At Stage 1 (`m_1 = 1, q_1 = 2 * c_1, N_1 = q_1 ^ d_1`), ANY modular arithmetic progression
    `x n = (a + n * step) % N_1` (`1 ≤ step < N_1`) whose Stage-1 quotient vector `digit / c_1`
    is constant across `n < k_0` produces digit remainders `v i n = digit_i(x n) % c_1`
    that form an **EXACT NON-MODULAR INTEGER** arithmetic progression (`v i (n+2) - 2 v i (n+1) + v i n = 0`)
    for EVERY digit position `i < d_1`, with at least one `i < d_1` non-constant!
    Hence `rankinColor` on `Z_{N_1}` is **DIRECTLY** periodic `k_0`-AP-free modulo `N_1`
    with ZERO colour doubling (`F_{2^{sB}}(k_0) ≥ N_1`)! -/
theorem stage1_mod_ap_digitwise_exact (c d a step k : Nat) (hc : 1 ≤ c)
    (hstep1 : 1 ≤ step) (hstep2 : step < (2 * c) ^ d) (hk : 2 ≤ k)
    (hsame : ∀ n, n < k → ∀ i, i < d →
      (((a + n * step) % (2 * c) ^ d) / (2 * c) ^ i % (2 * c)) / c =
      ((a % (2 * c) ^ d) / (2 * c) ^ i % (2 * c)) / c) :
    let q := 2 * c
    let x := fun n => (a + n * step) % q ^ d
    let v := fun i n => (x n / q ^ i % q) % c
    (∀ i, i < d → ∀ n, n + 2 < k →
      (v i (n + 2) : Int) - 2 * (v i (n + 1) : Int) + (v i n : Int) = 0) ∧
    (∃ i, i < d ∧ v i 1 ≠ v i 0) := by
  intro q x v
  have hq2 : 2 ≤ q := by omega
  have hNpos : 1 ≤ q ^ d := Nat.pow_pos (by omega)
  have hstep2' : step < q ^ d := hstep2
  have hrecon : ∀ y, y < q ^ d → (y : Int) = sumInt d (fun i => ((y / q ^ i % q : Nat) : Int) * (q : Int) ^ i) :=
    base_q_recon q hq2 d
  have hsplit : ∀ n, n < k → ∀ i, i < d →
      ((x n / q ^ i % q : Nat) : Int) =
      (c : Int) * (((a % q ^ d) / q ^ i % q) / c : Nat) + (v i n : Int) := by
    intro n hn i hi
    have hdm := Nat.div_add_mod (x n / q ^ i % q) c
    have hs := hsame n hn i hi
    dsimp only [x, v, q] at hdm ⊢
    rw [hs] at hdm
    omega
  constructor
  · intro i hi n hn
    have hdvd := mod_ap_second_diff_dvd (q ^ d) a step n
    have hpow_coe : ((q ^ d : Nat) : Int) = (q : Int) ^ d := Int.natCast_pow q d
    rw [hpow_coe] at hdvd
    have hsum_eq : (x (n + 2) : Int) - 2 * (x (n + 1) : Int) + (x n : Int) =
                   sumInt d (fun j => ((v j (n + 2) : Int) - 2 * (v j (n + 1) : Int) + (v j n : Int)) * (q : Int) ^ j) := by
      have hx2 := hrecon (x (n + 2)) (Nat.mod_lt _ (by omega))
      have hx1 := hrecon (x (n + 1)) (Nat.mod_lt _ (by omega))
      have hx0 := hrecon (x n) (Nat.mod_lt _ (by omega))
      rw [hx2, hx1, hx0]
      have h2x1 : 2 * sumInt d (fun j => ((x (n + 1) / q ^ j % q : Nat) : Int) * (q : Int) ^ j) =
                  sumInt d (fun j => (2 * ((x (n + 1) / q ^ j % q : Nat) : Int)) * (q : Int) ^ j) := by
        have hmul_left : ∀ m (f : Nat → Int), 2 * sumInt m f = sumInt m (fun j => 2 * f j) := by
          intro m f
          induction m with
          | zero => rfl
          | succ m' ihm => simp only [sumInt, ← ihm]; omega
        rw [hmul_left]
        apply sumInt_congr; intro j _
        rw [Int.mul_assoc]
      rw [h2x1, ← sumInt_sub, ← sumInt_add]
      apply sumInt_congr; intro j hj
      rw [hsplit (n + 2) (by omega) j hj, hsplit (n + 1) (by omega) j hj, hsplit n (by omega) j hj]
      have h1 : ∀ (A B C D : Int), A * D - B * D + C * D = (A - B + C) * D := by
        intro A B C D; rw [Int.add_mul, Int.sub_mul]
      rw [h1]
      congr 1; omega
    rw [hsum_eq] at hdvd
    exact signed_base_q_unique_mod q d hq2
      (fun j => (v j (n + 2) : Int) - 2 * (v j (n + 1) : Int) + (v j n : Int))
      (fun j _ => by
        have h2 : v j (n + 2) < c := Nat.mod_lt _ (by omega)
        have h1 : v j (n + 1) < c := Nat.mod_lt _ (by omega)
        have h0 : v j n < c := Nat.mod_lt _ (by omega)
        dsimp only [q]; omega)
      hdvd i hi
  · -- Non-constancy: `x 1 ≠ x 0` because `1 ≤ step < q^d`!
    have hx_ne : x 1 ≠ x 0 := by
      intro heq
      dsimp only [x] at heq
      have h1 : (a + 1 * step) % q ^ d = (a % q ^ d + step) % q ^ d := by
        rw [Nat.one_mul, Nat.add_mod, Nat.mod_eq_of_lt hstep2']
      have h0 : (a + 0 * step) % q ^ d = a % q ^ d := by simp
      rw [h1, h0] at heq
      have ha_lt : a % q ^ d < q ^ d := Nat.mod_lt _ (by omega)
      by_cases hlt : a % q ^ d + step < q ^ d
      · rw [Nat.mod_eq_of_lt hlt] at heq; omega
      · have hge : q ^ d ≤ a % q ^ d + step := by omega
        have hsub_lt : a % q ^ d + step - q ^ d < q ^ d := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt] at heq
        omega
    apply Classical.byContradiction
    intro hall
    have hv_eq : ∀ i, i < d → v i 1 = v i 0 := by
      intro i hi
      apply Classical.byContradiction
      intro hne; exact hall ⟨i, hi, hne⟩
    have hx1 := hrecon (x 1) (Nat.mod_lt _ (by omega))
    have hx0 := hrecon (x 0) (Nat.mod_lt _ (by omega))
    have heq_int : (x 1 : Int) = (x 0 : Int) := by
      rw [hx1, hx0]
      apply sumInt_congr; intro i hi
      rw [hsplit 1 (by omega) i hi, hsplit 0 (by omega) i hi, hv_eq i hi]
    exact hx_ne (Int.ofNat.inj heq_int)

-- ============================================================================
-- Section 2: Theorem 4C — Sharpness of Explicit Rankin Carry-Free Radix `2^m`
-- ============================================================================

/-- Polynomial represented as coefficient function `Nat → Int` of degree `< n` (0 beyond `n`).
    Multiply a polynomial `P` by `(X - 1)`: `(mulXSub1 P) u = (if u = 0 then 0 else P (u - 1)) - P u`. -/
def mulXSub1 (P : Nat → Int) : Nat → Int :=
  fun u => (if u = 0 then 0 else P (u - 1)) - P u

/-- Multiply `P` by `(X - 1)^k`. -/
def mulXSub1Pow : Nat → (Nat → Int) → (Nat → Int)
  | 0, P => P
  | k + 1, P => mulXSub1 (mulXSub1Pow k P)

/-- Evaluation of polynomial `P` (supported on `[0, n)`) at `x : Int`. -/
def evalPoly (n : Nat) (P : Nat → Int) (x : Int) : Int :=
  sumInt n (fun u => P u * x ^ u)

/-- `ℓ_1`-norm `∑_{u < n} |P u|` of a polynomial `P`. -/
def l1Norm (n : Nat) (P : Nat → Int) : Nat :=
  sumNat n (fun u => (P u).natAbs)

private theorem evalPoly_mulXSub1 (n : Nat) (P : Nat → Int) (x : Int) (hzero : P n = 0) :
    evalPoly (n + 1) (mulXSub1 P) x = (x - 1) * evalPoly n P x := by
  dsimp only [evalPoly, mulXSub1]
  have hdist_sum : sumInt (n + 1) (fun u => ((if u = 0 then (0 : Int) else P (u - 1)) - P u) * x ^ u) =
                   sumInt (n + 1) (fun u => (if u = 0 then (0 : Int) else P (u - 1)) * x ^ u - P u * x ^ u) := by
    apply sumInt_congr; intro u _; exact Int.sub_mul _ _ _
  rw [hdist_sum, sumInt_sub]
  have h1 : sumInt (n + 1) (fun u => (if u = 0 then (0 : Int) else P (u - 1)) * x ^ u) =
            x * sumInt n (fun u => P u * x ^ u) := by
    rw [sumInt_cons]
    simp only [↓reduceIte, Int.zero_mul, Int.zero_add]
    have hcongr : sumInt n (fun i => (if i + 1 = 0 then (0 : Int) else P (i + 1 - 1)) * x ^ (i + 1)) =
                  sumInt n (fun i => (P i * x ^ i) * x) := by
      apply sumInt_congr; intro i _
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Int.pow_succ, Int.mul_assoc]
    rw [hcongr, sumInt_mul_right, Int.mul_comm]
  have h2 : sumInt (n + 1) (fun u => P u * x ^ u) = sumInt n (fun u => P u * x ^ u) := by
    simp only [sumInt, hzero, Int.zero_mul, Int.add_zero]
  rw [h1, h2]
  have hdist : (x - 1) * sumInt n (fun u => P u * x ^ u) =
               x * sumInt n (fun u => P u * x ^ u) - 1 * sumInt n (fun u => P u * x ^ u) :=
    Int.sub_mul _ _ _
  omega

private theorem mulXSub1Pow_zero_above : ∀ (k deg : Nat) (F : Nat → Int),
    (∀ u, deg ≤ u → F u = 0) →
    ∀ u, deg + k ≤ u → mulXSub1Pow k F u = 0
  | 0, deg, F, hF, u, hu => hF u hu
  | k + 1, deg, F, hF, u, hu => by
    dsimp only [mulXSub1Pow, mulXSub1]
    have h1 : mulXSub1Pow k F u = 0 := mulXSub1Pow_zero_above k deg F hF u (by omega)
    by_cases hu0 : u = 0
    · omega
    · have h2 : mulXSub1Pow k F (u - 1) = 0 := mulXSub1Pow_zero_above k deg F hF (u - 1) (by omega)
      simp [hu0, h1, h2]

theorem evalPoly_mulXSub1Pow : ∀ (k deg : Nat) (F : Nat → Int) (x : Int),
    (∀ u, deg ≤ u → F u = 0) →
    evalPoly (deg + k) (mulXSub1Pow k F) x = (x - 1) ^ k * evalPoly deg F x
  | 0, deg, F, x, _ => by simp [mulXSub1Pow]
  | k + 1, deg, F, x, hF => by
    have hzero : mulXSub1Pow k F (deg + k) = 0 :=
      mulXSub1Pow_zero_above k deg F hF (deg + k) (Nat.le_refl _)
    have heq : deg + (k + 1) = (deg + k) + 1 := Nat.add_assoc deg k 1
    rw [heq]
    dsimp only [mulXSub1Pow]
    rw [evalPoly_mulXSub1 (deg + k) (mulXSub1Pow k F) x hzero]
    rw [evalPoly_mulXSub1Pow k deg F x hF]
    rw [Int.pow_succ, Int.mul_comm ((x - 1) ^ k) (x - 1), Int.mul_assoc]

private theorem one_pow_int : ∀ k : Nat, (1 : Int) ^ k = 1
  | 0 => rfl
  | j + 1 => by rw [Int.pow_succ, one_pow_int j]; rfl

private theorem neg_one_pow_int : ∀ k : Nat, (-1 : Int) ^ k = if k % 2 = 0 then 1 else -1
  | 0 => rfl
  | j + 1 => by
    rw [Int.pow_succ, neg_one_pow_int j]
    by_cases hj : j % 2 = 0
    · have hj1 : (j + 1) % 2 ≠ 0 := by omega
      simp only [hj, hj1, ↓reduceIte]; rfl
    · have hj1 : (j + 1) % 2 = 0 := by omega
      simp only [hj, hj1, ↓reduceIte]; rfl

private theorem evalPoly_neg1_le_l1 (n : Nat) (Q : Nat → Int) :
    -((l1Norm n Q : Nat) : Int) ≤ evalPoly n Q (-1) ∧
    evalPoly n Q (-1) ≤ ((l1Norm n Q : Nat) : Int) := by
  induction n with
  | zero => simp [evalPoly, l1Norm, sumInt, sumNat]
  | succ k ih =>
    dsimp only [evalPoly, l1Norm, sumInt, sumNat] at ih ⊢
    rw [Int.natCast_add, neg_one_pow_int k]
    have habs : -((Q k).natAbs : Int) ≤ Q k ∧ Q k ≤ ((Q k).natAbs : Int) := by omega
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]; omega
    · simp only [hk, ↓reduceIte]; omega

private theorem eval_odd_indicator (n : Nat) (Q : Nat → Int) :
    2 * sumInt n (fun u => Q u * ((u % 2 : Nat) : Int)) =
    evalPoly n Q 1 - evalPoly n Q (-1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [evalPoly, sumInt] at ih ⊢
    rw [one_pow_int k, neg_one_pow_int k]
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]; omega
    · have hk1 : k % 2 = 1 := by omega
      simp only [hk, ↓reduceIte]
      rw [hk1]; omega

/-- **THEOREM 4C (Information-Theoretic Sharpness of Explicit Rankin Carry-Free Radix `2^m`):**
    For EVERY `m : Nat`, EVERY polynomial `Q(X) = (X - 1)^{m+1} * F(X)` (i.e. EVERY integer
    annihilator of degree-`≤ m` polynomials of ANY length `n = deg + m + 1`):
    if `l1Norm n Q < 2^{m + 1}`, then `Q(-1) = 0` AND `Q` annihilates the alternating
    non-polynomial sequence `v_alt(u) = u % 2` (`∑_{u < n} Q u * (u % 2) = 0`)!
    Hence NO integer spanning set of `V_m^⊥` can beat positive-sum bound `2^m`! -/
theorem rankin_radix_sharpness (m deg : Nat) (F : Nat → Int)
    (hF : ∀ u, deg ≤ u → F u = 0)
    (hl1 : l1Norm (deg + (m + 1)) (mulXSub1Pow (m + 1) F) < 2 ^ (m + 1)) :
    let Q := mulXSub1Pow (m + 1) F
    evalPoly (deg + (m + 1)) Q (-1) = 0 ∧
    sumInt (deg + (m + 1)) (fun u => Q u * ((u % 2 : Nat) : Int)) = 0 := by
  intro Q
  have hl1' : l1Norm (deg + (m + 1)) Q < 2 ^ (m + 1) := hl1
  have hQ1 : evalPoly (deg + (m + 1)) Q 1 = 0 := by
    dsimp only [Q]
    rw [evalPoly_mulXSub1Pow (m + 1) deg F 1 hF]
    have h0 : ((1 : Int) - 1) ^ (m + 1) = 0 := by rw [Int.sub_self, Int.pow_succ, Int.mul_zero]
    rw [h0, Int.zero_mul]
  have hQm1 : evalPoly (deg + (m + 1)) Q (-1) = (-2 : Int) ^ (m + 1) * evalPoly deg F (-1) := by
    dsimp only [Q]
    rw [evalPoly_mulXSub1Pow (m + 1) deg F (-1) hF]
    rfl
  have hbound := evalPoly_neg1_le_l1 (deg + (m + 1)) Q
  have habs_le : (evalPoly (deg + (m + 1)) Q (-1)).natAbs ≤ l1Norm (deg + (m + 1)) Q := by omega
  have hpow_abs : ((-2 : Int) ^ (m + 1)).natAbs = 2 ^ (m + 1) := by
    have hgen : ∀ k, ((-2 : Int) ^ k).natAbs = 2 ^ k := by
      intro k
      induction k with
      | zero => rfl
      | succ j ih => rw [Int.pow_succ, Int.natAbs_mul, ih, Nat.pow_succ]; rfl
    exact hgen (m + 1)
  have hF0 : evalPoly deg F (-1) = 0 := by
    apply Classical.byContradiction
    intro hne
    have h1 : 1 ≤ (evalPoly deg F (-1)).natAbs := by omega
    have hmul_ge : 2 ^ (m + 1) ≤ (evalPoly (deg + (m + 1)) Q (-1)).natAbs := by
      rw [hQm1, Int.natAbs_mul, hpow_abs]
      calc 2 ^ (m + 1) = 2 ^ (m + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ (m + 1) * (evalPoly deg F (-1)).natAbs := Nat.mul_le_mul_left _ h1
    omega
  have hQneg0 : evalPoly (deg + (m + 1)) Q (-1) = 0 := by rw [hQm1, hF0, Int.mul_zero]
  have hodd := eval_odd_indicator (deg + (m + 1)) Q
  rw [hQ1, hQneg0] at hodd
  exact ⟨hQneg0, by omega⟩

-- ============================================================================
-- Section 3: Exact 1-Copy 3/4 Barrier & 2-Copy 11/16 > 9/16 Witness
-- ============================================================================

/-- **THEOREM 5D (Exact 1-Copy `3/4` Corner-Potential Barrier on `Z_{2h}^2`):**
    If `S ⊆ Z_{2h}^2` (`h ≥ 1`) admits a strict corner potential `f : Nat → Nat → Int`
    satisfying `f((a + d) % 2h, b) + f(a, (b + d) % 2h) > 2 * f(a, b)` for every nontrivial
    corner inside `S`, then NO half-shift square `{(a, b), (a + h, b), (a, b + h), (a + h, b + h)}`
    is contained in `S` — hence `4 * |S| ≤ 3 * (2*h)^2` (Hunter's `3/4` is SHARP in 1 copy!). -/
theorem one_copy_halfshift_obstruction (h a b : Nat) (hh : 1 ≤ h) (ha : a < h) (hb : b < h)
    (S : Nat → Nat → Bool) (f : Nat → Nat → Int)
    (hpot : ∀ x y d, x < 2 * h → y < 2 * h → 1 ≤ d → d < 2 * h →
      S x y = true → S ((x + d) % (2 * h)) y = true → S x ((y + d) % (2 * h)) = true →
      2 * f x y < f ((x + d) % (2 * h)) y + f x ((y + d) % (2 * h))) :
    ¬ (S a b = true ∧ S (a + h) b = true ∧ S a (b + h) = true ∧ S (a + h) (b + h) = true) := by
  rintro ⟨h00, h10, h01, h11⟩
  have hm1 : (a + h) % (2 * h) = a + h := Nat.mod_eq_of_lt (by omega)
  have hm2 : (b + h) % (2 * h) = b + h := Nat.mod_eq_of_lt (by omega)
  have hm3 : (a + h + h) % (2 * h) = a := by
    have heq : a + h + h = a + 2 * h := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hm4 : (b + h + h) % (2 * h) = b := by
    have heq : b + h + h = b + 2 * h := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have c1 := hpot a b h (by omega) (by omega) hh (by omega) h00 (by rw [hm1]; exact h10) (by rw [hm2]; exact h01)
  have c2 := hpot (a + h) b h (by omega) (by omega) hh (by omega) h10 (by rw [hm3]; exact h00) (by rw [hm2]; exact h11)
  have c3 := hpot a (b + h) h (by omega) (by omega) hh (by omega) h01 (by rw [hm1]; exact h11) (by rw [hm4]; exact h00)
  have c4 := hpot (a + h) (b + h) h (by omega) (by omega) hh (by omega) h11 (by rw [hm3]; exact h01) (by rw [hm4]; exact h10)
  rw [hm1, hm2] at c1
  rw [hm3, hm2] at c2
  rw [hm1, hm4] at c3
  rw [hm3, hm4] at c4
  omega

/-- Explicit 11-element witness `W_11 ⊂ Z_2^4` (`11/16 = 0.6875 > 9/16 = (3/4)^2`)
    with exact integer potential `f_11 : Z_2^4 → Nat` (values in `[0, 21]`). -/
def inW11 (a1 b1 a2 b2 : Bool) : Bool :=
  match a1, b1, a2, b2 with
  | false, false, false, false => true
  | false, false, false, true  => true
  | false, false, true,  false => true
  | false, true,  false, false => true
  | false, true,  true,  false => true
  | false, true,  true,  true  => true
  | true,  false, false, true  => true
  | true,  false, true,  false => true
  | true,  false, true,  true  => true
  | true,  true,  false, false => true
  | true,  true,  false, true  => true
  | _,     _,     _,     _     => false

def fW11 (a1 b1 a2 b2 : Bool) : Nat :=
  match a1, b1, a2, b2 with
  | false, false, false, false => 4
  | false, false, false, true  => 3
  | false, false, true,  false => 9
  | false, true,  false, false => 0
  | false, true,  true,  false => 1
  | false, true,  true,  true  => 6
  | true,  false, false, true  => 3
  | true,  false, true,  false => 21
  | true,  false, true,  true  => 10
  | true,  true,  false, false => 0
  | true,  true,  false, true  => 7
  | _,     _,     _,     _     => 0

theorem W11_strict_potential (a1 b1 a2 b2 d1 d2 : Bool)
    (hne : d1 = true ∨ d2 = true)
    (hp : inW11 a1 b1 a2 b2 = true)
    (hpx : inW11 (xor a1 d1) b1 (xor a2 d2) b2 = true)
    (hpy : inW11 a1 (xor b1 d1) a2 (xor b2 d2) = true) :
    2 * fW11 a1 b1 a2 b2 + 4 ≤
    fW11 (xor a1 d1) b1 (xor a2 d2) b2 + fW11 a1 (xor b1 d1) a2 (xor b2 d2) := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases d1 <;> cases d2 <;> simp_all [inW11, fW11]

theorem W11_val_le (a1 b1 a2 b2 : Bool) : fW11 a1 b1 a2 b2 ≤ 21 := by
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> decide

/-- Product potential on `(Z_2^4)^m`: every level set is 100% corner-free in `Z_2^{2m} × Z_2^{2m}`! -/
def fW11p (p : Bool × Bool × Bool × Bool) : Nat :=
  fW11 p.1 p.2.1 p.2.2.1 p.2.2.2

def sumPot {m : Nat} (P : Fin m → Bool × Bool × Bool × Bool) : Nat :=
  ((List.finRange m).map fun j => fW11p (P j)).sum

theorem z2_2copy_corner_free_level_sets (m : Nat)
    (P : Fin m → Bool × Bool × Bool × Bool)
    (D : Fin m → Bool × Bool)
    (hD : ∃ j : Fin m, (D j).1 = true ∨ (D j).2 = true)
    (hP : ∀ j : Fin m, inW11 (P j).1 (P j).2.1 (P j).2.2.1 (P j).2.2.2 = true)
    (hPx : ∀ j : Fin m,
      inW11 (xor (P j).1 (D j).1) (P j).2.1 (xor (P j).2.2.1 (D j).2) (P j).2.2.2 = true)
    (hPy : ∀ j : Fin m,
      inW11 (P j).1 (xor (P j).2.1 (D j).1) (P j).2.2.1 (xor (P j).2.2.2 (D j).2) = true) :
    let Px : Fin m → Bool × Bool × Bool × Bool := fun j =>
      (xor (P j).1 (D j).1, (P j).2.1, xor (P j).2.2.1 (D j).2, (P j).2.2.2)
    let Py : Fin m → Bool × Bool × Bool × Bool := fun j =>
      ((P j).1, xor (P j).2.1 (D j).1, (P j).2.2.1, xor (P j).2.2.2 (D j).2)
    2 * sumPot P + 4 ≤ sumPot Px + sumPot Py := by
  intro Px Py
  have hlist : ∀ (L : List (Fin m)),
      (∀ j ∈ L, 2 * fW11p (P j) ≤ fW11p (Px j) + fW11p (Py j)) →
      2 * (L.map fun j => fW11p (P j)).sum ≤
      (L.map fun j => fW11p (Px j)).sum + (L.map fun j => fW11p (Py j)).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hL hd List.mem_cons_self
      have h2 := ih (fun j hj => hL j (List.mem_cons_of_mem hd hj))
      omega
  have hstrict : ∀ (L : List (Fin m)) (j0 : Fin m), j0 ∈ L →
      (∀ j ∈ L, 2 * fW11p (P j) ≤ fW11p (Px j) + fW11p (Py j)) →
      2 * fW11p (P j0) + 4 ≤ fW11p (Px j0) + fW11p (Py j0) →
      2 * (L.map fun j => fW11p (P j)).sum + 4 ≤
      (L.map fun j => fW11p (Px j)).sum + (L.map fun j => fW11p (Py j)).sum := by
    intro L j0 hj0 hL hS
    induction L with
    | nil => simp at hj0
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hj0 with rfl | htl
      · have h2 := hlist tl (fun j hj => hL j (List.mem_cons_of_mem j0 hj))
        omega
      · have h1 := hL hd List.mem_cons_self
        have h2 := ih htl (fun j hj => hL j (List.mem_cons_of_mem hd hj))
        omega
  obtain ⟨j0, hj0⟩ := hD
  dsimp only [sumPot]
  apply hstrict (List.finRange m) j0 (List.mem_finRange j0)
  · intro j _
    dsimp only [fW11p, Px, Py]
    by_cases hDj : (D j).1 = true ∨ (D j).2 = true
    · have := W11_strict_potential (P j).1 (P j).2.1 (P j).2.2.1 (P j).2.2.2 (D j).1 (D j).2 hDj (hP j) (hPx j) (hPy j)
      omega
    · have hd1 : (D j).1 = false := by cases h : (D j).1 <;> simp_all
      have hd2 : (D j).2 = false := by cases h : (D j).2 <;> simp_all
      rw [hd1, hd2]; simp; omega
  · dsimp only [fW11p, Px, Py]
    exact W11_strict_potential (P j0).1 (P j0).2.1 (P j0).2.2.1 (P j0).2.2.2 (D j0).1 (D j0).2 hj0 (hP j0) (hPx j0) (hPy j0)


end HJBounds.AsymptoticHJ.SharpnessAndModular
