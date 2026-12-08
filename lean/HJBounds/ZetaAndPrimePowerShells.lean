import HJBounds.Basic

/-!
# HJBounds.ZetaAndPrimePowerShells

Pure-kernel Lean 4.35.0 proofs (ZERO `sorry`, ZERO `native_decide`, ZERO Mathlib) of the
structural lemmas behind the prime-power shell lift and the CRT axial wedge:

  1. `top_digit_step` -- carry-free top-digit identity
     `((y + K1 * v) % (K1 * M)) / K1 = (y / K1 + v) % M` for `y < K1 * M`.
  2. `exists_pow_mul_not_dvd` -- every `d` with `¬ M^k ∣ d` factors as `M^ν * u`, `ν < k`, `¬ M ∣ u`.
  3. `shell_reduction` -- for every `B` and every `d` with `¬ M^k ∣ d`, the top base-`M` digit of
     `B + d * (M^j * s)` (on the active shell `j = k - 1 - ν`) equals `(y0 + u * s) % M`
     for one fixed `y0 < M` and one fixed `u` with `¬ M ∣ u`, simultaneously for ALL `s`.
  4. `shell_lift_polychromatic`, `shell_lift_nonmono`, `shell_lift_punctured` -- the base
     properties (h-polychromatic / non-monochromatic / origin-punctured) on `Z_M` lift to `Z_{M^k}`
     with the multi-shell weight set `{M^j * s : j < k, s ∈ S0}` and colouring
     `z ↦ m0 ((z % M^k) / M^(k-1))`.  `M` need not be prime.
  5. `periodic_oneWeight_lower`, `shell_lift_HJLower` -- a period-`Q` one-weight colouring that is
     non-monochromatic on every homothet with step `1 ≤ d < Q` gives `HJ(t, r) ≥ Q`.
  6. `crt_wedge_arm_polychromatic`, `crt_wedge_arm_nonmono`, `coprime_split` -- CRT axial wedge:
     with `F x = (m1 (x % Q1) + m2 (x % Q2)) % h` and arm weights `W` with `W % Q1 = s`, `Q2 ∣ W`,
     every step `d` with `¬ Q1 ∣ d` keeps the arm polychromatic / non-monochromatic; for coprime
     `Q1, Q2` and `¬ Q1 * Q2 ∣ d`, one of the two arms is always active.
  7. `punctured_origin_lower` -- recolouring the single simplex vertex `Q e_0` upgrades a period-`Q`
     palette satisfying (H1) and the origin-punctured condition (H2) to `HJ(t, r) ≥ Q + 1`.

Not formalized here (hand proof + exhaustive checks in `05_Zeta_PrimePower_and_Tensor_Breakthroughs/`):
the smallest-prime-divisor obstruction `h ≤ p_min(q)` and the Jordan-totient counting identities.
-/

namespace HJBounds
namespace PrimePowerShells

/-! ## 1. Carry-free top-digit identity -/

theorem top_digit_step (M K1 y v : Nat) (hM : 0 < M) (hK : 0 < K1) :
    ((y + K1 * v) % (K1 * M)) / K1 = (y / K1 + v) % M := by
  have hdm := Nat.div_add_mod y K1
  have hlow : y % K1 < K1 := Nat.mod_lt y hK
  have hdm2 := Nat.div_add_mod (y / K1 + v) M
  have hr : (y / K1 + v) % M < M := Nat.mod_lt _ hM
  generalize ha : y / K1 = a at hdm hdm2 hr ⊢
  generalize hb : y % K1 = b at hdm hlow
  generalize hc : (a + v) / M = c at hdm2
  generalize he : (a + v) % M = e at hdm2 hr ⊢
  have hexp : y + K1 * v = (b + K1 * e) + (K1 * M) * c := by
    have h1 : K1 * (a + v) = K1 * a + K1 * v := Nat.mul_add K1 a v
    have h2 : K1 * (M * c + e) = (K1 * M) * c + K1 * e := by
      rw [Nat.mul_add, Nat.mul_assoc]
    have h3 : K1 * (a + v) = K1 * (M * c + e) := by rw [hdm2]
    omega
  have hle : K1 * (e + 1) ≤ K1 * M := Nat.mul_le_mul_left K1 hr
  rw [Nat.mul_add, Nat.mul_one] at hle
  have hlt : b + K1 * e < K1 * M := by omega
  rw [hexp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ hK,
    Nat.div_eq_of_lt hlow, Nat.zero_add]

/-! ## 2. `M`-adic valuation splitting -/

theorem exists_pow_mul_not_dvd (M : Nat) :
    ∀ (k d : Nat), ¬ M ^ k ∣ d → ∃ nu, nu < k ∧ ∃ u, d = M ^ nu * u ∧ ¬ M ∣ u
  | 0, d, hd => absurd (by simp) hd
  | k + 1, d, hd => by
    by_cases hdiv : M ∣ d
    · rcases hdiv with ⟨d', rfl⟩
      have hd' : ¬ M ^ k ∣ d' := by
        rintro ⟨e, he⟩
        apply hd
        refine ⟨e, ?_⟩
        rw [he, Nat.pow_succ, Nat.mul_comm (M ^ k) M, Nat.mul_assoc]
      obtain ⟨nu, hnu, u, hu, hnd⟩ := exists_pow_mul_not_dvd M k d' hd'
      refine ⟨nu + 1, by omega, u, ?_, hnd⟩
      rw [hu, Nat.pow_succ, Nat.mul_comm (M ^ nu) M, Nat.mul_assoc]
    · exact ⟨0, by omega, d, by simp, hdiv⟩

/-! ## 3. Shell reduction -/

theorem pow_pred_mul (M k : Nat) (hk : 1 ≤ k) : M ^ k = M ^ (k - 1) * M := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact Nat.pow_succ M j

/-- The top base-`M` digit of a residue modulo `M^k`. -/
def topDigit (M k B : Nat) : Nat := (B / M ^ (k - 1)) % M

theorem topDigit_lt (M k B : Nat) (hM : 2 ≤ M) : topDigit M k B < M := by
  unfold topDigit
  exact Nat.mod_lt _ (by omega)

theorem shell_reduction (M k : Nat) (hM : 2 ≤ M) (hk : 1 ≤ k) (B d : Nat) (hd : ¬ M ^ k ∣ d) :
    ∃ j, j < k ∧ ∃ u, ¬ M ∣ u ∧ ∀ s : Nat,
      ((B + d * (M ^ j * s)) % M ^ k) / M ^ (k - 1) = (topDigit M k B + u * s) % M := by
  obtain ⟨nu, hnu, u, hdu, hndu⟩ := exists_pow_mul_not_dvd M k d hd
  refine ⟨k - 1 - nu, by omega, u, hndu, fun s => ?_⟩
  have hK : 0 < M ^ (k - 1) := Nat.pow_pos (by omega)
  have hpk : M ^ k = M ^ (k - 1) * M := pow_pred_mul M k hk
  have hshift : d * (M ^ (k - 1 - nu) * s) = M ^ (k - 1) * (u * s) := by
    have hexp : M ^ (k - 1) = M ^ nu * M ^ (k - 1 - nu) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hdu, hexp]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  rw [hshift, hpk, top_digit_step M (M ^ (k - 1)) B (u * s) (by omega) hK]
  unfold topDigit
  exact (Nat.mod_add_mod _ _ _).symm

/-! ## 4. Lifting polychromatic / non-monochromatic / punctured blocks -/

/-- The lifted colouring on `Z_{M^k}`. -/
def liftColour {h : Nat} (M k : Nat) (m0 : Nat → Fin h) (z : Nat) : Fin h :=
  m0 ((z % M ^ k) / M ^ (k - 1))

theorem shell_lift_polychromatic {h t0 : Nat} (M k : Nat) (hM : 2 ≤ M) (hk : 1 ≤ k)
    (S0 : Fin t0 → Nat) (m0 : Nat → Fin h)
    (hbase : ∀ y0, y0 < M → ∀ u, ¬ M ∣ u → ∀ c : Fin h, ∃ a : Fin t0, m0 ((y0 + u * S0 a) % M) = c) :
    ∀ B d, ¬ M ^ k ∣ d → ∀ c : Fin h, ∃ j, j < k ∧ ∃ a : Fin t0,
      liftColour M k m0 (B + d * (M ^ j * S0 a)) = c := by
  intro B d hd c
  obtain ⟨j, hj, u, hu, hred⟩ := shell_reduction M k hM hk B d hd
  obtain ⟨a, ha⟩ := hbase (topDigit M k B) (topDigit_lt M k B hM) u hu c
  exact ⟨j, hj, a, by unfold liftColour; rw [hred]; exact ha⟩

theorem shell_lift_nonmono {r t0 : Nat} (M k : Nat) (hM : 2 ≤ M) (hk : 1 ≤ k)
    (S0 : Fin t0 → Nat) (m0 : Nat → Fin r)
    (hbase : ∀ y0, y0 < M → ∀ u, ¬ M ∣ u → ∃ a1 a2 : Fin t0,
      m0 ((y0 + u * S0 a1) % M) ≠ m0 ((y0 + u * S0 a2) % M)) :
    ∀ B d, ¬ M ^ k ∣ d → ∃ j, j < k ∧ ∃ a1 a2 : Fin t0,
      liftColour M k m0 (B + d * (M ^ j * S0 a1)) ≠ liftColour M k m0 (B + d * (M ^ j * S0 a2)) := by
  intro B d hd
  obtain ⟨j, hj, u, hu, hred⟩ := shell_reduction M k hM hk B d hd
  obtain ⟨a1, a2, hne⟩ := hbase (topDigit M k B) (topDigit_lt M k B hM) u hu
  exact ⟨j, hj, a1, a2, by unfold liftColour; rw [hred, hred]; exact hne⟩

theorem topDigit_zero (M k : Nat) : topDigit M k 0 = 0 := by
  unfold topDigit; simp

/-- Origin-punctured condition (needed for `HJ ≥ Q + 1`): the base condition at `y0 = 0` restricted
    to NONZERO weights lifts to the multi-shell weights. -/
theorem shell_lift_punctured {r t0 : Nat} (M k : Nat) (hM : 2 ≤ M) (hk : 1 ≤ k)
    (S0 : Fin t0 → Nat) (m0 : Nat → Fin r)
    (hbase : ∀ u, ¬ M ∣ u → ∃ a1 a2 : Fin t0, S0 a1 ≠ 0 ∧ S0 a2 ≠ 0 ∧
      m0 ((u * S0 a1) % M) ≠ m0 ((u * S0 a2) % M)) :
    ∀ d, ¬ M ^ k ∣ d → ∃ j, j < k ∧ ∃ a1 a2 : Fin t0, M ^ j * S0 a1 ≠ 0 ∧ M ^ j * S0 a2 ≠ 0 ∧
      liftColour M k m0 (d * (M ^ j * S0 a1)) ≠ liftColour M k m0 (d * (M ^ j * S0 a2)) := by
  intro d hd
  obtain ⟨j, hj, u, hu, hred⟩ := shell_reduction M k hM hk 0 d hd
  obtain ⟨a1, a2, h1, h2, hne⟩ := hbase u hu
  have hpj : 0 < M ^ j := Nat.pow_pos (by omega)
  refine ⟨j, hj, a1, a2, ?_, ?_, ?_⟩
  · intro h0; rcases Nat.mul_eq_zero.mp h0 with h | h <;> omega
  · intro h0; rcases Nat.mul_eq_zero.mp h0 with h | h <;> omega
  · unfold liftColour
    have e1 := hred (S0 a1)
    have e2 := hred (S0 a2)
    rw [Nat.zero_add, topDigit_zero, Nat.zero_add] at e1 e2
    rw [e1, e2]; exact hne

/-! ## 5. From periodic one-weight colourings to `HJ` lower bounds -/

theorem periodic_oneWeight_lower {t r Q : Nat} (hQ : 0 < Q) (ω : Fin t → Nat) (m : Nat → Fin r)
    (hnm : ∀ B d, 1 ≤ d → d < Q → ∃ a1 a2 : Fin t, m ((B + d * ω a1) % Q) ≠ m ((B + d * ω a2) % Q)) :
    HJLower t r (Q - 1) := by
  apply oneWeight_lift ω (fun x => m (x % Q))
  intro k base hk hsum ⟨col, hcol⟩
  have hkQ : k < Q := by omega
  obtain ⟨a1, a2, hne⟩ := hnm _ k hk hkQ
  exact hne ((hcol a1).trans (hcol a2).symm)

theorem not_dvd_of_pos_lt (Q d : Nat) (hd : 1 ≤ d) (hdQ : d < Q) : ¬ Q ∣ d := by
  intro hdiv
  have := Nat.le_of_dvd (by omega) hdiv
  omega

/-- **Shell-lift lower bound**: a non-monochromatic base block on `Z_M` with weights `S0`
    yields `HJ(t, r) ≥ M^k` for any weight vector `ω` covering all shell weights `M^j * S0 a`. -/
theorem shell_lift_HJLower {t r t0 : Nat} (M k : Nat) (hM : 2 ≤ M) (hk : 1 ≤ k)
    (S0 : Fin t0 → Nat) (m0 : Nat → Fin r) (ω : Fin t → Nat)
    (hbase : ∀ y0, y0 < M → ∀ u, ¬ M ∣ u → ∃ a1 a2 : Fin t0,
      m0 ((y0 + u * S0 a1) % M) ≠ m0 ((y0 + u * S0 a2) % M))
    (hcover : ∀ j, j < k → ∀ a : Fin t0, ∃ i : Fin t, ω i = M ^ j * S0 a) :
    HJLower t r (M ^ k - 1) := by
  have hpos : 0 < M ^ k := Nat.pow_pos (by omega)
  apply periodic_oneWeight_lower hpos ω (liftColour M k m0)
  intro B d hd hdQ
  obtain ⟨j, hj, a1, a2, hne⟩ :=
    shell_lift_nonmono M k hM hk S0 m0 hbase B d (not_dvd_of_pos_lt _ d hd hdQ)
  obtain ⟨i1, hi1⟩ := hcover j hj a1
  obtain ⟨i2, hi2⟩ := hcover j hj a2
  refine ⟨i1, i2, ?_⟩
  unfold liftColour at hne ⊢
  rw [Nat.mod_mod, Nat.mod_mod, hi1, hi2]
  exact hne

/-! ## 6. CRT axial wedge -/

/-- Wedge colouring `F x = (m1 (x % Q1) + m2 (x % Q2)) % h`. -/
def wedgeColour {h : Nat} (hh : 0 < h) (Q1 Q2 : Nat) (m1 m2 : Nat → Fin h) (x : Nat) : Fin h :=
  ⟨((m1 (x % Q1)).1 + (m2 (x % Q2)).1) % h, Nat.mod_lt _ hh⟩

theorem arm_mod_Q2 (Q2 B d W : Nat) (hW : Q2 ∣ W) : (B + d * W) % Q2 = B % Q2 := by
  rcases hW with ⟨w, rfl⟩
  rw [Nat.mul_left_comm, Nat.add_mul_mod_self_left]

theorem arm_mod_Q1 (Q1 B d W s : Nat) (hW : W % Q1 = s) :
    (B + d * W) % Q1 = (B % Q1 + d * s) % Q1 := by
  have hs : s % Q1 = s := by rw [← hW, Nat.mod_mod]
  have h3 : (d * W) % Q1 = (d * s) % Q1 := by
    rw [Nat.mul_mod d W, hW, Nat.mul_mod d s, hs]
  rw [Nat.mod_add_mod, ← Nat.add_mod_mod B (d * W), h3, Nat.add_mod_mod]

theorem shift_mod_cancel (c x h : Nat) (hc : c < h) (hx : x < h) :
    ((c + h - x) % h + x) % h = c := by
  rw [Nat.mod_add_mod]
  have : c + h - x + x = c + h := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc]

theorem crt_wedge_arm_polychromatic {h t1 : Nat} (hh : 0 < h) (Q1 Q2 : Nat) (hQ1 : 0 < Q1)
    (m1 m2 : Nat → Fin h) (S1 W1 : Fin t1 → Nat)
    (hW1 : ∀ a, W1 a % Q1 = S1 a) (hW2 : ∀ a, Q2 ∣ W1 a)
    (hbase : ∀ y, y < Q1 → ∀ d, ¬ Q1 ∣ d → ∀ c : Fin h, ∃ a : Fin t1, m1 ((y + d * S1 a) % Q1) = c) :
    ∀ B d, ¬ Q1 ∣ d → ∀ c : Fin h, ∃ a : Fin t1, wedgeColour hh Q1 Q2 m1 m2 (B + d * W1 a) = c := by
  intro B d hd c
  let x := (m2 (B % Q2)).1
  have hx : x < h := (m2 (B % Q2)).2
  let c' : Fin h := ⟨(c.1 + h - x) % h, Nat.mod_lt _ hh⟩
  obtain ⟨a, ha⟩ := hbase (B % Q1) (Nat.mod_lt _ hQ1) d hd c'
  refine ⟨a, Fin.ext ?_⟩
  unfold wedgeColour
  simp only
  rw [arm_mod_Q2 Q2 B d (W1 a) (hW2 a), arm_mod_Q1 Q1 B d (W1 a) (S1 a) (hW1 a), ha]
  exact shift_mod_cancel c.1 x h c.2 hx

theorem add_mod_inj (x y z r : Nat) (hx : x < r) (hy : y < r) (heq : (x + z) % r = (y + z) % r) :
    x = y := by
  have hr : 0 < r := by omega
  have e1 : (x + z) % r = (x + z % r) % r := (Nat.add_mod_mod x z r).symm
  have e2 : (y + z) % r = (y + z % r) % r := (Nat.add_mod_mod y z r).symm
  rw [e1, e2] at heq
  have hw : z % r < r := Nat.mod_lt _ hr
  generalize z % r = w at heq hw
  have reduce : ∀ v, v < r → (v + w) % r = if v + w < r then v + w else v + w - r := by
    intro v hv
    by_cases hlt : v + w < r
    · simp only [hlt, ↓reduceIte]; exact Nat.mod_eq_of_lt hlt
    · simp only [hlt, ↓reduceIte]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [reduce x hx, reduce y hy] at heq
  split at heq <;> split at heq <;> omega

theorem crt_wedge_arm_nonmono {r t1 : Nat} (hr : 0 < r) (Q1 Q2 : Nat) (hQ1 : 0 < Q1)
    (m1 m2 : Nat → Fin r) (S1 W1 : Fin t1 → Nat)
    (hW1 : ∀ a, W1 a % Q1 = S1 a) (hW2 : ∀ a, Q2 ∣ W1 a)
    (hbase : ∀ y, y < Q1 → ∀ d, ¬ Q1 ∣ d → ∃ a1 a2 : Fin t1,
      m1 ((y + d * S1 a1) % Q1) ≠ m1 ((y + d * S1 a2) % Q1)) :
    ∀ B d, ¬ Q1 ∣ d → ∃ a1 a2 : Fin t1,
      wedgeColour hr Q1 Q2 m1 m2 (B + d * W1 a1) ≠ wedgeColour hr Q1 Q2 m1 m2 (B + d * W1 a2) := by
  intro B d hd
  obtain ⟨a1, a2, hne⟩ := hbase (B % Q1) (Nat.mod_lt _ hQ1) d hd
  refine ⟨a1, a2, fun heq => hne ?_⟩
  have hv := congrArg Fin.val heq
  unfold wedgeColour at hv
  simp only at hv
  rw [arm_mod_Q2 Q2 B d (W1 a1) (hW2 a1), arm_mod_Q1 Q1 B d (W1 a1) (S1 a1) (hW1 a1),
    arm_mod_Q2 Q2 B d (W1 a2) (hW2 a2), arm_mod_Q1 Q1 B d (W1 a2) (S1 a2) (hW1 a2)] at hv
  exact Fin.ext (add_mod_inj _ _ _ r (m1 _).2 (m1 _).2 hv)

/-- For coprime moduli, any step not divisible by `Q1 * Q2` activates at least one arm. -/
theorem coprime_split (Q1 Q2 d : Nat) (hcop : Nat.gcd Q1 Q2 = 1) (hd : ¬ Q1 * Q2 ∣ d) :
    ¬ Q1 ∣ d ∨ ¬ Q2 ∣ d := by
  by_cases h1 : Q1 ∣ d
  · right
    intro h2
    apply hd
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h1 h2
  · left; exact h1

/-! ## 7. Origin-punctured recolouring: `HJ(t, r) ≥ Q + 1` -/

private theorem le_sum_of_mem {α : Type} (g : α → Nat) :
    ∀ (xs : List α) (x : α), x ∈ xs → g x ≤ (xs.map g).sum
  | [], _, hx => nomatch hx
  | hd :: tl, x, hx => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hm
    · omega
    · have := le_sum_of_mem g tl x hm; omega

private theorem pair_le_sum {α : Type} (g : α → Nat) :
    ∀ (xs : List α) (i a : α), xs.Nodup → i ∈ xs → a ∈ xs → a ≠ i → g i + g a ≤ (xs.map g).sum
  | [], _, _, _, hi, _, _ => nomatch hi
  | hd :: tl, i, a, hnd, hi, ha, hne => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with rfl | hi'
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact absurd rfl hne
      · have := le_sum_of_mem g tl a ha'; omega
    · rcases List.mem_cons.mp ha with rfl | ha'
      · have := le_sum_of_mem g tl i hi'; omega
      · have := pair_le_sum g tl i a hnd.2 hi' ha' hne; omega

private theorem weighted_sum_zero {t : Nat} (ω base : Fin t → Nat) :
    ∀ (xs : List (Fin t)), (∀ a ∈ xs, base a = 0) → (xs.map (fun a => ω a * base a)).sum = 0
  | [], _ => rfl
  | hd :: tl, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [h hd (by simp), Nat.mul_zero, weighted_sum_zero ω base tl (fun a ha => h a (by simp [ha]))]

private theorem weighted_sum_point {t : Nat} (ω base : Fin t → Nat) (i : Fin t) :
    ∀ (xs : List (Fin t)), xs.Nodup → i ∈ xs → (∀ a ∈ xs, a ≠ i → base a = 0) →
      (xs.map (fun a => ω a * base a)).sum = ω i * base i
  | [], _, hi, _ => nomatch hi
  | hd :: tl, hnd, hi, h => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with rfl | hi'
    · rw [weighted_sum_zero ω base tl (fun a ha => h a (by simp [ha])
        (fun he => hnd.1 (he ▸ ha))), Nat.add_zero]
    · have hhd : hd ≠ i := fun he => hnd.1 (he ▸ hi')
      rw [h hd (by simp) hhd, Nat.mul_zero, Nat.zero_add,
        weighted_sum_point ω base i tl hnd.2 hi' (fun a ha hne => h a (by simp [ha]) hne)]

private theorem sum_add_ite {t : Nat} (g : Fin t → Nat) (x : Fin t) (c : Nat) :
    ∀ (xs : List (Fin t)), xs.Nodup →
      (xs.map (fun a => g a + if x = a then c else 0)).sum = (xs.map g).sum + (if x ∈ xs then c else 0)
  | [], _ => by simp
  | hd :: tl, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, sum_add_ite g x c tl hnd.2]
    by_cases h : x = hd
    · subst h
      have hn : ¬ x ∈ tl := hnd.1
      simp only [ite_true, List.mem_cons, true_or, hn, ite_false]
      omega
    · by_cases hm : x ∈ tl
      · simp only [h, ite_false, List.mem_cons, hm, or_true, ite_true]; omega
      · simp only [h, ite_false, List.mem_cons, hm, or_false]; omega

private theorem level_eval {t : Nat} (ω base : Fin t → Nat) (k : Nat) (x : Fin t) :
    ((List.finRange t).map (fun a => ω a * (base a + if x = a then k else 0))).sum =
      ((List.finRange t).map (fun a => ω a * base a)).sum + k * ω x := by
  have hfun : (fun a => ω a * (base a + if x = a then k else 0)) =
      (fun a => ω a * base a + if x = a then k * ω x else 0) := by
    funext a
    by_cases h : x = a
    · subst h; simp only [ite_true, Nat.mul_add, Nat.mul_comm (ω x) k]
    · simp only [h, ite_false, Nat.add_zero]
  rw [hfun, sum_add_ite (fun a => ω a * base a) x (k * ω x) (List.finRange t) (List.nodup_finRange t)]
  simp [List.mem_finRange]

/-- **Origin-punctured recolouring.** Let `Q ≥ 1`, `ω 0 = 0`, and let `m` be a period-`Q` palette
    such that (H1) every homothet `B + d ω` with `1 ≤ d < Q` is non-monochromatic, and (H2) for
    `B = 0` the NONZERO letters alone already carry two colours.  Recolouring only the simplex vertex
    `Q e_0` by any colour `rc ≠ m 0` gives a corner-free colouring of `T_Q^(t)`; hence `HJ(t, r) ≥ Q + 1`. -/
theorem punctured_origin_lower {t r Q : Nat} (ht : 2 ≤ t) (hQ : 1 ≤ Q) (ω : Fin t → Nat)
    (hω0 : ω ⟨0, by omega⟩ = 0) (m : Nat → Fin r) (rc : Fin r) (hrc : rc ≠ m 0)
    (H1 : ∀ B d, 1 ≤ d → d < Q → ∃ a1 a2 : Fin t, m ((B + d * ω a1) % Q) ≠ m ((B + d * ω a2) % Q))
    (H2 : ∀ d, 1 ≤ d → d < Q → ∃ a1 a2 : Fin t, a1.1 ≠ 0 ∧ a2.1 ≠ 0 ∧
      m ((d * ω a1) % Q) ≠ m ((d * ω a2) % Q)) :
    HJLower t r Q := by
  let z : Fin t := ⟨0, by omega⟩
  let f : (Fin t → Nat) → Fin r := fun v =>
    if v z = Q then rc else m (((List.finRange t).map (fun a => ω a * v a)).sum % Q)
  apply simplex_lift f
  intro k base hk hsum ⟨col, hcol⟩
  let B := ((List.finRange t).map (fun a => ω a * base a)).sum
  have hlev : ∀ x : Fin t, ((List.finRange t).map
      (fun a => ω a * (base a + if x = a then k else 0))).sum = B + k * ω x :=
    fun x => level_eval ω base k x
  have hbz : base z ≤ Q - k := by
    have := le_sum_of_mem base (List.finRange t) z (List.mem_finRange z); omega
  have hgen : ∀ x : Fin t, (base z + if x = z then k else 0) ≠ Q →
      f (fun a => base a + if x = a then k else 0) = m ((B + k * ω x) % Q) := by
    intro x hx
    show (if (base z + if x = z then k else 0) = Q then rc else _) = _
    rw [ite_eq_right hx, hlev x]
  by_cases hkQ : k = Q
  · -- diagonal corner: base = 0
    have hall : ∀ a ∈ List.finRange t, base a = 0 := by
      intro a ha; have := le_sum_of_mem base (List.finRange t) a ha; omega
    have hB : B = 0 := weighted_sum_zero ω base (List.finRange t) hall
    let one : Fin t := ⟨1, by omega⟩
    have hz : f (fun a => base a + if z = a then k else 0) = rc := by
      show (if (base z + if z = z then k else 0) = Q then rc else _) = rc
      rw [ite_eq_left (by simp [hall z (List.mem_finRange z), hkQ])]
    have hone_ne : one ≠ z := by intro h; have := congrArg Fin.val h; simp [one, z] at this
    have h1 : f (fun a => base a + if one = a then k else 0) = m 0 := by
      rw [hgen one (by simp [hone_ne, hall z (List.mem_finRange z)]; omega), hB, Nat.zero_add, hkQ,
        Nat.mul_mod_right]
    exact hrc ((hz.symm.trans (hcol z)).trans ((hcol one).symm.trans h1))
  · by_cases hz : base z = Q - k
    · -- the shifted corner at the recoloured vertex: only nonzero letters matter
      have hothers : ∀ a ∈ List.finRange t, a ≠ z → base a = 0 := by
        intro a ha hne
        have := pair_le_sum base (List.finRange t) z a (List.nodup_finRange t)
          (List.mem_finRange z) ha hne
        omega
      have hB : B = 0 := by
        show ((List.finRange t).map (fun a => ω a * base a)).sum = 0
        rw [weighted_sum_point ω base z (List.finRange t) (List.nodup_finRange t)
          (List.mem_finRange z) hothers]
        show ω ⟨0, _⟩ * base z = 0
        rw [hω0, Nat.zero_mul]
      obtain ⟨a1, a2, h1, h2, hne⟩ := H2 k hk (by omega)
      have ne1 : a1 ≠ z := by intro h; apply h1; rw [h]
      have ne2 : a2 ≠ z := by intro h; apply h2; rw [h]
      have e1 := hgen a1 (by simp [ne1]; omega)
      have e2 := hgen a2 (by simp [ne2]; omega)
      rw [hB, Nat.zero_add] at e1 e2
      exact hne (e1.symm.trans ((hcol a1).trans ((hcol a2).symm.trans e2)))
    · -- generic corner: no point is the recoloured vertex
      obtain ⟨a1, a2, hne⟩ := H1 B k hk (by omega)
      have hv : ∀ x : Fin t, (base z + if x = z then k else 0) ≠ Q := by
        intro x
        by_cases hx : x = z
        · simp only [hx, ite_true]; omega
        · simp only [hx, ite_false]; omega
      exact hne ((hgen a1 (hv a1)).symm.trans ((hcol a1).trans ((hcol a2).symm.trans (hgen a2 (hv a2)))))

end PrimePowerShells
end HJBounds
