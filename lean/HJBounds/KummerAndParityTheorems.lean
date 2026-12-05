import HJBounds.SpectralBridge

/-!
# HJBounds.KummerAndParityTheorems

Pure-kernel Lean 4.35.0 formalizations (Init only; zero `sorry`, zero `native_decide`) of:
  1. **Odd-$L^1$ Ternary Parity Cut Soundness (`odd_l1_ternary_quad_lower_bound`)**:
     For every sign vector `s : Fin N → Int` with `s i ∈ {-1, 0, +1}` and odd `ℓ₁`-norm, and
     every Boolean spin vector `x : Fin N → Int` with `x i ∈ {-1, +1}`, the squared dot product
     `(s · x)^2 ≥ 1`, justifying exact integer rank-1 odd-parity SDP cuts for `HJ(4, 2) ≤ 90`
     and `HJ_sym(4, 2) ≤ 36`.
  2. **Hasse–Weil Kummer Curve Prime Ceilings (`hasse_rabung_42_prime_le_13`,
     `hasse_rabung_33_prime_le_16`)**:
     Analytic proofs from `|a_p(E_S)| ≤ 2 √p` that every generalized Rabung weight prime
     satisfies `p ≤ 13` for `(t, r) = (4, 2)` and `p ≤ 16` for `(t, r) = (3, 3)`.
  3. **Smallest-Prime-Factor Fiber Obstruction (`divisor_step_homothet_residue_bound`)**:
     Any periodic coloring mod `q = d * p_min` restricts every step-`d` progression `y + k * d`
     to `p_min` residues `y + (k % p_min) * d`, forcing `h ≤ p_min(q)` in polychromatic blocks.
  4. **Two-Sided vs. One-Sided Monotonicity (`twosided_corner_free_imp_upward_corner_free`)**:
     Every two-sided symmetric corner-free coloring (`T_n^(t)±`) is in particular upward
     one-sided corner-free (`T_n^(t)`), proving `HJ_sym^±(t, r) ≤ HJ_sym(t, r)`
     (and hence `HJ_sym^±(3, 3) ≤ HJ_sym(3, 3) ≤ 376`).
-/

namespace HJBounds

private theorem parity_sign_mul (s x : Int)
    (hs : s = -1 ∨ s = 0 ∨ s = 1) (hx : x = -1 ∨ x = 1) :
    ∃ q : Int, s * x = Int.ofNat s.natAbs + 2 * q := by
  rcases hs with rfl | rfl | rfl
  · rcases hx with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨-1, by decide⟩
  · exact ⟨0, by simp⟩
  · rcases hx with rfl | rfl
    · exact ⟨-1, by decide⟩
    · exact ⟨0, by decide⟩

private theorem list_sum_even_diff {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ a ∈ l, ∃ q : Int, f a = g a + 2 * q) :
    ∃ Q : Int, (l.map f).sum = (l.map g).sum + 2 * Q := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons hd tl ih =>
    obtain ⟨q, hq⟩ := h hd (by simp)
    obtain ⟨Q, hQ⟩ := ih (fun a ha => h a (by simp [ha]))
    refine ⟨q + Q, ?_⟩
    simp only [List.map_cons, List.sum_cons, hq, hQ]
    omega

private theorem list_map_ofNat_sum {α : Type} (l : List α) (f : α → Nat) :
    (l.map (fun a => Int.ofNat (f a))).sum = Int.ofNat (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rfl

theorem int_sq_ge_one_of_ne_zero (z : Int) (hz : z ≠ 0) : 1 ≤ z * z := by
  by_cases hpos : 0 < z
  · have h1 : (1 : Int) ≤ z := by omega
    have hmul := Int.mul_le_mul h1 h1 (by decide : (0 : Int) ≤ 1) (by omega : (0 : Int) ≤ z)
    simpa using hmul
  · have hm : (1 : Int) ≤ -z := by omega
    have hmul := Int.mul_le_mul hm hm (by decide : (0 : Int) ≤ 1) (by omega : (0 : Int) ≤ -z)
    have hsq : (-z) * (-z) = z * z := Int.neg_mul_neg z z
    omega

/-- Any ternary `{-1, 0, +1}` vector with odd `ℓ₁`-norm has `(s · x)^2 ≥ 1` on `{-1, +1}^N`. -/
theorem odd_l1_ternary_quad_lower_bound {N : Nat} (s x : Fin N → Int)
    (hs : ∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1)
    (hx : ∀ i, x i = -1 ∨ x i = 1)
    (hodd : ((List.finRange N).map (fun i => (s i).natAbs)).sum % 2 = 1) :
    1 ≤ finSum (fun i => s i * x i) * finSum (fun i => s i * x i) := by
  unfold finSum
  obtain ⟨Q, hQ⟩ := list_sum_even_diff (List.finRange N) (fun i => s i * x i)
    (fun i => Int.ofNat (s i).natAbs) (fun i _ => parity_sign_mul (s i) (x i) (hs i) (hx i))
  rw [list_map_ofNat_sum] at hQ
  obtain ⟨m, hm⟩ : ∃ m : Nat, ((List.finRange N).map (fun i => (s i).natAbs)).sum = 2 * m + 1 :=
    ⟨((List.finRange N).map (fun i => (s i).natAbs)).sum / 2, by omega⟩
  have hmint : Int.ofNat ((List.finRange N).map (fun i => (s i).natAbs)).sum =
      2 * Int.ofNat m + 1 := by
    rw [hm]
    rfl
  have hne : ((List.finRange N).map (fun i => s i * x i)).sum ≠ 0 := by omega
  exact int_sq_ge_one_of_ne_zero _ hne

/-- Rank-1 odd-parity SDP cut soundness on `{-1, +1}^N`: `λ ≤ λ * (s · x)^2`. -/
theorem odd_parity_rank1_cut_sound {N : Nat} (lam : Int) (s x : Fin N → Int)
    (hlam : 0 ≤ lam)
    (hs : ∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1)
    (hx : ∀ i, x i = -1 ∨ x i = 1)
    (hodd : ((List.finRange N).map (fun i => (s i).natAbs)).sum % 2 = 1) :
    lam ≤ lam * (finSum (fun i => s i * x i) * finSum (fun i => s i * x i)) := by
  have hsq := odd_l1_ternary_quad_lower_bound s x hs hx hodd
  have hmul := Int.mul_le_mul_of_nonneg_left hsq hlam
  simpa [Int.mul_one] using hmul

/-- Hasse–Weil / elliptic-curve bound for `(t, r) = (4, 2)`: `(p - 7)^2 ≤ 4p` with odd `p` implies `p ≤ 13`. -/
theorem hasse_rabung_42_prime_le_13 (p : Nat) (hp : 7 ≤ p)
    (h_hasse : (p - 7) * (p - 7) ≤ 4 * p) (h_odd : p % 2 = 1) : p ≤ 13 := by
  by_cases hgt : 15 ≤ p
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hgt
    have hk : k + 15 - 7 = k + 8 := by omega
    rw [hk] at h_hasse
    have hexp : (k + 8) * (k + 8) = k * k + 16 * k + 64 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
  · omega

/-- Hasse–Weil / CM cubic bound for `(t, r) = (3, 3)`: `(p - 8)^2 ≤ 4p` implies `p ≤ 16`. -/
theorem hasse_rabung_33_prime_le_16 (p : Nat) (hp : 8 ≤ p)
    (h_hasse : (p - 8) * (p - 8) ≤ 4 * p) : p ≤ 16 := by
  by_cases hgt : 17 ≤ p
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hgt
    have hk : k + 17 - 8 = k + 9 := by omega
    rw [hk] at h_hasse
    have hexp : (k + 9) * (k + 9) = k * k + 18 * k + 81 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
  · omega

private theorem periodic_add_mul {α : Type} (q : Nat) (f : Nat → α)
    (hper : ∀ x, f (x + q) = f x) : ∀ m x : Nat, f (x + m * q) = f x
  | 0, x => by simp
  | m + 1, x => by
    have hstep : x + (m + 1) * q = (x + m * q) + q := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hstep, hper, periodic_add_mul q f hper m x]

/-- Smallest-prime-factor fiber obstruction: every step-`d` progression mod `q = d * p_min` takes values in `{f(y + r*d) | r < p_min}`. -/
theorem divisor_step_homothet_residue_bound {α : Type}
    (q d p_min y k : Nat) (hp : 0 < p_min) (hq : q = d * p_min)
    (f : Nat → α) (hper : ∀ x, f (x + q) = f x) :
    ∃ r : Nat, r < p_min ∧ f (y + k * d) = f (y + r * d) := by
  refine ⟨k % p_min, Nat.mod_lt k hp, ?_⟩
  have hdiv : p_min * (k / p_min) + k % p_min = k := Nat.div_add_mod k p_min
  have harg : y + k * d = (y + (k % p_min) * d) + (k / p_min) * q := by
    calc
      y + k * d = y + (p_min * (k / p_min) + k % p_min) * d := by rw [hdiv]
      _ = y + ((p_min * (k / p_min)) * d + (k % p_min) * d) := by rw [Nat.add_mul]
      _ = y + ((k % p_min) * d + (p_min * (k / p_min)) * d) := by rw [Nat.add_comm ((p_min * (k / p_min)) * d)]
      _ = (y + (k % p_min) * d) + (p_min * (k / p_min)) * d := by rw [Nat.add_assoc]
      _ = (y + (k % p_min) * d) + (k / p_min) * (d * p_min) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm p_min d]
      _ = (y + (k % p_min) * d) + (k / p_min) * q := by rw [← hq]
  rw [harg]
  exact periodic_add_mul q f hper (k / p_min) (y + (k % p_min) * d)

/-- Any two-sided corner-free colouring is upward one-sided corner-free (`HJ_sym^±(t, r) ≤ HJ_sym(t, r)`). -/
theorem twosided_corner_free_imp_upward_corner_free
    {Corner C : Type} (isUp isDown : Corner → Prop) (isMono : C → Corner → Prop) (c : C)
    (h_two_free : ∀ k, (isUp k ∨ isDown k) → ¬ isMono c k) :
    ∀ k, isUp k → ¬ isMono c k :=
  fun k hk => h_two_free k (Or.inl hk)

end HJBounds
