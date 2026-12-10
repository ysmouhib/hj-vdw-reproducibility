/-!
# AsymptoticHJ_Part3_TorusLift.lean

Pure-kernel Lean 4.35.0 (`Init`-only, ZERO `sorry`, ZERO `native_decide`, ZERO Mathlib) proofs of:
  1. `mixed_radix_torus_lift` — Supermultiplicativity in alphabet size `(t - 1)` with ZERO coprimality:
       `TorusCornerFree dim1 r M1 → TorusCornerFree dim2 r M2 → TorusCornerFree (dim1 + dim2) r (M1 * M2)`
  2. `color_product_torus_lift` — Supermultiplicativity in colours `r` with ZERO coprimality:
       `TorusCornerFree dim r1 M1 → TorusCornerFree dim r2 M2 → TorusCornerFree dim (r1 * r2) (M1 * M2)`
  3. `torus_to_bracket_free` — Every `TorusCornerFree dim r M` yields a symmetric `[M - 1]`-line-free
       `r`-colouring of `[dim + 1]^n` in EVERY dimension `n` (hence `κ_sym(dim + 1, r) ≥ M - 1`
       and `HJ_sym(dim + 1, r) ≥ M`).
  4. `periodic_wrap_lemma` — Any `k`-AP-free `r`-colouring of `[0, N)` yields a periodic `k`-AP-free
       `(2 * r)`-colouring of `Z_{2N}`.
  5. `oneD_ap_to_torus` & `interval_ap_to_torus` — Periodic `k`-AP-free `r`-colourings of `Z_M`
       (and interval `k`-AP-free `r`-colourings of `[0, N)`) induce `TorusCornerFree`.
-/

namespace HJBounds.AsymptoticHJ

/-! ## Core definitions -/

/-- A `(dim + 1)`-corner-free `r`-colouring of the `dim`-dimensional torus `(Z_M)^{dim}`:
    no homothetic corner `{x, x + d e_0, ..., x + d e_{dim-1}}` with `1 ≤ d < M` is monochromatic. -/
structure TorusCornerFree (dim r M : Nat) where
  hM : 1 ≤ M
  hr : 1 ≤ r
  col : (Fin dim → Nat) → Fin r
  periodic : ∀ x y : Fin dim → Nat, (∀ i, x i % M = y i % M) → col x = col y
  no_corner : ∀ (x : Fin dim → Nat) (d : Nat), 1 ≤ d → d < M →
    ∃ i : Fin dim, col (fun j => if j = i then x j + d else x j) ≠ col x

/-! ## Helper arithmetic lemmas -/

private theorem add_mod_inj (a b z r : Nat) (ha : a < r) (hb : b < r)
    (heq : (a + z) % r = (b + z) % r) : a = b := by
  have hr : 0 < r := by omega
  have e1 : (a + z) % r = (a + z % r) % r := (Nat.add_mod_mod a z r).symm
  have e2 : (b + z) % r = (b + z % r) % r := (Nat.add_mod_mod b z r).symm
  rw [e1, e2] at heq
  have hw : z % r < r := Nat.mod_lt _ hr
  generalize z % r = w at heq hw
  have red : ∀ v, v < r → (v + w) % r = if v + w < r then v + w else v + w - r := by
    intro v hv
    by_cases hlt : v + w < r
    · simp only [hlt, ↓reduceIte]; exact Nat.mod_eq_of_lt hlt
    · simp only [hlt, ↓reduceIte]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [red a ha, red b hb] at heq
  split at heq <;> split at heq <;> omega

private theorem add_comm_mod_inj (z a b r : Nat) (ha : a < r) (hb : b < r)
    (heq : (z + a) % r = (z + b) % r) : a = b := by
  rw [Nat.add_comm z a, Nat.add_comm z b] at heq
  exact add_mod_inj a b z r ha hb heq

private theorem div_mod_of_mul_mod (x M1 M2 : Nat) (h1 : 0 < M1) :
    (x % (M1 * M2)) / M1 % M2 = (x / M1) % M2 := by
  have hdm := Nat.div_add_mod x (M1 * M2)
  have h1eq : x = (x % (M1 * M2)) + M1 * (M2 * (x / (M1 * M2))) := by
    have : M1 * M2 * (x / (M1 * M2)) = M1 * (M2 * (x / (M1 * M2))) := Nat.mul_assoc _ _ _
    omega
  have hdiv : x / M1 = (x % (M1 * M2)) / M1 + M2 * (x / (M1 * M2)) := by
    conv => lhs; rw [h1eq]
    exact Nat.add_mul_div_left _ _ h1
  rw [hdiv, Nat.add_comm, Nat.mul_add_mod]

private theorem mod_of_mul_mod (x M1 M2 : Nat) :
    (x % (M1 * M2)) % M1 = x % M1 :=
  Nat.mod_mod_of_dvd x ⟨M2, rfl⟩

/-! ## Theorem 3A(1): Supermultiplicativity in `(t - 1)` (Mixed-Radix Torus Lift) -/

/-- **Bi-Supermultiplicative Mixed-Radix Torus Lift (Alphabet Axis):**
    For ANY `dim1, dim2, r, M1, M2` (with ZERO coprimality required on `M1, M2`),
    `TorusCornerFree dim1 r M1` and `TorusCornerFree dim2 r M2` combine into
    `TorusCornerFree (dim1 + dim2) r (M1 * M2)` via
      `χ(x, y) = (ψ1(x) + ψ2(⌊y / M1⌋)) mod r`. -/
def mixed_radix_torus_lift {dim1 dim2 r M1 M2 : Nat}
    (T1 : TorusCornerFree dim1 r M1) (T2 : TorusCornerFree dim2 r M2) :
    TorusCornerFree (dim1 + dim2) r (M1 * M2) where
  hM := Nat.mul_pos T1.hM T2.hM
  hr := T1.hr
  col := fun z =>
    let x1 : Fin dim1 → Nat := fun i => z ⟨i.1, by omega⟩
    let x2 : Fin dim2 → Nat := fun j => (z ⟨dim1 + j.1, by omega⟩) / M1
    ⟨((T1.col x1).1 + (T2.col x2).1) % r, Nat.mod_lt _ T1.hr⟩
  periodic := by
    intro z1 z2 hmod
    have h1 : T1.col (fun i => z1 ⟨i.1, by omega⟩) = T1.col (fun i => z2 ⟨i.1, by omega⟩) := by
      apply T1.periodic
      intro i
      have hi := hmod ⟨i.1, by omega⟩
      have e1 := mod_of_mul_mod (z1 ⟨i.1, by omega⟩) M1 M2
      have e2 := mod_of_mul_mod (z2 ⟨i.1, by omega⟩) M1 M2
      rw [← e1, ← e2, hi]
    have h2 : T2.col (fun j => (z1 ⟨dim1 + j.1, by omega⟩) / M1) =
              T2.col (fun j => (z2 ⟨dim1 + j.1, by omega⟩) / M1) := by
      apply T2.periodic
      intro j
      have hj := hmod ⟨dim1 + j.1, by omega⟩
      have e1 := div_mod_of_mul_mod (z1 ⟨dim1 + j.1, by omega⟩) M1 M2 T1.hM
      have e2 := div_mod_of_mul_mod (z2 ⟨dim1 + j.1, by omega⟩) M1 M2 T1.hM
      rw [← e1, ← e2, hj]
    exact Fin.ext (by simp only [h1, h2])
  no_corner := by
    intro z d hd1 hdM
    by_cases hdiv : M1 ∣ d
    · rcases hdiv with ⟨u, rfl⟩
      have hu1 : 1 ≤ u := by
        cases u with
        | zero => simp at hd1
        | succ _ => omega
      have hu2 : u < M2 := Nat.lt_of_mul_lt_mul_left hdM
      let x1 : Fin dim1 → Nat := fun i => z ⟨i.1, by omega⟩
      let x2 : Fin dim2 → Nat := fun j => (z ⟨dim1 + j.1, by omega⟩) / M1
      obtain ⟨j0, hj0⟩ := T2.no_corner x2 u hu1 hu2
      refine ⟨⟨dim1 + j0.1, by omega⟩, ?_⟩
      intro heq
      have hv := congrArg Fin.val heq
      simp only at hv
      have hleft : T1.col (fun i : Fin dim1 =>
          if (⟨i.1, by omega⟩ : Fin (dim1 + dim2)) = ⟨dim1 + j0.1, by omega⟩
          then z ⟨i.1, by omega⟩ + M1 * u else z ⟨i.1, by omega⟩) = T1.col x1 := by
        congr 1; funext i
        have hne : (⟨i.1, by omega⟩ : Fin (dim1 + dim2)) ≠ ⟨dim1 + j0.1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne, x1]
      have hright : T2.col (fun j : Fin dim2 =>
          (if (⟨dim1 + j.1, by omega⟩ : Fin (dim1 + dim2)) = ⟨dim1 + j0.1, by omega⟩
           then z ⟨dim1 + j.1, by omega⟩ + M1 * u else z ⟨dim1 + j.1, by omega⟩) / M1) =
          T2.col (fun j => if j = j0 then x2 j + u else x2 j) := by
        congr 1; funext j
        by_cases hj : j = j0
        · subst hj
          simp only [↓reduceIte, x2]
          exact Nat.add_mul_div_left _ _ T1.hM
        · have hne : (⟨dim1 + j.1, by omega⟩ : Fin (dim1 + dim2)) ≠ ⟨dim1 + j0.1, by omega⟩ := by
            intro h; apply hj; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
          simp only [hne, hj, ↓reduceIte, x2]
      rw [hleft, hright] at hv
      exact hj0 (Fin.ext (add_comm_mod_inj _ _ _ r (T2.col _).2 (T2.col _).2 hv))
    · have hdpos : 1 ≤ d % M1 := by
        have hne : d % M1 ≠ 0 := fun h0 => hdiv (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hdlt : d % M1 < M1 := Nat.mod_lt d T1.hM
      let x1 : Fin dim1 → Nat := fun i => z ⟨i.1, by omega⟩
      let x2 : Fin dim2 → Nat := fun j => (z ⟨dim1 + j.1, by omega⟩) / M1
      obtain ⟨i0, hi0⟩ := T1.no_corner x1 (d % M1) hdpos hdlt
      refine ⟨⟨i0.1, by omega⟩, ?_⟩
      intro heq
      have hv := congrArg Fin.val heq
      simp only at hv
      have hleft : T1.col (fun i : Fin dim1 =>
          if (⟨i.1, by omega⟩ : Fin (dim1 + dim2)) = ⟨i0.1, by omega⟩
          then z ⟨i.1, by omega⟩ + d else z ⟨i.1, by omega⟩) =
          T1.col (fun i => if i = i0 then x1 i + d % M1 else x1 i) := by
        apply T1.periodic
        intro i
        by_cases hi : i = i0
        · subst hi
          simp only [↓reduceIte, x1]
          exact (Nat.add_mod_mod _ _ _).symm
        · have hne : (⟨i.1, by omega⟩ : Fin (dim1 + dim2)) ≠ ⟨i0.1, by omega⟩ := by
            intro h; apply hi; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
          simp only [hne, hi, ↓reduceIte, x1]
      have hright : T2.col (fun j : Fin dim2 =>
          (if (⟨dim1 + j.1, by omega⟩ : Fin (dim1 + dim2)) = ⟨i0.1, by omega⟩
           then z ⟨dim1 + j.1, by omega⟩ + d else z ⟨dim1 + j.1, by omega⟩) / M1) = T2.col x2 := by
        congr 1; funext j
        have hne : (⟨dim1 + j.1, by omega⟩ : Fin (dim1 + dim2)) ≠ ⟨i0.1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne, x2]
      rw [hleft, hright] at hv
      exact hi0 (Fin.ext (add_mod_inj _ _ _ r (T1.col _).2 (T1.col _).2 hv))

/-! ## Theorem 3A(2): Supermultiplicativity in `r` (Carry-Free Base-`M1` Product Lift) -/

private theorem pair_encode_lt (a b r1 r2 : Nat) (ha : a < r1) (hb : b < r2) :
    a * r2 + b < r1 * r2 := by
  have h1 : (a + 1) * r2 ≤ r1 * r2 := Nat.mul_le_mul_right r2 ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private theorem pair_encode_inj (a1 b1 a2 b2 r2 : Nat) (hb1 : b1 < r2) (hb2 : b2 < r2)
    (heq : a1 * r2 + b1 = a2 * r2 + b2) : a1 = a2 ∧ b1 = b2 := by
  have hr2 : 0 < r2 := by omega
  have h1 : (a1 * r2 + b1) / r2 = a1 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hr2, Nat.div_eq_of_lt hb1, Nat.zero_add]
  have h2 : (a2 * r2 + b2) / r2 = a2 := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hr2, Nat.div_eq_of_lt hb2, Nat.zero_add]
  have ha : a1 = a2 := by rw [← h1, ← h2, heq]
  subst ha
  exact ⟨rfl, by omega⟩

/-- **Bi-Supermultiplicative Color-Product Torus Lift (Colour Axis):**
    For ANY `dim, r1, r2, M1, M2` (ZERO coprimality required!),
    `TorusCornerFree dim r1 M1` and `TorusCornerFree dim r2 M2` yield
    `TorusCornerFree dim (r1 * r2) (M1 * M2)` via `Ψ(x) = (ψ1(x), ψ2(⌊x / M1⌋))`. -/
def color_product_torus_lift {dim r1 r2 M1 M2 : Nat}
    (T1 : TorusCornerFree dim r1 M1) (T2 : TorusCornerFree dim r2 M2) :
    TorusCornerFree dim (r1 * r2) (M1 * M2) where
  hM := Nat.mul_pos T1.hM T2.hM
  hr := Nat.mul_pos T1.hr T2.hr
  col := fun x =>
    let c1 := T1.col x
    let c2 := T2.col (fun j => x j / M1)
    ⟨c1.1 * r2 + c2.1, pair_encode_lt c1.1 c2.1 r1 r2 c1.2 c2.2⟩
  periodic := by
    intro x y hmod
    have h1 : T1.col x = T1.col y := by
      apply T1.periodic
      intro i
      rw [← mod_of_mul_mod (x i) M1 M2, ← mod_of_mul_mod (y i) M1 M2, hmod i]
    have h2 : T2.col (fun j => x j / M1) = T2.col (fun j => y j / M1) := by
      apply T2.periodic
      intro j
      rw [← div_mod_of_mul_mod (x j) M1 M2 T1.hM,
          ← div_mod_of_mul_mod (y j) M1 M2 T1.hM, hmod j]
    exact Fin.ext (by simp only [h1, h2])
  no_corner := by
    intro x d hd1 hdM
    by_cases hdiv : M1 ∣ d
    · rcases hdiv with ⟨u, rfl⟩
      have hu1 : 1 ≤ u := by cases u with | zero => simp at hd1 | succ _ => omega
      have hu2 : u < M2 := Nat.lt_of_mul_lt_mul_left hdM
      obtain ⟨i0, hi0⟩ := T2.no_corner (fun j => x j / M1) u hu1 hu2
      refine ⟨i0, ?_⟩
      intro heq
      have hv := congrArg Fin.val heq
      simp only at hv
      have ⟨_, hb⟩ := pair_encode_inj _ _ _ _ r2 (T2.col _).2 (T2.col _).2 hv
      have h2eq : T2.col (fun j => (if j = i0 then x j + M1 * u else x j) / M1) =
                  T2.col (fun j => if j = i0 then x j / M1 + u else x j / M1) := by
        congr 1; funext j
        by_cases hj : j = i0
        · subst hj; simp only [↓reduceIte]; exact Nat.add_mul_div_left _ _ T1.hM
        · simp only [hj, ↓reduceIte]
      rw [h2eq] at hb
      exact hi0 (Fin.ext hb)
    · have hdpos : 1 ≤ d % M1 := by
        have hne : d % M1 ≠ 0 := fun h0 => hdiv (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hdlt : d % M1 < M1 := Nat.mod_lt d T1.hM
      obtain ⟨i0, hi0⟩ := T1.no_corner x (d % M1) hdpos hdlt
      refine ⟨i0, ?_⟩
      intro heq
      have hv := congrArg Fin.val heq
      simp only at hv
      have ⟨ha, _⟩ := pair_encode_inj _ _ _ _ r2 (T2.col _).2 (T2.col _).2 hv
      have h1eq : T1.col (fun j => if j = i0 then x j + d else x j) =
                  T1.col (fun j => if j = i0 then x j + d % M1 else x j) := by
        apply T1.periodic
        intro j
        by_cases hj : j = i0
        · subst hj; simp only [↓reduceIte]; exact (Nat.add_mod_mod _ _ _).symm
        · simp only [hj, ↓reduceIte]
      rw [h1eq] at ha
      exact hi0 (Fin.ext ha)

/-! ## Connection to Symmetric Bracket-Free Colourings of `[t]^n` -/

def substLine {t n : Nat} (root : Fin n → Option (Fin t)) (a : Fin t) : Fin n → Fin t :=
  fun i => match root i with
    | none => a
    | some b => b

def letterCount {t n : Nat} (w : Fin n → Fin t) (a : Fin t) : Nat :=
  ((List.finRange n).filter (fun i => w i == a)).length

def activeCount {t n : Nat} (root : Fin n → Option (Fin t)) : Nat :=
  ((List.finRange n).filter (fun i => root i == none)).length

def fixedCount {t n : Nat} (root : Fin n → Option (Fin t)) (a : Fin t) : Nat :=
  ((List.finRange n).filter (fun i => root i == some a)).length

private theorem filter_length_subst_eq {t n : Nat} (root : Fin n → Option (Fin t)) (a : Fin t) :
    ∀ (xs : List (Fin n)),
      (xs.filter (fun i => substLine root a i == a)).length =
      (xs.filter (fun i => root i == some a)).length +
      (xs.filter (fun i => root i == none)).length
  | [] => rfl
  | hd :: tl => by
    have ih := filter_length_subst_eq root a tl
    simp only [List.filter_cons]
    cases h : root hd with
    | none =>
      have h1 : (substLine root a hd == a) = true := by simp [substLine, h]
      have h2 : (none == some a) = false := rfl
      have h3 : (none == (none : Option (Fin t))) = true := rfl
      rw [h1, h2, h3]
      simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega
    | some b =>
      by_cases hba : b = a
      · subst hba
        have h1 : (substLine root b hd == b) = true := by simp [substLine, h]
        have h2 : (some b == some b) = true := by simp
        have h3 : (some b == (none : Option (Fin t))) = false := rfl
        rw [h1, h2, h3]
        simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
        omega
      · have h1 : (substLine root a hd == a) = false := by
          simp only [substLine, h]; exact beq_false_of_ne hba
        have h2 : (some b == some a) = false := by
          cases hs : (some b == some a)
          · rfl
          · exfalso; exact hba (Option.some.inj (eq_of_beq hs))
        have h3 : (some b == (none : Option (Fin t))) = false := rfl
        rw [h1, h2, h3]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem filter_length_subst_ne {t n : Nat} (root : Fin n → Option (Fin t)) (a b : Fin t)
    (hne : a ≠ b) :
    ∀ (xs : List (Fin n)),
      (xs.filter (fun i => substLine root a i == b)).length =
      (xs.filter (fun i => root i == some b)).length
  | [] => rfl
  | hd :: tl => by
    have ih := filter_length_subst_ne root a b hne tl
    simp only [List.filter_cons]
    cases h : root hd with
    | none =>
      have h1 : (substLine root a hd == b) = false := by
        simp only [substLine, h]; exact beq_false_of_ne hne
      have h2 : (none == some b) = false := rfl
      rw [h1, h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih
    | some c =>
      by_cases hcb : c = b
      · subst hcb
        have h1 : (substLine root a hd == c) = true := by simp [substLine, h]
        have h2 : (some c == some c) = true := by simp
        rw [h1, h2]
        simp only [↓reduceIte, List.length_cons]
        omega
      · have h1 : (substLine root a hd == b) = false := by
          simp only [substLine, h]; exact beq_false_of_ne hcb
        have h2 : (some c == some b) = false := by
          cases hs : (some c == some b)
          · rfl
          · exfalso; exact hcb (Option.some.inj (eq_of_beq hs))
        rw [h1, h2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih

/-- **Theorem 3B (Torus-to-Bracket Lift):**
    Every `TorusCornerFree dim r M` defines a symmetric `r`-colouring of `[dim + 1]^n`
    in EVERY dimension `n` avoiding ALL monochromatic combinatorial lines with
    `1 ≤ activeCount root < M`. Thus `κ_sym(dim + 1, r) ≥ M - 1` and `HJ_sym(dim + 1, r) ≥ M`. -/
theorem torus_to_bracket_free {dim r M : Nat} (T : TorusCornerFree dim r M) (n : Nat) :
    ∃ χ : (Fin n → Fin (dim + 1)) → Fin r,
      (∀ w1 w2, (∀ a, letterCount w1 a = letterCount w2 a) → χ w1 = χ w2) ∧
      (∀ root : Fin n → Option (Fin (dim + 1)),
        1 ≤ activeCount root → activeCount root < M →
        ∃ a1 a2 : Fin (dim + 1), χ (substLine root a1) ≠ χ (substLine root a2)) := by
  let χ : (Fin n → Fin (dim + 1)) → Fin r :=
    fun w => T.col (fun j : Fin dim => letterCount w ⟨j.1 + 1, by omega⟩)
  refine ⟨χ, ?_, ?_⟩
  · intro w1 w2 hcnt
    change T.col _ = T.col _
    congr 1; funext j; exact hcnt ⟨j.1 + 1, by omega⟩
  · intro root hd1 hdM
    let base : Fin dim → Nat := fun j => fixedCount root ⟨j.1 + 1, by omega⟩
    let d := activeCount root
    obtain ⟨i0, hi0⟩ := T.no_corner base d hd1 hdM
    refine ⟨⟨i0.1 + 1, by omega⟩, ⟨0, by omega⟩, ?_⟩
    have h0 : χ (substLine root ⟨0, by omega⟩) = T.col base := by
      change T.col _ = T.col base
      congr 1; funext j
      have hne : (⟨0, by omega⟩ : Fin (dim + 1)) ≠ ⟨j.1 + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      exact filter_length_subst_ne root _ _ hne (List.finRange n)
    have h1 : χ (substLine root ⟨i0.1 + 1, by omega⟩) =
              T.col (fun j => if j = i0 then base j + d else base j) := by
      change T.col _ = T.col _
      congr 1; funext j
      by_cases hj : j = i0
      · subst hj
        simp only [↓reduceIte, base, d, letterCount, fixedCount, activeCount]
        exact filter_length_subst_eq root ⟨j.1 + 1, by omega⟩ (List.finRange n)
      · simp only [hj, ↓reduceIte, base, letterCount, fixedCount]
        have hne : (⟨i0.1 + 1, by omega⟩ : Fin (dim + 1)) ≠ ⟨j.1 + 1, by omega⟩ := by
          intro h; apply hj; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
        exact filter_length_subst_ne root _ _ hne (List.finRange n)
    rw [h0, h1]
    exact hi0

/-! ## Theorem 3C: Periodic-Wrap Lemma (`[0, N)` → `Z_{2N}`) and 1D-to-Torus Lift -/

structure PeriodicAPFree (dim r M : Nat) where
  hM : 1 ≤ M
  hr : 1 ≤ r
  col : Nat → Fin r
  periodic : ∀ x, col (x % M) = col x
  no_ap : ∀ (a d : Nat), 1 ≤ d → d < M →
    ∃ j : Fin (dim + 1), col ((a + j.1 * d) % M) ≠ col (a % M)

def oneD_ap_to_torus {dim r M : Nat} (P : PeriodicAPFree dim r M) :
    TorusCornerFree dim r M where
  hM := P.hM
  hr := P.hr
  col := fun x =>
    P.col (((List.finRange dim).map (fun i => (i.1 + 1) * x i)).sum)
  periodic := by
    intro x y hmod
    have hsum : ∀ (xs : List (Fin dim)),
        (xs.map (fun i => (i.1 + 1) * x i)).sum % M =
        (xs.map (fun i => (i.1 + 1) * y i)).sum % M := by
      intro xs
      induction xs with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have hm : ((hd.1 + 1) * x hd) % M = ((hd.1 + 1) * y hd) % M := by
          rw [Nat.mul_mod, hmod hd, ← Nat.mul_mod]
        rw [Nat.add_mod ((hd.1 + 1) * x hd), hm, ih, ← Nat.add_mod ((hd.1 + 1) * y hd)]
    rw [← P.periodic (((List.finRange dim).map (fun i => (i.1 + 1) * x i)).sum),
        ← P.periodic (((List.finRange dim).map (fun i => (i.1 + 1) * y i)).sum),
        hsum (List.finRange dim)]
  no_corner := by
    intro x d hd1 hdM
    let B := ((List.finRange dim).map (fun i => (i.1 + 1) * x i)).sum
    obtain ⟨j, hj⟩ := P.no_ap B d hd1 hdM
    have hj_pos : j.1 ≠ 0 := by
      intro h0
      rw [h0, Nat.zero_mul, Nat.add_zero] at hj
      exact hj rfl
    let i0 : Fin dim := ⟨j.1 - 1, by omega⟩
    refine ⟨i0, ?_⟩
    have hsum_upd : ∀ (xs : List (Fin dim)), xs.Nodup → i0 ∈ xs →
        (xs.map (fun i => (i.1 + 1) * (if i = i0 then x i + d else x i))).sum =
        (xs.map (fun i => (i.1 + 1) * x i)).sum + (i0.1 + 1) * d := by
      intro xs hnd hmem
      induction xs with
      | nil => nomatch hmem
      | cons hd tl ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with hhd | htl
        · have htl_eq : tl.map (fun i => (i.1 + 1) * (if i = i0 then x i + d else x i)) =
                        tl.map (fun i => (i.1 + 1) * x i) := by
            apply List.map_congr_left
            intro a ha
            have hne : a ≠ i0 := fun he => hnd.1 (hhd ▸ he ▸ ha)
            simp [hne]
          rw [htl_eq, ← hhd]
          simp only [↓reduceIte, Nat.mul_add]
          omega
        · have hne : hd ≠ i0 := fun he => hnd.1 (he ▸ htl)
          simp only [hne, ↓reduceIte, ih hnd.2 htl]
          omega
    have heval := hsum_upd (List.finRange dim) (List.nodup_finRange dim) (List.mem_finRange i0)
    have hj1 : i0.1 + 1 = j.1 := by simp [i0]; omega
    rw [hj1] at heval
    intro heq
    apply hj
    rw [P.periodic, P.periodic]
    rw [← heval]
    exact heq

/-- **Periodic-Wrap Lemma (Theorem 3C):**
    Any `k`-AP-free `r`-colouring `c0` of `[0, N)` extends to a periodic `k`-AP-free
    `(2 * r)`-colouring of `Z_{2N}` via `c(x) = (⌊(x % 2N) / N⌋, c0(x % N))`. -/
def periodic_wrap_lemma {dim r N : Nat} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (c0 : Nat → Fin r)
    (hfree : ∀ a s : Nat, 1 ≤ s → a + dim * s < N →
      ∃ j : Fin (dim + 1), c0 (a + j.1 * s) ≠ c0 a) :
    PeriodicAPFree dim (2 * r) (2 * N) where
  hM := by omega
  hr := by omega
  col := fun x =>
    let half := (x % (2 * N)) / N
    let rem := x % N
    have hhalf : half < 2 := by
      have hlt : x % (2 * N) < 2 * N := Nat.mod_lt x (by omega)
      exact Nat.div_lt_of_lt_mul (by omega)
    ⟨half * r + (c0 rem).1, pair_encode_lt half (c0 rem).1 2 r hhalf (c0 rem).2⟩
  periodic := by
    intro x
    have h1 : (x % (2 * N)) % (2 * N) = x % (2 * N) := Nat.mod_mod _ _
    have h2 : (x % (2 * N)) % N = x % N := Nat.mod_mod_of_dvd x ⟨2, Nat.mul_comm 2 N⟩
    exact Fin.ext (by simp only [h1, h2])
  no_ap := by
    intro a d hd1 hd2N
    apply Classical.byContradiction
    intro hno
    have hall : ∀ j : Fin (dim + 1),
        ((a + j.1 * d) % (2 * N)) / N = (a % (2 * N)) / N ∧
        c0 ((a + j.1 * d) % N) = c0 (a % N) := by
      intro j
      have hcol_eq :
          (⟨(((a + j.1 * d) % (2 * N)) % (2 * N)) / N * r + (c0 (((a + j.1 * d) % (2 * N)) % N)).1,
            pair_encode_lt _ _ 2 r (Nat.div_lt_of_lt_mul (by have := Nat.mod_lt ((a + j.1 * d) % (2 * N)) (show 0 < 2 * N by omega); omega)) (c0 _).2⟩ : Fin (2 * r)) =
          ⟨((a % (2 * N)) % (2 * N)) / N * r + (c0 ((a % (2 * N)) % N)).1,
            pair_encode_lt _ _ 2 r (Nat.div_lt_of_lt_mul (by have := Nat.mod_lt (a % (2 * N)) (show 0 < 2 * N by omega); omega)) (c0 _).2⟩ :=
        Classical.byContradiction fun hne => hno ⟨j, hne⟩
      have hv := congrArg Fin.val hcol_eq
      simp only [Nat.mod_mod, Nat.mod_mod_of_dvd _ (show N ∣ 2 * N from ⟨2, Nat.mul_comm 2 N⟩)] at hv
      have ⟨hH, hC⟩ := pair_encode_inj _ _ _ _ r (c0 _).2 (c0 _).2 hv
      exact ⟨hH, Fin.ext hC⟩
    have hdim : 1 ≤ dim := by
      by_cases hd0 : dim = 0
      · subst hd0
        obtain ⟨⟨j, hj⟩, hne⟩ := hfree 0 1 (by omega) (by omega)
        have : j = 0 := by omega
        subst this; simp at hne
      · omega
    let r0 := a % N
    have hr0 : r0 < N := Nat.mod_lt a hN
    let h0 := (a % (2 * N)) / N
    have hh0 : h0 < 2 := Nat.div_lt_of_lt_mul (by have := Nat.mod_lt a (show 0 < 2 * N by omega); omega)
    have hd_ne_N : d ≠ N := by
      intro hdN
      have h1 := (hall ⟨1, by omega⟩).1
      rw [Nat.one_mul, hdN] at h1
      have ha_lt : a % (2 * N) < 2 * N := Nat.mod_lt a (by omega)
      have ha_add : (a + N) % (2 * N) = (a % (2 * N) + N) % (2 * N) := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show N < 2 * N by omega)]
      rw [ha_add] at h1
      by_cases hlow : a % (2 * N) < N
      · have h1a : (a % (2 * N)) / N = 0 := Nat.div_eq_of_lt hlow
        have h1b : (a % (2 * N) + N) % (2 * N) = a % (2 * N) + N := Nat.mod_eq_of_lt (by omega)
        rw [h1a, h1b, Nat.add_div_right _ hN, h1a] at h1
        omega
      · have h1a : (a % (2 * N)) / N = 1 := by
          have : a % (2 * N) = (a % (2 * N) - N) + N := by omega
          rw [this, Nat.add_div_right _ hN, Nat.div_eq_of_lt (by omega)]
        have h1b : (a % (2 * N) + N) % (2 * N) = a % (2 * N) - N := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [h1a, h1b, Nat.div_eq_of_lt (by omega)] at h1
        omega
    by_cases hltN : d < N
    · have hind : ∀ j : Nat, j ≤ dim → r0 + j * d < N ∧ (a + j * d) % (2 * N) = h0 * N + (r0 + j * d) := by
        intro j hj
        induction j with
        | zero =>
          refine ⟨by omega, ?_⟩
          have hdm := Nat.div_add_mod (a % (2 * N)) N
          have hm : (a % (2 * N)) % N = r0 := Nat.mod_mod_of_dvd a ⟨2, Nat.mul_comm 2 N⟩
          rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero]
          have : N * h0 + r0 = a % (2 * N) := by rw [← hm]; exact hdm
          rw [Nat.mul_comm] at this; omega
        | succ k ih =>
          obtain ⟨hk_lt, hk_eq⟩ := ih (by omega)
          have hstep : (a + (k + 1) * d) % (2 * N) = ((a + k * d) % (2 * N) + d) % (2 * N) := by
            have : a + (k + 1) * d = (a + k * d) + d := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
            rw [this, Nat.add_mod, Nat.mod_eq_of_lt (show d < 2 * N by omega)]
          rw [hk_eq] at hstep
          have hhalf_k1 : ((a + (k + 1) * d) % (2 * N)) / N = h0 := (hall ⟨k + 1, by omega⟩).1
          have hnext_lt : r0 + (k + 1) * d < N :=
            Classical.byContradiction fun hge => by
              have hge' : N ≤ r0 + k * d + d := by rw [Nat.add_mul, Nat.one_mul] at hge; omega
              have hlt2N : r0 + k * d + d < 2 * N := by omega
              have hsum_eq : h0 * N + (r0 + k * d) + d = h0 * N + (r0 + k * d + d) := by omega
              rw [hsum_eq] at hstep
              by_cases hh0_0 : h0 = 0
              · rw [hh0_0, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hlt2N] at hstep
                rw [hstep] at hhalf_k1
                have hdiv1 : (r0 + k * d + d) / N = 1 := by
                  have : r0 + k * d + d = (r0 + k * d + d - N) + N := by omega
                  rw [this, Nat.add_div_right _ hN, Nat.div_eq_of_lt (by omega)]
                rw [hdiv1] at hhalf_k1
                omega
              · have hh0_1 : h0 = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hh0) (Nat.pos_of_ne_zero hh0_0)
                rw [hh0_1, Nat.one_mul] at hstep
                have hmod : (N + (r0 + k * d + d)) % (2 * N) = r0 + k * d + d - N := by
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                rw [hmod] at hstep
                rw [hstep, Nat.div_eq_of_lt (by omega)] at hhalf_k1
                omega
          have hmod_lt : h0 * N + (r0 + k * d) + d < 2 * N := by
            have : h0 * N ≤ N := by
              by_cases h : h0 = 0
              · rw [h, Nat.zero_mul]; omega
              · have : h0 = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hh0) (Nat.pos_of_ne_zero h)
                rw [this, Nat.one_mul]; exact Nat.le_refl N
            rw [Nat.add_mul, Nat.one_mul] at hnext_lt; omega
          rw [Nat.mod_eq_of_lt hmod_lt] at hstep
          refine ⟨hnext_lt, ?_⟩
          rw [hstep, Nat.add_mul, Nat.one_mul]; omega
      obtain ⟨hbound, _⟩ := hind dim (Nat.le_refl dim)
      obtain ⟨j, hj⟩ := hfree r0 d hd1 hbound
      apply hj
      have hj_eq := (hind j.1 (by omega)).2
      have hrem : (a + j.1 * d) % N = r0 + j.1 * d := by
        rw [← Nat.mod_mod_of_dvd (a + j.1 * d) ⟨2, Nat.mul_comm 2 N⟩, hj_eq]
        rw [Nat.mul_comm h0 N, Nat.mul_add_mod, Nat.mod_eq_of_lt (hind j.1 (by omega)).1]
      rw [← hrem]
      exact (hall j).2
    · let s := 2 * N - d
      have hs1 : 1 ≤ s := by omega
      have hsN : s < N := by omega
      have hind : ∀ j : Nat, j ≤ dim → j * s ≤ r0 ∧ (a + j * d) % (2 * N) = h0 * N + (r0 - j * s) := by
        intro j hj
        induction j with
        | zero =>
          refine ⟨by omega, ?_⟩
          have hdm := Nat.div_add_mod (a % (2 * N)) N
          have hm : (a % (2 * N)) % N = r0 := Nat.mod_mod_of_dvd a ⟨2, Nat.mul_comm 2 N⟩
          rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.sub_zero]
          have : N * h0 + r0 = a % (2 * N) := by rw [← hm]; exact hdm
          rw [Nat.mul_comm] at this; omega
        | succ k ih =>
          obtain ⟨hk_le, hk_eq⟩ := ih (by omega)
          have hstep : (a + (k + 1) * d) % (2 * N) = ((a + k * d) % (2 * N) + d) % (2 * N) := by
            have : a + (k + 1) * d = (a + k * d) + d := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
            rw [this, Nat.add_mod, Nat.mod_eq_of_lt (show d < 2 * N by omega)]
          rw [hk_eq] at hstep
          have hhalf_k1 : ((a + (k + 1) * d) % (2 * N)) / N = h0 := (hall ⟨k + 1, by omega⟩).1
          have hnext_le : (k + 1) * s ≤ r0 :=
            Classical.byContradiction fun hlt => by
              have hlt' : r0 - k * s < s := by rw [Nat.add_mul, Nat.one_mul] at hlt; omega
              by_cases hh0_0 : h0 = 0
              · rw [hh0_0, Nat.zero_mul, Nat.zero_add] at hstep
                have hval : (r0 - k * s + d) % (2 * N) = r0 - k * s + d := Nat.mod_eq_of_lt (by omega)
                rw [hval] at hstep
                rw [hstep] at hhalf_k1
                have hdiv1 : (r0 - k * s + d) / N = 1 := by
                  have : r0 - k * s + d = (r0 - k * s + d - N) + N := by omega
                  rw [this, Nat.add_div_right _ hN, Nat.div_eq_of_lt (by omega)]
                rw [hdiv1] at hhalf_k1
                omega
              · have hh0_1 : h0 = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hh0) (Nat.pos_of_ne_zero hh0_0)
                rw [hh0_1, Nat.one_mul] at hstep
                have hval : (N + (r0 - k * s) + d) % (2 * N) = N + (r0 - k * s) - s := by
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                rw [hval] at hstep
                rw [hstep, Nat.div_eq_of_lt (by omega)] at hhalf_k1
                omega
          have hd_sub : h0 * N + (r0 - k * s) + d = (h0 * N + (r0 - (k + 1) * s)) + 2 * N := by
            rw [Nat.add_mul, Nat.one_mul] at hnext_le ⊢; omega
          have hlt2N : h0 * N + (r0 - (k + 1) * s) < 2 * N := by
            by_cases h : h0 = 0
            · rw [h, Nat.zero_mul]; omega
            · have : h0 = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hh0) (Nat.pos_of_ne_zero h)
              rw [this, Nat.one_mul]; omega
          rw [hd_sub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2N] at hstep
          exact ⟨hnext_le, hstep⟩
      obtain ⟨hbound, _⟩ := hind dim (Nat.le_refl dim)
      let a_start := r0 - dim * s
      have hstart_lt : a_start + dim * s < N := by omega
      obtain ⟨j, hj⟩ := hfree a_start s hs1 hstart_lt
      let j' : Fin (dim + 1) := ⟨dim - j.1, by omega⟩
      have hmatch : a_start + j.1 * s = r0 - j'.1 * s := by
        have hmul : dim * s = j.1 * s + (dim - j.1) * s := by
          rw [← Nat.add_mul]; congr 1; omega
        simp only [a_start, j']; omega
      have hrem_j' : (a + j'.1 * d) % N = r0 - j'.1 * s := by
        rw [← Nat.mod_mod_of_dvd (a + j'.1 * d) ⟨2, Nat.mul_comm 2 N⟩, (hind j'.1 (by omega)).2]
        rw [Nat.mul_comm h0 N, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hrem_dim : (a + dim * d) % N = a_start := by
        rw [← Nat.mod_mod_of_dvd (a + dim * d) ⟨2, Nat.mul_comm 2 N⟩, (hind dim (Nat.le_refl dim)).2]
        rw [Nat.mul_comm h0 N, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      apply hj
      rw [hmatch, ← hrem_j', ← hrem_dim, (hall j').2, (hall ⟨dim, by omega⟩).2]

def interval_ap_to_torus {dim r N : Nat} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (c0 : Nat → Fin r)
    (hfree : ∀ a s : Nat, 1 ≤ s → a + dim * s < N →
      ∃ j : Fin (dim + 1), c0 (a + j.1 * s) ≠ c0 a) :
    TorusCornerFree dim (2 * r) (2 * N) :=
  oneD_ap_to_torus (periodic_wrap_lemma hN hr c0 hfree)

end HJBounds.AsymptoticHJ
