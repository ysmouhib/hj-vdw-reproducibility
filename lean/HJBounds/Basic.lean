/-!
# HJBounds.Basic

Foundational definitions for Hales–Jewett numbers `HJ(t, r)`, combinatorial lines,
Lavrov's exact 4-point line density identity, and the discrete simplex / one-weight
lift theorems. Pure Lean 4 standard library (zero `sorry`, zero external dependencies).
-/

namespace HJBounds

/-- A word in `[t]^n`, modeled as a function `Fin n → Fin t`. -/
abbrev Word (t n : Nat) := Fin n → Fin t

/-- A combinatorial root in `([t] ∪ {*})^n` with at least one wildcard (`none`). -/
structure Root (t n : Nat) where
  coord : Fin n → Option (Fin t)
  hasWild : ∃ i : Fin n, coord i = none

/-- Substituting letter `x : Fin t` into all wildcard coordinates of root `τ`. -/
def Root.eval {t n : Nat} (τ : Root t n) (x : Fin t) : Word t n :=
  fun i => match τ.coord i with
    | none => x
    | some a => a

/-- A combinatorial line `τ` is monochromatic under colouring `c : Word t n → Fin r`. -/
def IsMono {t r n : Nat} (c : Word t n → Fin r) (τ : Root t n) : Prop :=
  ∃ col : Fin r, ∀ x : Fin t, c (τ.eval x) = col

/-- `c` contains a monochromatic combinatorial line. -/
def HasMonoLine (t r n : Nat) (c : Word t n → Fin r) : Prop :=
  ∃ τ : Root t n, IsMono c τ

/-- Upper bound predicate: `HJ(t, r) ≤ n`. -/
def HJUpper (t r n : Nat) : Prop :=
  ∀ c : Word t n → Fin r, HasMonoLine t r n c

/-- Lower bound predicate: `HJ(t, r) > n` (equivalently `HJ(t, r) ≥ n + 1`). -/
def HJLower (t r n : Nat) : Prop :=
  ∃ c : Word t n → Fin r, ¬ HasMonoLine t r n c

/-! ## Lavrov's Exact 4-Point Line Identity (`t = 4, r = 2`) -/

/-- Number of `true` values on a 4-point Boolean line `(b0, b1, b2, b3)`. -/
def lineCount (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 1 else 0) +
  (if b2 then 1 else 0) + (if b3 then 1 else 0)

/-- Number of monochromatic unordered pairs among the 6 pairs of a 4-point line. -/
def monoPairs4 (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 == b1 then 1 else 0) + (if b0 == b2 then 1 else 0) +
  (if b0 == b3 then 1 else 0) + (if b1 == b2 then 1 else 0) +
  (if b1 == b3 then 1 else 0) + (if b2 == b3 then 1 else 0)

/-- Indicator `1` if the 4-point line is balanced (2 of each colour), else `0`. -/
def indBal (b0 b1 b2 b3 : Bool) : Nat :=
  if lineCount b0 b1 b2 b3 == 2 then 1 else 0

/-- Indicator `1` if the 4-point line is odd (3 of one colour, 1 of the other), else `0`. -/
def indOdd (b0 b1 b2 b3 : Bool) : Nat :=
  let s := lineCount b0 b1 b2 b3
  if s == 1 || s == 3 then 1 else 0

/-- Indicator `1` if the 4-point line is monochromatic (4 of one colour), else `0`. -/
def indMono (b0 b1 b2 b3 : Bool) : Nat :=
  let s := lineCount b0 b1 b2 b3
  if s == 0 || s == 4 then 1 else 0

/-- Exact partition of unity: every 4-point 2-coloured line is balanced, odd, or monochromatic. -/
theorem line_type_partition (b0 b1 b2 b3 : Bool) :
    indBal b0 b1 b2 b3 + indOdd b0 b1 b2 b3 + indMono b0 b1 b2 b3 = 1 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- Lavrov's Eq. (1) in cleared-denominator integer form:
    `6 q = 2 p_2 + 3 p_3 + 6 p_4`. -/
theorem lavrov_pair_count_identity (b0 b1 b2 b3 : Bool) :
    monoPairs4 b0 b1 b2 b3 =
      2 * indBal b0 b1 b2 b3 + 3 * indOdd b0 b1 b2 b3 + 6 * indMono b0 b1 b2 b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- Lavrov's Eq. (2) in cleared-denominator integer form:
    `4 p_4 = 6 q - p_3 - 2`, i.e., `p_4 = (3/2) * (q - (1/6) p_3 - 1/3)`. -/
theorem lavrov_exact_identity (b0 b1 b2 b3 : Bool) :
    4 * indMono b0 b1 b2 b3 + indOdd b0 b1 b2 b3 + 2 = monoPairs4 b0 b1 b2 b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- On any non-monochromatic 4-point line (`indMono = 0`), `monoPairs4 = 2 + indOdd ≤ 3`
    (equivalently `q = 1/3 + (1/6) p_3 ≤ 1/2`). -/
theorem line_free_pair_identity (b0 b1 b2 b3 : Bool)
    (hnm : indMono b0 b1 b2 b3 = 0) :
    monoPairs4 b0 b1 b2 b3 = 2 + indOdd b0 b1 b2 b3 ∧ monoPairs4 b0 b1 b2 b3 ≤ 3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp_all [indMono, indOdd, monoPairs4, lineCount]

/-! ## Letter-Count Type Map and One-Weight / Symmetric Lift Lemmas -/

/-- Count occurrences of letter `a : Fin t` in word `w : Word t n`. -/
def letterCount {t n : Nat} (w : Word t n) (a : Fin t) : Nat :=
  (List.finRange n).countP (fun i => decide (w i = a))

/-- Number of wildcard coordinates in root `τ`. -/
def Root.scale {t n : Nat} (τ : Root t n) : Nat :=
  (List.finRange n).countP (fun i => decide (τ.coord i = none))

/-- Number of passive (fixed) coordinates equal to `a` in root `τ`. -/
def Root.baseCount {t n : Nat} (τ : Root t n) (a : Fin t) : Nat :=
  (List.finRange n).countP (fun i => decide (τ.coord i = some a))

private theorem countP_add_disjoint {α : Type} (l : List α) (p q : α → Bool)
    (hdisj : ∀ x ∈ l, !(p x && q x)) :
    l.countP (fun x => p x || q x) = l.countP p + l.countP q := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    have hhd := hdisj hd (by simp)
    have htl : ∀ x ∈ tl, !(p x && q x) := fun x hx => hdisj x (by simp [hx])
    simp only [List.countP_cons]
    cases hp : p hd <;> cases hq : q hd <;> simp_all [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- A root has strictly positive scale `τ.scale ≥ 1`. -/
theorem Root.scale_pos {t n : Nat} (τ : Root t n) : 0 < τ.scale := by
  obtain ⟨i, hi⟩ := τ.hasWild
  unfold Root.scale
  rw [List.countP_pos_iff]
  exact ⟨i, List.mem_finRange i, by simp [hi]⟩

/-- Exact letter-count formula along a combinatorial line:
    `letterCount (τ.eval x) a = τ.baseCount a + (if x = a then τ.scale else 0)`. -/
theorem letterCount_eval {t n : Nat} (τ : Root t n) (x a : Fin t) :
    letterCount (τ.eval x) a = τ.baseCount a + (if x = a then τ.scale else 0) := by
  unfold letterCount Root.baseCount Root.scale
  by_cases hxa : x = a
  · subst hxa
    have hpred : (fun i : Fin n => decide (τ.eval x i = x)) =
        (fun i : Fin n => decide (τ.coord i = some x) || decide (τ.coord i = none)) := by
      funext i
      unfold Root.eval
      cases h : τ.coord i <;> simp
    rw [hpred, ite_eq_left rfl]
    apply countP_add_disjoint
    intro i _
    cases τ.coord i <;> simp
  · rw [ite_eq_right hxa, Nat.add_zero]
    congr 1
    funext i
    unfold Root.eval
    cases h : τ.coord i with
    | none => simp [hxa]
    | some c => simp

private theorem map_const_zero_sum {α : Type} (l : List α) :
    (l.map (fun _ => (0 : Nat))).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ tl ih => simp [ih]

private theorem sum_ite_eq_of_nodup {α : Type} [DecidableEq α] (xs : List α) (x : α) (c : Nat)
    (hnd : xs.Nodup) :
    (xs.map (fun a => if x = a then c else 0)).sum = if x ∈ xs then c else 0 := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, ih hnd.2]
    by_cases h : x = hd
    · subst h
      simp [hnd.1]
    · simp [h]

private theorem finRange_sum_ite {t : Nat} (x : Fin t) (c : Nat) :
    ((List.finRange t).map (fun a => if x = a then c else 0)).sum = c := by
  rw [sum_ite_eq_of_nodup (List.finRange t) x c (List.nodup_finRange t)]
  simp [List.mem_finRange]

/-- Exact sum of letter counts over all letters `a : Fin t` equals `n`. -/
private theorem sum_countP_fin {t : Nat} (l : List α) (f : α → Fin t) :
    ((List.finRange t).map (fun a => l.countP (fun i => decide (f i = a)))).sum = l.length := by
  induction l with
  | nil =>
    simpa using map_const_zero_sum (List.finRange t)
  | cons hd tl ih =>
    have h1 : ∀ a : Fin t,
        (hd :: tl).countP (fun i => decide (f i = a)) =
        (if f hd = a then 1 else 0) + tl.countP (fun i => decide (f i = a)) := by
      intro a
      simp only [List.countP_cons]
      by_cases h : f hd = a <;> simp [h, Nat.add_comm]
    have hmap : ((List.finRange t).map (fun a => (hd :: tl).countP (fun i => decide (f i = a)))).sum =
        ((List.finRange t).map (fun a => if f hd = a then 1 else 0)).sum +
        ((List.finRange t).map (fun a => tl.countP (fun i => decide (f i = a)))).sum := by
      clear ih
      suffices ∀ (xs : List (Fin t)),
          (xs.map (fun a => (hd :: tl).countP (fun i => decide (f i = a)))).sum =
          (xs.map (fun a => if f hd = a then 1 else 0)).sum +
          (xs.map (fun a => tl.countP (fun i => decide (f i = a)))).sum from this _
      intro xs
      induction xs with
      | nil => simp
      | cons a rest ihx =>
        simp only [List.map_cons, List.sum_cons, h1 a, ihx]
        omega
    rw [hmap, ih, finRange_sum_ite (f hd) 1]
    simp [Nat.add_comm]

theorem sum_letterCount {t n : Nat} (w : Word t n) :
    ((List.finRange t).map (letterCount w)).sum = n := by
  unfold letterCount
  rw [sum_countP_fin]
  exact List.length_finRange

/-- Sum of base counts plus scale equals `n` for every root `τ`. -/
theorem sum_baseCount_add_scale {t n : Nat} (τ : Root t n) :
    ((List.finRange t).map τ.baseCount).sum + τ.scale = n := by
  by_cases ht : t = 0
  · subst ht
    simp only [List.finRange_zero, List.map_nil, List.sum_nil, Nat.zero_add]
    unfold Root.scale
    have hall : ∀ i ∈ List.finRange n, decide (τ.coord i = none) = true := by
      intro i _
      cases h : τ.coord i with
      | none => rfl
      | some a => exact Fin.elim0 a
    rw [List.countP_eq_length.mpr hall]
    exact List.length_finRange
  · have h0 : 0 < t := Nat.pos_of_ne_zero ht
    let x0 : Fin t := ⟨0, h0⟩
    have hsum := sum_letterCount (τ.eval x0)
    have hterm : ((List.finRange t).map (letterCount (τ.eval x0))).sum =
        ((List.finRange t).map τ.baseCount).sum +
        ((List.finRange t).map (fun a => if x0 = a then τ.scale else 0)).sum := by
      suffices ∀ (xs : List (Fin t)),
          (xs.map (letterCount (τ.eval x0))).sum =
          (xs.map τ.baseCount).sum + (xs.map (fun a => if x0 = a then τ.scale else 0)).sum from this _
      intro xs
      induction xs with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons, letterCount_eval, ih]
        omega
    rw [hterm, finRange_sum_ite x0 τ.scale] at hsum
    exact hsum

/-- One-weight functional `ℓ_ω(w) = ∑_{a ∈ Fin t} ω(a) * letterCount w a`. -/
def weightLevel {t n : Nat} (ω : Fin t → Nat) (w : Word t n) : Nat :=
  ((List.finRange t).map (fun a => ω a * letterCount w a)).sum

/-- Exact homothet formula for one-weight functionals on combinatorial lines:
    `weightLevel ω (τ.eval x) = baseLevel + τ.scale * ω x`. -/
theorem weightLevel_eval {t n : Nat} (ω : Fin t → Nat) (τ : Root t n) (x : Fin t) :
    weightLevel ω (τ.eval x) =
      ((List.finRange t).map (fun a => ω a * τ.baseCount a)).sum + τ.scale * ω x := by
  unfold weightLevel
  have hsplit : ∀ (xs : List (Fin t)),
      (xs.map (fun a => ω a * letterCount (τ.eval x) a)).sum =
      (xs.map (fun a => ω a * τ.baseCount a)).sum +
      (xs.map (fun a => if x = a then τ.scale * ω x else 0)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [letterCount_eval]
      by_cases h : x = a
      · subst h
        simp only [ite_true, Nat.mul_add]
        have hc : ω x * τ.scale = τ.scale * ω x := Nat.mul_comm _ _
        omega
      · simp only [h, ite_false, Nat.add_zero]
        omega
  rw [hsplit, finRange_sum_ite x (τ.scale * ω x)]

/-- One-weight lift theorem: if a palette `χ : Nat → Fin r` avoids every monochromatic
    homothet `{b + k * ω a | a : Fin t}` realized by a base `v ∈ T_{n-k}^{(t)}` and `1 ≤ k ≤ n`,
    then `HJLower t r n` holds (i.e. `HJ(t, r) ≥ n + 1`). -/
theorem oneWeight_lift {t r n : Nat} (ω : Fin t → Nat) (χ : Nat → Fin r)
    (havoid : ∀ (k : Nat) (base : Fin t → Nat),
      1 ≤ k → ((List.finRange t).map base).sum + k = n →
      ¬ ∃ col : Fin r, ∀ a : Fin t,
        χ (((List.finRange t).map (fun j => ω j * base j)).sum + k * ω a) = col) :
    HJLower t r n := by
  refine ⟨fun w => χ (weightLevel ω w), ?_⟩
  rintro ⟨τ, col, hmono⟩
  apply havoid τ.scale τ.baseCount (Root.scale_pos τ) (sum_baseCount_add_scale τ)
  refine ⟨col, fun a => ?_⟩
  have h : χ (weightLevel ω (τ.eval a)) = col := hmono a
  rwa [weightLevel_eval] at h

/-- Symmetric simplex lift theorem: if a colouring `f : (Fin t → Nat) → Fin r` avoids every
    monochromatic corner `{base + k * e_a | a : Fin t}` with `∑ base + k = n` and `k ≥ 1`,
    then `HJLower t r n` holds (i.e. `HJ(t, r) ≥ n + 1`). -/
theorem simplex_lift {t r n : Nat} (f : (Fin t → Nat) → Fin r)
    (havoid : ∀ (k : Nat) (base : Fin t → Nat),
      1 ≤ k → ((List.finRange t).map base).sum + k = n →
      ¬ ∃ col : Fin r, ∀ x : Fin t,
        f (fun a => base a + (if x = a then k else 0)) = col) :
    HJLower t r n := by
  refine ⟨fun w => f (letterCount w), ?_⟩
  rintro ⟨τ, col, hmono⟩
  apply havoid τ.scale τ.baseCount (Root.scale_pos τ) (sum_baseCount_add_scale τ)
  refine ⟨col, fun x => ?_⟩
  have h : f (letterCount (τ.eval x)) = col := hmono x
  have hfun : letterCount (τ.eval x) = fun a => τ.baseCount a + (if x = a then τ.scale else 0) := by
    funext a
    exact letterCount_eval τ x a
  rwa [hfun] at h

end HJBounds
