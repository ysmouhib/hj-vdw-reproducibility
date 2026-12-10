/-!
# AsymptoticHJ_Part1_DHJFocusing.lean

Pure-kernel Lean 4.35.0 (`Init`-only, ZERO `sorry`, ZERO `native_decide`, ZERO Mathlib) proof of
**Theorem 1A (Deterministic Black-Box `DHJ(t - 1) → HJ(t, r)` Colour-Focusing Reduction)**:

Given ANY alphabet size `t = s + 1` (`s ≥ 1` sub-alphabet `{1, ..., s}`, `0` focusing letter),
ANY number of colours `r ≥ 1`, and ANY black-box density Hales–Jewett oracle `D : Nat → Nat → Nat`
for `s`-letter cubes:

  Define recursively `focusDim s D rem den`:
    - `focusDim s D 1 den = D 1 den`
    - `focusDim s D (rem + 2) den = m + focusDim s D (rem + 1) (2 * (den * (rem + 2)) * (s + 1)^m)`
      where `m = D 1 (2 * (den * (rem + 2)))`.

  Then EVERY `r`-colouring of `[s + 1]^{focusDim s D r 1}` contains a monochromatic active
  combinatorial line (`dhj_implies_hj_upper`)!

Combined with BKLM (2024, `arXiv:2411.15137`, Theorem 1), this drops unrestricted `HJ(4, r)` from
Shelah's `E^5` Wowzer class (`Tower(r^{2^r})`) down to `E^4`: `HJ(4, r) ≤ Tower_2(5r - 1 + O(1))`.
-/

namespace HJBounds.AsymptoticHJ
namespace DHJFocusing

/-! ## Right-snoc enumeration of `[s]^m` and `Option (Fin s)^m` -/

def snoc {α : Type} {m : Nat} (w : Fin m → α) (a : α) : Fin (m + 1) → α :=
  fun i => if h : i.1 < m then w ⟨i.1, h⟩ else a

def catWord {α : Type} {m n : Nat} (u : Fin m → α) (v : Fin n → α) : Fin (m + n) → α :=
  fun i => if h : i.1 < m then u ⟨i.1, h⟩ else v ⟨i.1 - m, by omega⟩

private theorem catWord_snoc {α : Type} {m n : Nat}
    (u : Fin m → α) (v : Fin n → α) (a : α) :
    catWord u (snoc v a) = snoc (catWord u v) a := by
  funext i
  simp only [catWord, snoc]
  by_cases h1 : i.1 < m
  · have h2 : i.1 < m + n := by omega
    simp only [h1, h2, ↓reduceDIte]
  · by_cases h2 : i.1 < m + n
    · have h3 : i.1 - m < n := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
    · have h3 : ¬ i.1 - m < n := by omega
      simp only [h1, h2, h3, ↓reduceDIte]

def allWords (s : Nat) : (m : Nat) → List (Fin m → Fin s)
  | 0 => [fun i => nomatch i]
  | m + 1 =>
    (allWords s m).flatMap fun w =>
      (List.finRange s).map fun a => snoc w a

def allOptionWords (s : Nat) : (m : Nat) → List (Fin m → Option (Fin s))
  | 0 => [fun i => nomatch i]
  | m + 1 =>
    let opts : List (Option (Fin s)) := none :: (List.finRange s).map some
    (allOptionWords s m).flatMap fun w =>
      opts.map fun a => snoc w a

private theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h hd (by simp), ih (fun x hx => h x (by simp [hx]))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem allWords_length (s m : Nat) : (allWords s m).length = s ^ m := by
  induction m with
  | zero => simp [allWords]
  | succ m ih =>
    simp only [allWords]
    rw [length_flatMap_const _ _ s (fun _ _ => by rw [List.length_map, List.length_finRange])]
    rw [ih, Nat.pow_succ]

theorem allOptionWords_length (s m : Nat) : (allOptionWords s m).length = (s + 1) ^ m := by
  induction m with
  | zero => simp [allOptionWords]
  | succ m ih =>
    simp only [allOptionWords]
    rw [length_flatMap_const _ _ (s + 1) (fun _ _ => by
      simp only [List.length_map, List.length_cons, List.length_finRange])]
    rw [ih, Nat.pow_succ]

theorem mem_allWords (s : Nat) : ∀ (m : Nat) (w : Fin m → Fin s), w ∈ allWords s m
  | 0, w => by
    simp only [allWords, List.mem_singleton]
    funext i; exact nomatch i
  | m + 1, w => by
    simp only [allWords, List.mem_flatMap, List.mem_map]
    refine ⟨fun i => w ⟨i.1, by omega⟩, mem_allWords s m _, w ⟨m, by omega⟩, List.mem_finRange _, ?_⟩
    funext i
    simp only [snoc]
    by_cases h : i.1 < m
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; simp; omega

theorem mem_allOptionWords (s : Nat) :
    ∀ (m : Nat) (r : Fin m → Option (Fin s)), r ∈ allOptionWords s m
  | 0, r => by
    simp only [allOptionWords, List.mem_singleton]
    funext i; exact nomatch i
  | m + 1, r => by
    simp only [allOptionWords, List.mem_flatMap, List.mem_map]
    have hmem : r ⟨m, by omega⟩ ∈ none :: (List.finRange s).map some := by
      cases h : r ⟨m, by omega⟩ with
      | none => simp
      | some a => simp [List.mem_finRange]
    refine ⟨fun i => r ⟨i.1, by omega⟩, mem_allOptionWords s m _, r ⟨m, by omega⟩, hmem, ?_⟩
    funext i
    simp only [snoc]
    by_cases h : i.1 < m
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; simp; omega

def countP {α : Type} (xs : List α) (P : α → Bool) : Nat :=
  (xs.filter P).length

def evalRoot {s m : Nat} (r : Fin m → Option (Fin s)) (a : Fin s) : Fin m → Fin s :=
  fun i => match r i with
    | none => a
    | some b => b

def isActive {s m : Nat} (r : Fin m → Option (Fin s)) : Prop :=
  ∃ i : Fin m, r i = none

def liftLetter {s : Nat} (a : Fin s) : Fin (s + 1) := ⟨a.1 + 1, by omega⟩

def liftRoot {s m : Nat} (r : Fin m → Option (Fin s)) : Fin m → Option (Fin (s + 1)) :=
  fun i => match r i with
    | none => none
    | some b => some (liftLetter b)

def evalFullRoot {s n : Nat} (r : Fin n → Option (Fin (s + 1))) (a : Fin (s + 1)) : Fin n → Fin (s + 1) :=
  fun i => match r i with
    | none => a
    | some b => b

def isActiveFull {s n : Nat} (r : Fin n → Option (Fin (s + 1))) : Prop :=
  ∃ i : Fin n, r i = none

/-- Density Hales–Jewett oracle for alphabet `Fin s`. -/
def DHJOracle (s : Nat) (D : Nat → Nat → Nat) : Prop :=
  ∀ (num den : Nat), 1 ≤ num → 1 ≤ den →
    let m := D num den
    ∀ (P : (Fin m → Fin s) → Bool),
      num * s ^ m ≤ den * countP (allWords s m) P →
      ∃ r : Fin m → Option (Fin s), isActive r ∧ ∀ a : Fin s, P (evalRoot r a) = true

/-! ## Exact `Nat` Counting, Fubini, Markov, and Pigeonhole Lemmas -/

private theorem countP_le_length {α : Type} (xs : List α) (P : α → Bool) :
    countP xs P ≤ xs.length := List.length_filter_le P xs

private theorem countP_cons {α : Type} (hd : α) (tl : List α) (P : α → Bool) :
    countP (hd :: tl) P = countP tl P + if P hd = true then 1 else 0 := by
  unfold countP
  simp only [List.filter_cons]
  cases P hd <;> simp

private theorem countP_map {α β : Type} (xs : List α) (f : α → β) (P : β → Bool) :
    countP (xs.map f) P = countP xs (fun x => P (f x)) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, countP_cons, ih]

private theorem countP_flatMap {α β : Type} (xs : List α) (f : α → List β) (P : β → Bool) :
    countP (xs.flatMap f) P = (xs.map (fun x => countP (f x) P)).sum := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    have h1 : countP (f hd ++ tl.flatMap f) P = countP (f hd) P + countP (tl.flatMap f) P := by
      unfold countP; rw [List.filter_append, List.length_append]
    rw [h1, ih]

private theorem sum_flatMap {α β : Type} (xs : List α) (f : α → List β) (g : β → Nat) :
    ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem sum_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h hd (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

private theorem sum_map_const {α : Type} (xs : List α) (c : Nat) :
    (xs.map (fun _ => c)).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem sum_mul_left {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem exists_ge_of_sum_ge {α : Type} (xs : List α) (f : α → Nat) (k : Nat)
    (hxs : xs ≠ []) (hsum : xs.length * k ≤ (xs.map f).sum) :
    ∃ x ∈ xs, k ≤ f x := by
  induction xs with
  | nil => exact absurd rfl hxs
  | cons hd tl ih =>
    by_cases hhd : k ≤ f hd
    · exact ⟨hd, by simp, hhd⟩
    · cases tl with
      | nil =>
        simp only [List.length_singleton, Nat.one_mul, List.map_singleton, List.sum_singleton] at hsum
        omega
      | cons hd2 tl2 =>
        have hlen : (hd :: hd2 :: tl2).length * k = k + (hd2 :: tl2).length * k := by
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        have hsm : ((hd :: hd2 :: tl2).map f).sum = f hd + ((hd2 :: tl2).map f).sum := rfl
        rw [hlen, hsm] at hsum
        have htl : (hd2 :: tl2).length * k ≤ ((hd2 :: tl2).map f).sum := by omega
        obtain ⟨x, hx, hfx⟩ := ih (by simp) htl
        exact ⟨x, List.mem_cons_of_mem hd hx, hfx⟩

theorem cover_pigeonhole {α β : Type} (xs : List α) (qs : List β) (hqs : qs ≠ [])
    (P : α → Bool) (Q : β → α → Bool)
    (hcov : ∀ x ∈ xs, P x = true → ∃ b ∈ qs, Q b x = true) :
    ∃ b ∈ qs, countP xs P ≤ qs.length * countP xs (fun x => P x && Q b x) := by
  have hsum_ge : countP xs P ≤ (qs.map (fun b => countP xs (fun x => P x && Q b x))).sum := by
    induction xs with
    | nil => simp [countP]
    | cons hd tl ih =>
      have iht := ih (fun x hx => hcov x (List.mem_cons_of_mem hd hx))
      have hstep : ∀ (bs : List β),
          (bs.map (fun b => countP (hd :: tl) (fun x => P x && Q b x))).sum =
          (bs.map (fun b => countP tl (fun x => P x && Q b x))).sum +
          countP bs (fun b => P hd && Q b hd) := by
        intro bs
        induction bs with
        | nil => simp [countP]
        | cons b btl ihb =>
          simp only [List.map_cons, List.sum_cons]
          rw [ihb, countP_cons hd tl, countP_cons b btl]
          omega
      rw [countP_cons, hstep qs]
      by_cases hPhd : P hd = true
      · obtain ⟨b0, hb0, hQ0⟩ := hcov hd (by simp) hPhd
        have hpos : 1 ≤ countP qs (fun b => P hd && Q b hd) := by
          unfold countP
          have hmem : b0 ∈ qs.filter (fun b => P hd && Q b hd) := by
            rw [List.mem_filter]; exact ⟨hb0, by simp [hPhd, hQ0]⟩
          cases hf : qs.filter (fun b => P hd && Q b hd) with
          | nil => rw [hf] at hmem; nomatch hmem
          | cons _ _ => simp
        have hite : (if P hd = true then 1 else 0) = 1 := by simp [hPhd]
        rw [hite]
        omega
      · have hite : (if P hd = true then 1 else 0) = 0 := by simp [hPhd]
        rw [hite]
        omega
  have hmul : qs.length * countP xs P ≤
      (qs.map (fun b => qs.length * countP xs (fun x => P x && Q b x))).sum := by
    rw [sum_mul_left]
    exact Nat.mul_le_mul_left qs.length hsum_ge
  exact exists_ge_of_sum_ge qs _ _ hqs hmul

theorem countP_cat_split (s m n : Nat) (P : (Fin (m + n) → Fin s) → Bool) :
    countP (allWords s (m + n)) P =
    ((allWords s n).map (fun v => countP (allWords s m) (fun u => P (catWord u v)))).sum := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, allWords, List.map_singleton, List.sum_singleton]
    have hcat : ∀ u : Fin m → Fin s, catWord u (fun i : Fin 0 => nomatch i) = u := by
      intro u; funext i; simp [catWord]
    congr 1; funext u; rw [hcat]
  | succ n ih =>
    change countP ((allWords s (m + n)).flatMap (fun w => (List.finRange s).map (fun a => snoc w a))) P =
           (((allWords s n).flatMap (fun v => (List.finRange s).map (fun a => snoc v a))).map
             (fun v => countP (allWords s m) (fun u => P (catWord u v)))).sum
    rw [countP_flatMap, sum_flatMap]
    have hswap : ∀ (ws : List (Fin (m + n) → Fin s)),
        (ws.map (fun w => countP ((List.finRange s).map (fun a => snoc w a)) P)).sum =
        ((List.finRange s).map (fun a => countP ws (fun w => P (snoc w a)))).sum := by
      intro ws
      induction ws with
      | nil =>
        simp only [List.map_nil, List.sum_nil, countP, List.filter_nil, List.length_nil]
        symm; rw [sum_map_const, Nat.mul_zero]
      | cons w tl ihw =>
        simp only [List.map_cons, List.sum_cons]
        rw [ihw, countP_map]
        have hadd : ∀ (as : List (Fin s)),
            countP as (fun a => P (snoc w a)) + (as.map (fun a => countP tl (fun x => P (snoc x a)))).sum =
            (as.map (fun a => countP (w :: tl) (fun x => P (snoc x a)))).sum := by
          intro as
          induction as with
          | nil => simp [countP]
          | cons a atl iha =>
            simp only [countP_cons, List.map_cons, List.sum_cons] at iha ⊢
            omega
        exact hadd (List.finRange s)
    refine (hswap (allWords s (m + n))).trans ?_
    have hih : (List.finRange s).map (fun a => countP (allWords s (m + n)) (fun w => P (snoc w a))) =
               (List.finRange s).map (fun a =>
                 ((allWords s n).map (fun v => countP (allWords s m) (fun u => P (snoc (catWord u v) a)))).sum) := by
      apply List.map_congr_left
      intro a _
      exact ih (fun w => P (snoc w a))
    rw [hih]
    have hswap2 : ∀ (vs : List (Fin n → Fin s)) (as : List (Fin s)),
        (as.map (fun a => (vs.map (fun v => countP (allWords s m) (fun u => P (snoc (catWord u v) a)))).sum)).sum =
        (vs.map (fun v => ((as.map (fun a => snoc v a)).map (fun v' => countP (allWords s m) (fun u => P (catWord u v')))).sum)).sum := by
      intro vs as
      induction vs with
      | nil =>
        simp only [List.map_nil, List.sum_nil]
        rw [sum_map_const, Nat.mul_zero]
      | cons v tl ihv =>
        simp only [List.map_cons, List.sum_cons, List.map_map]
        have hstep : ∀ (bs : List (Fin s)),
            (bs.map (fun a => countP (allWords s m) (fun u => P (snoc (catWord u v) a)) +
              (tl.map (fun v' => countP (allWords s m) (fun u => P (snoc (catWord u v') a)))).sum)).sum =
            (bs.map (fun a => countP (allWords s m) (fun u => P (catWord u (snoc v a))))).sum +
            (bs.map (fun a => (tl.map (fun v' => countP (allWords s m) (fun u => P (snoc (catWord u v') a)))).sum)).sum := by
          intro bs
          induction bs with
          | nil => simp
          | cons b btl ihb =>
            simp only [List.map_cons, List.sum_cons, ihb, catWord_snoc]
            omega
        exact (hstep as).trans (congrArg _ (by simpa only [List.map_map, Function.comp_def] using ihv))
    exact hswap2 (allWords s n) (List.finRange s)

theorem markov_block_avg (s m n num den : Nat) (hs : 1 ≤ s)
    (P : (Fin (m + n) → Fin s) → Bool)
    (hdens : num * s ^ (m + n) ≤ den * countP (allWords s (m + n)) P) :
    let good : (Fin n → Fin s) → Bool :=
      fun v => decide (num * s ^ m ≤ 2 * den * countP (allWords s m) (fun u => P (catWord u v)))
    num * s ^ n ≤ 2 * den * countP (allWords s n) good := by
  intro good
  have hsplit := countP_cat_split s m n P
  have hbound : ∀ v ∈ allWords s n,
      2 * den * countP (allWords s m) (fun u => P (catWord u v)) ≤
      (if good v then 2 * den * s ^ m else num * s ^ m) := by
    intro v _
    by_cases hg : good v = true
    · simp only [hg, ↓reduceIte]
      have hle : countP (allWords s m) (fun u => P (catWord u v)) ≤ s ^ m := by
        rw [← allWords_length s m]; exact countP_le_length _ _
      exact Nat.mul_le_mul_left (2 * den) hle
    · simp only [hg, Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ (num * s ^ m ≤ 2 * den * countP (allWords s m) (fun u => P (catWord u v))) := by
        intro h; apply hg; simp only [good, decide_eq_true_eq]; exact h
      omega
  have hsum_ub : 2 * den * countP (allWords s (m + n)) P ≤
      ((allWords s n).map (fun v => if good v then 2 * den * s ^ m else num * s ^ m)).sum := by
    rw [hsplit, ← sum_mul_left]
    exact sum_map_le (allWords s n) _ _ hbound
  have hite_sum : ∀ (vs : List (Fin n → Fin s)),
      (vs.map (fun v => if good v then 2 * den * s ^ m else num * s ^ m)).sum ≤
      2 * den * countP vs good * s ^ m + vs.length * (num * s ^ m) := by
    intro vs
    induction vs with
    | nil => simp [countP]
    | cons v tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, countP_cons]
      have h2 : (tl.length + 1) * (num * s ^ m) = tl.length * (num * s ^ m) + num * s ^ m := by
        rw [Nat.add_mul, Nat.one_mul]
      by_cases hg : good v = true
      · have hite1 : (if good v = true then 2 * den * s ^ m else num * s ^ m) = 2 * den * s ^ m := by simp [hg]
        have hite2 : (if good v = true then 1 else 0) = 1 := by simp [hg]
        rw [hite1, hite2]
        have h1 : 2 * den * (countP tl good + 1) * s ^ m =
                  2 * den * countP tl good * s ^ m + 2 * den * s ^ m := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
        rw [h1, h2]; omega
      · have hite1 : (if good v = true then 2 * den * s ^ m else num * s ^ m) = num * s ^ m := by simp [hg]
        have hite2 : (if good v = true then 1 else 0) = 0 := by simp [hg]
        rw [hite1, hite2, Nat.add_zero, h2]; omega
  have hrhs := hite_sum (allWords s n)
  rw [allWords_length s n] at hrhs
  have hlhs : 2 * num * s ^ (m + n) ≤ 2 * den * countP (allWords s (m + n)) P := by
    have := Nat.mul_le_mul_left 2 hdens
    rw [← Nat.mul_assoc, ← Nat.mul_assoc] at this
    exact this
  have hcomb : 2 * num * s ^ (m + n) ≤ 2 * den * countP (allWords s n) good * s ^ m + s ^ n * (num * s ^ m) :=
    Nat.le_trans hlhs (Nat.le_trans hsum_ub hrhs)
  have hpow : s ^ (m + n) = s ^ n * s ^ m := by rw [Nat.pow_add, Nat.mul_comm]
  rw [hpow] at hcomb
  have hrearr : (2 * num * s ^ n) * s ^ m ≤ (2 * den * countP (allWords s n) good + num * s ^ n) * s ^ m := by
    have e1 : 2 * num * (s ^ n * s ^ m) = (2 * num * s ^ n) * s ^ m := (Nat.mul_assoc (2 * num) (s ^ n) (s ^ m)).symm
    have e2 : s ^ n * (num * s ^ m) = (num * s ^ n) * s ^ m := by
      rw [← Nat.mul_assoc, Nat.mul_comm (s ^ n) num]
    rw [Nat.add_mul, ← e1, ← e2]
    exact hcomb
  have hpos : 0 < s ^ m := Nat.pow_pos hs
  have hcancel : 2 * num * s ^ n ≤ 2 * den * countP (allWords s n) good + num * s ^ n :=
    Nat.le_of_mul_le_mul_right hrearr hpos
  have h2eq : 2 * num * s ^ n = num * s ^ n + num * s ^ n := by
    rw [Nat.mul_assoc, Nat.two_mul]
  rw [h2eq] at hcancel
  omega

theorem extract_fixed_line {s n num den : Nat} (hs : 1 ≤ s) (hnum : 1 ≤ num) (hden : 1 ≤ den)
    (D : Nat → Nat → Nat) (hD : DHJOracle s D)
    (P : (Fin (D num (2 * den) + n) → Fin s) → Bool)
    (hdens : num * s ^ (D num (2 * den) + n) ≤ den * countP (allWords s (D num (2 * den) + n)) P) :
    let m := D num (2 * den)
    ∃ r0 : Fin m → Option (Fin s), isActive r0 ∧
      let V' : (Fin n → Fin s) → Bool :=
        fun v => (List.finRange s).all (fun a => P (catWord (evalRoot r0 a) v))
      num * s ^ n ≤ 2 * den * (s + 1) ^ m * countP (allWords s n) V' := by
  intro m
  let good : (Fin n → Fin s) → Bool :=
    fun v => decide (num * s ^ m ≤ 2 * den * countP (allWords s m) (fun u => P (catWord u v)))
  have hgood : num * s ^ n ≤ 2 * den * countP (allWords s n) good :=
    markov_block_avg s m n num den hs P hdens
  let Q : (Fin m → Option (Fin s)) → (Fin n → Fin s) → Bool :=
    fun r0 v =>
      (List.finRange m).any (fun i => r0 i == none) &&
      (List.finRange s).all (fun a => P (catWord (evalRoot r0 a) v))
  have hcov : ∀ v ∈ allWords s n, good v = true →
      ∃ r0 ∈ allOptionWords s m, Q r0 v = true := by
    intro v _ hgv
    have hge : num * s ^ m ≤ 2 * den * countP (allWords s m) (fun u => P (catWord u v)) := by
      simp only [good, decide_eq_true_eq] at hgv; exact hgv
    obtain ⟨r0, hact, hline⟩ := hD num (2 * den) hnum (by omega) (fun u => P (catWord u v)) hge
    refine ⟨r0, mem_allOptionWords s m r0, ?_⟩
    simp only [Q, Bool.and_eq_true, List.any_eq_true, List.all_eq_true]
    refine ⟨?_, fun a _ => hline a⟩
    obtain ⟨i0, hi0⟩ := hact
    exact ⟨i0, List.mem_finRange i0, by simp [hi0]⟩
  have hne : allOptionWords s m ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [allOptionWords_length, List.length_nil] at this
    have hpos : 0 < (s + 1) ^ m := Nat.pow_pos (by omega)
    omega
  obtain ⟨r0, _, hr0⟩ := cover_pigeonhole (allWords s n) (allOptionWords s m) hne good Q hcov
  rw [allOptionWords_length s m] at hr0
  have hdens_r0 : num * s ^ n ≤ 2 * den * (s + 1) ^ m *
      countP (allWords s n) (fun v => good v && Q r0 v) := by
    have h1 := Nat.mul_le_mul_left (2 * den) hr0
    rw [← Nat.mul_assoc] at h1
    exact Nat.le_trans hgood h1
  have hcnt_pos : 1 ≤ countP (allWords s n) (fun v => good v && Q r0 v) := by
    have hpos : 1 ≤ num * s ^ n := Nat.mul_pos hnum (Nat.pow_pos hs)
    cases h0 : countP (allWords s n) (fun v => good v && Q r0 v) with
    | zero => rw [h0, Nat.mul_zero] at hdens_r0; omega
    | succ _ => omega
  have hact_r0 : isActive r0 := by
    cases hf : (allWords s n).filter (fun v => good v && Q r0 v) with
    | nil => unfold countP at hcnt_pos; rw [hf] at hcnt_pos; simp at hcnt_pos
    | cons v0 _ =>
      have hmem : v0 ∈ (allWords s n).filter (fun v => good v && Q r0 v) := by rw [hf]; simp
      rw [List.mem_filter] at hmem
      have hQ := (Bool.and_eq_true _ _).mp hmem.2
      have hQ2 := (Bool.and_eq_true _ _).mp hQ.2
      obtain ⟨i0, _, hi0⟩ := List.any_eq_true.mp hQ2.1
      exact ⟨i0, eq_of_beq hi0⟩
  let V' : (Fin n → Fin s) → Bool :=
    fun v => (List.finRange s).all (fun a => P (catWord (evalRoot r0 a) v))
  have hmono : countP (allWords s n) (fun v => good v && Q r0 v) ≤ countP (allWords s n) V' := by
    have hle : ∀ (xs : List (Fin n → Fin s)),
        countP xs (fun v => good v && Q r0 v) ≤ countP xs V' := by
      intro xs
      induction xs with
      | nil => simp [countP]
      | cons hd tl ih =>
        rw [countP_cons, countP_cons]
        by_cases h1 : (good hd && Q r0 hd) = true
        · have hV : V' hd = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h1).2).2
          have e1 : (if (good hd && Q r0 hd) = true then 1 else 0) = 1 := by simp [h1]
          have e2 : (if V' hd = true then 1 else 0) = 1 := by simp [hV]
          rw [e1, e2]; omega
        · have e1 : (if (good hd && Q r0 hd) = true then 1 else 0) = 0 := by simp [h1]
          rw [e1]; omega
    exact hle (allWords s n)
  exact ⟨r0, hact_r0, Nat.le_trans hdens_r0 (Nat.mul_le_mul_left _ hmono)⟩

/-! ## Theorem 1A: Recursive Block-Length Schedule & Full Colour-Focusing Proof -/

/-- Exact remaining-colour recursion using `2 * (den * (rem + 2))` so that every intermediate
    dimension matches `extract_fixed_line` definitionally (`rfl`)! -/
def focusDim (s : Nat) (D : Nat → Nat → Nat) : (rem den : Nat) → Nat
  | 0, _ => 0
  | 1, den => D 1 den
  | rem + 2, den =>
    let m := D 1 (2 * (den * (rem + 2)))
    m + focusDim s D (rem + 1) (2 * (den * (rem + 2)) * (s + 1) ^ m)

structure FocusState (s r rem N_pre N_rem : Nat) (χ : (Fin (N_pre + N_rem) → Fin (s + 1)) → Fin r) where
  allowed : List (Fin r)
  h_allow_len : allowed.length = rem
  pref : Fin N_pre → Fin (s + 1)
  V : (Fin N_rem → Fin s) → Bool
  h_focus : ∀ c : Fin r, c ∉ allowed →
    ∃ ρ : Fin N_pre → Option (Fin (s + 1)),
      isActiveFull ρ ∧
      evalFullRoot ρ ⟨0, by omega⟩ = pref ∧
      ∀ (v : Fin N_rem → Fin s), V v = true → ∀ a : Fin s,
        χ (catWord (evalFullRoot ρ (liftLetter a)) (fun i => liftLetter (v i))) = c

private theorem catWord_assoc_eq {α : Type} {a b c : Nat}
    (u : Fin a → α) (v : Fin b → α) (w : Fin c → α) :
    ∀ i : Fin (a + (b + c)),
      catWord u (catWord v w) i =
      catWord (catWord u v) w ⟨i.1, by omega⟩ := by
  intro i
  simp only [catWord]
  by_cases h1 : i.1 < a
  · have h2 : i.1 < a + b := by omega
    simp only [h1, h2, ↓reduceDIte]
  · by_cases h2 : i.1 < a + b
    · have h3 : i.1 - a < b := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
    · have h3 : ¬ i.1 - a < b := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      congr 1; apply Fin.ext; simp; omega

private theorem lift_evalRoot {s m : Nat} (r0 : Fin m → Option (Fin s)) (a : Fin s) :
    (fun i => liftLetter (evalRoot r0 a i)) = evalFullRoot (liftRoot r0) (liftLetter a) := by
  funext i
  simp only [evalRoot, evalFullRoot, liftRoot]
  cases r0 i <;> rfl

theorem focus_avoids_forbidden {s r rem N_pre N_rem : Nat}
    {χ : (Fin (N_pre + N_rem) → Fin (s + 1)) → Fin r}
    (h_no_mono : ∀ ρ : Fin (N_pre + N_rem) → Option (Fin (s + 1)), isActiveFull ρ →
      ∃ a1 a2 : Fin (s + 1), χ (evalFullRoot ρ a1) ≠ χ (evalFullRoot ρ a2))
    (st : FocusState s r rem N_pre N_rem χ)
    (v : Fin N_rem → Fin s) (hv : st.V v = true) :
    χ (catWord st.pref (fun i => liftLetter (v i))) ∈ st.allowed := by
  apply Classical.byContradiction
  intro hnot
  let c := χ (catWord st.pref (fun i => liftLetter (v i)))
  obtain ⟨ρ, hact, h0, hcol⟩ := st.h_focus c hnot
  let ρ_full : Fin (N_pre + N_rem) → Option (Fin (s + 1)) :=
    catWord ρ (fun i => some (liftLetter (v i)))
  have hact_full : isActiveFull ρ_full := by
    obtain ⟨i0, hi0⟩ := hact
    refine ⟨⟨i0.1, by omega⟩, ?_⟩
    simp only [ρ_full, catWord, i0.2, ↓reduceDIte, hi0]
  obtain ⟨a1, a2, hne⟩ := h_no_mono ρ_full hact_full
  have heval_c : ∀ a : Fin (s + 1), χ (evalFullRoot ρ_full a) = c := by
    intro a
    have hword : evalFullRoot ρ_full a = catWord (evalFullRoot ρ a) (fun i => liftLetter (v i)) := by
      funext i
      simp only [evalFullRoot, ρ_full, catWord]
      by_cases h : i.1 < N_pre <;> simp [h]
    rw [hword]
    by_cases ha0 : a.1 = 0
    · have haeq : a = ⟨0, by omega⟩ := Fin.ext ha0
      rw [haeq, h0]
    · let a' : Fin s := ⟨a.1 - 1, by omega⟩
      have haeq : a = liftLetter a' := Fin.ext (by simp [liftLetter, a']; omega)
      rw [haeq]
      exact hcol v hv a'
  exact hne ((heval_c a1).trans (heval_c a2).symm)

private theorem erase_length_of_mem {α : Type} [DecidableEq α] (xs : List α) (x : α)
    (hmem : x ∈ xs) : (xs.erase x).length + 1 = xs.length := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    simp only [List.erase_cons]
    by_cases h : hd == x
    · simp only [h, ↓reduceIte, List.length_cons]
    · have hne : hd ≠ x := fun he => h (by simp [he])
      have htl : x ∈ tl := by
        rcases List.mem_cons.mp hmem with rfl | h'
        · exact absurd rfl hne
        · exact h'
      simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := ih htl; omega

private theorem mem_of_not_mem_erase {α : Type} [DecidableEq α] (xs : List α) (x y : α)
    (hy : y ∈ xs) (hne : y ≠ x) : y ∈ xs.erase x := by
  induction xs with
  | nil => nomatch hy
  | cons hd tl ih =>
    simp only [List.erase_cons]
    by_cases h : hd == x
    · have heq : hd = x := eq_of_beq h
      simp only [h, ↓reduceIte]
      rcases List.mem_cons.mp hy with rfl | htl
      · exact absurd heq hne
      · exact htl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hy with rfl | htl
      · simp
      · exact List.mem_cons_of_mem hd (ih htl)

theorem focus_induction (s r : Nat) (hs : 1 ≤ s) (D : Nat → Nat → Nat) (hD : DHJOracle s D) :
    ∀ (rem : Nat), 1 ≤ rem → ∀ (den : Nat), 1 ≤ den → ∀ (N_pre : Nat)
      (χ : (Fin (N_pre + focusDim s D rem den) → Fin (s + 1)) → Fin r),
      (∀ ρ : Fin (N_pre + focusDim s D rem den) → Option (Fin (s + 1)), isActiveFull ρ →
        ∃ a1 a2 : Fin (s + 1), χ (evalFullRoot ρ a1) ≠ χ (evalFullRoot ρ a2)) →
      ∀ (st : FocusState s r rem N_pre (focusDim s D rem den) χ),
        s ^ (focusDim s D rem den) ≤ den * countP (allWords s (focusDim s D rem den)) st.V →
        False
  | 0, hrem, _, _, _, _, _, _, _ => by omega
  | 1, _, den, hden, N_pre, χ, h_no_mono, st, hdens => by
    dsimp only [focusDim] at χ h_no_mono st hdens
    have hdens1 : 1 * s ^ (D 1 den) ≤ den * countP (allWords s (D 1 den)) st.V := by
      simpa only [Nat.one_mul] using hdens
    obtain ⟨r0, hact_r0, hline_r0⟩ := hD 1 den (by omega) hden st.V hdens1
    cases hall : st.allowed with
    | nil => have := st.h_allow_len; rw [hall] at this; simp at this
    | cons c0 tl =>
      have htl_nil : tl = [] := by
        have := st.h_allow_len; rw [hall] at this; simp at this; exact this
      subst htl_nil
      have hc0 : ∀ a : Fin s,
          χ (catWord st.pref (fun i => liftLetter (evalRoot r0 a i))) = c0 := by
        intro a
        have hmem := focus_avoids_forbidden h_no_mono st (evalRoot r0 a) (hline_r0 a)
        rw [hall] at hmem
        exact List.mem_singleton.mp hmem
      let w0 : Fin (N_pre + D 1 den) → Fin (s + 1) :=
        catWord st.pref (evalFullRoot (liftRoot r0) ⟨0, by omega⟩)
      let cw := χ w0
      by_cases hcw : cw = c0
      · let ρ0 : Fin (N_pre + D 1 den) → Option (Fin (s + 1)) :=
          catWord (fun i => some (st.pref i)) (liftRoot r0)
        have hact0 : isActiveFull ρ0 := by
          obtain ⟨i0, hi0⟩ := hact_r0
          refine ⟨⟨N_pre + i0.1, by omega⟩, ?_⟩
          simp only [ρ0, catWord]
          have hnot : ¬ (N_pre + i0.1 < N_pre) := by omega
          simp only [hnot, ↓reduceDIte]
          have hidx : (⟨N_pre + i0.1 - N_pre, by omega⟩ : Fin (D 1 den)) = i0 := Fin.ext (by simp)
          rw [hidx]; simp [liftRoot, hi0]
        obtain ⟨a1, a2, hne⟩ := h_no_mono ρ0 hact0
        have heval : ∀ a : Fin (s + 1), χ (evalFullRoot ρ0 a) = c0 := by
          intro a
          have hword : evalFullRoot ρ0 a = catWord st.pref (evalFullRoot (liftRoot r0) a) := by
            funext i
            simp only [evalFullRoot, ρ0, catWord]
            by_cases h : i.1 < N_pre <;> simp [h]
          rw [hword]
          by_cases ha0 : a.1 = 0
          · have haeq : a = ⟨0, by omega⟩ := Fin.ext ha0
            rw [haeq]; exact hcw
          · let a' : Fin s := ⟨a.1 - 1, by omega⟩
            have haeq : a = liftLetter a' := Fin.ext (by simp [liftLetter, a']; omega)
            rw [haeq, ← lift_evalRoot r0 a']
            exact hc0 a'
        exact hne ((heval a1).trans (heval a2).symm)
      · have hnot_mem : cw ∉ st.allowed := by rw [hall]; simp [hcw]
        obtain ⟨ρ_c, hact_c, h0_c, hcol_c⟩ := st.h_focus cw hnot_mem
        let ρ_comb : Fin (N_pre + D 1 den) → Option (Fin (s + 1)) := catWord ρ_c (liftRoot r0)
        have hact_comb : isActiveFull ρ_comb := by
          obtain ⟨i0, hi0⟩ := hact_c
          refine ⟨⟨i0.1, by omega⟩, ?_⟩
          simp only [ρ_comb, catWord, i0.2, ↓reduceDIte, hi0]
        obtain ⟨a1, a2, hne⟩ := h_no_mono ρ_comb hact_comb
        have heval : ∀ a : Fin (s + 1), χ (evalFullRoot ρ_comb a) = cw := by
          intro a
          have hword : evalFullRoot ρ_comb a = catWord (evalFullRoot ρ_c a) (evalFullRoot (liftRoot r0) a) := by
            funext i
            simp only [evalFullRoot, ρ_comb, catWord]
            by_cases h : i.1 < N_pre <;> simp [h]
          rw [hword]
          by_cases ha0 : a.1 = 0
          · have haeq : a = ⟨0, by omega⟩ := Fin.ext ha0
            rw [haeq, h0_c]
          · let a' : Fin s := ⟨a.1 - 1, by omega⟩
            have haeq : a = liftLetter a' := Fin.ext (by simp [liftLetter, a']; omega)
            rw [haeq, ← lift_evalRoot r0 a']
            exact hcol_c (evalRoot r0 a') (hline_r0 a') a'
        exact hne ((heval a1).trans (heval a2).symm)
  | rem + 2, _, den, hden, N_pre, χ, h_no_mono, st, hdens => by
    dsimp only [focusDim] at χ h_no_mono st hdens
    let m := D 1 (2 * (den * (rem + 2)))
    let N_next := focusDim s D (rem + 1) (2 * (den * (rem + 2)) * (s + 1) ^ m)
    have hallow_ne : st.allowed ≠ [] := by
      intro h; have := st.h_allow_len; rw [h] at this; simp at this
    let Qcol : Fin r → (Fin (m + N_next) → Fin s) → Bool :=
      fun c v => χ (catWord st.pref (fun i => liftLetter (v i))) == c
    have hcov_col : ∀ v ∈ allWords s (m + N_next), st.V v = true →
        ∃ c ∈ st.allowed, Qcol c v = true := by
      intro v _ hv
      refine ⟨χ (catWord st.pref (fun i => liftLetter (v i))),
        focus_avoids_forbidden h_no_mono st v hv, by simp [Qcol]⟩
    obtain ⟨c0, hc0_mem, hc0_cnt⟩ :=
      cover_pigeonhole (allWords s (m + N_next)) st.allowed hallow_ne st.V Qcol hcov_col
    rw [st.h_allow_len] at hc0_cnt
    let P_c0 : (Fin (m + N_next) → Fin s) → Bool := fun v => st.V v && Qcol c0 v
    have hdens_c0 : 1 * s ^ (m + N_next) ≤ (den * (rem + 2)) * countP (allWords s (m + N_next)) P_c0 := by
      have h1 : den * countP (allWords s (m + N_next)) st.V ≤
                (den * (rem + 2)) * countP (allWords s (m + N_next)) P_c0 :=
        Nat.le_trans (Nat.mul_le_mul_left den hc0_cnt)
          (Nat.le_of_eq (Nat.mul_assoc den (rem + 2) (countP (allWords s (m + N_next)) P_c0)).symm)
      rw [Nat.one_mul]
      exact Nat.le_trans hdens h1
    have hden' : 1 ≤ den * (rem + 2) := Nat.mul_pos hden (by omega)
    obtain ⟨r0, hact_r0, hV'_dens⟩ :=
      extract_fixed_line hs (by omega) hden' D hD P_c0 hdens_c0
    let V_next : (Fin N_next → Fin s) → Bool :=
      fun v => (List.finRange s).all (fun a => P_c0 (catWord (evalRoot r0 a) v))
    have hdens_next : s ^ N_next ≤ (2 * (den * (rem + 2)) * (s + 1) ^ m) * countP (allWords s N_next) V_next := by
      simpa only [Nat.one_mul] using hV'_dens
    let χ_next : (Fin ((N_pre + m) + N_next) → Fin (s + 1)) → Fin r :=
      fun w => χ (fun i => w ⟨i.1, Nat.lt_of_lt_of_eq i.2 (Nat.add_assoc N_pre m N_next).symm⟩)
    have h_no_mono_next : ∀ ρ : Fin ((N_pre + m) + N_next) → Option (Fin (s + 1)), isActiveFull ρ →
        ∃ a1 a2 : Fin (s + 1), χ_next (evalFullRoot ρ a1) ≠ χ_next (evalFullRoot ρ a2) := by
      intro ρ hact
      let ρ' : Fin (N_pre + (m + N_next)) → Option (Fin (s + 1)) :=
        fun i => ρ ⟨i.1, Nat.lt_of_lt_of_eq i.2 (Nat.add_assoc N_pre m N_next).symm⟩
      have hact' : isActiveFull ρ' := by
        obtain ⟨i0, hi0⟩ := hact
        exact ⟨⟨i0.1, Nat.lt_of_lt_of_eq i0.2 (Nat.add_assoc N_pre m N_next)⟩, by simp only [ρ']; exact hi0⟩
      obtain ⟨a1, a2, hne⟩ := h_no_mono ρ' hact'
      refine ⟨a1, a2, ?_⟩
      intro heq
      apply hne
      have h1 : evalFullRoot ρ' a1 = (fun i => evalFullRoot ρ a1 ⟨i.1, Nat.lt_of_lt_of_eq i.2 (Nat.add_assoc N_pre m N_next).symm⟩) := by
        funext i; simp only [evalFullRoot, ρ']
      have h2 : evalFullRoot ρ' a2 = (fun i => evalFullRoot ρ a2 ⟨i.1, Nat.lt_of_lt_of_eq i.2 (Nat.add_assoc N_pre m N_next).symm⟩) := by
        funext i; simp only [evalFullRoot, ρ']
      rw [h1, h2]; exact heq
    let pref_next : Fin (N_pre + m) → Fin (s + 1) :=
      catWord st.pref (evalFullRoot (liftRoot r0) ⟨0, by omega⟩)
    let st_next : FocusState s r (rem + 1) (N_pre + m) N_next χ_next := {
      allowed := st.allowed.erase c0
      h_allow_len := by
        have hlen := erase_length_of_mem st.allowed c0 hc0_mem
        rw [st.h_allow_len] at hlen; omega
      pref := pref_next
      V := V_next
      h_focus := by
        intro c hc_not
        by_cases hcc0 : c = c0
        · subst hcc0
          refine ⟨catWord (fun i => some (st.pref i)) (liftRoot r0), ?_, ?_, ?_⟩
          · obtain ⟨i0, hi0⟩ := hact_r0
            refine ⟨⟨N_pre + i0.1, by omega⟩, ?_⟩
            simp only [catWord]
            have hnot : ¬ (N_pre + i0.1 < N_pre) := by omega
            simp only [hnot, ↓reduceDIte]
            have hidx : (⟨N_pre + i0.1 - N_pre, by omega⟩ : Fin m) = i0 := Fin.ext (by simp)
            rw [hidx]; simp [liftRoot, hi0]
          · funext i
            simp only [evalFullRoot, pref_next, catWord]
            by_cases h : i.1 < N_pre <;> simp [h]
          · intro v hv a
            have hPa : P_c0 (catWord (evalRoot r0 a) v) = true :=
              (List.all_eq_true.mp hv) a (List.mem_finRange a)
            have hQ := ((Bool.and_eq_true _ _).mp hPa).2
            have hcol : χ (catWord st.pref (fun i => liftLetter (catWord (evalRoot r0 a) v i))) = c :=
              eq_of_beq hQ
            rw [← hcol]
            change χ _ = χ _
            congr 1; funext i
            have hassoc := catWord_assoc_eq st.pref (evalFullRoot (liftRoot r0) (liftLetter a)) (fun j => liftLetter (v j)) i
            have h1 : (fun j => liftLetter (catWord (evalRoot r0 a) v j)) =
                      catWord (evalFullRoot (liftRoot r0) (liftLetter a)) (fun j => liftLetter (v j)) := by
              funext j
              dsimp only [catWord]
              by_cases hj : j.1 < D 1 (2 * (den * (rem + 2)))
              · simp only [hj, ↓reduceDIte]
                exact congrFun (lift_evalRoot r0 a) ⟨j.1, hj⟩
              · simp only [hj, ↓reduceDIte]
            rw [h1, hassoc]
            simp only [evalFullRoot, catWord]
            by_cases hi1 : i.1 < N_pre + m
            · have hi1' : i.1 < N_pre + D 1 (2 * (den * (rem + 2))) := hi1
              simp only [hi1, hi1', ↓reduceDIte]
              by_cases hi2 : i.1 < N_pre
              · simp only [hi2, ↓reduceDIte]
              · simp only [hi2, ↓reduceDIte]
            · have hi1' : ¬ (i.1 < N_pre + D 1 (2 * (den * (rem + 2)))) := hi1
              simp only [hi1, hi1', ↓reduceDIte]
              rfl
        · have hc_not_old : c ∉ st.allowed := fun hmem => hc_not (mem_of_not_mem_erase st.allowed c0 c hmem hcc0)
          obtain ⟨ρ_c, hact_c, h0_c, hcol_c⟩ := st.h_focus c hc_not_old
          refine ⟨catWord ρ_c (liftRoot r0), ?_, ?_, ?_⟩
          · obtain ⟨i0, hi0⟩ := hact_c
            refine ⟨⟨i0.1, by omega⟩, ?_⟩
            simp only [catWord, i0.2, ↓reduceDIte, hi0]
          · funext i
            simp only [evalFullRoot, pref_next, catWord]
            by_cases h : i.1 < N_pre
            · simp only [h, ↓reduceDIte]; exact congrFun h0_c ⟨i.1, h⟩
            · simp only [h, ↓reduceDIte]
          · intro v hv a
            have hPa : P_c0 (catWord (evalRoot r0 a) v) = true :=
              (List.all_eq_true.mp hv) a (List.mem_finRange a)
            have hV : st.V (catWord (evalRoot r0 a) v) = true := ((Bool.and_eq_true _ _).mp hPa).1
            have hcol := hcol_c (catWord (evalRoot r0 a) v) hV a
            rw [← hcol]
            change χ _ = χ _
            congr 1; funext i
            have hassoc := catWord_assoc_eq (evalFullRoot ρ_c (liftLetter a))
              (evalFullRoot (liftRoot r0) (liftLetter a)) (fun j => liftLetter (v j)) i
            have h1 : (fun j => liftLetter (catWord (evalRoot r0 a) v j)) =
                      catWord (evalFullRoot (liftRoot r0) (liftLetter a)) (fun j => liftLetter (v j)) := by
              funext j
              dsimp only [catWord]
              by_cases hj : j.1 < D 1 (2 * (den * (rem + 2)))
              · simp only [hj, ↓reduceDIte]
                exact congrFun (lift_evalRoot r0 a) ⟨j.1, hj⟩
              · simp only [hj, ↓reduceDIte]
            rw [h1, hassoc]
            simp only [evalFullRoot, catWord]
            by_cases hi1 : i.1 < N_pre + m
            · have hi1' : i.1 < N_pre + D 1 (2 * (den * (rem + 2))) := hi1
              simp only [hi1, hi1', ↓reduceDIte]
              by_cases hi2 : i.1 < N_pre
              · simp only [hi2, ↓reduceDIte]
              · simp only [hi2, ↓reduceDIte]
            · have hi1' : ¬ (i.1 < N_pre + D 1 (2 * (den * (rem + 2)))) := hi1
              simp only [hi1, hi1', ↓reduceDIte]
              rfl
    }
    have hden_next : 1 ≤ 2 * (den * (rem + 2)) * (s + 1) ^ m :=
      Nat.mul_pos (Nat.mul_pos (by omega) hden') (Nat.pow_pos (by omega))
    exact focus_induction s r hs D hD (rem + 1) (by omega)
      (2 * (den * (rem + 2)) * (s + 1) ^ m) hden_next (N_pre + m) χ_next h_no_mono_next st_next hdens_next

/-- **THEOREM 1A (Full Black-Box `DHJ(t - 1) → HJ(t, r)` Upper Bound):**
    For EVERY `s ≥ 1` (`t = s + 1`), EVERY `r ≥ 1`, and ANY density Hales–Jewett oracle `D` for `[s]`,
    every `r`-colouring `χ` of `[s + 1]^{focusDim s D r 1}` contains a monochromatic active
    combinatorial line! -/
theorem dhj_implies_hj_upper (s r : Nat) (hs : 1 ≤ s) (hr : 1 ≤ r)
    (D : Nat → Nat → Nat) (hD : DHJOracle s D)
    (χ : (Fin (focusDim s D r 1) → Fin (s + 1)) → Fin r) :
    ∃ ρ : Fin (focusDim s D r 1) → Option (Fin (s + 1)), isActiveFull ρ ∧
      ∀ a1 a2 : Fin (s + 1), χ (evalFullRoot ρ a1) = χ (evalFullRoot ρ a2) := by
  apply Classical.byContradiction
  intro hno
  have h_no_mono : ∀ ρ : Fin (0 + focusDim s D r 1) → Option (Fin (s + 1)), isActiveFull ρ →
      ∃ a1 a2 : Fin (s + 1),
        χ (fun i => evalFullRoot ρ a1 ⟨i.1, by omega⟩) ≠
        χ (fun i => evalFullRoot ρ a2 ⟨i.1, by omega⟩) := by
    intro ρ hact
    let ρ' : Fin (focusDim s D r 1) → Option (Fin (s + 1)) := fun i => ρ ⟨i.1, by omega⟩
    have hact' : isActiveFull ρ' := by
      obtain ⟨i0, hi0⟩ := hact
      exact ⟨⟨i0.1, by omega⟩, by simp only [ρ']; exact hi0⟩
    apply Classical.byContradiction
    intro hall
    apply hno
    refine ⟨ρ', hact', fun a1 a2 => ?_⟩
    apply Classical.byContradiction
    intro hne
    apply hall
    refine ⟨a1, a2, ?_⟩
    have h1 : (fun i => evalFullRoot ρ a1 ⟨i.1, by omega⟩) = evalFullRoot ρ' a1 := by
      funext i; simp only [evalFullRoot, ρ']
    have h2 : (fun i => evalFullRoot ρ a2 ⟨i.1, by omega⟩) = evalFullRoot ρ' a2 := by
      funext i; simp only [evalFullRoot, ρ']
    rw [h1, h2]; exact hne
  let χ0 : (Fin (0 + focusDim s D r 1) → Fin (s + 1)) → Fin r :=
    fun w => χ (fun i => w ⟨i.1, by omega⟩)
  let st0 : FocusState s r r 0 (focusDim s D r 1) χ0 := {
    allowed := List.finRange r
    h_allow_len := List.length_finRange
    pref := fun i => nomatch i
    V := fun _ => true
    h_focus := fun c hnot => absurd (List.mem_finRange c) hnot
  }
  have hdens0 : s ^ (focusDim s D r 1) ≤ 1 * countP (allWords s (focusDim s D r 1)) st0.V := by
    rw [Nat.one_mul]
    have htr : countP (allWords s (focusDim s D r 1)) (fun _ => true) = (allWords s (focusDim s D r 1)).length := by
      unfold countP
      have : ∀ {α : Type} (xs : List α), (xs.filter (fun _ => true)).length = xs.length := by
        intro α xs; induction xs with | nil => rfl | cons _ _ ih => simp [ih]
      exact this _
    rw [htr, allWords_length]
    exact Nat.le_refl _
  exact focus_induction s r hs D hD r hr 1 (by omega) 0 χ0 h_no_mono st0 hdens0

end DHJFocusing
end HJBounds.AsymptoticHJ
