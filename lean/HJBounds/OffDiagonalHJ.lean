import HJBounds.Basic

/-!
# HJBounds.OffDiagonalHJ

Pure-kernel Lean 4.35.0 formalizations (ZERO `sorry`, ZERO `native_decide`, ZERO Mathlib)
for Off-Diagonal Hales–Jewett numbers `HJ(k, ℓ) = HJ(k, ℓ; 2)` as defined in
Conlon, Farnsworth & Robertson (arXiv:2607.18111, July 2026, Definitions 10–11):

  1. **Combinatorial Partial `ℓ`-Lines & Off-Diagonal Colouring Predicates**:
     Red avoids full `k`-lines `L(τ) = {τ(0), ..., τ(k-1)}`, while Blue avoids
     partial contiguous `ℓ`-lines `{τ(i), τ(i+1), ..., τ(i+ℓ-1)}` (`i + ℓ ≤ k`).
     For `ℓ = 2`, `hasBlueAdj2_iff_partial2` proves equivalence with consecutive
     pairs `{τ(a), τ(a+1)}`.
  2. **Off-Diagonal Type-Simplex Lift (`offdiag_simplex_lift`)**:
     Every symmetric colouring `f : (Fin k → Nat) → Fin 2` on `T_n^(k)` avoiding
     Red `k`-corners and Blue adjacent `2`-arcs lifts to an off-diagonal `(k, 2)`-line-free
     colouring of `[k]^n`.
     (Applied to `T_7^(10)`, verified independently in `certificates/off_diagonal/`, this
     yields `HJ(10, 2) ≥ HJ_sym(10, 2) ≥ 8 > 7 = G(10, 2)`, unconditionally refuting
     Conlon–Farnsworth–Robertson Open Question D.)
  3. **Off-Diagonal van der Waerden Projection (`offdiag_oneWeight_lift`)**:
     Formalizes Remark 17 of arXiv:2607.18111 via `w ↦ ∑_i (w i).1`: any 2-colouring
     of `[0, (k - 1) * n]` avoiding Red `k`-APs and Blue `ℓ`-APs lifts to an
     off-diagonal `(k, ℓ)`-line-free colouring of `[k]^n`, connecting Cao (arXiv:2609.31798)
     `w(3, k) ≥ k^{c log k}` to super-polynomial `HJ(k, 3; 2) ≥ ⌊(w(k, 3) - 2)/(k - 1)⌋ + 1`.
-/

namespace HJBounds

/-- A combinatorial root `τ` evaluates to an all-Red (`0`) full `k`-line under `c`. -/
def IsRedFullLine {k n : Nat} (c : Word k n → Fin 2) (τ : Root k n) : Prop :=
  ∀ x : Fin k, c (τ.eval x) = ⟨0, by decide⟩

/-- `c` contains a monochromatic Red (`0`) full combinatorial `k`-line. -/
def HasRedFullLine (k n : Nat) (c : Word k n → Fin 2) : Prop :=
  ∃ τ : Root k n, IsRedFullLine c τ

/-- A combinatorial root `τ` contains a monochromatic Blue (`1`) adjacent `2`-line `{τ(a), τ(a+1)}`. -/
def IsBlueAdj2Line {k n : Nat} (c : Word k n → Fin 2) (τ : Root k n) (a : Fin k) (ha : a.1 + 1 < k) : Prop :=
  c (τ.eval a) = ⟨1, by decide⟩ ∧ c (τ.eval ⟨a.1 + 1, ha⟩) = ⟨1, by decide⟩

/-- `c` contains a monochromatic Blue (`1`) adjacent `2`-line. -/
def HasBlueAdj2Line (k n : Nat) (c : Word k n → Fin 2) : Prop :=
  ∃ τ : Root k n, ∃ a : Fin k, ∃ ha : a.1 + 1 < k, IsBlueAdj2Line c τ a ha

/-- `c` contains a monochromatic Blue (`1`) partial `ℓ`-line `{τ(i), ..., τ(i+ℓ-1)}`. -/
def HasBluePartialLine (k l n : Nat) (c : Word k n → Fin 2) : Prop :=
  ∃ τ : Root k n, ∃ i : Nat, ∃ hi : i + l ≤ k,
    ∀ j : Fin l, c (τ.eval ⟨i + j.1, by omega⟩) = ⟨1, by decide⟩

/-- Lower bound witness for Conlon–Farnsworth–Robertson off-diagonal `HJ(k, ℓ) > n`. -/
def HJOffDiagLower (k l n : Nat) : Prop :=
  ∃ c : Word k n → Fin 2, ¬ HasRedFullLine k n c ∧ ¬ HasBluePartialLine k l n c

/-- Lower bound witness for `HJ(k, 2) > n` formulated directly with adjacent `2`-lines. -/
def HJOffDiag2Lower (k n : Nat) : Prop :=
  ∃ c : Word k n → Fin 2, ¬ HasRedFullLine k n c ∧ ¬ HasBlueAdj2Line k n c

/-- Adjacent Blue `2`-lines coincide exactly with partial Blue `2`-lines of Definition 10. -/
theorem hasBlueAdj2_iff_partial2 (k n : Nat) (c : Word k n → Fin 2) :
    HasBlueAdj2Line k n c ↔ HasBluePartialLine k 2 n c := by
  constructor
  · rintro ⟨τ, a, ha, h0, h1⟩
    refine ⟨τ, a.1, by omega, fun j => ?_⟩
    rcases j with ⟨jv, hjv⟩
    match jv with
    | 0 =>
      have heq : (⟨a.1 + 0, by omega⟩ : Fin k) = a := Fin.ext (by simp)
      rw [heq]; exact h0
    | 1 => exact h1
    | _ + 2 => omega
  · rintro ⟨τ, i, hi, hj⟩
    refine ⟨τ, ⟨i, by omega⟩, by dsimp; omega, ?_, ?_⟩
    · have h0 := hj ⟨0, by decide⟩
      dsimp only at h0
      have heq : (⟨i, by omega⟩ : Fin k) = ⟨i + 0, by omega⟩ := Fin.ext (by simp)
      rw [heq]; exact h0
    · have h1 := hj ⟨1, by decide⟩
      exact h1

/-- **Type-Simplex Off-Diagonal Lift (`HJ(k, 2) ≥ HJ_sym(k, 2) > n`):**
    Any 2-colouring of `T_n^(k)` avoiding Red `k`-corners and Blue adjacent `2`-arcs
    lifts via `letterCount` to an off-diagonal `(k, 2)`-line-free colouring of `[k]^n`. -/
theorem offdiag_simplex_lift {k n : Nat} (f : (Fin k → Nat) → Fin 2)
    (hRed : ∀ (d : Nat) (base : Fin k → Nat),
      1 ≤ d → ((List.finRange k).map base).sum + d = n →
      ¬ ∀ x : Fin k, f (fun a => base a + (if x = a then d else 0)) = ⟨0, by decide⟩)
    (hBlue : ∀ (d : Nat) (base : Fin k → Nat) (a : Fin k) (ha : a.1 + 1 < k),
      1 ≤ d → ((List.finRange k).map base).sum + d = n →
      ¬ (f (fun j => base j + (if a = j then d else 0)) = ⟨1, by decide⟩ ∧
         f (fun j => base j + (if (⟨a.1 + 1, ha⟩ : Fin k) = j then d else 0)) = ⟨1, by decide⟩)) :
    HJOffDiag2Lower k n := by
  refine ⟨fun w => f (letterCount w), ?_, ?_⟩
  · rintro ⟨τ, hτ⟩
    apply hRed τ.scale τ.baseCount (Root.scale_pos τ) (sum_baseCount_add_scale τ)
    intro x
    have hx := hτ x
    dsimp only at hx
    have hfun : letterCount (τ.eval x) = fun a => τ.baseCount a + (if x = a then τ.scale else 0) := by
      funext a
      exact letterCount_eval τ x a
    rwa [hfun] at hx
  · rintro ⟨τ, a, ha, h0, h1⟩
    apply hBlue τ.scale τ.baseCount a ha (Root.scale_pos τ) (sum_baseCount_add_scale τ)
    dsimp only at h0 h1
    have hf0 : letterCount (τ.eval a) = fun j => τ.baseCount j + (if a = j then τ.scale else 0) := by
      funext j
      exact letterCount_eval τ a j
    have hf1 : letterCount (τ.eval ⟨a.1 + 1, ha⟩) =
        fun j => τ.baseCount j + (if (⟨a.1 + 1, ha⟩ : Fin k) = j then τ.scale else 0) := by
      funext j
      exact letterCount_eval τ ⟨a.1 + 1, ha⟩ j
    rw [← hf0, ← hf1]
    exact ⟨h0, h1⟩

/-- **General Off-Diagonal `HJ(k, ℓ)` Type-Simplex Lift (`HJ(k, ℓ) ≥ HJ_sym(k, ℓ) > n`):**
    Any 2-colouring of `T_n^(k)` avoiding Red `k`-corners and Blue contiguous `ℓ`-arcs
    lifts via `letterCount` to an off-diagonal `(k, ℓ)`-line-free colouring of `[k]^n`. -/
theorem offdiag_ell_simplex_lift {k l n : Nat} (f : (Fin k → Nat) → Fin 2)
    (hRed : ∀ (d : Nat) (base : Fin k → Nat),
      1 ≤ d → ((List.finRange k).map base).sum + d = n →
      ¬ ∀ x : Fin k, f (fun a => base a + (if x = a then d else 0)) = ⟨0, by decide⟩)
    (hBlue : ∀ (d : Nat) (base : Fin k → Nat) (i : Nat) (hi : i + l ≤ k),
      1 ≤ d → ((List.finRange k).map base).sum + d = n →
      ¬ ∀ j : Fin l, f (fun a => base a + (if (⟨i + j.1, by omega⟩ : Fin k) = a then d else 0)) = ⟨1, by decide⟩) :
    HJOffDiagLower k l n := by
  refine ⟨fun w => f (letterCount w), ?_, ?_⟩
  · rintro ⟨τ, hτ⟩
    apply hRed τ.scale τ.baseCount (Root.scale_pos τ) (sum_baseCount_add_scale τ)
    intro x
    have hx := hτ x
    dsimp only at hx
    have hfun : letterCount (τ.eval x) = fun a => τ.baseCount a + (if x = a then τ.scale else 0) := by
      funext a
      exact letterCount_eval τ x a
    rwa [hfun] at hx
  · rintro ⟨τ, i, hi, hj⟩
    apply hBlue τ.scale τ.baseCount i hi (Root.scale_pos τ) (sum_baseCount_add_scale τ)
    intro j
    have hjj := hj j
    dsimp only at hjj
    have hfun : letterCount (τ.eval ⟨i + j.1, by omega⟩) =
        fun a => τ.baseCount a + (if (⟨i + j.1, by omega⟩ : Fin k) = a then τ.scale else 0) := by
      funext a
      exact letterCount_eval τ ⟨i + j.1, by omega⟩ a
    rwa [hfun] at hjj

/-- Specialization of `offdiag_ell_simplex_lift` to `ℓ = 3` (`HJ(k, 3) > n`). -/
theorem offdiag_k3_simplex_lift {k n : Nat} (f : (Fin k → Nat) → Fin 2)
    (hRed : ∀ (d : Nat) (base : Fin k → Nat),
      1 ≤ d → ((List.finRange k).map base).sum + d = n →
      ¬ ∀ x : Fin k, f (fun a => base a + (if x = a then d else 0)) = ⟨0, by decide⟩)
    (hBlue3 : ∀ (d : Nat) (base : Fin k → Nat) (i : Nat) (hi : i + 3 ≤ k),
      1 ≤ d → ((List.finRange k).map base).sum + d = n →
      ¬ (f (fun a => base a + (if (⟨i, by omega⟩ : Fin k) = a then d else 0)) = ⟨1, by decide⟩ ∧
         f (fun a => base a + (if (⟨i + 1, by omega⟩ : Fin k) = a then d else 0)) = ⟨1, by decide⟩ ∧
         f (fun a => base a + (if (⟨i + 2, by omega⟩ : Fin k) = a then d else 0)) = ⟨1, by decide⟩)) :
    HJOffDiagLower k 3 n := by
  refine offdiag_ell_simplex_lift f hRed ?_
  intro d base i hi hd hsum hmono
  refine hBlue3 d base i hi hd hsum ⟨?_, ?_, ?_⟩
  · simpa using hmono ⟨0, by decide⟩
  · exact hmono ⟨1, by decide⟩
  · exact hmono ⟨2, by decide⟩

/-- Lower bound witness for the 4-colour off-diagonal number `HJ(3, 3, 2, 2; 4) > n`
    studied by Conlon, Farnsworth & Robertson (arXiv:2607.18111, Section 5.3):
    colours `0, 1` avoid full `3`-lines, while colours `2, 3` avoid contiguous `2`-lines. -/
def HJ4_3322_Lower (n : Nat) : Prop :=
  ∃ c : Word 3 n → Fin 4,
    (∀ col ∈ ([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 4)),
      ∀ τ : Root 3 n, ¬ ∀ x : Fin 3, c (τ.eval x) = col) ∧
    (∀ col ∈ ([⟨2, by decide⟩, ⟨3, by decide⟩] : List (Fin 4)),
      ∀ (τ : Root 3 n) (a : Fin 3) (ha : a.1 + 1 < 3),
        ¬ (c (τ.eval a) = col ∧ c (τ.eval ⟨a.1 + 1, ha⟩) = col))

/-- **4-Colour Multi-Target Simplex Lift (`HJ(3, 3, 2, 2; 4) > n`):**
    Lifts any valid 4-colouring of the triangle simplex `T_n^(3)` to `[3]^n`. -/
theorem offdiag_3322_simplex_lift {n : Nat} (f : (Fin 3 → Nat) → Fin 4)
    (hFull : ∀ col ∈ ([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin 4)),
      ∀ (d : Nat) (base : Fin 3 → Nat),
        1 ≤ d → ((List.finRange 3).map base).sum + d = n →
        ¬ ∀ x : Fin 3, f (fun a => base a + (if x = a then d else 0)) = col)
    (hAdj2 : ∀ col ∈ ([⟨2, by decide⟩, ⟨3, by decide⟩] : List (Fin 4)),
      ∀ (d : Nat) (base : Fin 3 → Nat) (a : Fin 3) (ha : a.1 + 1 < 3),
        1 ≤ d → ((List.finRange 3).map base).sum + d = n →
        ¬ (f (fun j => base j + (if a = j then d else 0)) = col ∧
           f (fun j => base j + (if (⟨a.1 + 1, ha⟩ : Fin 3) = j then d else 0)) = col)) :
    HJ4_3322_Lower n := by
  refine ⟨fun w => f (letterCount w), ?_, ?_⟩
  · intro col hcol τ hmono
    apply hFull col hcol τ.scale τ.baseCount (Root.scale_pos τ) (sum_baseCount_add_scale τ)
    intro x
    have hx := hmono x
    dsimp only at hx
    have hfun : letterCount (τ.eval x) = fun a => τ.baseCount a + (if x = a then τ.scale else 0) := by
      funext a
      exact letterCount_eval τ x a
    rwa [hfun] at hx
  · rintro col hcol τ a ha ⟨h0, h1⟩
    apply hAdj2 col hcol τ.scale τ.baseCount a ha (Root.scale_pos τ) (sum_baseCount_add_scale τ)
    dsimp only at h0 h1
    have hf0 : letterCount (τ.eval a) = fun j => τ.baseCount j + (if a = j then τ.scale else 0) := by
      funext j
      exact letterCount_eval τ a j
    have hf1 : letterCount (τ.eval ⟨a.1 + 1, ha⟩) =
        fun j => τ.baseCount j + (if (⟨a.1 + 1, ha⟩ : Fin 3) = j then τ.scale else 0) := by
      funext j
      exact letterCount_eval τ ⟨a.1 + 1, ha⟩ j
    rw [← hf0, ← hf1]
    exact ⟨h0, h1⟩

private theorem sum_map_mul_fin_le (k : Nat) (hk : 0 < k) (g : Fin k → Nat) :
    ∀ (xs : List (Fin k)), (xs.map (fun a => a.1 * g a)).sum ≤ (k - 1) * (xs.map g).sum
  | [] => by simp
  | hd :: tl => by
    have ih := sum_map_mul_fin_le k hk g tl
    have hhd : hd.1 ≤ k - 1 := by omega
    have hmul : hd.1 * g hd ≤ (k - 1) * g hd := Nat.mul_le_mul_right (g hd) hhd
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

/-- **Off-Diagonal van der Waerden Projection Theorem (Conlon–Farnsworth–Robertson Remark 17):**
    If a 2-colouring `χ : Nat → Fin 2` avoids monochromatic Red `k`-APs and Blue `ℓ`-APs on
    `{0, ..., (k - 1) * n}`, then pulling `χ` back along `w ↦ ∑_i (w i).1` gives `HJOffDiagLower k l n`. -/
theorem offdiag_oneWeight_lift {k l n : Nat} (hk : 0 < k) (hl : 0 < l) (χ : Nat → Fin 2)
    (hRed : ∀ (b d : Nat), 1 ≤ d → b + d * (k - 1) ≤ (k - 1) * n →
      ¬ ∀ x : Fin k, χ (b + d * x.1) = ⟨0, by decide⟩)
    (hBlue : ∀ (b d : Nat), 1 ≤ d → b + d * (l - 1) ≤ (k - 1) * n →
      ¬ ∀ j : Fin l, χ (b + d * j.1) = ⟨1, by decide⟩) :
    HJOffDiagLower k l n := by
  let ω : Fin k → Nat := fun x => x.1
  refine ⟨fun w => χ (weightLevel ω w), ?_, ?_⟩
  · rintro ⟨τ, hτ⟩
    let b := ((List.finRange k).map (fun a => a.1 * τ.baseCount a)).sum
    have hd : 1 ≤ τ.scale := Root.scale_pos τ
    have hsum := sum_baseCount_add_scale τ
    have hble : b ≤ (k - 1) * ((List.finRange k).map τ.baseCount).sum :=
      sum_map_mul_fin_le k hk τ.baseCount (List.finRange k)
    have htot : (k - 1) * ((List.finRange k).map τ.baseCount).sum + (k - 1) * τ.scale = (k - 1) * n := by
      rw [← Nat.mul_add, hsum]
    have hbound : b + τ.scale * (k - 1) ≤ (k - 1) * n := by
      have hm : τ.scale * (k - 1) = (k - 1) * τ.scale := Nat.mul_comm _ _
      omega
    apply hRed b τ.scale hd hbound
    intro x
    have hx := hτ x
    dsimp only at hx
    rwa [weightLevel_eval ω τ x] at hx
  · rintro ⟨τ, i, hi, hj⟩
    let b0 := ((List.finRange k).map (fun a => a.1 * τ.baseCount a)).sum
    have hd : 1 ≤ τ.scale := Root.scale_pos τ
    have hsum := sum_baseCount_add_scale τ
    have hble : b0 ≤ (k - 1) * ((List.finRange k).map τ.baseCount).sum :=
      sum_map_mul_fin_le k hk τ.baseCount (List.finRange k)
    have htot : (k - 1) * ((List.finRange k).map τ.baseCount).sum + (k - 1) * τ.scale = (k - 1) * n := by
      rw [← Nat.mul_add, hsum]
    have hbound0 : b0 + τ.scale * (k - 1) ≤ (k - 1) * n := by
      have hm : τ.scale * (k - 1) = (k - 1) * τ.scale := Nat.mul_comm _ _
      omega
    have hi_le : i + (l - 1) ≤ k - 1 := by omega
    have hbound : (b0 + τ.scale * i) + τ.scale * (l - 1) ≤ (k - 1) * n := by
      have hm1 : τ.scale * i + τ.scale * (l - 1) = τ.scale * (i + (l - 1)) :=
        (Nat.mul_add τ.scale i (l - 1)).symm
      have hm2 : τ.scale * (i + (l - 1)) ≤ τ.scale * (k - 1) :=
        Nat.mul_le_mul_left τ.scale hi_le
      omega
    apply hBlue (b0 + τ.scale * i) τ.scale hd hbound
    intro j
    have hjj := hj j
    dsimp only at hjj
    rw [weightLevel_eval ω τ ⟨i + j.1, by omega⟩] at hjj
    have hexp : b0 + τ.scale * (i + j.1) = (b0 + τ.scale * i) + τ.scale * j.1 := by
      rw [Nat.mul_add, Nat.add_assoc]
    rwa [hexp] at hjj

/-! ## Pure-Kernel Refutation of Generalized Bracket Collapse on `(4, 2; 4)` -/

/-- Explicit linear mod-3 colouring of `[4]^n` (invariant under `S_n`):
    `c(w) = 1` (Blue) iff `∑_a a · count_a(w) ≡ 0 (mod 3)`, else `0` (Red). -/
def periodicMod3_42 (n : Nat) (w : Word 4 n) : Fin 2 :=
  if weightLevel (fun x : Fin 4 => x.1) w % 3 == 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩

private theorem periodicMod3_42_eq_one_iff (n : Nat) (w : Word 4 n) :
    periodicMod3_42 n w = ⟨1, by decide⟩ ↔ weightLevel (fun x : Fin 4 => x.1) w % 3 = 0 := by
  unfold periodicMod3_42
  by_cases h : weightLevel (fun x : Fin 4 => x.1) w % 3 = 0 <;> simp [h]

private theorem periodicMod3_42_eq_zero_iff (n : Nat) (w : Word 4 n) :
    periodicMod3_42 n w = ⟨0, by decide⟩ ↔ weightLevel (fun x : Fin 4 => x.1) w % 3 ≠ 0 := by
  unfold periodicMod3_42
  by_cases h : weightLevel (fun x : Fin 4 => x.1) w % 3 = 0 <;> simp [h]

/-- **Constructive Periodic Bracket `K = 2` Witness for `(4, 2; 4)`:**
    For every `n : Nat`, `periodicMod3_42 n` simultaneously avoids all Red full `4`-lines
    and all Blue adjacent `2`-lines of scale `d ∈ {1, 2}`, proving `κ_all(4, 2; 4) ≥ κ_sym(4, 2; 4) ≥ 2`. -/
theorem offdiag_42_periodic3_bracket2 (n : Nat) :
    (∀ τ : Root 4 n, 1 ≤ τ.scale → τ.scale ≤ 2 → ¬ IsRedFullLine (periodicMod3_42 n) τ) ∧
    (∀ (τ : Root 4 n) (a : Fin 4) (ha : a.1 + 1 < 4), 1 ≤ τ.scale → τ.scale ≤ 2 →
      ¬ IsBlueAdj2Line (periodicMod3_42 n) τ a ha) := by
  let ω : Fin 4 → Nat := fun x => x.1
  constructor
  · intro τ hd1 hd2 hred
    have h0 := (periodicMod3_42_eq_zero_iff n (τ.eval ⟨0, by decide⟩)).mp (hred ⟨0, by decide⟩)
    have h1 := (periodicMod3_42_eq_zero_iff n (τ.eval ⟨1, by decide⟩)).mp (hred ⟨1, by decide⟩)
    have h2 := (periodicMod3_42_eq_zero_iff n (τ.eval ⟨2, by decide⟩)).mp (hred ⟨2, by decide⟩)
    rw [weightLevel_eval ω τ ⟨0, by decide⟩] at h0
    rw [weightLevel_eval ω τ ⟨1, by decide⟩] at h1
    rw [weightLevel_eval ω τ ⟨2, by decide⟩] at h2
    change (_ + τ.scale * 0) % 3 ≠ 0 at h0
    change (_ + τ.scale * 1) % 3 ≠ 0 at h1
    change (_ + τ.scale * 2) % 3 ≠ 0 at h2
    have hsc : τ.scale = 1 ∨ τ.scale = 2 := by omega
    rcases hsc with hs | hs
    · rw [hs] at h0 h1 h2; omega
    · rw [hs] at h0 h1 h2; omega
  · intro τ a ha hd1 hd2 ⟨hb0, hb1⟩
    have h0 := (periodicMod3_42_eq_one_iff n (τ.eval a)).mp hb0
    have h1 := (periodicMod3_42_eq_one_iff n (τ.eval ⟨a.1 + 1, ha⟩)).mp hb1
    rw [weightLevel_eval ω τ a] at h0
    rw [weightLevel_eval ω τ ⟨a.1 + 1, ha⟩] at h1
    change (_ + τ.scale * a.1) % 3 = 0 at h0
    change (_ + τ.scale * (a.1 + 1)) % 3 = 0 at h1
    have hadd : τ.scale * (a.1 + 1) = τ.scale * a.1 + τ.scale := Nat.mul_succ τ.scale a.1
    omega

private inductive B3T where
  | N (c0 c1 c2 c3 : Nat) (t0 t1 : B3T)
  | R (d b0 b1 b2 b3 : Nat)
  | B (d b0 b1 b2 b3 a : Nat)

private def tup4 (c0 c1 c2 c3 : Nat) : Fin 4 → Nat
  | ⟨0, _⟩ => c0
  | ⟨1, _⟩ => c1
  | ⟨2, _⟩ => c2
  | ⟨3, _⟩ => c3

private def cornerPt4 (d b0 b1 b2 b3 x : Nat) : Nat × Nat × Nat × Nat :=
  (b0 + (if x == 0 then d else 0),
   b1 + (if x == 1 then d else 0),
   b2 + (if x == 2 then d else 0),
   b3 + (if x == 3 then d else 0))

private theorem tup4_cornerPt4 (d b0 b1 b2 b3 : Nat) (x : Fin 4) :
    let pt := cornerPt4 d b0 b1 b2 b3 x.1
    tup4 pt.1 pt.2.1 pt.2.2.1 pt.2.2.2 =
      fun a => tup4 b0 b1 b2 b3 a + (if x = a then d else 0) := by
  funext ⟨a, ha⟩
  rcases x with ⟨xv, hxv⟩
  match xv, a with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => simp [tup4, cornerPt4]
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
    simp [tup4, cornerPt4]
  | _ + 4, _ => omega
  | _, _ + 4 => omega

private def lookupCtx (ctx : List ((Nat × Nat × Nat × Nat) × Bool)) (pt : Nat × Nat × Nat × Nat) (v : Bool) : Bool :=
  ctx.any (fun p => p.1 == pt && p.2 == v)

private theorem lookupCtx_sound {ctx : List ((Nat × Nat × Nat × Nat) × Bool)}
    {f : (Fin 4 → Nat) → Fin 2}
    (hctx : ∀ p ∈ ctx, f (tup4 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) = if p.2 then ⟨1, by decide⟩ else ⟨0, by decide⟩)
    {pt : Nat × Nat × Nat × Nat} {v : Bool} (h : lookupCtx ctx pt v = true) :
    f (tup4 pt.1 pt.2.1 pt.2.2.1 pt.2.2.2) = if v then ⟨1, by decide⟩ else ⟨0, by decide⟩ := by
  unfold lookupCtx at h
  rw [List.any_eq_true] at h
  rcases h with ⟨p, hp, hpe⟩
  have h1 : p.1 = pt := by
    have : (p.1 == pt) = true := (Bool.and_eq_true _ _).mp hpe |>.1
    exact eq_of_beq this
  have h2 : p.2 = v := by
    have : (p.2 == v) = true := (Bool.and_eq_true _ _).mp hpe |>.2
    exact eq_of_beq this
  have hf := hctx p hp
  rw [h1, h2] at hf
  exact hf

private def B3T.valid (ctx : List ((Nat × Nat × Nat × Nat) × Bool)) : B3T → Bool
  | .N c0 c1 c2 c3 t0 t1 =>
      t0.valid (((c0, c1, c2, c3), false) :: ctx) &&
      t1.valid (((c0, c1, c2, c3), true) :: ctx)
  | .R d b0 b1 b2 b3 =>
      decide (1 ≤ d ∧ d ≤ 3 ∧ b0 + b1 + b2 + b3 + d = 4) &&
      lookupCtx ctx (cornerPt4 d b0 b1 b2 b3 0) false &&
      lookupCtx ctx (cornerPt4 d b0 b1 b2 b3 1) false &&
      lookupCtx ctx (cornerPt4 d b0 b1 b2 b3 2) false &&
      lookupCtx ctx (cornerPt4 d b0 b1 b2 b3 3) false
  | .B d b0 b1 b2 b3 a =>
      decide (1 ≤ d ∧ d ≤ 3 ∧ b0 + b1 + b2 + b3 + d = 4 ∧ a + 1 < 4) &&
      lookupCtx ctx (cornerPt4 d b0 b1 b2 b3 a) true &&
      lookupCtx ctx (cornerPt4 d b0 b1 b2 b3 (a + 1)) true

private theorem sum_tup4 (b0 b1 b2 b3 : Nat) :
    ((List.finRange 4).map (tup4 b0 b1 b2 b3)).sum = b0 + b1 + b2 + b3 := by
  simp [List.finRange, tup4]
  omega

private theorem b3t_sound (f : (Fin 4 → Nat) → Fin 2)
    (hRed : ∀ (d : Nat) (base : Fin 4 → Nat),
      1 ≤ d → d ≤ 3 → ((List.finRange 4).map base).sum + d = 4 →
      ¬ ∀ x : Fin 4, f (fun a => base a + (if x = a then d else 0)) = ⟨0, by decide⟩)
    (hBlue : ∀ (d : Nat) (base : Fin 4 → Nat) (a : Fin 4) (ha : a.1 + 1 < 4),
      1 ≤ d → d ≤ 3 → ((List.finRange 4).map base).sum + d = 4 →
      ¬ (f (fun j => base j + (if a = j then d else 0)) = ⟨1, by decide⟩ ∧
         f (fun j => base j + (if (⟨a.1 + 1, ha⟩ : Fin 4) = j then d else 0)) = ⟨1, by decide⟩))
    (t : B3T) (ctx : List ((Nat × Nat × Nat × Nat) × Bool))
    (hctx : ∀ p ∈ ctx, f (tup4 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) = if p.2 then ⟨1, by decide⟩ else ⟨0, by decide⟩)
    (hv : t.valid ctx = true) : False := by
  induction t generalizing ctx with
  | N c0 c1 c2 c3 t0 t1 ih0 ih1 =>
      simp only [B3T.valid, Bool.and_eq_true] at hv
      match hval : f (tup4 c0 c1 c2 c3) with
      | ⟨0, _⟩ =>
          apply ih0 (((c0, c1, c2, c3), false) :: ctx) ?_ hv.1
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hval
          · exact hctx p hp'
      | ⟨1, _⟩ =>
          apply ih1 (((c0, c1, c2, c3), true) :: ctx) ?_ hv.2
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hval
          · exact hctx p hp'
      | ⟨k + 2, hk⟩ => omega
  | R d b0 b1 b2 b3 =>
      simp only [B3T.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨⟨⟨hd1, hd3, hsum⟩, h0⟩, h1⟩, h2⟩, h3⟩
      apply hRed d (tup4 b0 b1 b2 b3) hd1 hd3 (by rw [sum_tup4]; exact hsum)
      intro ⟨x, hx⟩
      rw [← tup4_cornerPt4 d b0 b1 b2 b3 ⟨x, hx⟩]
      match x with
      | 0 => exact lookupCtx_sound hctx h0
      | 1 => exact lookupCtx_sound hctx h1
      | 2 => exact lookupCtx_sound hctx h2
      | 3 => exact lookupCtx_sound hctx h3
      | _ + 4 => omega
  | B d b0 b1 b2 b3 a =>
      simp only [B3T.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨hd1, hd3, hsum, ha⟩, h0⟩, h1⟩
      apply hBlue d (tup4 b0 b1 b2 b3) ⟨a, by omega⟩ ha hd1 hd3 (by rw [sum_tup4]; exact hsum)
      refine ⟨?_, ?_⟩
      · have hs := lookupCtx_sound hctx h0
        rw [← tup4_cornerPt4 d b0 b1 b2 b3 ⟨a, by omega⟩]
        exact hs
      · have hs := lookupCtx_sound hctx h1
        rw [← tup4_cornerPt4 d b0 b1 b2 b3 ⟨a + 1, ha⟩]
        exact hs

private def tree_42_sym_bracket3 : B3T :=
  (.N 0 0 1 3 (.N 0 0 2 2 (.N 0 1 1 2 (.N 1 0 1 2 (.R 1 0 0 1 2) (.N 1 0 0 3 (.N 1 0 2 1 (.N 1 0 3 0 (.N 1 1 0
  2 (.N 0 1 0 3 (.N 0 2 0 2 (.R 1 0 1 0 2) (.N 2 0 0 2 (.N 0 0 0 4 (.R 1 0 0 0 3) (.N 0 0 3 1 (.N 0 2 1 1 (.N
  0 1 2 1 (.R 1 0 0 2 1) (.N 0 1 3 0 (.N 0 2 2 0 (.N 0 0 4 0 (.R 1 0 0 3 0) (.N 0 3 1 0 (.N 0 3 0 1 (.N 1 2 1
  0 (.R 1 0 2 1 0) (.N 2 1 1 0 (.R 2 0 1 1 0) (.B 1 1 1 1 0 0))) (.B 2 0 1 0 1 1)) (.B 3 0 0 1 0 1))) (.B 2 0
  2 0 0 2)) (.B 1 0 1 2 0 2))) (.B 1 0 2 0 1 2)) (.B 3 0 0 0 1 2))) (.B 2 0 0 0 2 0))) (.N 0 1 2 1 (.N 0 0 3 1
  (.R 1 0 0 2 1) (.N 0 2 1 1 (.N 0 0 0 4 (.N 0 1 3 0 (.N 0 0 4 0 (.N 0 3 0 1 (.N 1 1 1 1 (.R 1 0 1 1 1) (.N 1
  1 2 0 (.N 1 2 0 1 (.N 0 2 0 2 (.R 1 0 2 0 1) (.N 0 2 2 0 (.R 1 0 1 2 0) (.B 2 0 2 0 0 2))) (.B 1 1 1 0 1 1))
  (.B 1 1 1 1 0 2))) (.B 3 0 0 0 1 1)) (.B 1 0 0 3 0 2)) (.B 3 0 1 0 0 2)) (.B 3 0 0 0 1 2)) (.B 2 0 0 1 1
  1))) (.B 2 0 1 0 1 2))) (.B 1 1 0 0 2 1)) (.B 2 1 0 1 0 2)) (.B 1 1 0 1 1 2)) (.B 1 1 0 0 2 2))) (.N 1 0 1 2
  (.N 0 1 0 3 (.N 0 1 2 1 (.N 0 1 3 0 (.N 0 2 0 2 (.N 0 0 0 4 (.N 1 0 0 3 (.R 1 0 0 0 3) (.N 1 0 2 1 (.N 0 0 3
  1 (.R 1 0 0 2 1) (.N 0 3 0 1 (.N 0 2 1 1 (.N 1 0 3 0 (.N 0 0 4 0 (.N 1 2 0 1 (.R 1 0 2 0 1) (.N 2 1 0 1 (.R
  2 0 1 0 1) (.B 1 1 1 0 1 0))) (.B 1 0 0 3 0 2)) (.B 3 1 0 0 0 2)) (.B 2 0 0 1 1 1)) (.B 3 0 0 0 1 1))) (.B 2
  1 0 0 1 2))) (.N 0 0 3 1 (.N 1 0 2 1 (.R 1 0 0 2 1) (.N 1 0 0 3 (.N 1 0 3 0 (.N 1 1 1 1 (.N 1 2 0 1 (.N 0 0
  4 0 (.R 1 0 0 3 0) (.N 0 2 2 0 (.N 0 3 1 0 (.N 1 1 2 0 (.R 1 0 1 2 0) (.N 1 1 0 2 (.N 1 2 1 0 (.N 0 2 1 1
  (.R 1 0 2 1 0) (.N 0 3 0 1 (.N 2 1 0 1 (.R 1 1 1 0 1) (.N 2 0 1 1 (.N 1 3 0 0 (.N 2 1 1 0 (.N 2 0 2 0 (.N 3
  0 1 0 (.R 1 2 0 1 0) (.N 3 0 0 1 (.N 2 0 0 2 (.R 1 1 0 0 2) (.N 3 1 0 0 (.N 0 4 0 0 (.R 1 0 3 0 0) (.N 2 2 0
  0 (.R 1 1 2 0 0) (.B 2 0 2 0 0 0))) (.B 1 3 0 0 0 1))) (.B 1 2 0 0 1 0))) (.B 1 1 0 2 0 0)) (.B 1 2 1 0 0
  2)) (.B 2 1 1 0 0 1)) (.B 1 2 0 0 1 1))) (.B 1 0 2 0 1 1))) (.B 1 1 1 1 0 1)) (.B 2 1 1 0 0 2))) (.B 3 0 0 1
  0 1)) (.B 2 0 0 2 0 1))) (.B 2 1 0 0 1 1)) (.B 1 1 0 1 1 1)) (.B 1 1 0 2 0 2)) (.B 2 1 0 0 1 2))) (.B 3 0 0
  0 1 2))) (.B 1 0 1 0 2 1)) (.B 2 0 1 1 0 2)) (.B 1 0 1 1 1 2)) (.B 1 0 1 0 2 2)) (.B 1 0 0 1 2 0))) (.N 0 0
  3 1 (.N 0 1 1 2 (.N 0 2 0 2 (.N 0 0 0 4 (.N 0 0 4 0 (.N 0 1 0 3 (.N 1 0 0 3 (.R 1 0 0 0 3) (.N 1 0 1 2 (.N 1
  0 3 0 (.N 0 1 3 0 (.R 1 0 0 3 0) (.N 0 3 1 0 (.N 3 0 1 0 (.R 3 0 0 1 0) (.N 1 2 1 0 (.N 0 2 2 0 (.N 0 2 1 1
  (.R 1 0 2 1 0) (.N 0 1 2 1 (.N 0 3 0 1 (.N 3 0 0 1 (.R 3 0 0 0 1) (.B 1 3 0 0 0 2)) (.B 1 0 2 0 1 1)) (.B 1
  0 1 1 1 1))) (.B 1 0 1 2 0 1)) (.B 2 1 0 1 0 0))) (.B 2 0 1 1 0 1))) (.B 3 1 0 0 0 2)) (.B 1 1 0 0 2 2)))
  (.N 0 1 3 0 (.N 1 0 0 3 (.N 0 1 2 1 (.N 1 0 3 0 (.R 1 0 0 3 0) (.N 1 0 1 2 (.N 1 0 2 1 (.N 1 1 2 0 (.N 0 2 2
  0 (.R 1 0 1 2 0) (.N 0 2 1 1 (.N 0 3 1 0 (.N 1 1 1 1 (.R 1 0 1 1 1) (.N 2 0 1 1 (.R 2 0 0 1 1) (.B 1 1 0 1 1
  0))) (.B 1 0 2 1 0 1)) (.B 1 0 2 1 0 2))) (.B 1 1 0 2 0 1)) (.B 1 1 0 2 0 2)) (.B 2 1 0 1 0 2))) (.B 2 0 1 0
  1 2)) (.B 1 0 0 0 3 0)) (.B 3 0 1 0 0 2))) (.B 2 0 0 2 0 2)) (.B 2 0 0 0 2 2)) (.B 2 0 0 0 2 1)) (.B 1 0 0 1
  2 1)) (.B 1 0 0 2 1 2))) (.N 0 0 2 2 (.N 0 0 3 1 (.N 0 1 0 3 (.N 0 0 0 4 (.N 0 0 4 0 (.N 0 1 2 1 (.N 1 0 2 1
  (.R 1 0 0 2 1) (.N 1 0 0 3 (.N 1 0 3 0 (.N 0 1 3 0 (.R 1 0 0 3 0) (.N 0 2 2 0 (.N 0 1 1 2 (.N 1 0 1 2 (.N 1
  1 1 1 (.N 0 2 1 1 (.R 1 0 1 1 1) (.N 0 2 0 2 (.N 0 3 0 1 (.N 1 1 0 2 (.R 1 0 1 0 2) (.N 2 0 0 2 (.R 2 0 0 0
  2) (.B 1 1 0 0 2 0))) (.B 1 0 2 0 1 1)) (.B 1 0 2 0 1 2))) (.B 1 1 0 1 1 1)) (.B 1 1 0 1 1 2)) (.B 2 0 1 1 0
  2)) (.B 1 0 1 2 0 1))) (.B 1 1 0 2 0 2)) (.B 2 1 0 0 1 2))) (.N 0 1 3 0 (.N 0 3 0 1 (.N 1 0 2 1 (.N 0 1 1 2
  (.N 0 2 1 1 (.N 1 0 3 0 (.R 1 0 0 3 0) (.N 1 0 0 3 (.N 1 0 1 2 (.N 3 0 0 1 (.R 3 0 0 0 1) (.N 1 2 0 1 (.N 0
  2 0 2 (.R 1 0 2 0 1) (.N 1 1 0 2 (.N 2 0 0 2 (.R 1 1 0 0 2) (.B 2 0 0 0 2 0)) (.B 1 0 1 0 2 0))) (.B 2 1 0 0
  1 0))) (.B 2 1 0 1 0 2)) (.B 3 1 0 0 0 2))) (.B 1 0 1 1 1 1)) (.B 1 0 1 1 1 2)) (.B 1 0 0 2 1 0)) (.B 2 0 1
  0 1 1)) (.B 1 0 1 2 0 2))) (.B 3 0 0 1 0 2)) (.B 1 0 0 0 3 2)) (.B 1 0 0 0 3 1)) (.B 2 0 0 1 1 2)) (.B 1 0 0
  1 2 2)))

/-- **Pure-Kernel Bracket Collapse Refutation on `T_4^(4)` (`κ_sym(4, 2; 4) ≤ 2 < 3 = HJ(4, 2) - 1`):**
    No symmetric `2`-colouring `f` of `T_4^(4)` avoids both Red `4`-corners and Blue adjacent `2`-arcs
    of scales `d ∈ {1, 2, 3}`, checked purely via kernel `rfl` on a 137-leaf DPLL proof tree. -/
theorem offdiag_42_sym_bracket3_unsat (f : (Fin 4 → Nat) → Fin 2)
    (hRed : ∀ (d : Nat) (base : Fin 4 → Nat),
      1 ≤ d → d ≤ 3 → ((List.finRange 4).map base).sum + d = 4 →
      ¬ ∀ x : Fin 4, f (fun a => base a + (if x = a then d else 0)) = ⟨0, by decide⟩)
    (hBlue : ∀ (d : Nat) (base : Fin 4 → Nat) (a : Fin 4) (ha : a.1 + 1 < 4),
      1 ≤ d → d ≤ 3 → ((List.finRange 4).map base).sum + d = 4 →
      ¬ (f (fun j => base j + (if a = j then d else 0)) = ⟨1, by decide⟩ ∧
         f (fun j => base j + (if (⟨a.1 + 1, ha⟩ : Fin 4) = j then d else 0)) = ⟨1, by decide⟩)) :
    False :=
  b3t_sound f hRed hBlue tree_42_sym_bracket3 [] (fun _ h => by cases h) rfl

end HJBounds
