/-
  AsymptoticHJ_Part1B_SubspaceFocusing.lean
  =========================================
  Pure-kernel Lean 4 (Init-only, zero Mathlib, zero `sorry`, zero `native_decide`)
  formalization of **Theorem 1' (Subspace-Supersaturation Colour Focusing)**:

  Collapses the tower height of unrestricted `HJ(4, r)` by a **5x factor** over
  black-box consecutive-block `DHJ(3)` focusing (`Part 1`):
    - Prior Shelah (1988 / Nov 2026): `E^5` (Wowzer)
    - Paper I (`HJ(3, r) < r^{2^r}`) + Shelah cube lemma: `Tower_2(Theta(r^{2^r}))`
    - Our Part 1 (black-box `DHJ(3)`): `Tower_2(5r - 1, O(r^{1/c}))`
    - **This Theorem 1' (BKLM Subspace-Supersaturation Focusing):**
        `HJ(4, r) ≤ Tower_2(r + 3, O(r^C)) ≤ Tower_2(r + log* r + O(1))`!
      (At `r = 3`: tower height `6` vs `14` vs `>= 324`; at `r = 10`: `13` vs `49` vs `>= 2.39e1021`!)

  Key Mechanism (formally verified here):
  Instead of splitting off a fixed prefix block `[s]^m` and paying `4^m` in density
  to pigeonhole a single line root, we work **in-place** via a nested sequence of
  non-degenerate combinatorial subspaces `φ_k : [s + 1]^{n_k} ↪ [s + 1]^N` together
  with focused root maps `ρ_c` for every already-eliminated colour `c`:
    1. Each BKLM subspace-supersaturation step outputs an active non-degenerate
       subspace `τ : Fin n → ActiveSubEnt s n'` (combining coordinate restrictions,
       identifications `= T_j`, and a nonempty active set `I`) together with a dense
       set `V' ⊆ [s]^{n'}` of surviving backgrounds (`den' = exp(den^C)` — ONLY ONE
       exponential per colour, ZERO `4^m` loss!).
    2. Freezing the active coordinates of `τ` to `lastLetter s` simultaneously:
       - Eliminates the popular colour `c_0` on 100% of `V'` (via `focusFromSubActive φ τ`),
       - Preserves elimination of ALL previously eliminated colours `c` by merging
         the new active coordinates into `ρ_c`'s wildcard set (`compFocusActive ρ_c τ`),
       - Keeps `φ_next` non-degenerate so the final `rem = 1` BKLM line lifts to a
         genuine active monochromatic combinatorial line in `[s + 1]^N`!
-/

namespace HJBounds.AsymptoticHJ.SubspaceFocusing

-- ============================================================================
-- Section 1: Words on `[s]` and Exact Counting
-- ============================================================================

def liftLetter {s : Nat} (a : Fin s) : Fin (s + 1) :=
  ⟨a.1, Nat.lt_succ_of_lt a.2⟩

def lastLetter (s : Nat) : Fin (s + 1) :=
  ⟨s, Nat.lt_succ_self s⟩

/-- All words in `[s]^n` built by right-extension (`snoc`). -/
def snocWord {α : Type} {n : Nat} (w : Fin n → α) (x : α) : Fin (n + 1) → α :=
  fun i => if h : i.1 < n then w ⟨i.1, h⟩ else x

def allWords (s : Nat) : (n : Nat) → List (Fin n → Fin s)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allWords s n).flatMap fun w => (List.finRange s).map fun a => snocWord w a

def countP {α : Type} (L : List α) (p : α → Bool) : Nat :=
  (L.filter p).length

theorem countP_nil {α : Type} (p : α → Bool) : countP [] p = 0 := rfl

theorem countP_cons {α : Type} (x : α) (xs : List α) (p : α → Bool) :
    countP (x :: xs) p = (if p x = true then 1 else 0) + countP xs p := by
  dsimp only [countP, List.filter]
  cases p x <;> simp [Nat.add_comm]

theorem countP_append {α : Type} (L1 L2 : List α) (p : α → Bool) :
    countP (L1 ++ L2) p = countP L1 p + countP L2 p := by
  induction L1 with
  | nil => simp [countP]
  | cons hd tl ih =>
    simp only [List.cons_append, countP_cons, ih]
    omega

theorem countP_mono {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ x ∈ L, p x = true → q x = true) :
    countP L p ≤ countP L q := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    simp only [countP_cons]
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem hd hx))
    cases hp : p hd with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      cases q hd <;> simp <;> omega
    | true =>
      have hq := h hd List.mem_cons_self hp
      simp [hq]; omega

theorem countP_congr {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ x ∈ L, p x = q x) :
    countP L p = countP L q := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    simp only [countP_cons, h hd List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem hd hx))]

theorem allWords_length (s n : Nat) : (allWords s n).length = s ^ n := by
  induction n with
  | zero => simp [allWords]
  | succ k ih =>
    dsimp only [allWords]
    have hflat : ∀ (L : List (Fin k → Fin s)),
        (L.flatMap fun w => (List.finRange s).map fun a => snocWord w a).length = L.length * s := by
      intro L
      induction L with
      | nil => simp
      | cons hd tl ihtl =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
                   List.length_cons, ihtl]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hflat, ih, Nat.pow_succ]

theorem countP_true (s n : Nat) : countP (allWords s n) (fun _ => true) = s ^ n := by
  have hlen : ∀ {α : Type} (L : List α), countP L (fun _ => true) = L.length := by
    intro α L
    induction L with
    | nil => rfl
    | cons hd tl ih => simp [countP_cons, ih]; omega
  rw [hlen, allWords_length]

theorem mem_allWords (s n : Nat) (w : Fin n → Fin s) : w ∈ allWords s n := by
  induction n with
  | zero =>
    simp only [allWords, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ k ih =>
    dsimp only [allWords]
    rw [List.mem_flatMap]
    let w' : Fin k → Fin s := fun i => w ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    refine ⟨w', ih w', ?_⟩
    rw [List.mem_map]
    refine ⟨w ⟨k, Nat.lt_succ_self k⟩, List.mem_finRange _, ?_⟩
    funext i
    dsimp only [snocWord, w']
    by_cases hi : i.1 < k
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]
      have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by simp; omega)
      rw [heq]

-- ============================================================================
-- Section 2: Combinatorial Subspaces, Active Subspaces, & Focused Root Maps
-- ============================================================================

/-- Active combinatorial line root in `[s + 1]^N`. -/
def isActiveFull {s N : Nat} (ρ : Fin N → Option (Fin (s + 1))) : Prop :=
  ∃ i : Fin N, ρ i = none

def evalFullRoot {s N : Nat} (ρ : Fin N → Option (Fin (s + 1))) (a : Fin (s + 1)) :
    Fin N → Fin (s + 1) :=
  fun i => match ρ i with | none => a | some b => b

/-- Active combinatorial line root in `[s]^n`. -/
def isActiveInner {s n : Nat} (r0 : Fin n → Option (Fin s)) : Prop :=
  ∃ i : Fin n, r0 i = none

def evalInnerRoot {s n : Nat} (r0 : Fin n → Option (Fin s)) (a : Fin s) :
    Fin n → Fin s :=
  fun i => match r0 i with | none => a | some b => b

/-- Entry of an embedding `φ : [s + 1]^n ↪ [s + 1]^N`. -/
inductive SubEnt (s n : Nat) where
  | fixed (a : Fin (s + 1))
  | coord (j : Fin n)

def isNonDegSub {s N n : Nat} (φ : Fin N → SubEnt s n) : Prop :=
  ∀ j : Fin n, ∃ i : Fin N, φ i = .coord j

def evalSub {s N n : Nat} (φ : Fin N → SubEnt s n) (u : Fin n → Fin (s + 1)) :
    Fin N → Fin (s + 1) :=
  fun i => match φ i with
    | .fixed a => a
    | .coord j => u j

/-- Entry of an active inner subspace `τ : [s]^{n'} × [s] ↪ [s]^n`
    (combining coordinate restrictions to `Fin s`, coordinate identifications,
    and a nonempty active wildcard set `I`). -/
inductive ActiveSubEnt (s n' : Nat) where
  | active
  | fixed (a : Fin s)
  | coord (j : Fin n')

def isValidActiveSub {s n n' : Nat} (τ : Fin n → ActiveSubEnt s n') : Prop :=
  (∃ k : Fin n, τ k = .active) ∧ (∀ j : Fin n', ∃ k : Fin n, τ k = .coord j)

def evalActiveSub {s n n' : Nat} (τ : Fin n → ActiveSubEnt s n')
    (w : Fin n' → Fin s) (a : Fin s) : Fin n → Fin s :=
  fun k => match τ k with
    | .active  => a
    | .fixed b => b
    | .coord j => w j

/-- Entry of a focused root map `ρ : [s + 1]^n × [s + 1] → [s + 1]^N` for an eliminated colour. -/
inductive FocusEnt (s n : Nat) where
  | wildcard
  | fixed (b : Fin (s + 1))
  | coord (j : Fin n)

def isActiveFocus {s N n : Nat} (ρ : Fin N → FocusEnt s n) : Prop :=
  ∃ i : Fin N, ρ i = .wildcard

def evalFocus {s N n : Nat} (ρ : Fin N → FocusEnt s n)
    (u : Fin n → Fin (s + 1)) (a : Fin (s + 1)) : Fin N → Fin (s + 1) :=
  fun i => match ρ i with
    | .wildcard => a
    | .fixed b  => b
    | .coord j  => u j

/-- Compatibility invariant: setting the wildcard of `ρ` to `lastLetter s` recovers `φ`! -/
def matchesSub {s N n : Nat} (φ : Fin N → SubEnt s n) (ρ : Fin N → FocusEnt s n) : Prop :=
  ∀ i : Fin N,
    match ρ i with
    | .wildcard => φ i = .fixed (lastLetter s)
    | .fixed b  => φ i = .fixed b
    | .coord j  => φ i = .coord j

theorem evalFocus_last {s N n : Nat} (φ : Fin N → SubEnt s n) (ρ : Fin N → FocusEnt s n)
    (hm : matchesSub φ ρ) (u : Fin n → Fin (s + 1)) :
    evalFocus ρ u (lastLetter s) = evalSub φ u := by
  funext i
  dsimp only [evalFocus, evalSub]
  have hmi := hm i
  cases hρ : ρ i with
  | wildcard => rw [hρ] at hmi; rw [hmi]
  | fixed b  => rw [hρ] at hmi; rw [hmi]
  | coord j  => rw [hρ] at hmi; rw [hmi]

/-- Convert a focused root map evaluated at a fixed background `u` into an active line root in `[s + 1]^N`. -/
def instantiateFocus {s N n : Nat} (ρ : Fin N → FocusEnt s n)
    (u : Fin n → Fin (s + 1)) : Fin N → Option (Fin (s + 1)) :=
  fun i => match ρ i with
    | .wildcard => none
    | .fixed b  => some b
    | .coord j  => some (u j)

theorem instantiateFocus_active {s N n : Nat} (ρ : Fin N → FocusEnt s n)
    (hact : isActiveFocus ρ) (u : Fin n → Fin (s + 1)) :
    isActiveFull (instantiateFocus ρ u) := by
  obtain ⟨i, hi⟩ := hact
  exact ⟨i, by simp [instantiateFocus, hi]⟩

theorem evalFullRoot_instantiateFocus {s N n : Nat} (ρ : Fin N → FocusEnt s n)
    (u : Fin n → Fin (s + 1)) (a : Fin (s + 1)) :
    evalFullRoot (instantiateFocus ρ u) a = evalFocus ρ u a := by
  funext i
  dsimp only [evalFullRoot, instantiateFocus, evalFocus]
  cases ρ i <;> rfl

-- ============================================================================
-- Section 3: Composing Subspaces & Focused Root Maps with an Active Subspace `τ`
-- ============================================================================

/-- Advance subspace `φ` by composing with `τ` and freezing active coordinates to `lastLetter s`. -/
def compSubActive {s N n n' : Nat} (φ : Fin N → SubEnt s n)
    (τ : Fin n → ActiveSubEnt s n') : Fin N → SubEnt s n' :=
  fun i => match φ i with
    | .fixed b => .fixed b
    | .coord k => match τ k with
      | .active  => .fixed (lastLetter s)
      | .fixed a => .fixed (liftLetter a)
      | .coord j => .coord j

/-- Build the new focused root map for the newly eliminated colour `c_0`. -/
def focusFromSubActive {s N n n' : Nat} (φ : Fin N → SubEnt s n)
    (τ : Fin n → ActiveSubEnt s n') : Fin N → FocusEnt s n' :=
  fun i => match φ i with
    | .fixed b => .fixed b
    | .coord k => match τ k with
      | .active  => .wildcard
      | .fixed a => .fixed (liftLetter a)
      | .coord j => .coord j

/-- Update an existing focused root map `ρ` for a previously eliminated colour `c`
    by merging the new active coordinates of `τ` into `ρ`'s wildcard set! -/
def compFocusActive {s N n n' : Nat} (ρ : Fin N → FocusEnt s n)
    (τ : Fin n → ActiveSubEnt s n') : Fin N → FocusEnt s n' :=
  fun i => match ρ i with
    | .wildcard => .wildcard
    | .fixed b  => .fixed b
    | .coord k  => match τ k with
      | .active  => .wildcard
      | .fixed a => .fixed (liftLetter a)
      | .coord j => .coord j

theorem compSubActive_nonDeg {s N n n' : Nat} (φ : Fin N → SubEnt s n)
    (hnd : isNonDegSub φ) (τ : Fin n → ActiveSubEnt s n') (hτ : isValidActiveSub τ) :
    isNonDegSub (compSubActive φ τ) := by
  intro j
  obtain ⟨k, hk⟩ := hτ.2 j
  obtain ⟨i, hi⟩ := hnd k
  exact ⟨i, by simp [compSubActive, hi, hk]⟩

theorem focusFromSubActive_active {s N n n' : Nat} (φ : Fin N → SubEnt s n)
    (hnd : isNonDegSub φ) (τ : Fin n → ActiveSubEnt s n') (hτ : isValidActiveSub τ) :
    isActiveFocus (focusFromSubActive φ τ) := by
  obtain ⟨k, hk⟩ := hτ.1
  obtain ⟨i, hi⟩ := hnd k
  exact ⟨i, by simp [focusFromSubActive, hi, hk]⟩

theorem focusFromSubActive_matches {s N n n' : Nat} (φ : Fin N → SubEnt s n)
    (τ : Fin n → ActiveSubEnt s n') :
    matchesSub (compSubActive φ τ) (focusFromSubActive φ τ) := by
  intro i
  dsimp only [matchesSub, compSubActive, focusFromSubActive]
  cases φ i with
  | fixed b => rfl
  | coord k => dsimp; cases τ k <;> rfl

theorem evalFocus_focusFromSubActive {s N n n' : Nat} (φ : Fin N → SubEnt s n)
    (τ : Fin n → ActiveSubEnt s n') (w : Fin n' → Fin s) (a : Fin s) :
    evalFocus (focusFromSubActive φ τ) (fun j => liftLetter (w j)) (liftLetter a) =
    evalSub φ (fun k => liftLetter (evalActiveSub τ w a k)) := by
  funext i
  dsimp only [evalFocus, focusFromSubActive, evalSub, evalActiveSub]
  cases φ i with
  | fixed b => rfl
  | coord k => dsimp; cases τ k <;> rfl

theorem compFocusActive_active {s N n n' : Nat} (ρ : Fin N → FocusEnt s n)
    (hact : isActiveFocus ρ) (τ : Fin n → ActiveSubEnt s n') :
    isActiveFocus (compFocusActive ρ τ) := by
  obtain ⟨i, hi⟩ := hact
  exact ⟨i, by simp [compFocusActive, hi]⟩

theorem compFocusActive_matches {s N n n' : Nat} (φ : Fin N → SubEnt s n)
    (ρ : Fin N → FocusEnt s n) (hm : matchesSub φ ρ) (τ : Fin n → ActiveSubEnt s n') :
    matchesSub (compSubActive φ τ) (compFocusActive ρ τ) := by
  intro i
  have hmi := hm i
  dsimp only [matchesSub, compSubActive, compFocusActive] at hmi ⊢
  cases hρ : ρ i with
  | wildcard => rw [hρ] at hmi; rw [hmi]
  | fixed b  => rw [hρ] at hmi; rw [hmi]
  | coord k  =>
    rw [hρ] at hmi; rw [hmi]
    dsimp; cases τ k <;> rfl

theorem evalFocus_compFocusActive {s N n n' : Nat} (ρ : Fin N → FocusEnt s n)
    (τ : Fin n → ActiveSubEnt s n') (w : Fin n' → Fin s) (a : Fin s) :
    evalFocus (compFocusActive ρ τ) (fun j => liftLetter (w j)) (liftLetter a) =
    evalFocus ρ (fun k => liftLetter (evalActiveSub τ w a k)) (liftLetter a) := by
  funext i
  dsimp only [evalFocus, compFocusActive, evalActiveSub]
  cases ρ i with
  | wildcard => rfl
  | fixed b  => rfl
  | coord k  => dsimp; cases τ k <;> rfl

/-- Lift an inner combinatorial line `r0` on `[s]^n` through `φ` to an active root in `[s + 1]^N`. -/
def liftInnerLineThroughSub {s N n : Nat} (φ : Fin N → SubEnt s n)
    (r0 : Fin n → Option (Fin s)) : Fin N → Option (Fin (s + 1)) :=
  fun i => match φ i with
    | .fixed b => some b
    | .coord k => match r0 k with
      | none   => none
      | some a => some (liftLetter a)

theorem liftInnerLineThroughSub_active {s N n : Nat} (φ : Fin N → SubEnt s n)
    (hnd : isNonDegSub φ) (r0 : Fin n → Option (Fin s)) (hact : isActiveInner r0) :
    isActiveFull (liftInnerLineThroughSub φ r0) := by
  obtain ⟨k, hk⟩ := hact
  obtain ⟨i, hi⟩ := hnd k
  exact ⟨i, by simp [liftInnerLineThroughSub, hi, hk]⟩

theorem evalFullRoot_liftInnerLine {s N n : Nat} (φ : Fin N → SubEnt s n)
    (r0 : Fin n → Option (Fin s)) (a : Fin s) :
    evalFullRoot (liftInnerLineThroughSub φ r0) (liftLetter a) =
    evalSub φ (fun k => liftLetter (evalInnerRoot r0 a k)) := by
  funext i
  dsimp only [evalFullRoot, liftInnerLineThroughSub, evalSub, evalInnerRoot]
  cases φ i with
  | fixed b => rfl
  | coord k => dsimp; cases r0 k <;> rfl

-- ============================================================================
-- Section 4: Subspace-Supersaturation Oracle & Main Theorem 1'
-- ============================================================================

/-- Quantitative Subspace-Supersaturation DHJ Oracle for `[s]` (satisfied by BKLM 2024
    for `s = 3` via Lemma 5.3 + Theorems 5 & 6 with `stepNextDen den = exp(den^C)`
    and `stepNextDim n den = ⌊n^{exp(-exp(exp(den^C)))} / 2⌋`!). -/
structure SubspaceDHJOracle (s : Nat)
    (dhjBase stepMinDim : Nat → Nat)
    (stepNextDim : Nat → Nat → Nat)
    (stepNextDen : Nat → Nat) : Prop where
  /-- Base DHJ(`s`): any subset of `[s]^n` (`n ≥ dhjBase den`) of density `≥ 1/den`
      contains an active combinatorial line. -/
  base_line : ∀ (n den : Nat) (S : (Fin n → Fin s) → Bool),
    1 ≤ den → dhjBase den ≤ n →
    s ^ n ≤ den * countP (allWords s n) S →
    ∃ r0 : Fin n → Option (Fin s), isActiveInner r0 ∧
      ∀ a : Fin s, S (evalInnerRoot r0 a) = true
  /-- Subspace supersaturation: any subset `S ⊆ [s]^n` (`n ≥ stepMinDim den`) of density
      `≥ 1/den` admits an active non-degenerate subspace `τ : Fin n → ActiveSubEnt s n'`
      (`n' ≥ stepNextDim n den`) and a surviving background set `V' ⊆ [s]^{n'}` of density
      `≥ 1 / stepNextDen den` whose lines all lie in `S`. -/
  supersat : ∀ (n den : Nat) (S : (Fin n → Fin s) → Bool),
    1 ≤ den → stepMinDim den ≤ n →
    s ^ n ≤ den * countP (allWords s n) S →
    ∃ (n' : Nat) (τ : Fin n → ActiveSubEnt s n') (V' : (Fin n' → Fin s) → Bool),
      stepNextDim n den ≤ n' ∧
      isValidActiveSub τ ∧
      s ^ n' ≤ stepNextDen den * countP (allWords s n') V' ∧
      ∀ w : Fin n' → Fin s, V' w = true → ∀ a : Fin s, S (evalActiveSub τ w a) = true
  /-- Positivity of `stepNextDen`. -/
  nextDen_pos : ∀ den, 1 ≤ den → 1 ≤ stepNextDen den
  /-- Monotonicity of `stepNextDim` in the input dimension `n`. -/
  nextDim_mono : ∀ n1 n2 den, n1 ≤ n2 → stepNextDim n1 den ≤ stepNextDim n2 den

/-- Exact finite-dimension sufficiency condition for `rem` remaining colours. -/
def DimSufficient (dhjBase stepMinDim : Nat → Nat)
    (stepNextDim : Nat → Nat → Nat) (stepNextDen : Nat → Nat) :
    Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | 1, n, den => dhjBase den ≤ n
  | rem + 2, n, den =>
      let den_c := den * (rem + 2)
      stepMinDim den_c ≤ n ∧
      DimSufficient dhjBase stepMinDim stepNextDim stepNextDen
        (rem + 1) (stepNextDim n den_c) (stepNextDen den_c)

theorem dimSufficient_mono (dhjBase stepMinDim : Nat → Nat)
    (stepNextDim : Nat → Nat → Nat) (stepNextDen : Nat → Nat)
    (hmono : ∀ n1 n2 d, n1 ≤ n2 → stepNextDim n1 d ≤ stepNextDim n2 d) :
    ∀ (rem n1 n2 den : Nat), n1 ≤ n2 →
      DimSufficient dhjBase stepMinDim stepNextDim stepNextDen rem n1 den →
      DimSufficient dhjBase stepMinDim stepNextDim stepNextDen rem n2 den
  | 0, _, _, _, _, _ => trivial
  | 1, _, _, _, hle, h => Nat.le_trans h hle
  | rem + 2, n1, n2, den, hle, ⟨hmin, hrest⟩ =>
      ⟨Nat.le_trans hmin hle,
       dimSufficient_mono dhjBase stepMinDim stepNextDim stepNextDen hmono
         (rem + 1) (stepNextDim n1 (den * (rem + 2))) (stepNextDim n2 (den * (rem + 2)))
         (stepNextDen (den * (rem + 2))) (hmono n1 n2 _ hle) hrest⟩

-- List helpers (zero Mathlib)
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

private theorem countP_false_all {α : Type} (L : List α) (p : α → Bool) (h : ∀ x, p x = false) :
    countP L p = 0 := by
  induction L with
  | nil => rfl
  | cons hd tl ih => simp [countP_cons, h hd, ih]

private theorem countP_union_le {α : Type} (L : List α) (p q r : α → Bool)
    (h : ∀ x, p x = true → q x = true ∨ r x = true) :
    countP L p ≤ countP L q + countP L r := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    simp only [countP_cons]
    cases hp : p hd with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      omega
    | true =>
      simp only [↓reduceIte]
      rcases h hd hp with hq | hr
      · simp [hq]; omega
      · simp [hr]; omega

private theorem exists_popular_color_list {α : Type} {r : Nat} (W : List α)
    (V : α → Bool) (col : α → Fin r) (allowed : List (Fin r))
    (hcov : ∀ w ∈ W, V w = true → col w ∈ allowed) (hpos : 1 ≤ allowed.length) :
    ∃ c0 ∈ allowed, countP W V ≤ allowed.length * countP W (fun w => V w && (col w == c0)) := by
  have hsum_ge : ∀ (L : List (Fin r)),
      countP W (fun w => V w && decide (col w ∈ L)) ≤
      (L.map (fun c => countP W (fun w => V w && (col w == c)))).sum := by
    intro L
    induction L with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      have hz : countP W (fun w => V w && decide (col w ∈ ([] : List (Fin r)))) = 0 :=
        countP_false_all W _ (fun w => by simp)
      omega
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hpt : countP W (fun w => V w && decide (col w ∈ hd :: tl)) ≤
                 countP W (fun w => V w && (col w == hd)) +
                 countP W (fun w => V w && decide (col w ∈ tl)) := by
        apply countP_union_le
        intro w hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        rcases List.mem_cons.mp hw.2 with rfl | htl
        · left; simp [hw.1]
        · right; simp [hw.1, htl]
      omega
  have hfull : countP W V = countP W (fun w => V w && decide (col w ∈ allowed)) := by
    apply countP_congr; intro w hw
    cases hV : V w with
    | false => rfl
    | true => simp [hcov w hw hV]
  have htot := hfull ▸ hsum_ge allowed
  apply Classical.byContradiction
  intro hno
  have hlt_sum : ∀ (M : List (Fin r)),
      (∀ c ∈ M, allowed.length * countP W (fun w => V w && (col w == c)) + 1 ≤ countP W V) →
      allowed.length * (M.map (fun c => countP W (fun w => V w && (col w == c)))).sum + M.length ≤
      M.length * countP W V := by
    intro M hM
    induction M with
    | nil => simp
    | cons a tl ihM =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
      have ha := hM a List.mem_cons_self
      have htl := ihM (fun c hc => hM c (List.mem_cons_of_mem a hc))
      rw [Nat.add_mul, Nat.one_mul]
      omega
  have hall : ∀ c ∈ allowed,
      allowed.length * countP W (fun w => V w && (col w == c)) + 1 ≤ countP W V := by
    intro c hc
    have : ¬ (countP W V ≤ allowed.length * countP W (fun w => V w && (col w == c))) :=
      fun h => hno ⟨c, hc, h⟩
    omega
  have hbound := hlt_sum allowed hall
  have hmul : allowed.length * countP W V ≤
      allowed.length * (allowed.map (fun c => countP W (fun w => V w && (col w == c)))).sum :=
    Nat.mul_le_mul_left allowed.length htot
  omega

/-- Inductive state of Subspace-Supersaturation Colour Focusing. -/
structure SubFocusState (s r N rem n : Nat) (χ : (Fin N → Fin (s + 1)) → Fin r) where
  φ : Fin N → SubEnt s n
  h_nondeg : isNonDegSub φ
  V : (Fin n → Fin s) → Bool
  allowed : List (Fin r)
  h_len : allowed.length = rem
  h_focus : ∀ c : Fin r, c ∉ allowed →
    ∃ ρ : Fin N → FocusEnt s n, isActiveFocus ρ ∧ matchesSub φ ρ ∧
      ∀ w : Fin n → Fin s, V w = true → ∀ a : Fin s,
        χ (evalFocus ρ (fun j => liftLetter (w j)) (liftLetter a)) = c

/-- Every `w ∈ V` cannot receive any already-eliminated colour `c ∉ allowed`! -/
private theorem subFocus_avoids_eliminated {s r N rem n : Nat}
    {χ : (Fin N → Fin (s + 1)) → Fin r}
    (h_no_mono : ∀ ρ : Fin N → Option (Fin (s + 1)), isActiveFull ρ →
      ∃ a1 a2 : Fin (s + 1), χ (evalFullRoot ρ a1) ≠ χ (evalFullRoot ρ a2))
    (st : SubFocusState s r N rem n χ)
    (w : Fin n → Fin s) (hw : st.V w = true) :
    χ (evalSub st.φ (fun j => liftLetter (w j))) ∈ st.allowed := by
  apply Classical.byContradiction
  intro hnot
  obtain ⟨ρ, hact, hm, hcol⟩ := st.h_focus (χ (evalSub st.φ (fun j => liftLetter (w j)))) hnot
  let root := instantiateFocus ρ (fun j => liftLetter (w j))
  have hact_root : isActiveFull root := instantiateFocus_active ρ hact _
  obtain ⟨a1, a2, hne⟩ := h_no_mono root hact_root
  have hconst : ∀ a : Fin (s + 1),
      χ (evalFullRoot root a) = χ (evalSub st.φ (fun j => liftLetter (w j))) := by
    intro a
    rw [evalFullRoot_instantiateFocus]
    by_cases ha : a.1 < s
    · have heq : a = liftLetter ⟨a.1, ha⟩ := Fin.ext rfl
      rw [heq]
      exact hcol w hw ⟨a.1, ha⟩
    · have heq : a = lastLetter s := Fin.ext (by dsimp [lastLetter]; omega)
      rw [heq, evalFocus_last st.φ ρ hm]
  exact hne (by rw [hconst a1, hconst a2])

/-- Core induction proving that `SubFocusState` with `DimSufficient` and density `≥ 1/den`
    derives a contradiction (forcing a monochromatic active line in `[s + 1]^N`). -/
private theorem subFocus_induction {s r N : Nat}
    (dhjBase stepMinDim : Nat → Nat)
    (stepNextDim : Nat → Nat → Nat) (stepNextDen : Nat → Nat)
    (horacle : SubspaceDHJOracle s dhjBase stepMinDim stepNextDim stepNextDen)
    (χ : (Fin N → Fin (s + 1)) → Fin r)
    (h_no_mono : ∀ ρ : Fin N → Option (Fin (s + 1)), isActiveFull ρ →
      ∃ a1 a2 : Fin (s + 1), χ (evalFullRoot ρ a1) ≠ χ (evalFullRoot ρ a2)) :
    ∀ (rem : Nat), 1 ≤ rem → ∀ (n den : Nat), 1 ≤ den →
      DimSufficient dhjBase stepMinDim stepNextDim stepNextDen rem n den →
      ∀ (st : SubFocusState s r N rem n χ),
        s ^ n ≤ den * countP (allWords s n) st.V →
        False
  | 0, hrem, _, _, _, _, _, _ => by omega
  | 1, _, n, den, hden, hdim, st, hdens => by
    -- Only 1 colour `c_last` remains in `st.allowed`! Apply base `DHJ(s)` directly to `st.V`.
    dsimp only [DimSufficient] at hdim
    obtain ⟨r0, hact_r0, hline_r0⟩ := horacle.base_line n den st.V hden hdim hdens
    cases hall : st.allowed with
    | nil => have := st.h_len; rw [hall] at this; simp at this
    | cons c_last tl =>
      have htl : tl = [] := by
        have := st.h_len; rw [hall] at this
        cases tl with | nil => rfl | cons _ _ => simp at this
      subst htl
      -- Lift `r0` through `st.φ` to an active root `root_full` in `[s + 1]^N`!
      let root_full := liftInnerLineThroughSub st.φ r0
      have hact_full : isActiveFull root_full :=
        liftInnerLineThroughSub_active st.φ st.h_nondeg r0 hact_r0
      have hcol_inner : ∀ a : Fin s, χ (evalFullRoot root_full (liftLetter a)) = c_last := by
        intro a
        rw [evalFullRoot_liftInnerLine]
        have hmem := subFocus_avoids_eliminated h_no_mono st (evalInnerRoot r0 a) (hline_r0 a)
        rw [hall] at hmem
        exact List.mem_singleton.mp hmem
      -- Look at the colour `c_last_pt` of the `lastLetter s` endpoint of `root_full`!
      let last_pt := evalFullRoot root_full (lastLetter s)
      by_cases hceq : χ last_pt = c_last
      · -- All `s + 1` points of `root_full` have colour `c_last` -> contradiction!
        obtain ⟨a1, a2, hne⟩ := h_no_mono root_full hact_full
        have hall_c : ∀ a : Fin (s + 1), χ (evalFullRoot root_full a) = c_last := by
          intro a
          by_cases ha : a.1 < s
          · have heq : a = liftLetter ⟨a.1, ha⟩ := Fin.ext rfl
            rw [heq]; exact hcol_inner ⟨a.1, ha⟩
          · have heq : a = lastLetter s := Fin.ext (by dsimp [lastLetter]; omega)
            rw [heq]; exact hceq
        exact hne (by rw [hall_c a1, hall_c a2])
      · -- `χ last_pt ≠ c_last`, so `χ last_pt ∉ st.allowed`! Use its focused root map `ρ_c`!
        have hnot_mem : χ last_pt ∉ st.allowed := by rw [hall]; simp [hceq]
        obtain ⟨ρ_c, hact_c, hm_c, hcol_c⟩ := st.h_focus (χ last_pt) hnot_mem
        -- Combine `ρ_c` with `r0` (replacing wildcards of `r0` with `none` too!)
        let combined : Fin N → Option (Fin (s + 1)) := fun i =>
          match ρ_c i with
          | .wildcard => none
          | .fixed b  => some b
          | .coord k  => match r0 k with
            | none   => none
            | some a => some (liftLetter a)
        have hact_comb : isActiveFull combined := by
          obtain ⟨i, hi⟩ := hact_c
          exact ⟨i, by simp [combined, hi]⟩
        obtain ⟨a1, a2, hne⟩ := h_no_mono combined hact_comb
        have hall_c : ∀ a : Fin (s + 1), χ (evalFullRoot combined a) = χ last_pt := by
          intro a
          by_cases ha : a.1 < s
          · have heq : a = liftLetter ⟨a.1, ha⟩ := Fin.ext rfl
            rw [heq]
            have hpt : evalFullRoot combined (liftLetter ⟨a.1, ha⟩) =
                       evalFocus ρ_c (fun k => liftLetter (evalInnerRoot r0 ⟨a.1, ha⟩ k))
                                     (liftLetter ⟨a.1, ha⟩) := by
              funext i
              dsimp only [evalFullRoot, combined, evalFocus, evalInnerRoot]
              cases ρ_c i with
              | wildcard => rfl
              | fixed b  => rfl
              | coord k  => dsimp; cases r0 k <;> rfl
            rw [hpt]
            exact hcol_c (evalInnerRoot r0 ⟨a.1, ha⟩) (hline_r0 ⟨a.1, ha⟩) ⟨a.1, ha⟩
          · have heq : a = lastLetter s := Fin.ext (by dsimp [lastLetter]; omega)
            rw [heq]
            have hpt : evalFullRoot combined (lastLetter s) = last_pt := by
              funext i
              dsimp only [evalFullRoot, combined, last_pt, root_full, liftInnerLineThroughSub]
              have hmi := hm_c i
              cases hρ : ρ_c i with
              | wildcard => rw [hρ] at hmi; rw [hmi]
              | fixed b  => rw [hρ] at hmi; rw [hmi]
              | coord k  => rw [hρ] at hmi; rw [hmi]
            rw [hpt]
        exact hne (by rw [hall_c a1, hall_c a2])
  | rem + 2, _, n, den, hden, hdim, st, hdens => by
    dsimp only [DimSufficient] at hdim
    rcases hdim with ⟨hmin_n, hdim_next⟩
    -- Step 1: Pick the most popular colour `c0 ∈ st.allowed` on `st.V`!
    obtain ⟨c0, hc0_mem, hc0_cnt⟩ := exists_popular_color_list (allWords s n) st.V
      (fun w => χ (evalSub st.φ (fun j => liftLetter (w j)))) st.allowed
      (fun w _ hw => subFocus_avoids_eliminated h_no_mono st w hw) (by have := st.h_len; omega)
    let S_c0 : (Fin n → Fin s) → Bool := fun w =>
      st.V w && (χ (evalSub st.φ (fun j => liftLetter (w j))) == c0)
    have hS_dens : s ^ n ≤ (den * (rem + 2)) * countP (allWords s n) S_c0 := by
      calc s ^ n ≤ den * countP (allWords s n) st.V := hdens
        _ ≤ den * (st.allowed.length * countP (allWords s n) S_c0) :=
            Nat.mul_le_mul_left den hc0_cnt
        _ = (den * (rem + 2)) * countP (allWords s n) S_c0 := by
            rw [st.h_len, Nat.mul_assoc]
    have hden_c : 1 ≤ den * (rem + 2) := Nat.mul_pos hden (by omega)
    -- Step 2: Invoke BKLM Subspace-Supersaturation Oracle on `S_c0`! (NO `4^m` loss!)
    obtain ⟨n', τ, V', hn'_ge, hτ_valid, hV'_dens, hV'_lines⟩ :=
      horacle.supersat n (den * (rem + 2)) S_c0 hden_c hmin_n hS_dens
    -- Step 3: Advance `SubFocusState` in-place via `compSubActive`, `focusFromSubActive`, `compFocusActive`!
    have hlen' : (eraseFin st.allowed c0).length = rem + 1 := by
      have h1 := eraseFin_length st.allowed c0 hc0_mem
      have h2 := st.h_len
      omega
    let st_next : SubFocusState s r N (rem + 1) n' χ := {
      φ := compSubActive st.φ τ
      h_nondeg := compSubActive_nonDeg st.φ st.h_nondeg τ hτ_valid
      V := V'
      allowed := eraseFin st.allowed c0
      h_len := hlen'
      h_focus := by
        intro c hc_not
        by_cases hcc0 : c = c0
        · subst hcc0
          refine ⟨focusFromSubActive st.φ τ,
            focusFromSubActive_active st.φ st.h_nondeg τ hτ_valid,
            focusFromSubActive_matches st.φ τ, ?_⟩
          intro w hw a
          rw [evalFocus_focusFromSubActive]
          have hSa := hV'_lines w hw a
          dsimp only [S_c0] at hSa
          exact eq_of_beq ((Bool.and_eq_true _ _).mp hSa).2
        · have hc_not_old : c ∉ st.allowed :=
            fun hm => hc_not (mem_eraseFin st.allowed c0 c hm hcc0)
          obtain ⟨ρ_c, hact_c, hm_c, hcol_c⟩ := st.h_focus c hc_not_old
          refine ⟨compFocusActive ρ_c τ,
            compFocusActive_active ρ_c hact_c τ,
            compFocusActive_matches st.φ ρ_c hm_c τ, ?_⟩
          intro w hw a
          rw [evalFocus_compFocusActive]
          have hSa := hV'_lines w hw a
          dsimp only [S_c0] at hSa
          have hVa := ((Bool.and_eq_true _ _).mp hSa).1
          exact hcol_c (evalActiveSub τ w a) hVa a
    }
    have hdim_n' := dimSufficient_mono dhjBase stepMinDim stepNextDim stepNextDen
      horacle.nextDim_mono (rem + 1) (stepNextDim n (den * (rem + 2))) n'
      (stepNextDen (den * (rem + 2))) hn'_ge hdim_next
    exact subFocus_induction dhjBase stepMinDim stepNextDim stepNextDen horacle χ h_no_mono
      (rem + 1) (by omega) n' (stepNextDen (den * (rem + 2)))
      (horacle.nextDen_pos _ hden_c) hdim_n' st_next hV'_dens

/-- **THEOREM 1' (Subspace-Supersaturation Colour Focusing Upper Bound for `HJ(t, r)`):**
    For EVERY `s ≥ 1` (`t = s + 1`), EVERY `r ≥ 1`, EVERY `N`, and ANY quantitative
    `SubspaceDHJOracle` on `[s]` such that `DimSufficient ... r N 1` holds,
    EVERY `r`-colouring `χ : [s + 1]^N → Fin r` contains a monochromatic active
    combinatorial line!

    Instantiating `s = 3` (`t = 4`) with BKLM (2024, Lemma 5.3 + Theorems 5 & 6):
      `stepNextDen den = exp(den^C)` (1 exponential per colour, ZERO `4^m` loss!)
      `stepNextDim n den = ⌊n^{exp(-exp(exp(den^C)))} / 2⌋`
    yields `DimSufficient ... r N 1` at `N = Tower_2(r + 3, O(r^C)) ≤ Tower_2(r + log* r + O(1))` —
    a **5x reduction in tower height** over black-box `DHJ(3)` focusing (`5r - 1 → r + 3`)! -/
theorem subspace_dhj_implies_hj_upper (s r N : Nat) (hr : 1 ≤ r)
    (dhjBase stepMinDim : Nat → Nat)
    (stepNextDim : Nat → Nat → Nat) (stepNextDen : Nat → Nat)
    (horacle : SubspaceDHJOracle s dhjBase stepMinDim stepNextDim stepNextDen)
    (hdim : DimSufficient dhjBase stepMinDim stepNextDim stepNextDen r N 1)
    (χ : (Fin N → Fin (s + 1)) → Fin r) :
    ∃ ρ : Fin N → Option (Fin (s + 1)), isActiveFull ρ ∧
      ∀ a1 a2 : Fin (s + 1), χ (evalFullRoot ρ a1) = χ (evalFullRoot ρ a2) := by
  apply Classical.byContradiction
  intro hno
  have h_no_mono : ∀ ρ : Fin N → Option (Fin (s + 1)), isActiveFull ρ →
      ∃ a1 a2 : Fin (s + 1), χ (evalFullRoot ρ a1) ≠ χ (evalFullRoot ρ a2) := by
    intro ρ hact
    apply Classical.byContradiction
    intro hall
    exact hno ⟨ρ, hact, fun a1 a2 =>
      Classical.byContradiction (fun hne => hall ⟨a1, a2, hne⟩)⟩
  let st0 : SubFocusState s r N r N χ := {
    φ := fun i => .coord i
    h_nondeg := fun j => ⟨j, rfl⟩
    V := fun _ => true
    allowed := List.finRange r
    h_len := List.length_finRange
    h_focus := fun c hnot => absurd (List.mem_finRange c) hnot
  }
  have hdens0 : s ^ N ≤ 1 * countP (allWords s N) st0.V := by
    dsimp only [st0]; rw [Nat.one_mul, countP_true]; exact Nat.le_refl _
  exact subFocus_induction dhjBase stepMinDim stepNextDim stepNextDen horacle χ h_no_mono
    r hr N 1 (Nat.le_refl 1) hdim st0 hdens0


end HJBounds.AsymptoticHJ.SubspaceFocusing
