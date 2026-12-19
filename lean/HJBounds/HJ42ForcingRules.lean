/-!
# HJ42ForcingRules.lean

Pure-kernel (`Init`-only, zero `sorry`, zero `native_decide`, zero `Classical.choice`,
zero custom axioms) Lean 4.35.0 formalization of **4-Uniform Hales–Jewett Forcing Rules**,
their compositional rule algebra, and the **Three-Layer Forcing Hierarchy**:

1. **4-Uniform HJ Hypergraphs, Sign Colorings, & Exact Line-Free Ideal Duality (`Section 1`):**
   - Ordered 4-point lines `Line4 V := V × V × V × V`, global `±1` sign colorings `f : V → Int`,
     line-freeness `LineFree4 f L` (`∑ f(L_i) ∉ {-4, 4}`), `(2, 2)`-balanced indicators `lineBal f L`,
     `(4, 0)`-monochromatic indicators `lineMonoInd f L`, and `F_2` even-XOR indicators `f2LineEven z L`.
   - `line_free_iff_degree4_ideal`: `LineFree4 f L ↔ 1 + pairCorr4 f L + quadProd4 f L = 0`.
   - `line_free_balance_duality`: on every line-free 4-tuple,
       `2 * lineBal = -pairCorr4 = 1 + quadProd4` and `(-1)^lineBal = -quadProd4`.
   - `f2LineEven_eq_bal_add_mono`: `f2LineEven z L = lineBal f_z L + lineMonoInd f_z L`, exposing
     `(4, 0)`-monochromatic lines as the exact algebraic obstruction separating `F_2`-parity forcing
     (Layers 1–2) from non-parity line-free catalyst forcing (Layer 3).

2. **Formal `ForcingRule` Objects & Compositional Rule Calculus (`Section 2`):**
   - `ForcingRule V` consists of `weightedLines : List (Line4 V × Nat)`, unweighted
     `catalystLines : List (Line4 V)`, and integer threshold `bound : Nat`.
   - Semantic predicates:
     * `R.Sound`: `R.eval f ≥ R.bound` for all sign colorings `f` line-free on `R.requiredLines`.
     * `R.F2Sound`: `R.evalF2 z ≥ R.bound` for all unrestricted Boolean assignments `z : V → Bool`.
     * `R.StrictlyNonParity`: `R.Sound ∧ ¬ R.F2Sound` (genuine Layer-3 catalyst forcing).
   - Hierarchy & closure theorems:
     * `ForcingRule.f2Sound_implies_sound`: every `F2Sound` rule is automatically `Sound`.
     * `ForcingRule.map_sound` & `ForcingRule.map_f2Sound`: pushforward along ANY map `φ : V₁ → V₂`
       (unifying simplex translation `u ↦ w + u`, simplex dilation `u ↦ d • u`, and subcube slice
       embeddings) preserves `totalWeight`, `bound`, `Sound`, and `F2Sound`.
     * `ForcingRule.add_sound`, `ForcingRule.add_f2Sound`, `ForcingRule.scale_sound`,
       `ForcingRule.scale_f2Sound`, `ForcingRule.addCatalysts_sound`: sound forcing rules form a
       convex cone closed under catalyst extension.
     * `ForcingRule.catalyst_monochromatic_trap_sound`: first-principles soundness criterion for
       Layer-3 zero-weight catalyst rules.

3. **Layer-2 Closed Odd `F_2`-Cohomology Rules & Constructive Layer-3 Separation (`Section 3`):**
   - First-principles even-multiplicity vertex cancellation (`cancelInsert`, `cancelAll`,
     `cancelAll_eq_nil_iff_even_multiplicity`, `even_multiplicity_signProd_eq_one`,
     `even_multiplicity_xorList_eq_false`).
   - `odd_f2_cohomology_rule_f2Sound` & `odd_f2_cohomology_rule_sound`: ANY odd-length family
     `C : List (Line4 V)` in which every vertex `v : V` has even total endpoint multiplicity
     (`countEq v (allEndpoints C) % 2 = 0`) defines a catalyst-free unit-weight `ForcingRule V`
     with `bound = 1` that is BOTH `F2Sound` and `Sound` (zero SAT solver required!).
   - Concrete instantiations:
     * `T2_five_star_rule_sound`: classic 10-vertex, 5-corner `T_2^(4)` star (`1/5` density) as the
       `m = 2` base case of `odd_f2_cohomology_rule_sound`.
     * `atomic_K5_catalyst_strictly_non_parity`: minimal 5-vertex, 4-weighted + 1-catalyst 4-simplex
       boundary rule proved `StrictlyNonParity` (`Sound ∧ ¬ F2Sound`).
-/

namespace HJ42.ForcingRules

-- =============================================================================
-- SECTION 1: 4-UNIFORM HALES-JEWETT HYPERGRAPHS, COLORINGS, & IDEAL DUALITY
-- =============================================================================

/-- An ordered 4-point hyperedge (combinatorial line on `[4]^n` or corner on `T_n^(4)`). -/
abbrev Line4 (V : Type) := V × V × V × V

/-- Map a vertex homomorphism `φ : V₁ → V₂` across a 4-point line. -/
def Line4.map {V₁ V₂ : Type} (φ : V₁ → V₂) (L : Line4 V₁) : Line4 V₂ :=
  (φ L.1, φ L.2.1, φ L.2.2.1, φ L.2.2.2)

/-- The 4 ordered endpoint vertices of `L`. -/
def Line4.endpoints {V : Type} (L : Line4 V) : List V :=
  [L.1, L.2.1, L.2.2.1, L.2.2.2]

/-- Sign value in `{-1, +1}`. -/
def IsSign (x : Int) : Prop := x = 1 ∨ x = -1

theorem IsSign.mul_self {x : Int} (hx : IsSign x) : x * x = 1 := by
  rcases hx with rfl | rfl <;> rfl

theorem IsSign.mul {x y : Int} (hx : IsSign x) (hy : IsSign y) : IsSign (x * y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem IsSign.neg {x : Int} (hx : IsSign x) : IsSign (-x) := by
  rcases hx with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Global `±1` sign coloring on vertex type `V`. -/
def IsGlobalSignColoring {V : Type} (f : V → Int) : Prop :=
  ∀ v : V, IsSign (f v)

/-- Encoding of `Bool` into `{-1, +1}` via `false ↦ +1, true ↦ -1` (`(-1)^b`). -/
def boolToSign (b : Bool) : Int := if b then -1 else 1

/-- Decoding of `{-1, +1}` into `Bool` (`+1 ↦ false, -1 ↦ true`). -/
def signToBool (x : Int) : Bool := decide (x = -1)

theorem boolToSign_isSign (b : Bool) : IsSign (boolToSign b) := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem boolToSign_signToBool {x : Int} (hx : IsSign x) :
    boolToSign (signToBool x) = x := by
  rcases hx with rfl | rfl <;> rfl

theorem boolToSign_xor (a b : Bool) :
    boolToSign (xor a b) = boolToSign a * boolToSign b := by
  cases a <;> cases b <;> rfl

/-- Sum of the 4 endpoint spins along `L`. -/
def lineSum4 {V : Type} (f : V → Int) (L : Line4 V) : Int :=
  f L.1 + f L.2.1 + f L.2.2.1 + f L.2.2.2

/-- Degree-2 pairwise correlation sum `∑_{0 ≤ i < j ≤ 3} f(L_i) f(L_j)` along `L`. -/
def pairCorr4 {V : Type} (f : V → Int) (L : Line4 V) : Int :=
  f L.1 * f L.2.1 + f L.1 * f L.2.2.1 + f L.1 * f L.2.2.2 +
  f L.2.1 * f L.2.2.1 + f L.2.1 * f L.2.2.2 + f L.2.2.1 * f L.2.2.2

/-- Degree-4 multiplicative parity `∏_{t=0}^3 f(L_t)` along `L`. -/
def quadProd4 {V : Type} (f : V → Int) (L : Line4 V) : Int :=
  f L.1 * f L.2.1 * f L.2.2.1 * f L.2.2.2

/-- `L` is non-monochromatic (line-free) under `f`. -/
def LineFree4 {V : Type} (f : V → Int) (L : Line4 V) : Prop :=
  lineSum4 f L ≠ 4 ∧ lineSum4 f L ≠ -4

/-- `f` is line-free on every line in `E`. -/
def LineFreeOn {V : Type} (E : List (Line4 V)) (f : V → Int) : Prop :=
  ∀ L ∈ E, LineFree4 f L

/-- `(2, 2)`-balanced indicator `e_L(f) ∈ {0, 1}` (`1` iff `∑ f(L_i) = 0`). -/
def lineBal {V : Type} (f : V → Int) (L : Line4 V) : Nat :=
  if lineSum4 f L = 0 then 1 else 0

/-- `(4, 0)`-monochromatic indicator `m_L(f) ∈ {0, 1}` (`1` iff `∑ f(L_i) = ±4`). -/
def lineMonoInd {V : Type} (f : V → Int) (L : Line4 V) : Nat :=
  if lineSum4 f L = 4 ∨ lineSum4 f L = -4 then 1 else 0

/-- Parity sign `(-1)^e` for an indicator `e : Nat` (`e = 1 ↦ -1`, `e = 0 ↦ +1`). -/
def paritySign (e : Nat) : Int := if e = 1 then -1 else 1

/-- `F_2` even-parity line indicator `e_L^{F_2}(z) ∈ {0, 1}` (`1` iff `z(L_0) ⊕ z(L_1) ⊕ z(L_2) ⊕ z(L_3) = false`). -/
def f2LineEven {V : Type} (z : V → Bool) (L : Line4 V) : Nat :=
  if xor (xor (xor (z L.1) (z L.2.1)) (z L.2.2.1)) (z L.2.2.2) = false then 1 else 0

/-- **Theorem 1.1 (`line_free_iff_degree4_ideal`)**:
    Over `{-1, +1}^4`, non-monochromaticity is equivalent to the exact degree-4 polynomial
    ideal law `1 + ∑_{i<j} a_i a_j + a_0 a_1 a_2 a_3 = 0`. -/
theorem line_free_iff_degree4_ideal {V : Type} (f : V → Int) (L : Line4 V)
    (h0 : IsSign (f L.1)) (h1 : IsSign (f L.2.1))
    (h2 : IsSign (f L.2.2.1)) (h3 : IsSign (f L.2.2.2)) :
    LineFree4 f L ↔ 1 + pairCorr4 f L + quadProd4 f L = 0 := by
  unfold LineFree4 lineSum4 pairCorr4 quadProd4
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
  rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
  rw [h0, h1, h2, h3] <;> decide

/-- **Theorem 1.2 (`line_free_balance_duality`)**:
    On every line-free 4-tuple of spins, the `(2, 2)`-balanced indicator `e_L(f)` satisfies:
    1. Degree-2 pairwise correlation identity: `2 * e_L(f) = - pairCorr4 f L`,
    2. Degree-4 parity identity: `2 * e_L(f) = 1 + quadProd4 f L`,
    3. Multiplicative sign law: `(-1)^{e_L(f)} = - quadProd4 f L`. -/
theorem line_free_balance_duality {V : Type} (f : V → Int) (L : Line4 V)
    (h0 : IsSign (f L.1)) (h1 : IsSign (f L.2.1))
    (h2 : IsSign (f L.2.2.1)) (h3 : IsSign (f L.2.2.2))
    (hlf : LineFree4 f L) :
    2 * (lineBal f L : Int) = - pairCorr4 f L ∧
    2 * (lineBal f L : Int) = 1 + quadProd4 f L ∧
    paritySign (lineBal f L) = - quadProd4 f L := by
  unfold LineFree4 lineBal lineSum4 pairCorr4 quadProd4 paritySign at *
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
  rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
  rw [h0, h1, h2, h3] at hlf ⊢ <;> simp_all

/-- **Theorem 1.3 (`f2LineEven_eq_bal_add_mono`)**:
    For EVERY Boolean assignment `z : V → Bool`, the `F_2` even-XOR indicator counts
    BOTH `(2, 2)`-balanced lines AND `(4, 0)`-monochromatic lines:
      `f2LineEven z L = lineBal (boolToSign ∘ z) L + lineMonoInd (boolToSign ∘ z) L`. -/
private theorem f2LineEven_bal_mono_bool (b0 b1 b2 b3 : Bool) :
    (if xor (xor (xor b0 b1) b2) b3 = false then 1 else 0) =
    (if boolToSign b0 + boolToSign b1 + boolToSign b2 + boolToSign b3 = 0 then 1 else 0) +
    (if boolToSign b0 + boolToSign b1 + boolToSign b2 + boolToSign b3 = 4 ∨
        boolToSign b0 + boolToSign b1 + boolToSign b2 + boolToSign b3 = -4 then 1 else 0) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem f2LineEven_eq_bal_add_mono {V : Type} (z : V → Bool) (L : Line4 V) :
    f2LineEven z L =
      lineBal (fun v => boolToSign (z v)) L +
      lineMonoInd (fun v => boolToSign (z v)) L :=
  f2LineEven_bal_mono_bool (z L.1) (z L.2.1) (z L.2.2.1) (z L.2.2.2)

/-- On any line-free coloring `f`, `lineBal f L` agrees identically with `f2LineEven (signToBool ∘ f) L`. -/
theorem lineFree_lineBal_eq_f2LineEven {V : Type} (f : V → Int) (L : Line4 V)
    (h0 : IsSign (f L.1)) (h1 : IsSign (f L.2.1))
    (h2 : IsSign (f L.2.2.1)) (h3 : IsSign (f L.2.2.2))
    (hlf : LineFree4 f L) :
    lineBal f L = f2LineEven (fun v => signToBool (f v)) L := by
  unfold LineFree4 lineBal lineSum4 f2LineEven signToBool at *
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
  rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
  rw [h0, h1, h2, h3] at hlf ⊢ <;> simp_all

theorem paritySign_f2LineEven {V : Type} (z : V → Bool) (L : Line4 V) :
    paritySign (f2LineEven z L) =
      -(boolToSign (xor (xor (xor (z L.1) (z L.2.1)) (z L.2.2.1)) (z L.2.2.2))) := by
  unfold paritySign f2LineEven boolToSign
  cases z L.1 <;> cases z L.2.1 <;> cases z L.2.2.1 <;> cases z L.2.2.2 <;> rfl

-- =============================================================================
-- SECTION 2: FORMAL `ForcingRule` OBJECTS & COMPOSITIONAL RULE CALCULUS
-- =============================================================================

/-- Sum of weights in a weighted line list. -/
def sumWeights {V : Type} : List (Line4 V × Nat) → Nat
  | [] => 0
  | (_, w) :: rest => w + sumWeights rest

/-- Weighted sum of `(2, 2)`-balanced indicators `∑_{(L, w)} w * e_L(f)`. -/
def evalWeighted {V : Type} (f : V → Int) : List (Line4 V × Nat) → Nat
  | [] => 0
  | (L, w) :: rest => w * lineBal f L + evalWeighted f rest

/-- Weighted sum of `F_2` even-XOR indicators `∑_{(L, w)} w * e_L^{F_2}(z)`. -/
def evalWeightedF2 {V : Type} (z : V → Bool) : List (Line4 V × Nat) → Nat
  | [] => 0
  | (L, w) :: rest => w * f2LineEven z L + evalWeightedF2 z rest

/-- **Formal Definition of a 4-Uniform Hales–Jewett Forcing Rule (`ForcingRule V`)**:
    - `weightedLines`: finite packet of `(Line4 V, weight)` pairs entering the balanced-line objective,
    - `catalystLines`: unweighted lines whose non-monochromaticity is assumed (`weight = 0`),
    - `bound`: integer lower bound `B` forced on `∑_{(L, w)} w * e_L(f)`. -/
structure ForcingRule (V : Type) where
  weightedLines : List (Line4 V × Nat)
  catalystLines : List (Line4 V)
  bound : Nat

namespace ForcingRule

/-- Total denominator weight `W_den = ∑_{(L, w)} w`. -/
def totalWeight {V : Type} (R : ForcingRule V) : Nat :=
  sumWeights R.weightedLines

/-- Full set of lines required to be non-monochromatic (`E_wt ∪ E_cat`). -/
def requiredLines {V : Type} (R : ForcingRule V) : List (Line4 V) :=
  R.weightedLines.map Prod.fst ++ R.catalystLines

/-- Weighted balanced-line score `∑_{(L, w) ∈ E_wt} w * e_L(f)`. -/
def eval {V : Type} (R : ForcingRule V) (f : V → Int) : Nat :=
  evalWeighted f R.weightedLines

/-- Weighted `F_2` even-parity score `∑_{(L, w) ∈ E_wt} w * e_L^{F_2}(z)`. -/
def evalF2 {V : Type} (R : ForcingRule V) (z : V → Bool) : Nat :=
  evalWeightedF2 z R.weightedLines

/-- **Semantic Line-Free Soundness (`R.Sound`)**:
    Every global sign coloring `f : V → {-1, +1}` that avoids monochromatic lines on
    `R.requiredLines` satisfies `R.eval f ≥ R.bound`. -/
def Sound {V : Type} (R : ForcingRule V) : Prop :=
  ∀ f : V → Int, IsGlobalSignColoring f → LineFreeOn R.requiredLines f → R.eval f ≥ R.bound

/-- **`F_2`-Parity Soundness (`R.F2Sound`, Layers 1 & 2)**:
    Every unrestricted Boolean assignment `z : V → Bool` (even allowing `(4, 0)`-monochromatic
    lines on both `weightedLines` and `catalystLines`) satisfies `R.evalF2 z ≥ R.bound`. -/
def F2Sound {V : Type} (R : ForcingRule V) : Prop :=
  ∀ z : V → Bool, R.evalF2 z ≥ R.bound

/-- **Strict Layer-3 Non-Parity Catalyst Forcing (`R.StrictlyNonParity`)**:
    `R` is sound on line-free colorings (`R.Sound`), yet fails over unrestricted `F_2^V` (`¬ R.F2Sound`). -/
def StrictlyNonParity {V : Type} (R : ForcingRule V) : Prop :=
  R.Sound ∧ ¬ R.F2Sound

private theorem evalWeighted_eq_evalWeightedF2 {V : Type} (f : V → Int)
    (hf : IsGlobalSignColoring f) :
    ∀ (wl : List (Line4 V × Nat)),
      (∀ p ∈ wl, LineFree4 f p.1) →
      evalWeighted f wl = evalWeightedF2 (fun v => signToBool (f v)) wl
  | [], _ => rfl
  | (L, w) :: rest, hlf => by
    have hL : LineFree4 f L := hlf (L, w) (by simp)
    have hrest : ∀ p ∈ rest, LineFree4 f p.1 := fun p hp => hlf p (by simp [hp])
    simp only [evalWeighted, evalWeightedF2,
      lineFree_lineBal_eq_f2LineEven f L (hf L.1) (hf L.2.1) (hf L.2.2.1) (hf L.2.2.2) hL,
      evalWeighted_eq_evalWeightedF2 f hf rest hrest]

/-- **Theorem 2.1 (`f2Sound_implies_sound`)**:
    Every `F2Sound` forcing rule is unconditionally `Sound` on line-free sign colorings. -/
theorem f2Sound_implies_sound {V : Type} (R : ForcingRule V) (hf2 : R.F2Sound) :
    R.Sound := by
  intro f hf hlf
  unfold eval
  have hwl : ∀ p ∈ R.weightedLines, LineFree4 f p.1 := by
    intro p hp
    apply hlf p.1
    unfold requiredLines
    rw [List.mem_append]
    exact Or.inl (List.mem_map_of_mem hp)
  rw [evalWeighted_eq_evalWeightedF2 f hf R.weightedLines hwl]
  exact hf2 (fun v => signToBool (f v))

/-- Pushforward of a forcing rule `R` along any map `φ : V₁ → V₂`
    (unifying simplex translation `u ↦ w + u`, dilation `u ↦ d • u`, and subcube embeddings). -/
def map {V₁ V₂ : Type} (φ : V₁ → V₂) (R : ForcingRule V₁) : ForcingRule V₂ where
  weightedLines := R.weightedLines.map (fun p => (Line4.map φ p.1, p.2))
  catalystLines := R.catalystLines.map (Line4.map φ)
  bound := R.bound

@[simp] theorem map_bound {V₁ V₂ : Type} (φ : V₁ → V₂) (R : ForcingRule V₁) :
    (R.map φ).bound = R.bound := rfl

theorem map_totalWeight {V₁ V₂ : Type} (φ : V₁ → V₂) (R : ForcingRule V₁) :
    (R.map φ).totalWeight = R.totalWeight := by
  unfold map totalWeight
  dsimp only
  induction R.weightedLines with
  | nil => rfl
  | cons hd tl ih => simp [sumWeights, ih]

private theorem evalWeighted_map {V₁ V₂ : Type} (φ : V₁ → V₂) (f : V₂ → Int) :
    ∀ (wl : List (Line4 V₁ × Nat)),
      evalWeighted f (wl.map (fun p => (Line4.map φ p.1, p.2))) =
      evalWeighted (fun u => f (φ u)) wl
  | [] => rfl
  | (L, w) :: tl => by
    simp only [List.map_cons, evalWeighted, evalWeighted_map φ f tl]
    rfl

private theorem evalWeightedF2_map {V₁ V₂ : Type} (φ : V₁ → V₂) (z : V₂ → Bool) :
    ∀ (wl : List (Line4 V₁ × Nat)),
      evalWeightedF2 z (wl.map (fun p => (Line4.map φ p.1, p.2))) =
      evalWeightedF2 (fun u => z (φ u)) wl
  | [] => rfl
  | (L, w) :: tl => by
    simp only [List.map_cons, evalWeightedF2, evalWeightedF2_map φ z tl]
    rfl

/-- **Theorem 2.2A (`map_sound`)**:
    Homomorphism / embedding invariance of `Sound`: if `R` is sound on `V₁`, then `R.map φ`
    is sound on `V₂` for ANY vertex map `φ : V₁ → V₂`. -/
theorem map_sound {V₁ V₂ : Type} (φ : V₁ → V₂) (R : ForcingRule V₁) (hs : R.Sound) :
    (R.map φ).Sound := by
  intro f hf hlf
  unfold eval map
  dsimp only
  rw [evalWeighted_map φ f R.weightedLines]
  apply hs (fun u => f (φ u))
  · intro u; exact hf (φ u)
  · intro L hL
    have hmem : Line4.map φ L ∈ (R.map φ).requiredLines := by
      unfold map requiredLines at *
      dsimp only
      rw [List.mem_append] at hL ⊢
      rcases hL with h1 | h2
      · left
        rw [List.map_map]
        rcases List.mem_map.mp h1 with ⟨p, hp, rfl⟩
        exact List.mem_map.mpr ⟨p, hp, rfl⟩
      · right
        exact List.mem_map_of_mem h2
    exact hlf (Line4.map φ L) hmem

/-- **Theorem 2.2B (`map_f2Sound`)**:
    Homomorphism / embedding invariance of `F2Sound`. -/
theorem map_f2Sound {V₁ V₂ : Type} (φ : V₁ → V₂) (R : ForcingRule V₁) (hf2 : R.F2Sound) :
    (R.map φ).F2Sound := by
  intro z
  unfold evalF2 map
  dsimp only
  rw [evalWeightedF2_map φ z R.weightedLines]
  exact hf2 (fun u => z (φ u))

/-- Conic sum `R₁ + R₂` of two forcing rules on `V`. -/
def add {V : Type} (R₁ R₂ : ForcingRule V) : ForcingRule V where
  weightedLines := R₁.weightedLines ++ R₂.weightedLines
  catalystLines := R₁.catalystLines ++ R₂.catalystLines
  bound := R₁.bound + R₂.bound

/-- Nonnegative integer scaling `c • R` of a forcing rule on `V`. -/
def scale {V : Type} (c : Nat) (R : ForcingRule V) : ForcingRule V where
  weightedLines := R.weightedLines.map (fun p => (p.1, c * p.2))
  catalystLines := R.catalystLines
  bound := c * R.bound

/-- Extend `R` with additional zero-weight catalyst lines `extra`. -/
def addCatalysts {V : Type} (extra : List (Line4 V)) (R : ForcingRule V) : ForcingRule V where
  weightedLines := R.weightedLines
  catalystLines := R.catalystLines ++ extra
  bound := R.bound

private theorem sumWeights_append {V : Type} :
    ∀ (a b : List (Line4 V × Nat)), sumWeights (a ++ b) = sumWeights a + sumWeights b
  | [], b => by simp [sumWeights]
  | (_, w) :: tl, b => by simp [sumWeights, sumWeights_append tl b, Nat.add_assoc]

private theorem evalWeighted_append {V : Type} (f : V → Int) :
    ∀ (a b : List (Line4 V × Nat)), evalWeighted f (a ++ b) = evalWeighted f a + evalWeighted f b
  | [], b => by simp [evalWeighted]
  | (_, _) :: tl, b => by simp [evalWeighted, evalWeighted_append f tl b, Nat.add_assoc]

private theorem evalWeightedF2_append {V : Type} (z : V → Bool) :
    ∀ (a b : List (Line4 V × Nat)), evalWeightedF2 z (a ++ b) = evalWeightedF2 z a + evalWeightedF2 z b
  | [], b => by simp [evalWeightedF2]
  | (_, _) :: tl, b => by simp [evalWeightedF2, evalWeightedF2_append z tl b, Nat.add_assoc]

private theorem evalWeighted_scale {V : Type} (c : Nat) (f : V → Int) :
    ∀ (wl : List (Line4 V × Nat)),
      evalWeighted f (wl.map (fun p => (p.1, c * p.2))) = c * evalWeighted f wl
  | [] => by simp [evalWeighted]
  | (L, w) :: tl => by
    simp only [List.map_cons, evalWeighted, evalWeighted_scale c f tl, Nat.mul_add, Nat.mul_assoc]

private theorem evalWeightedF2_scale {V : Type} (c : Nat) (z : V → Bool) :
    ∀ (wl : List (Line4 V × Nat)),
      evalWeightedF2 z (wl.map (fun p => (p.1, c * p.2))) = c * evalWeightedF2 z wl
  | [] => by simp [evalWeightedF2]
  | (L, w) :: tl => by
    simp only [List.map_cons, evalWeightedF2, evalWeightedF2_scale c z tl, Nat.mul_add, Nat.mul_assoc]

@[simp] theorem add_totalWeight {V : Type} (R₁ R₂ : ForcingRule V) :
    (R₁.add R₂).totalWeight = R₁.totalWeight + R₂.totalWeight :=
  sumWeights_append R₁.weightedLines R₂.weightedLines

/-- **Theorem 2.3A (`add_sound` & `add_f2Sound`)**: Conic addition preserves `Sound` and `F2Sound`. -/
theorem add_sound {V : Type} (R₁ R₂ : ForcingRule V) (h₁ : R₁.Sound) (h₂ : R₂.Sound) :
    (R₁.add R₂).Sound := by
  intro f hf hlf
  unfold eval add
  dsimp only
  rw [evalWeighted_append]
  have hlf₁ : LineFreeOn R₁.requiredLines f := by
    intro L hL; apply hlf L
    unfold add requiredLines at *; dsimp only
    rw [List.mem_append] at hL
    rw [List.map_append, List.mem_append]
    rcases hL with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · exact Or.inr (List.mem_append_left _ h)
  have hlf₂ : LineFreeOn R₂.requiredLines f := by
    intro L hL; apply hlf L
    unfold add requiredLines at *; dsimp only
    rw [List.mem_append] at hL
    rw [List.map_append, List.mem_append]
    rcases hL with h | h
    · exact Or.inl (List.mem_append_right _ h)
    · exact Or.inr (List.mem_append_right _ h)
  have e₁ := h₁ f hf hlf₁
  have e₂ := h₂ f hf hlf₂
  unfold eval at e₁ e₂
  omega

theorem add_f2Sound {V : Type} (R₁ R₂ : ForcingRule V) (h₁ : R₁.F2Sound) (h₂ : R₂.F2Sound) :
    (R₁.add R₂).F2Sound := by
  intro z
  unfold evalF2 add
  dsimp only
  rw [evalWeightedF2_append]
  have e₁ := h₁ z; have e₂ := h₂ z
  unfold evalF2 at e₁ e₂
  omega

/-- **Theorem 2.3B (`scale_sound` & `scale_f2Sound`)**: Nonnegative scaling preserves `Sound` and `F2Sound`. -/
theorem scale_sound {V : Type} (c : Nat) (R : ForcingRule V) (hs : R.Sound) :
    (R.scale c).Sound := by
  intro f hf hlf
  unfold eval scale
  dsimp only
  rw [evalWeighted_scale]
  have hlfR : LineFreeOn R.requiredLines f := by
    intro L hL; apply hlf L
    unfold scale requiredLines at *; dsimp only
    rw [List.mem_append] at hL ⊢
    rcases hL with h | h
    · left
      rw [List.map_map]
      rcases List.mem_map.mp h with ⟨p, hp, rfl⟩
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    · exact Or.inr h
  exact Nat.mul_le_mul_left c (hs f hf hlfR)

theorem scale_f2Sound {V : Type} (c : Nat) (R : ForcingRule V) (hf2 : R.F2Sound) :
    (R.scale c).F2Sound := by
  intro z
  unfold evalF2 scale
  dsimp only
  rw [evalWeightedF2_scale]
  exact Nat.mul_le_mul_left c (hf2 z)

/-- **Theorem 2.4 (`addCatalysts_sound`)**: Extending the catalyst set preserves `Sound`. -/
theorem addCatalysts_sound {V : Type} (extra : List (Line4 V)) (R : ForcingRule V) (hs : R.Sound) :
    (R.addCatalysts extra).Sound := by
  intro f hf hlf
  apply hs f hf
  intro L hL
  apply hlf L
  unfold addCatalysts requiredLines at *; dsimp only
  rw [List.mem_append] at hL ⊢
  rcases hL with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_append_left _ h)

/-- **Theorem 2.5 (`catalyst_monochromatic_trap_sound`, Layer-3 Catalyst Soundness Principle)**:
    Suppose that for every global sign coloring `f : V → {-1, +1}` that is line-free on the
    weighted lines of `R`, violating `R.eval f ≥ R.bound` (`R.eval f < R.bound`) forces all 4
    endpoints of at least one unweighted catalyst line `L* ∈ R.catalystLines` to take equal sign.
    Then `R.Sound` holds unconditionally! -/
theorem catalyst_monochromatic_trap_sound {V : Type} (R : ForcingRule V)
    (htrap : ∀ f : V → Int,
      IsGlobalSignColoring f →
      (∀ p ∈ R.weightedLines, LineFree4 f p.1) →
      R.eval f < R.bound →
      ∃ L ∈ R.catalystLines, f L.1 = f L.2.1 ∧ f L.2.1 = f L.2.2.1 ∧ f L.2.2.1 = f L.2.2.2) :
    R.Sound := by
  intro f hf hlf
  by_cases hge : R.eval f ≥ R.bound
  · exact hge
  · have hlt : R.eval f < R.bound := by omega
    have hwl : ∀ p ∈ R.weightedLines, LineFree4 f p.1 := by
      intro p hp
      apply hlf p.1
      unfold requiredLines
      exact List.mem_append_left _ (List.mem_map_of_mem hp)
    rcases htrap f hf hwl hlt with ⟨L, hLcat, e1, e2, e3⟩
    have hlfL : LineFree4 f L := hlf L (List.mem_append_right _ hLcat)
    unfold LineFree4 lineSum4 at hlfL
    have hs : IsSign (f L.1) := hf L.1
    rcases hs with h1 | h1 <;> omega

end ForcingRule

-- =============================================================================
-- SECTION 3: LAYER-2 CLOSED ODD `F_2`-COHOMOLOGY RULES (FIRST-PRINCIPLES PROOF)
-- =============================================================================

/-- Exact multiplicity of `v` in `xs`. -/
def countEq {V : Type} [DecidableEq V] (v : V) : List V → Nat
  | [] => 0
  | x :: xs => (if x = v then 1 else 0) + countEq v xs

/-- Flattened endpoint multiset (length `4 * C.length`) of a list of 4-point lines `C`. -/
def allEndpoints {V : Type} (C : List (Line4 V)) : List V :=
  match C with
  | [] => []
  | L :: rest => L.1 :: L.2.1 :: L.2.2.1 :: L.2.2.2 :: allEndpoints rest

/-- Every vertex `v : V` appears an EVEN total number of times across `allEndpoints C`
    (equivalently `A^T 1_C = 0 ∈ F_2^V`). -/
def IsEvenDegreeCycle {V : Type} [DecidableEq V] (C : List (Line4 V)) : Prop :=
  ∀ v : V, (countEq v (allEndpoints C)) % 2 = 0

/-- Duplicate-free list predicate (`Init`-only recursive form). -/
def ListNodup {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ ListNodup xs

/-- **Formal Definition of a Closed Odd `F_2`-Cohomology Cycle (`IsOddF2CohomologyCycle C`)**:
    1. `ListNodup C`: distinct 4-point lines,
    2. `C.length % 2 = 1`: strictly odd cardinality `|C| = 2r + 1`,
    3. `IsEvenDegreeCycle C`: every vertex `v : V` has even incidence multiplicity in `C`. -/
def IsOddF2CohomologyCycle {V : Type} [DecidableEq V] (C : List (Line4 V)) : Prop :=
  ListNodup C ∧ C.length % 2 = 1 ∧ IsEvenDegreeCycle C

/-- Canonical catalyst-free unit-weight `ForcingRule V` associated with an odd `F_2`-cycle `C`. -/
def ForcingRule.ofOddF2Cycle {V : Type} (C : List (Line4 V)) : ForcingRule V where
  weightedLines := C.map (fun L => (L, 1))
  catalystLines := []
  bound := 1

@[simp] theorem ofOddF2Cycle_totalWeight {V : Type} (C : List (Line4 V)) :
    (ForcingRule.ofOddF2Cycle C).totalWeight = C.length := by
  unfold ForcingRule.ofOddF2Cycle ForcingRule.totalWeight
  dsimp only
  induction C with
  | nil => rfl
  | cons _ tl ih => simp [sumWeights, ih, Nat.add_comm]

/-- Mod-2 cancellation insertion: removes a matching occurrence of `x` if present, else inserts `x`. -/
def cancelInsert {V : Type} [DecidableEq V] (x : V) : List V → List V
  | [] => [x]
  | y :: ys => if x = y then ys else y :: cancelInsert x ys

/-- Fold `cancelInsert` over a list to compute its unique duplicate-free odd-multiplicity residual! -/
def cancelAll {V : Type} [DecidableEq V] : List V → List V
  | [] => []
  | x :: xs => cancelInsert x (cancelAll xs)

/-- Product of `f v` across `vs : List V`. -/
def signProd {V : Type} (f : V → Int) : List V → Int
  | [] => 1
  | v :: vs => f v * signProd f vs

/-- Boolean XOR sum of `z v` across `vs : List V`. -/
def xorList {V : Type} (z : V → Bool) : List V → Bool
  | [] => false
  | v :: vs => xor (z v) (xorList z vs)

theorem countEq_eq_zero_of_not_mem {V : Type} [DecidableEq V] (v : V) :
    ∀ (xs : List V), v ∉ xs → countEq v xs = 0
  | [], _ => rfl
  | x :: xs, hnm => by
    have hne : x ≠ v := fun h => hnm (by subst h; simp)
    have hrest : v ∉ xs := fun h => hnm (by simp [h])
    simp [countEq, hne, countEq_eq_zero_of_not_mem v xs hrest]

theorem countEq_cancelInsert_mod2 {V : Type} [DecidableEq V] (v x : V) :
    ∀ (ys : List V),
      (countEq v (cancelInsert x ys)) % 2 = ((if x = v then 1 else 0) + countEq v ys) % 2
  | [] => by simp [cancelInsert, countEq]
  | y :: ys => by
    simp only [cancelInsert]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, countEq]
      by_cases hxv : x = v <;> simp [hxv] <;> omega
    · simp only [hxy, ↓reduceIte, countEq]
      have ih := countEq_cancelInsert_mod2 v x ys
      omega

theorem countEq_cancelAll_mod2 {V : Type} [DecidableEq V] (v : V) :
    ∀ (xs : List V), (countEq v (cancelAll xs)) % 2 = (countEq v xs) % 2
  | [] => rfl
  | x :: xs => by
    simp only [cancelAll, countEq]
    rw [countEq_cancelInsert_mod2 v x (cancelAll xs)]
    have ih := countEq_cancelAll_mod2 v xs
    omega

theorem mem_cancelInsert_ne {V : Type} [DecidableEq V] {u x : V} (hne : u ≠ x) :
    ∀ {ys : List V}, u ∈ cancelInsert x ys → u ∈ ys
  | [], h => by
    simp [cancelInsert] at h
    exact absurd h hne
  | y :: ys, h => by
    simp only [cancelInsert] at h
    by_cases hxy : x = y
    · subst hxy; simp at h; exact List.mem_cons_of_mem _ h
    · simp only [hxy, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | hrest
      · simp
      · exact List.mem_cons_of_mem _ (mem_cancelInsert_ne hne hrest)

theorem cancelInsert_nodup {V : Type} [DecidableEq V] (x : V) :
    ∀ {ys : List V}, ListNodup ys → ListNodup (cancelInsert x ys)
  | [], _ => ⟨by simp, trivial⟩
  | y :: ys, ⟨hny, hnd_tl⟩ => by
    simp only [cancelInsert]
    by_cases hxy : x = y
    · subst hxy; simp [hnd_tl]
    · simp only [hxy, ↓reduceIte, ListNodup]
      refine ⟨?_, cancelInsert_nodup x hnd_tl⟩
      intro hy_mem
      have hyx : y ≠ x := fun h => hxy h.symm
      exact hny (mem_cancelInsert_ne hyx hy_mem)

theorem cancelAll_nodup {V : Type} [DecidableEq V] :
    ∀ (xs : List V), ListNodup (cancelAll xs)
  | [] => trivial
  | x :: xs => cancelInsert_nodup x (cancelAll_nodup xs)

/-- **Theorem 3.1 (`cancelAll_eq_nil_iff_even_multiplicity`)**:
    `cancelAll xs = []` if and only if every element `v : V` occurs an EVEN number of times in `xs`! -/
theorem cancelAll_eq_nil_iff_even_multiplicity {V : Type} [DecidableEq V] (xs : List V) :
    cancelAll xs = [] ↔ ∀ v : V, (countEq v xs) % 2 = 0 := by
  constructor
  · intro hnil v
    have hmod := countEq_cancelAll_mod2 v xs
    rw [hnil] at hmod
    simpa [countEq] using hmod.symm
  · intro heven
    cases hca : cancelAll xs with
    | nil => rfl
    | cons w ws =>
      have hnd : ListNodup (w :: ws) := hca ▸ cancelAll_nodup xs
      rcases hnd with ⟨hnw, _⟩
      have hcnt : countEq w (w :: ws) = 1 := by
        simp [countEq, countEq_eq_zero_of_not_mem w ws hnw]
      have hmod := countEq_cancelAll_mod2 w xs
      rw [hca, hcnt, heven w] at hmod
      omega

theorem signProd_cancelInsert {V : Type} [DecidableEq V] (f : V → Int)
    (hf : IsGlobalSignColoring f) (x : V) :
    ∀ (ys : List V), signProd f (cancelInsert x ys) = f x * signProd f ys
  | [] => by simp [cancelInsert, signProd]
  | y :: ys => by
    simp only [cancelInsert]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, signProd]
      rw [← Int.mul_assoc, (hf x).mul_self, Int.one_mul]
    · simp only [hxy, ↓reduceIte, signProd, signProd_cancelInsert f hf x ys]
      rw [← Int.mul_assoc, Int.mul_comm (f y) (f x), Int.mul_assoc]

theorem signProd_cancelAll {V : Type} [DecidableEq V] (f : V → Int)
    (hf : IsGlobalSignColoring f) :
    ∀ (xs : List V), signProd f (cancelAll xs) = signProd f xs
  | [] => rfl
  | x :: xs => by
    simp only [cancelAll, signProd, signProd_cancelInsert f hf x (cancelAll xs),
      signProd_cancelAll f hf xs]

theorem xorList_cancelInsert {V : Type} [DecidableEq V] (z : V → Bool) (x : V) :
    ∀ (ys : List V), xorList z (cancelInsert x ys) = xor (z x) (xorList z ys)
  | [] => by simp [cancelInsert, xorList]
  | y :: ys => by
    simp only [cancelInsert]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, xorList]
      cases z x <;> cases xorList z ys <;> rfl
    · simp only [hxy, ↓reduceIte, xorList, xorList_cancelInsert z x ys]
      cases z y <;> cases z x <;> cases xorList z ys <;> rfl

theorem xorList_cancelAll {V : Type} [DecidableEq V] (z : V → Bool) :
    ∀ (xs : List V), xorList z (cancelAll xs) = xorList z xs
  | [] => rfl
  | x :: xs => by
    simp only [cancelAll, xorList, xorList_cancelInsert z x (cancelAll xs),
      xorList_cancelAll z xs]

/-- **Theorem 3.2A (`even_multiplicity_signProd_eq_one`)**:
    For ANY vertex list `xs : List V` where every vertex has even multiplicity and ANY global sign
    coloring `f : V → {-1, +1}`, the product `∏_{v ∈ xs} f(v)` equals `+1`. -/
theorem even_multiplicity_signProd_eq_one {V : Type} [DecidableEq V]
    (xs : List V) (heven : ∀ v : V, (countEq v xs) % 2 = 0)
    (f : V → Int) (hf : IsGlobalSignColoring f) :
    signProd f xs = 1 := by
  rw [← signProd_cancelAll f hf xs, (cancelAll_eq_nil_iff_even_multiplicity xs).mpr heven]
  rfl

/-- **Theorem 3.2B (`even_multiplicity_xorList_eq_false`)**:
    For ANY vertex list `xs : List V` where every vertex has even multiplicity and ANY Boolean
    assignment `z : V → Bool`, the XOR sum `⨁_{v ∈ xs} z(v)` equals `false`. -/
theorem even_multiplicity_xorList_eq_false {V : Type} [DecidableEq V]
    (xs : List V) (heven : ∀ v : V, (countEq v xs) % 2 = 0) (z : V → Bool) :
    xorList z xs = false := by
  rw [← xorList_cancelAll z xs, (cancelAll_eq_nil_iff_even_multiplicity xs).mpr heven]
  rfl

private theorem evalF2_zero_imp_xorList_parity {V : Type} (z : V → Bool) :
    ∀ (C : List (Line4 V)),
      evalWeightedF2 z (C.map (fun L => (L, 1))) = 0 →
      boolToSign (xorList z (allEndpoints C)) = if C.length % 2 = 1 then -1 else 1
  | [], _ => rfl
  | L :: rest, h0 => by
    simp only [List.map_cons, evalWeightedF2, Nat.one_mul] at h0
    have hL0 : f2LineEven z L = 0 := by omega
    have hrest0 : evalWeightedF2 z (rest.map (fun M => (M, 1))) = 0 := by omega
    have ih := evalF2_zero_imp_xorList_parity z rest hrest0
    have hLxor : xor (xor (xor (z L.1) (z L.2.1)) (z L.2.2.1)) (z L.2.2.2) = true := by
      unfold f2LineEven at hL0
      cases h : xor (xor (xor (z L.1) (z L.2.1)) (z L.2.2.1)) (z L.2.2.2)
      · rw [h] at hL0; simp at hL0
      · rfl
    have hexp : xorList z (allEndpoints (L :: rest)) =
        xor (xor (xor (xor (z L.1) (z L.2.1)) (z L.2.2.1)) (z L.2.2.2))
            (xorList z (allEndpoints rest)) := by
      simp only [allEndpoints, xorList]
      cases z L.1 <;> cases z L.2.1 <;> cases z L.2.2.1 <;> cases z L.2.2.2 <;>
      cases xorList z (allEndpoints rest) <;> rfl
    rw [hexp, hLxor, boolToSign_xor, ih]
    simp only [boolToSign, List.length_cons]
    by_cases hp : rest.length % 2 = 1
    · have hp2 : (rest.length + 1) % 2 = 0 := by omega
      simp [hp, hp2]
    · have hp2 : (rest.length + 1) % 2 = 1 := by omega
      simp [hp, hp2]

/-- **Theorem 3.3A (`odd_f2_cohomology_rule_f2Sound`, Master Layer-2 `F_2` Soundness Theorem)**:
    For ANY vertex type `V` with `[DecidableEq V]` and ANY list of 4-point lines `C : List (Line4 V)`
    having ODD length (`C.length % 2 = 1`) and EVEN vertex incidence degrees (`IsEvenDegreeCycle C`),
    the catalyst-free unit-weight forcing rule `ForcingRule.ofOddF2Cycle C` is `F2Sound`! -/
theorem odd_f2_cohomology_rule_f2Sound {V : Type} [DecidableEq V]
    (C : List (Line4 V)) (hodd : C.length % 2 = 1) (heven : IsEvenDegreeCycle C) :
    (ForcingRule.ofOddF2Cycle C).F2Sound := by
  intro z
  unfold ForcingRule.ofOddF2Cycle ForcingRule.evalF2
  dsimp only
  cases h : evalWeightedF2 z (C.map (fun L => (L, 1))) with
  | zero =>
    have hpar := evalF2_zero_imp_xorList_parity z C h
    have hzero := even_multiplicity_xorList_eq_false (allEndpoints C) heven z
    rw [hzero, hodd] at hpar
    simp [boolToSign] at hpar
  | succ n =>
    omega

/-- **Theorem 3.3B (`odd_f2_cohomology_rule_sound`, Master Layer-2 Line-Free Soundness Theorem)**:
    Every closed odd `F_2`-cohomology cycle `C` (`C.length % 2 = 1` and `IsEvenDegreeCycle C`)
    defines an unconditionally `Sound` Hales–Jewett forcing rule (`∑_{L ∈ C} e_L(f) ≥ 1` on every
    line-free `±1` coloring `f`, with zero catalyst lines and zero SAT solving)! -/
theorem odd_f2_cohomology_rule_sound {V : Type} [DecidableEq V]
    (C : List (Line4 V)) (hodd : C.length % 2 = 1) (heven : IsEvenDegreeCycle C) :
    (ForcingRule.ofOddF2Cycle C).Sound :=
  ForcingRule.f2Sound_implies_sound _ (odd_f2_cohomology_rule_f2Sound C hodd heven)

/-- Executable Boolean certificate checker for `IsOddF2CohomologyCycle` via `cancelAll`:
    runs in pure Lean 4 kernel (`decide`, zero `native_decide`!). -/
def checkOddF2Cycle {V : Type} [DecidableEq V] (C : List (Line4 V)) : Bool :=
  let rec nodupBool : List (Line4 V) → Bool
    | [] => true
    | x :: xs => !(xs.contains x) && nodupBool xs
  nodupBool C && decide (C.length % 2 = 1) && decide (cancelAll (allEndpoints C) = [])

private theorem nodupBool_true_imp_listNodup {V : Type} [DecidableEq V] :
    ∀ (C : List (Line4 V)), checkOddF2Cycle.nodupBool C = true → ListNodup C
  | [], _ => trivial
  | x :: xs, h => by
    simp only [checkOddF2Cycle.nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨?_, nodupBool_true_imp_listNodup xs h.2⟩
    intro hmem
    have hc : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [hc] at h
    cases h.1

/-- Soundness of the executable pure-kernel cycle verifier `checkOddF2Cycle`:
    `checkOddF2Cycle C = true` implies `IsOddF2CohomologyCycle C`, `(ofOddF2Cycle C).F2Sound`,
    and `(ofOddF2Cycle C).Sound`! -/
theorem checkOddF2Cycle_sound {V : Type} [DecidableEq V] (C : List (Line4 V))
    (hok : checkOddF2Cycle C = true) :
    IsOddF2CohomologyCycle C ∧
    (ForcingRule.ofOddF2Cycle C).F2Sound ∧
    (ForcingRule.ofOddF2Cycle C).Sound := by
  unfold checkOddF2Cycle at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hnd_b, hodd⟩, hcan⟩
  have hnd : ListNodup C := nodupBool_true_imp_listNodup C hnd_b
  have heven : IsEvenDegreeCycle C :=
    (cancelAll_eq_nil_iff_even_multiplicity (allEndpoints C)).mp hcan
  exact ⟨⟨hnd, hodd, heven⟩,
    odd_f2_cohomology_rule_f2Sound C hodd heven,
    odd_f2_cohomology_rule_sound C hodd heven⟩

-- =============================================================================
-- SECTION 4: CANONICAL INSTANCES — LAYER-1 `T_2` STAR vs LAYER-3 ATOMIC CATALYST
-- =============================================================================

/-- Canonical 5-corner `T_2^(4)` star on 10 vertices `Fin 10`
    (`0..3` outer vertices, `4..9` edge midpoints `m01, m02, m03, m12, m13, m23`). -/
def T2FiveStarCycle : List (Line4 (Fin 10)) :=
  [ (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩),
    (⟨0, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩),
    (⟨4, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩),
    (⟨5, by decide⟩, ⟨7, by decide⟩, ⟨2, by decide⟩, ⟨9, by decide⟩),
    (⟨6, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨3, by decide⟩) ]

/-- **Corollary 4.1 (`T2_five_star_rule_sound`)**:
    The classic 10-vertex, 5-corner `T_2^(4)` star is a verified length-5 closed odd `F_2`-cycle,
    hence both `F2Sound` and `Sound` (`bound = 1`, `totalWeight = 5`, forced density `1/5`). -/
theorem T2_five_star_rule_sound :
    IsOddF2CohomologyCycle T2FiveStarCycle ∧
    (ForcingRule.ofOddF2Cycle T2FiveStarCycle).F2Sound ∧
    (ForcingRule.ofOddF2Cycle T2FiveStarCycle).Sound :=
  checkOddF2Cycle_sound T2FiveStarCycle (by decide)

/-- Minimal 5-vertex Layer-3 Catalyst Rule on `Fin 5` (`{v_0, v_1, v_2, v_3, a}`):
    4 weighted faces `L_0..L_3` incident to apex `a = 4`, plus 1 unweighted base catalyst
    face `L* = (0, 1, 2, 3)`, forcing `bound = 1` (`density = 1/4 > 0`). -/
def atomicK5CatalystRule : ForcingRule (Fin 5) where
  weightedLines :=
    [ ((⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩), 1),
      ((⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩), 1),
      ((⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩), 1),
      ((⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩), 1) ]
  catalystLines :=
    [ (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩) ]
  bound := 1

private theorem atomic_K5_trap_spins (x0 x1 x2 x3 xa : Int)
    (s0 : IsSign x0) (s1 : IsSign x1) (s2 : IsSign x2) (s3 : IsSign x3) (sa : IsSign xa)
    (lf0 : x1 + x2 + x3 + xa ≠ 4 ∧ x1 + x2 + x3 + xa ≠ -4)
    (lf1 : x0 + x2 + x3 + xa ≠ 4 ∧ x0 + x2 + x3 + xa ≠ -4)
    (lf2 : x0 + x1 + x3 + xa ≠ 4 ∧ x0 + x1 + x3 + xa ≠ -4)
    (lf3 : x0 + x1 + x2 + xa ≠ 4 ∧ x0 + x1 + x2 + xa ≠ -4)
    (hsum : (if x1 + x2 + x3 + xa = 0 then 1 else 0) +
            (if x0 + x2 + x3 + xa = 0 then 1 else 0) +
            (if x0 + x1 + x3 + xa = 0 then 1 else 0) +
            (if x0 + x1 + x2 + xa = 0 then 1 else 0) = 0) :
    x0 = x1 ∧ x1 = x2 ∧ x2 = x3 := by
  rcases s0 with rfl | rfl <;> rcases s1 with rfl | rfl <;>
  rcases s2 with rfl | rfl <;> rcases s3 with rfl | rfl <;>
  rcases sa with rfl | rfl <;>
  revert lf0 lf1 lf2 lf3 hsum <;> decide

/-- **Theorem 4.2 (`atomic_K5_catalyst_strictly_non_parity`)**:
    Constructive separation between Layer-2 `F_2`-Cohomology and Layer-3 Catalyst Rules:
    `atomicK5CatalystRule` is `Sound` on line-free colorings (`bound = 1` out of `totalWeight = 4`),
    yet NOT `F2Sound` (`evalF2 z₀ = 0 < 1` under `z₀ = (false, false, false, false, true)` where
    the unweighted catalyst line `(0, 1, 2, 3)` is `(4, 0)`-monochromatic)! -/
theorem atomic_K5_catalyst_strictly_non_parity :
    atomicK5CatalystRule.StrictlyNonParity := by
  constructor
  · apply ForcingRule.catalyst_monochromatic_trap_sound
    intro f hf hwl hlt
    let v0 : Fin 5 := ⟨0, by decide⟩
    let v1 : Fin 5 := ⟨1, by decide⟩
    let v2 : Fin 5 := ⟨2, by decide⟩
    let v3 : Fin 5 := ⟨3, by decide⟩
    let va : Fin 5 := ⟨4, by decide⟩
    have lf0 : LineFree4 f (v1, v2, v3, va) := hwl ((v1, v2, v3, va), 1) (List.Mem.head _)
    have lf1 : LineFree4 f (v0, v2, v3, va) := hwl ((v0, v2, v3, va), 1) (List.Mem.tail _ (List.Mem.head _))
    have lf2 : LineFree4 f (v0, v1, v3, va) := hwl ((v0, v1, v3, va), 1) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have lf3 : LineFree4 f (v0, v1, v2, va) := hwl ((v0, v1, v2, va), 1) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    have hsum : lineBal f (v1, v2, v3, va) + lineBal f (v0, v2, v3, va) +
        lineBal f (v0, v1, v3, va) + lineBal f (v0, v1, v2, va) = 0 := by
      change 1 * lineBal f (v1, v2, v3, va) + (1 * lineBal f (v0, v2, v3, va) +
        (1 * lineBal f (v0, v1, v3, va) + (1 * lineBal f (v0, v1, v2, va) + 0))) < 1 at hlt
      simp only [Nat.one_mul, Nat.add_zero, ← Nat.add_assoc] at hlt
      exact Nat.lt_one_iff.mp hlt
    exact ⟨(v0, v1, v2, v3), List.Mem.head _,
      atomic_K5_trap_spins (f v0) (f v1) (f v2) (f v3) (f va)
        (hf v0) (hf v1) (hf v2) (hf v3) (hf va) lf0 lf1 lf2 lf3 hsum⟩
  · intro hf2
    let z0 : Fin 5 → Bool := fun i => decide (i.val = 4)
    have hz : atomicK5CatalystRule.evalF2 z0 ≥ 1 := hf2 z0
    have hev : atomicK5CatalystRule.evalF2 z0 = 0 := by decide
    rw [hev] at hz
    exact absurd hz (by decide)

end HJ42.ForcingRules
