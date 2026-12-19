import HJBounds.HJ42ForcingRules

/-!
# HJ42StructureAndRankTheorems.lean

Pure-kernel (`Init`-only, zero `sorry`, zero `native_decide`, zero `Classical.choice`,
zero custom axioms) Lean 4.35.0 formalization of the **Structural, Poset-Rank, `F_2`-Syzygy,
Simplex-Separation, and Abelian Automaton Theorems** governing `HJ(4, 2)`:

1. **Open Boundary Composite-Spin Rules & Complete Mirsky Poset Rank-Collapse (`Section 1`):**
   - `open_3line_vtx_packet_lower_bound` & `open_4line_edge_packet_lower_bound`
   - `mirsky_poset_rank_collapse`
   - `universal_2spin_irreflexive_ceiling_1_9`
   - `poset_height_le_2_zero_ceiling`, `poset_height_le_4_ceiling_1_15`, `poset_height_le_6_ceiling_1_13`
   - `canonical_chain_alternating_tight_all_k`

2. **Exact `F_2`-Incidence Syzygy Basis `P_S` on `[4]^d` — Annihilation & Independence (`Section 2`):**
   - `syzygyP_annihilates_every_combinatorial_line`
   - `syzygyP_vanishes_on_pure_axes`
   - `syzygyP_family_linearly_independent`

3. **Constructive `T_10^(4)` Layer-3 Separation & PureTI Abelian MPS Classification (`Section 3`):**
   - `t10_simplex_f2_all_t2_amo_witness`
   - `abelian_automaton_bracket_line_free_all_n`
   - `mod8_tm_line_free_scales_1_to_7_and_mono_scale_8`
   - `mod11_linear_globally_line_free_up_to_dim_10`
   - `mod13_automaton_globally_line_free_up_to_dim_12`
-/

namespace HJ42.StructureAndRank

open HJ42.ForcingRules

-- =============================================================================
-- SECTION 1: OPEN COMPOSITE-SPIN PACKETS & MIRSKY POSET RANK-COLLAPSE THEOREM
-- =============================================================================

private theorem lineBal_zero_or_one {V : Type} (f : V → Int) (L : Line4 V) :
    lineBal f L = 0 ∨ lineBal f L = 1 := by
  unfold lineBal
  by_cases h : lineSum4 f L = 0
  · simp [h]
  · simp [h]

/-- **Theorem 1.1 (`open_3line_vtx_packet_lower_bound`)**:
    On any 3 line-free lines `L₁, L₂, L₃` whose endpoint products cancel interior vertices to leave
    two boundary composite spins `X, Y ∈ {-1, +1}` (`quadProd4 L₁ * quadProd4 L₂ * quadProd4 L₃ = X * Y`),
    `2 * (e_{L₁} + e_{L₂} + e_{L₃}) ≥ 1 + X * Y`. -/
theorem open_3line_vtx_packet_lower_bound {V : Type}
    (f : V → Int) (hf : IsGlobalSignColoring f)
    (L₁ L₂ L₃ : Line4 V)
    (hlf₁ : LineFree4 f L₁) (hlf₂ : LineFree4 f L₂) (hlf₃ : LineFree4 f L₃)
    (X Y : Int) (hX : IsSign X) (hY : IsSign Y)
    (hcancel : quadProd4 f L₁ * quadProd4 f L₂ * quadProd4 f L₃ = X * Y) :
    2 * ((lineBal f L₁ + lineBal f L₂ + lineBal f L₃ : Nat) : Int) ≥ 1 + X * Y := by
  have p₁ := (line_free_balance_duality f L₁ (hf _) (hf _) (hf _) (hf _) hlf₁).2.2
  have p₂ := (line_free_balance_duality f L₂ (hf _) (hf _) (hf _) (hf _) hlf₂).2.2
  have p₃ := (line_free_balance_duality f L₃ (hf _) (hf _) (hf _) (hf _) hlf₃).2.2
  have hprod : paritySign (lineBal f L₁) * paritySign (lineBal f L₂) * paritySign (lineBal f L₃) =
      -(X * Y) := by
    rw [p₁, p₂, p₃]
    have halg : (-quadProd4 f L₁) * (-quadProd4 f L₂) * (-quadProd4 f L₃) =
        -(quadProd4 f L₁ * quadProd4 f L₂ * quadProd4 f L₃) := by
      simp [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [halg, hcancel]
  rcases lineBal_zero_or_one f L₁ with b₁ | b₁ <;>
  rcases lineBal_zero_or_one f L₂ with b₂ | b₂ <;>
  rcases lineBal_zero_or_one f L₃ with b₃ | b₃ <;>
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
  rw [b₁, b₂, b₃] at hprod ⊢ <;>
  dsimp [paritySign] at hprod <;> omega

/-- **Theorem 1.2 (`open_4line_edge_packet_lower_bound`)**:
    On any 4 line-free lines `L₁, L₂, L₃, L₄` whose endpoint products cancel interior vertices to leave
    two boundary composite spins `X, Y ∈ {-1, +1}` (`∏_{i=1}^4 quadProd4 L_i = X * Y`),
    `2 * (e_{L₁} + e_{L₂} + e_{L₃} + e_{L₄}) ≥ 1 - X * Y`. -/
theorem open_4line_edge_packet_lower_bound {V : Type}
    (f : V → Int) (hf : IsGlobalSignColoring f)
    (L₁ L₂ L₃ L₄ : Line4 V)
    (hlf₁ : LineFree4 f L₁) (hlf₂ : LineFree4 f L₂)
    (hlf₃ : LineFree4 f L₃) (hlf₄ : LineFree4 f L₄)
    (X Y : Int) (hX : IsSign X) (hY : IsSign Y)
    (hcancel : quadProd4 f L₁ * quadProd4 f L₂ * quadProd4 f L₃ * quadProd4 f L₄ = X * Y) :
    2 * ((lineBal f L₁ + lineBal f L₂ + lineBal f L₃ + lineBal f L₄ : Nat) : Int) ≥ 1 - X * Y := by
  have p₁ := (line_free_balance_duality f L₁ (hf _) (hf _) (hf _) (hf _) hlf₁).2.2
  have p₂ := (line_free_balance_duality f L₂ (hf _) (hf _) (hf _) (hf _) hlf₂).2.2
  have p₃ := (line_free_balance_duality f L₃ (hf _) (hf _) (hf _) (hf _) hlf₃).2.2
  have p₄ := (line_free_balance_duality f L₄ (hf _) (hf _) (hf _) (hf _) hlf₄).2.2
  have hprod : paritySign (lineBal f L₁) * paritySign (lineBal f L₂) *
      paritySign (lineBal f L₃) * paritySign (lineBal f L₄) = X * Y := by
    rw [p₁, p₂, p₃, p₄]
    have halg : (-quadProd4 f L₁) * (-quadProd4 f L₂) * (-quadProd4 f L₃) * (-quadProd4 f L₄) =
        quadProd4 f L₁ * quadProd4 f L₂ * quadProd4 f L₃ * quadProd4 f L₄ := by
      simp [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [halg, hcancel]
  rcases lineBal_zero_or_one f L₁ with b₁ | b₁ <;>
  rcases lineBal_zero_or_one f L₂ with b₂ | b₂ <;>
  rcases lineBal_zero_or_one f L₃ with b₃ | b₃ <;>
  rcases lineBal_zero_or_one f L₄ with b₄ | b₄ <;>
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
  rw [b₁, b₂, b₃, b₄] at hprod ⊢ <;>
  dsimp [paritySign] at hprod <;> omega

/-- Weighted 2-spin packet system on an index / poset type `P`. -/
structure Weighted2SpinSystem (P : Type) where
  vtxWeights : List (P × Nat)
  edgeWeights : List (P × P × Nat)

namespace Weighted2SpinSystem

def sumVtx {P : Type} : List (P × Nat) → Nat
  | [] => 0
  | (_, α) :: rest => α + sumVtx rest

def sumEdge {P : Type} : List (P × P × Nat) → Nat
  | [] => 0
  | (_, _, β) :: rest => β + sumEdge rest

/-- Total line weight `W = 3 * ∑ α_u + 4 * ∑ β_{uv}`. -/
def totalLineCost {P : Type} (sys : Weighted2SpinSystem P) : Nat :=
  3 * sumVtx sys.vtxWeights + 4 * sumEdge sys.edgeWeights

def evalVtx2 {P : Type} (x y : P → Int) : List (P × Nat) → Int
  | [] => 0
  | (u, α) :: rest => (α : Int) * (1 + x u * y u) + evalVtx2 x y rest

def evalEdge2 {P : Type} (x y : P → Int) : List (P × P × Nat) → Int
  | [] => 0
  | (u, v, β) :: rest => (β : Int) * (1 - x u * y v) + evalEdge2 x y rest

/-- Doubled 2-spin packet payoff `Φ(x, y) = ∑ α_u (1 + x_u y_u) + ∑ β_{uv} (1 - x_u y_v)`. -/
def payoff2 {P : Type} (sys : Weighted2SpinSystem P) (x y : P → Int) : Int :=
  evalVtx2 x y sys.vtxWeights + evalEdge2 x y sys.edgeWeights

/-- Pushforward of `sys` along any homomorphism / rank map `rk : P → Q`. -/
def map {P Q : Type} (rk : P → Q) (sys : Weighted2SpinSystem P) : Weighted2SpinSystem Q where
  vtxWeights := sys.vtxWeights.map (fun p => (rk p.1, p.2))
  edgeWeights := sys.edgeWeights.map (fun e => (rk e.1, rk e.2.1, e.2.2))

private theorem sumVtx_map {P Q : Type} (rk : P → Q) :
    ∀ (vs : List (P × Nat)), sumVtx (vs.map (fun p => (rk p.1, p.2))) = sumVtx vs
  | [] => rfl
  | (_, _) :: tl => by simp [sumVtx, sumVtx_map rk tl]

private theorem sumEdge_map {P Q : Type} (rk : P → Q) :
    ∀ (es : List (P × P × Nat)), sumEdge (es.map (fun e => (rk e.1, rk e.2.1, e.2.2))) = sumEdge es
  | [] => rfl
  | (_, _, _) :: tl => by simp [sumEdge, sumEdge_map rk tl]

private theorem evalVtx2_map {P Q : Type} (rk : P → Q) (xQ yQ : Q → Int) :
    ∀ (vs : List (P × Nat)),
      evalVtx2 xQ yQ (vs.map (fun p => (rk p.1, p.2))) =
      evalVtx2 (fun u => xQ (rk u)) (fun u => yQ (rk u)) vs
  | [] => rfl
  | (_, _) :: tl => by simp [evalVtx2, evalVtx2_map rk xQ yQ tl]

private theorem evalEdge2_map {P Q : Type} (rk : P → Q) (xQ yQ : Q → Int) :
    ∀ (es : List (P × P × Nat)),
      evalEdge2 xQ yQ (es.map (fun e => (rk e.1, rk e.2.1, e.2.2))) =
      evalEdge2 (fun u => xQ (rk u)) (fun u => yQ (rk u)) es
  | [] => rfl
  | (_, _, _) :: tl => by simp [evalEdge2, evalEdge2_map rk xQ yQ tl]

end Weighted2SpinSystem

/-- **Theorem 1.3 (`mirsky_poset_rank_collapse`, Complete Mirsky Poset Rank-Collapse Theorem)**:
    For ANY weighted 2-spin system `sys` on `P`, ANY target chain `Q`, and ANY map `rk : P → Q`:
    1. `(sys.map rk).totalLineCost = sys.totalLineCost`, and
    2. Pulling back ANY spin assignment `(xQ, yQ)` on `Q` to `(xQ ∘ rk, yQ ∘ rk)` on `P` preserves
       `payoff2` identically! -/
theorem mirsky_poset_rank_collapse {P Q : Type}
    (sys : Weighted2SpinSystem P) (rk : P → Q) (xQ yQ : Q → Int) :
    (sys.map rk).totalLineCost = sys.totalLineCost ∧
    sys.payoff2 (fun u => xQ (rk u)) (fun u => yQ (rk u)) = (sys.map rk).payoff2 xQ yQ := by
  constructor
  · unfold Weighted2SpinSystem.totalLineCost Weighted2SpinSystem.map
    dsimp only
    rw [Weighted2SpinSystem.sumVtx_map, Weighted2SpinSystem.sumEdge_map]
  · unfold Weighted2SpinSystem.payoff2 Weighted2SpinSystem.map
    dsimp only
    rw [Weighted2SpinSystem.evalVtx2_map, Weighted2SpinSystem.evalEdge2_map]

/-- Integer sum over a list `∑_{a ∈ xs} g a`. -/
def intListSum {α : Type} (g : α → Int) : List α → Int
  | [] => 0
  | x :: xs => g x + intListSum g xs

theorem intListSum_add {α : Type} (g₁ g₂ : α → Int) :
    ∀ (xs : List α), intListSum (fun a => g₁ a + g₂ a) xs = intListSum g₁ xs + intListSum g₂ xs
  | [] => rfl
  | _ :: xs => by simp only [intListSum, intListSum_add g₁ g₂ xs]; omega

theorem intListSum_mul_left {α : Type} (c : Int) (g : α → Int) :
    ∀ (xs : List α), intListSum (fun a => c * g a) xs = c * intListSum g xs
  | [] => by simp [intListSum]
  | _ :: xs => by simp only [intListSum, intListSum_mul_left c g xs, Int.mul_add]

theorem intListSum_const {α : Type} (c : Int) :
    ∀ (xs : List α), intListSum (fun _ => c) xs = c * (xs.length : Int)
  | [] => by simp [intListSum]
  | _ :: xs => by
    simp only [intListSum, intListSum_const c xs, List.length_cons]
    have : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [this, Int.mul_add, Int.mul_one]
    omega

private theorem intListSum_append {α : Type} (g : α → Int) :
    ∀ (a b : List α), intListSum g (a ++ b) = intListSum g a + intListSum g b
  | [], _ => by simp [intListSum]
  | _ :: tl, b => by simp only [List.cons_append, intListSum, intListSum_append g tl b]; omega

private theorem intListSum_map {α β : Type} (f : α → β) (g : β → Int) :
    ∀ (xs : List α), intListSum g (xs.map f) = intListSum (fun a => g (f a)) xs
  | [] => rfl
  | _ :: tl => by simp [intListSum, intListSum_map f g tl]

/-- Computable pigeonhole minimum principle (zero `Classical.choice`!). -/
theorem exists_mem_le_of_weighted_sum_le {α : Type} (w val : α → Int) (B : Int) :
    ∀ (xs : List α),
      (∀ a ∈ xs, 0 ≤ w a) →
      0 < intListSum w xs →
      intListSum (fun a => w a * val a) xs ≤ B * intListSum w xs →
      ∃ a ∈ xs, 0 < w a ∧ val a ≤ B
  | [], _, hpos, _ => by simp [intListSum] at hpos
  | x :: xs, hw, hpos, hle => by
    simp only [intListSum] at hpos hle
    have hwx : 0 ≤ w x := hw x (List.Mem.head _)
    by_cases hxpos : 0 < w x
    · by_cases hval : val x ≤ B
      · exact ⟨x, List.Mem.head _, hxpos, hval⟩
      · have hgt : B + 1 ≤ val x := by omega
        have hmul : w x * (B + 1) ≤ w x * val x := Int.mul_le_mul_of_nonneg_left hgt hwx
        have hwxB : B * w x + w x ≤ w x * val x := by
          have hc : w x * (B + 1) = B * w x + w x := by
            rw [Int.mul_add, Int.mul_one, Int.mul_comm]
          omega
        have hrest_pos : 0 < intListSum w xs := by
          by_cases hr : 0 < intListSum w xs
          · exact hr
          · have hsum_nonneg : ∀ (ys : List α), (∀ a ∈ ys, 0 ≤ w a) → 0 ≤ intListSum w ys := by
              intro ys hys
              induction ys with
              | nil => exact Int.le_refl 0
              | cons y tl ih =>
                simp only [intListSum]
                have hy := hys y (List.Mem.head _)
                have htl := ih (fun a ha => hys a (List.Mem.tail _ ha))
                omega
            have hr0 : intListSum w xs = 0 := by
              have hnn := hsum_nonneg xs (fun a ha => hw a (List.Mem.tail _ ha))
              omega
            have h0s : ∀ (ys : List α), (∀ a ∈ ys, 0 ≤ w a) → intListSum w ys = 0 →
                intListSum (fun a => w a * val a) ys = 0 := by
              intro ys hys hz
              induction ys with
              | nil => rfl
              | cons y tl ih =>
                simp only [intListSum] at hz ⊢
                have hy := hys y (List.Mem.head _)
                have htl_nn : 0 ≤ intListSum w tl :=
                  hsum_nonneg tl (fun a ha => hys a (List.Mem.tail _ ha))
                have hy0 : w y = 0 := by omega
                have htl0 : intListSum w tl = 0 := by omega
                rw [hy0, Int.zero_mul, Int.zero_add]
                exact ih (fun a ha => hys a (List.Mem.tail _ ha)) htl0
            have hrz := h0s xs (fun a ha => hw a (List.Mem.tail _ ha)) hr0
            rw [hr0, hrz, Int.add_zero, Int.add_zero] at hle
            omega
        have hrest_le : intListSum (fun a => w a * val a) xs ≤ B * intListSum w xs := by
          rw [Int.mul_add] at hle
          omega
        rcases exists_mem_le_of_weighted_sum_le w val B xs
            (fun a ha => hw a (List.Mem.tail _ ha)) hrest_pos hrest_le with ⟨a, ha, hwa, hva⟩
        exact ⟨a, List.Mem.tail _ ha, hwa, hva⟩
    · have hwx0 : w x = 0 := by omega
      rw [hwx0] at hpos hle
      simp only [Int.zero_add, Int.zero_mul] at hpos hle
      rcases exists_mem_le_of_weighted_sum_le w val B xs
          (fun a ha => hw a (List.Mem.tail _ ha)) hpos hle with ⟨a, ha, hwa, hva⟩
      exact ⟨a, List.Mem.tail _ ha, hwa, hva⟩

/-- Prepend a single spin pair `(sx, sy)` at coordinate `0`. -/
def consSpinPair {m : Nat} (sx sy : Int) (cfg : (Fin m → Int) × (Fin m → Int)) :
    (Fin (m + 1) → Int) × (Fin (m + 1) → Int) :=
  (Fin.cases sx cfg.1, Fin.cases sy cfg.2)

/-- All `3^m` ternary 2-spin configurations `{(+1,+1), (+1,-1), (-1,+1)}^m` on `Fin m`. -/
def ternaryConfigs : (m : Nat) → List ((Fin m → Int) × (Fin m → Int))
  | 0 => [(fun i => Fin.elim0 i, fun i => Fin.elim0 i)]
  | m + 1 =>
    (ternaryConfigs m).map (consSpinPair 1 1) ++
    ((ternaryConfigs m).map (consSpinPair 1 (-1)) ++
     (ternaryConfigs m).map (consSpinPair (-1) 1))

private theorem ternaryConfigs_signs :
    ∀ (m : Nat) (cfg : (Fin m → Int) × (Fin m → Int)),
      cfg ∈ ternaryConfigs m → IsGlobalSignColoring cfg.1 ∧ IsGlobalSignColoring cfg.2
  | 0, _, _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | m + 1, cfg, hmem => by
    simp only [ternaryConfigs, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · rcases ternaryConfigs_signs m c hc with ⟨hx, hy⟩
      refine ⟨?_, ?_⟩ <;> intro i <;> refine Fin.cases ?_ ?_ i
      · exact Or.inl rfl
      · exact fun j => hx j
      · exact Or.inl rfl
      · exact fun j => hy j
    · rcases ternaryConfigs_signs m c hc with ⟨hx, hy⟩
      refine ⟨?_, ?_⟩ <;> intro i <;> refine Fin.cases ?_ ?_ i
      · exact Or.inl rfl
      · exact fun j => hx j
      · exact Or.inr rfl
      · exact fun j => hy j
    · rcases ternaryConfigs_signs m c hc with ⟨hx, hy⟩
      refine ⟨?_, ?_⟩ <;> intro i <;> refine Fin.cases ?_ ?_ i
      · exact Or.inr rfl
      · exact fun j => hx j
      · exact Or.inl rfl
      · exact fun j => hy j

private theorem ternaryConfigs_length_pos : ∀ (m : Nat), 0 < (ternaryConfigs m).length
  | 0 => by decide
  | m + 1 => by
    have ih := ternaryConfigs_length_pos m
    simp only [ternaryConfigs, List.length_append, List.length_map]
    omega

private theorem ternary_sum_single :
    ∀ (m : Nat) (u : Fin m),
      (3 * intListSum (fun cfg => cfg.1 u) (ternaryConfigs m) = ((ternaryConfigs m).length : Int)) ∧
      (3 * intListSum (fun cfg => cfg.2 u) (ternaryConfigs m) = ((ternaryConfigs m).length : Int)) ∧
      (intListSum (fun cfg => 9 * (1 + cfg.1 u * cfg.2 u)) (ternaryConfigs m) =
        6 * ((ternaryConfigs m).length : Int)) := by
  intro m
  induction m with
  | zero => intro u; exact Fin.elim0 u
  | succ m ih =>
    intro u
    refine Fin.cases ?_ ?_ u
    · simp only [ternaryConfigs, intListSum_append, intListSum_map, consSpinPair,
        List.length_append, List.length_map]
      have h1 : intListSum (fun _ => (1 : Int)) (ternaryConfigs m) = ((ternaryConfigs m).length : Int) := by
        rw [intListSum_const]; omega
      have hm1 : intListSum (fun _ => (-1 : Int)) (ternaryConfigs m) = -((ternaryConfigs m).length : Int) := by
        rw [intListSum_const]; omega
      have h18 : intListSum (fun _ => (18 : Int)) (ternaryConfigs m) = 18 * ((ternaryConfigs m).length : Int) := by
        rw [intListSum_const]
      have h0 : intListSum (fun _ => (0 : Int)) (ternaryConfigs m) = 0 := by
        rw [intListSum_const]; omega
      dsimp only [Fin.cases_zero]
      change _ ∧ _ ∧
        (intListSum (fun _ => (18 : Int)) (ternaryConfigs m) +
         (intListSum (fun _ => (0 : Int)) (ternaryConfigs m) +
          intListSum (fun _ => (0 : Int)) (ternaryConfigs m))) = _
      rw [h1, hm1, h18, h0]
      refine ⟨by omega, by omega, by omega⟩
    · intro j
      rcases ih j with ⟨hx, hy, hxy⟩
      simp only [ternaryConfigs, intListSum_append, intListSum_map, consSpinPair,
        List.length_append, List.length_map, Fin.cases_succ]
      refine ⟨by omega, by omega, by omega⟩

private theorem ternary_sum_pair :
    ∀ (m : Nat) (u v : Fin m), u ≠ v →
      intListSum (fun cfg => 9 * (1 - cfg.1 u * cfg.2 v)) (ternaryConfigs m) =
        8 * ((ternaryConfigs m).length : Int) := by
  intro m
  induction m with
  | zero => intro u _ _; exact Fin.elim0 u
  | succ m ih_m =>
    intro u v
    refine Fin.cases ?_ ?_ u
    · refine Fin.cases ?_ ?_ v
      · exact fun h => absurd rfl h
      · intro j _
        rcases ternary_sum_single m j with ⟨_, hy, _⟩
        simp only [ternaryConfigs, intListSum_append, intListSum_map, consSpinPair,
          List.length_append, List.length_map, Fin.cases_zero, Fin.cases_succ]
        have hpos1 : intListSum (fun c : (Fin m → Int) × (Fin m → Int) => 9 * (1 - 1 * c.2 j)) (ternaryConfigs m) =
            9 * ((ternaryConfigs m).length : Int) + (-9) * intListSum (fun c => c.2 j) (ternaryConfigs m) := by
          have hlin : (fun c : (Fin m → Int) × (Fin m → Int) => 9 * (1 - 1 * c.2 j)) =
              (fun c => (9 : Int) + (-9) * c.2 j) := by funext c; omega
          rw [hlin, intListSum_add, intListSum_const, intListSum_mul_left, Int.mul_comm 9]
        have hneg1 : intListSum (fun c : (Fin m → Int) × (Fin m → Int) => 9 * (1 - (-1) * c.2 j)) (ternaryConfigs m) =
            9 * ((ternaryConfigs m).length : Int) + 9 * intListSum (fun c => c.2 j) (ternaryConfigs m) := by
          have hlin : (fun c : (Fin m → Int) × (Fin m → Int) => 9 * (1 - (-1) * c.2 j)) =
              (fun c => (9 : Int) + 9 * c.2 j) := by funext c; omega
          rw [hlin, intListSum_add, intListSum_const, intListSum_mul_left, Int.mul_comm 9]
        rw [hpos1, hneg1]
        omega
    · intro i
      refine Fin.cases ?_ ?_ v
      · intro _
        rcases ternary_sum_single m i with ⟨hx, _, _⟩
        simp only [ternaryConfigs, intListSum_append, intListSum_map, consSpinPair,
          List.length_append, List.length_map, Fin.cases_zero, Fin.cases_succ]
        have hpos1 : intListSum (fun c : (Fin m → Int) × (Fin m → Int) => 9 * (1 - c.1 i * 1)) (ternaryConfigs m) =
            9 * ((ternaryConfigs m).length : Int) + (-9) * intListSum (fun c => c.1 i) (ternaryConfigs m) := by
          have hlin : (fun c : (Fin m → Int) × (Fin m → Int) => 9 * (1 - c.1 i * 1)) =
              (fun c => (9 : Int) + (-9) * c.1 i) := by funext c; omega
          rw [hlin, intListSum_add, intListSum_const, intListSum_mul_left, Int.mul_comm 9]
        have hneg1 : intListSum (fun c : (Fin m → Int) × (Fin m → Int) => 9 * (1 - c.1 i * (-1))) (ternaryConfigs m) =
            9 * ((ternaryConfigs m).length : Int) + 9 * intListSum (fun c => c.1 i) (ternaryConfigs m) := by
          have hlin : (fun c : (Fin m → Int) × (Fin m → Int) => 9 * (1 - c.1 i * (-1))) =
              (fun c => (9 : Int) + 9 * c.1 i) := by funext c; omega
          rw [hlin, intListSum_add, intListSum_const, intListSum_mul_left, Int.mul_comm 9]
        rw [hpos1, hneg1]
        omega
      · intro j hne_ij
        have hij : i ≠ j := fun h => hne_ij (congrArg Fin.succ h)
        have ih := ih_m i j hij
        simp only [ternaryConfigs, intListSum_append, intListSum_map, consSpinPair,
          List.length_append, List.length_map, Fin.cases_succ]
        omega

/-- **Theorem 1.4 (`universal_2spin_irreflexive_ceiling_1_9`)**:
    For ANY `m ∈ ℕ` and ANY irreflexive weighted 2-spin graph `sys` on `Fin m` (`u ≠ v` on all edges,
    even allowing arbitrary directed cycles!), there exists a sign assignment `x, y : Fin m → {-1, +1}`
    such that `9 * sys.payoff2 x y ≤ 2 * sys.totalLineCost` (forced balanced density `≤ 1/9`). -/
theorem universal_2spin_irreflexive_ceiling_1_9 (m : Nat)
    (sys : Weighted2SpinSystem (Fin m))
    (hirr : ∀ e ∈ sys.edgeWeights, e.1 ≠ e.2.1) :
    ∃ x y : Fin m → Int,
      IsGlobalSignColoring x ∧ IsGlobalSignColoring y ∧
      9 * sys.payoff2 x y ≤ 2 * (sys.totalLineCost : Int) := by
  have hp := ternaryConfigs_length_pos m
  have hv_sum : ∀ (vs : List (Fin m × Nat)),
      intListSum (fun cfg => 9 * Weighted2SpinSystem.evalVtx2 cfg.1 cfg.2 vs) (ternaryConfigs m) =
      6 * (Weighted2SpinSystem.sumVtx vs : Int) * ((ternaryConfigs m).length : Int) := by
    intro vs
    induction vs with
    | nil => simp [Weighted2SpinSystem.evalVtx2, Weighted2SpinSystem.sumVtx, intListSum_const]
    | cons hd tl ih =>
      rcases hd with ⟨u, α⟩
      have hlin : (fun cfg : (Fin m → Int) × (Fin m → Int) =>
          9 * Weighted2SpinSystem.evalVtx2 cfg.1 cfg.2 ((u, α) :: tl)) =
          (fun cfg => (α : Int) * (9 * (1 + cfg.1 u * cfg.2 u)) +
            9 * Weighted2SpinSystem.evalVtx2 cfg.1 cfg.2 tl) := by
        funext cfg
        dsimp only [Weighted2SpinSystem.evalVtx2]
        rw [Int.mul_add, ← Int.mul_assoc 9 (α : Int), Int.mul_comm 9 (α : Int), Int.mul_assoc]
      rw [hlin, intListSum_add, intListSum_mul_left, (ternary_sum_single m u).2.2, ih]
      simp only [Weighted2SpinSystem.sumVtx]
      have hcast : ((α + Weighted2SpinSystem.sumVtx tl : Nat) : Int) =
          (α : Int) + (Weighted2SpinSystem.sumVtx tl : Int) := by omega
      rw [hcast, Int.mul_add, Int.add_mul]
      have ha6 : (α : Int) * (6 * ((ternaryConfigs m).length : Int)) =
          6 * (α : Int) * ((ternaryConfigs m).length : Int) := by
        rw [← Int.mul_assoc, Int.mul_comm (α : Int) 6]
      rw [ha6]
  have he_sum : ∀ (es : List (Fin m × Fin m × Nat)),
      (∀ e ∈ es, e.1 ≠ e.2.1) →
      intListSum (fun cfg => 9 * Weighted2SpinSystem.evalEdge2 cfg.1 cfg.2 es) (ternaryConfigs m) =
      8 * (Weighted2SpinSystem.sumEdge es : Int) * ((ternaryConfigs m).length : Int) := by
    intro es hes
    induction es with
    | nil => simp [Weighted2SpinSystem.evalEdge2, Weighted2SpinSystem.sumEdge, intListSum_const]
    | cons hd tl ih =>
      rcases hd with ⟨u, v, β⟩
      have huv : u ≠ v := hes (u, v, β) (List.Mem.head _)
      have hlin : (fun cfg : (Fin m → Int) × (Fin m → Int) =>
          9 * Weighted2SpinSystem.evalEdge2 cfg.1 cfg.2 ((u, v, β) :: tl)) =
          (fun cfg => (β : Int) * (9 * (1 - cfg.1 u * cfg.2 v)) +
            9 * Weighted2SpinSystem.evalEdge2 cfg.1 cfg.2 tl) := by
        funext cfg
        dsimp only [Weighted2SpinSystem.evalEdge2]
        rw [Int.mul_add, ← Int.mul_assoc 9 (β : Int), Int.mul_comm 9 (β : Int), Int.mul_assoc]
      rw [hlin, intListSum_add, intListSum_mul_left, ternary_sum_pair m u v huv,
        ih (fun e he => hes e (List.Mem.tail _ he))]
      simp only [Weighted2SpinSystem.sumEdge]
      have hcast : ((β + Weighted2SpinSystem.sumEdge tl : Nat) : Int) =
          (β : Int) + (Weighted2SpinSystem.sumEdge tl : Int) := by omega
      rw [hcast, Int.mul_add, Int.add_mul]
      have hb8 : (β : Int) * (8 * ((ternaryConfigs m).length : Int)) =
          8 * (β : Int) * ((ternaryConfigs m).length : Int) := by
        rw [← Int.mul_assoc, Int.mul_comm (β : Int) 8]
      rw [hb8]
  have htot : intListSum (fun cfg => 1 * (9 * sys.payoff2 cfg.1 cfg.2)) (ternaryConfigs m) ≤
      (2 * (sys.totalLineCost : Int)) * intListSum (fun _ => (1 : Int)) (ternaryConfigs m) := by
    have h1 : (fun cfg : (Fin m → Int) × (Fin m → Int) => 1 * (9 * sys.payoff2 cfg.1 cfg.2)) =
        (fun cfg => 9 * Weighted2SpinSystem.evalVtx2 cfg.1 cfg.2 sys.vtxWeights +
                    9 * Weighted2SpinSystem.evalEdge2 cfg.1 cfg.2 sys.edgeWeights) := by
      funext cfg; unfold Weighted2SpinSystem.payoff2; simp [Int.mul_add]
    rw [h1, intListSum_add, hv_sum, he_sum sys.edgeWeights hirr, intListSum_const, Int.one_mul]
    unfold Weighted2SpinSystem.totalLineCost
    have hcast : ((3 * Weighted2SpinSystem.sumVtx sys.vtxWeights +
        4 * Weighted2SpinSystem.sumEdge sys.edgeWeights : Nat) : Int) =
        3 * (Weighted2SpinSystem.sumVtx sys.vtxWeights : Int) +
        4 * (Weighted2SpinSystem.sumEdge sys.edgeWeights : Int) := by omega
    rw [hcast, Int.mul_add, Int.add_mul,
        ← Int.mul_assoc 2 3, ← Int.mul_assoc 2 4]
    exact Int.le_refl _
  have hwpos : 0 < intListSum (fun _ => (1 : Int)) (ternaryConfigs m) := by
    rw [intListSum_const]; omega
  rcases exists_mem_le_of_weighted_sum_le (fun _ => 1)
      (fun cfg => 9 * sys.payoff2 cfg.1 cfg.2) (2 * (sys.totalLineCost : Int))
      (ternaryConfigs m) (fun _ _ => by omega) hwpos htot with ⟨cfg, hmem, _, hle⟩
  rcases ternaryConfigs_signs m cfg hmem with ⟨hx, hy⟩
  exact ⟨cfg.1, cfg.2, hx, hy, hle⟩

/-- Pure recursive list indexing with default (zero `Decidable` bounds checks!). -/
def listGetD {α : Type} (dflt : α) : List α → Nat → α
  | [], _ => dflt
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetD dflt xs n

/-- Verify in exact `Int` that a weighted dual mixture `mix` of `(xVec, yVec, weight)` states on
    `Fin h` certifies forced 2-spin density `≤ num / den` across ALL vertices `u` and pairs `u < v`. -/
def checkChainDualMixture (h : Nat) (num den : Int)
    (mix : List (List Int × List Int × Int)) : Bool :=
  let totW := intListSum (fun s => s.2.2) mix
  let validStates := mix.all (fun s =>
    decide (s.1.length = h) && decide (s.2.1.length = h) && decide (0 < s.2.2) &&
    (List.finRange h).all (fun i =>
      let xi := listGetD 0 s.1 i.val
      let yi := listGetD 0 s.2.1 i.val
      decide (xi = 1 ∨ xi = -1) && decide (yi = 1 ∨ yi = -1)))
  let vtxOK := (List.finRange h).all (fun u =>
    let lhs := intListSum (fun s =>
      s.2.2 * (den * (1 + listGetD 0 s.1 u.val * listGetD 0 s.2.1 u.val))) mix
    decide (lhs ≤ 6 * num * totW))
  let edgeOK := (List.finRange h).all (fun u =>
    (List.finRange h).all (fun v =>
      if u.val < v.val then
        let lhs := intListSum (fun s =>
          s.2.2 * (den * (1 - listGetD 0 s.1 u.val * listGetD 0 s.2.1 v.val))) mix
        decide (lhs ≤ 8 * num * totW)
      else true))
  decide (0 < totW) && validStates && vtxOK && edgeOK

/-- General transfer theorem from a verified `checkChainDualMixture h num den mix = true` to ANY
    poset `P` admitting a strict rank homomorphism `rk : P → Fin h`! -/
theorem poset_ceiling_of_chain_dual_mixture {P : Type}
    (h : Nat) (num den : Int) (mix : List (List Int × List Int × Int))
    (hcert : checkChainDualMixture h num den mix = true)
    (sys : Weighted2SpinSystem P) (rk : P → Fin h)
    (hrk : ∀ e ∈ sys.edgeWeights, (rk e.1).val < (rk e.2.1).val) :
    ∃ x y : P → Int,
      IsGlobalSignColoring x ∧ IsGlobalSignColoring y ∧
      den * sys.payoff2 x y ≤ 2 * num * (sys.totalLineCost : Int) := by
  unfold checkChainDualMixture at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨htotW, hstates⟩, hvtx⟩, hedge⟩
  let totW := intListSum (fun s => s.2.2) mix
  have hw_nn : ∀ s ∈ mix, 0 ≤ s.2.2 := by
    intro s hs
    have hall := List.all_eq_true.mp hstates s hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    exact Int.le_of_lt hall.1.2
  have hv_bound : ∀ u : Fin h,
      intListSum (fun s => s.2.2 * (den * (1 + listGetD 0 s.1 u.val * listGetD 0 s.2.1 u.val))) mix ≤
      (6 * num) * totW := by
    intro u
    have hu := List.all_eq_true.mp hvtx u (List.mem_finRange u)
    simpa [decide_eq_true_eq, Int.mul_assoc] using hu
  have he_bound : ∀ u v : Fin h, u.val < v.val →
      intListSum (fun s => s.2.2 * (den * (1 - listGetD 0 s.1 u.val * listGetD 0 s.2.1 v.val))) mix ≤
      (8 * num) * totW := by
    intro u v huv
    have hu := List.all_eq_true.mp hedge u (List.mem_finRange u)
    have hv := List.all_eq_true.mp hu v (List.mem_finRange v)
    simp only [huv, ↓reduceIte] at hv
    simpa [decide_eq_true_eq, Int.mul_assoc] using hv
  let chainSys := sys.map rk
  have hchain_edges : ∀ e ∈ chainSys.edgeWeights, e.1.val < e.2.1.val := by
    intro e he
    unfold chainSys Weighted2SpinSystem.map at he
    rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
    exact hrk e0 he0
  have hv_sum : ∀ (vs : List (Fin h × Nat)),
      intListSum (fun s => s.2.2 * (den * Weighted2SpinSystem.evalVtx2
        (fun i : Fin h => listGetD 0 s.1 i.val) (fun i : Fin h => listGetD 0 s.2.1 i.val) vs)) mix ≤
      (6 * num * (Weighted2SpinSystem.sumVtx vs : Int)) * totW := by
    intro vs
    induction vs with
    | nil =>
      have hz : (fun s : List Int × List Int × Int =>
          s.2.2 * (den * Weighted2SpinSystem.evalVtx2
            (fun i : Fin h => listGetD 0 s.1 i.val) (fun i : Fin h => listGetD 0 s.2.1 i.val) [])) = (fun _ => 0) := by
        funext _; simp [Weighted2SpinSystem.evalVtx2]
      rw [hz, intListSum_const]
      change 0 * (mix.length : Int) ≤ (6 * num * (0 : Int)) * totW
      omega
    | cons hd tl ih =>
      rcases hd with ⟨u, α⟩
      have hlin : (fun s : List Int × List Int × Int =>
          s.2.2 * (den * Weighted2SpinSystem.evalVtx2
            (fun i : Fin h => listGetD 0 s.1 i.val) (fun i : Fin h => listGetD 0 s.2.1 i.val) ((u, α) :: tl))) =
          (fun s => (α : Int) * (s.2.2 * (den * (1 + listGetD 0 s.1 u.val * listGetD 0 s.2.1 u.val))) +
            s.2.2 * (den * Weighted2SpinSystem.evalVtx2
              (fun i : Fin h => listGetD 0 s.1 i.val) (fun i : Fin h => listGetD 0 s.2.1 i.val) tl)) := by
        funext s
        simp only [Weighted2SpinSystem.evalVtx2]
        rw [Int.mul_add, Int.mul_add]
        have h1 : s.2.2 * (den * ((α : Int) * (1 + listGetD 0 s.1 u.val * listGetD 0 s.2.1 u.val))) =
            (α : Int) * (s.2.2 * (den * (1 + listGetD 0 s.1 u.val * listGetD 0 s.2.1 u.val))) := by
          rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (s.2.2 * den) (α : Int),
              Int.mul_assoc, Int.mul_assoc]
        rw [h1]
      rw [hlin, intListSum_add, intListSum_mul_left]
      have hbu := Int.mul_le_mul_of_nonneg_left (hv_bound u) (by omega : (0 : Int) ≤ (α : Int))
      simp only [Weighted2SpinSystem.sumVtx]
      have hcast : ((α + Weighted2SpinSystem.sumVtx tl : Nat) : Int) =
          (α : Int) + (Weighted2SpinSystem.sumVtx tl : Int) := by omega
      rw [hcast, Int.mul_add, Int.add_mul]
      have he1 : (α : Int) * ((6 * num) * totW) = (6 * num * (α : Int)) * totW := by
        rw [← Int.mul_assoc, Int.mul_comm (α : Int) (6 * num)]
      rw [he1] at hbu
      exact Int.add_le_add hbu ih
  have he_sum : ∀ (es : List (Fin h × Fin h × Nat)),
      (∀ e ∈ es, e.1.val < e.2.1.val) →
      intListSum (fun s => s.2.2 * (den * Weighted2SpinSystem.evalEdge2
        (fun i : Fin h => listGetD 0 s.1 i.val) (fun i : Fin h => listGetD 0 s.2.1 i.val) es)) mix ≤
      (8 * num * (Weighted2SpinSystem.sumEdge es : Int)) * totW := by
    intro es hes
    induction es with
    | nil =>
      have hz : (fun s : List Int × List Int × Int =>
          s.2.2 * (den * Weighted2SpinSystem.evalEdge2
            (fun i : Fin h => listGetD 0 s.1 i.val) (fun i : Fin h => listGetD 0 s.2.1 i.val) [])) = (fun _ => 0) := by
        funext _; simp [Weighted2SpinSystem.evalEdge2]
      rw [hz, intListSum_const]
      change 0 * (mix.length : Int) ≤ (8 * num * (0 : Int)) * totW
      omega
    | cons hd tl ih =>
      rcases hd with ⟨u, v, β⟩
      have huv : u.val < v.val := hes (u, v, β) (List.Mem.head _)
      have hlin : (fun s : List Int × List Int × Int =>
          s.2.2 * (den * Weighted2SpinSystem.evalEdge2
            (fun i : Fin h => listGetD 0 s.1 i.val) (fun i : Fin h => listGetD 0 s.2.1 i.val) ((u, v, β) :: tl))) =
          (fun s => (β : Int) * (s.2.2 * (den * (1 - listGetD 0 s.1 u.val * listGetD 0 s.2.1 v.val))) +
            s.2.2 * (den * Weighted2SpinSystem.evalEdge2
              (fun i : Fin h => listGetD 0 s.1 i.val) (fun i : Fin h => listGetD 0 s.2.1 i.val) tl)) := by
        funext s
        simp only [Weighted2SpinSystem.evalEdge2]
        rw [Int.mul_add, Int.mul_add]
        have h1 : s.2.2 * (den * ((β : Int) * (1 - listGetD 0 s.1 u.val * listGetD 0 s.2.1 v.val))) =
            (β : Int) * (s.2.2 * (den * (1 - listGetD 0 s.1 u.val * listGetD 0 s.2.1 v.val))) := by
          rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (s.2.2 * den) (β : Int),
              Int.mul_assoc, Int.mul_assoc]
        rw [h1]
      rw [hlin, intListSum_add, intListSum_mul_left]
      have hbu := Int.mul_le_mul_of_nonneg_left (he_bound u v huv) (by omega : (0 : Int) ≤ (β : Int))
      have ihtl := ih (fun e he => hes e (List.Mem.tail _ he))
      simp only [Weighted2SpinSystem.sumEdge]
      have hcast : ((β + Weighted2SpinSystem.sumEdge tl : Nat) : Int) =
          (β : Int) + (Weighted2SpinSystem.sumEdge tl : Int) := by omega
      rw [hcast, Int.mul_add, Int.add_mul]
      have he1 : (β : Int) * ((8 * num) * totW) = (8 * num * (β : Int)) * totW := by
        rw [← Int.mul_assoc, Int.mul_comm (β : Int) (8 * num)]
      rw [he1] at hbu
      exact Int.add_le_add hbu ihtl
  have htot : intListSum (fun s => s.2.2 * (den * chainSys.payoff2
      (fun i : Fin h => listGetD 0 s.1 i.val) (fun i : Fin h => listGetD 0 s.2.1 i.val))) mix ≤
      (2 * num * (chainSys.totalLineCost : Int)) * totW := by
    have h1 : (fun s : List Int × List Int × Int => s.2.2 * (den * chainSys.payoff2
        (fun i : Fin h => listGetD 0 s.1 i.val) (fun i : Fin h => listGetD 0 s.2.1 i.val))) =
        (fun s => s.2.2 * (den * Weighted2SpinSystem.evalVtx2
                    (fun i : Fin h => listGetD 0 s.1 i.val) (fun i : Fin h => listGetD 0 s.2.1 i.val) chainSys.vtxWeights) +
                  s.2.2 * (den * Weighted2SpinSystem.evalEdge2
                    (fun i : Fin h => listGetD 0 s.1 i.val) (fun i : Fin h => listGetD 0 s.2.1 i.val) chainSys.edgeWeights)) := by
      funext s; unfold Weighted2SpinSystem.payoff2; rw [Int.mul_add, Int.mul_add]
    rw [h1, intListSum_add]
    have hv1 := hv_sum chainSys.vtxWeights
    have he1 := he_sum chainSys.edgeWeights hchain_edges
    have hrhs : (6 * num * (Weighted2SpinSystem.sumVtx chainSys.vtxWeights : Int)) * totW +
        (8 * num * (Weighted2SpinSystem.sumEdge chainSys.edgeWeights : Int)) * totW =
        (2 * num * (chainSys.totalLineCost : Int)) * totW := by
      unfold Weighted2SpinSystem.totalLineCost
      have hcast : ((3 * Weighted2SpinSystem.sumVtx chainSys.vtxWeights +
          4 * Weighted2SpinSystem.sumEdge chainSys.edgeWeights : Nat) : Int) =
          3 * (Weighted2SpinSystem.sumVtx chainSys.vtxWeights : Int) +
          4 * (Weighted2SpinSystem.sumEdge chainSys.edgeWeights : Int) := by omega
      rw [hcast, Int.mul_add, Int.add_mul]
      have r1 : 2 * num * (3 * (Weighted2SpinSystem.sumVtx chainSys.vtxWeights : Int)) =
          6 * num * (Weighted2SpinSystem.sumVtx chainSys.vtxWeights : Int) := by
        rw [← Int.mul_assoc]; congr 1; omega
      have r2 : 2 * num * (4 * (Weighted2SpinSystem.sumEdge chainSys.edgeWeights : Int)) =
          8 * num * (Weighted2SpinSystem.sumEdge chainSys.edgeWeights : Int) := by
        rw [← Int.mul_assoc]; congr 1; omega
      rw [r1, r2]
    rw [← hrhs]
    exact Int.add_le_add hv1 he1
  rcases exists_mem_le_of_weighted_sum_le (fun s => s.2.2)
      (fun s => den * chainSys.payoff2 (fun i : Fin h => listGetD 0 s.1 i.val) (fun i : Fin h => listGetD 0 s.2.1 i.val))
      (2 * num * (chainSys.totalLineCost : Int))
      mix hw_nn htotW htot with ⟨s, hs, _, hs_le⟩
  let xQ : Fin h → Int := fun i => listGetD 0 s.1 i.val
  let yQ : Fin h → Int := fun i => listGetD 0 s.2.1 i.val
  have hs_valid := List.all_eq_true.mp hstates s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs_valid
  have hsigns : ∀ i : Fin h, IsSign (xQ i) ∧ IsSign (yQ i) := by
    intro i
    have hi := List.all_eq_true.mp hs_valid.2 i (List.mem_finRange i)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hi
  rcases mirsky_poset_rank_collapse sys rk xQ yQ with ⟨hcost, hpay⟩
  refine ⟨fun u => xQ (rk u), fun u => yQ (rk u),
    fun u => (hsigns (rk u)).1, fun u => (hsigns (rk u)).2, ?_⟩
  rw [hpay, ← hcost]
  exact hs_le

/-- Certified dual adversary mixtures on `K_2`, `K_4`, and `K_6`. -/
def dualMixH2 : List (List Int × List Int × Int) :=
  [ ([1, -1], [-1, 1], 1) ]

def dualMixH4 : List (List Int × List Int × Int) :=
  [ ([-1, -1, -1, -1], [1, 1, -1, -1], 1),
    ([1, -1, -1, -1], [-1, 1, 1, -1], 1),
    ([1, 1, -1, -1], [-1, -1, 1, 1], 3),
    ([-1, -1, 1, -1], [1, -1, -1, -1], 1),
    ([1, -1, 1, -1], [-1, 1, -1, 1], 4),
    ([-1, 1, 1, -1], [-1, -1, -1, 1], 3),
    ([1, 1, 1, -1], [-1, 1, 1, 1], 2) ]

def dualMixH6 : List (List Int × List Int × Int) :=
  [ ([-1, -1, -1, -1, -1, -1], [1, 1, 1, -1, -1, -1], 1),
    ([1, -1, 1, -1, -1, -1], [-1, 1, -1, 1, 1, -1], 1),
    ([1, 1, 1, -1, -1, -1], [-1, -1, 1, 1, 1, 1], 1),
    ([-1, 1, -1, 1, -1, -1], [1, -1, 1, -1, 1, -1], 1),
    ([1, 1, -1, 1, -1, -1], [-1, 1, 1, -1, 1, 1], 1),
    ([1, -1, 1, 1, -1, -1], [1, 1, -1, -1, 1, 1], 1),
    ([1, 1, 1, 1, -1, -1], [-1, 1, 1, 1, 1, 1], 1),
    ([1, 1, -1, -1, 1, -1], [-1, -1, 1, 1, -1, 1], 1),
    ([-1, 1, 1, -1, 1, -1], [-1, -1, -1, 1, -1, 1], 1),
    ([1, -1, -1, 1, 1, -1], [-1, 1, 1, -1, -1, 1], 1),
    ([-1, -1, 1, 1, 1, -1], [1, 1, -1, -1, -1, 1], 1),
    ([-1, 1, 1, 1, 1, -1], [1, -1, -1, -1, 1, 1], 1),
    ([1, 1, 1, 1, 1, -1], [1, 1, 1, 1, 1, 1], 1) ]

/-- **Theorem 1.5A (`poset_height_le_2_zero_ceiling`)**: Every poset of height `≤ 2` has forced 2-spin density `0`. -/
theorem poset_height_le_2_zero_ceiling {P : Type}
    (sys : Weighted2SpinSystem P) (rk : P → Fin 2)
    (hrk : ∀ e ∈ sys.edgeWeights, (rk e.1).val < (rk e.2.1).val) :
    ∃ x y : P → Int,
      IsGlobalSignColoring x ∧ IsGlobalSignColoring y ∧
      1 * sys.payoff2 x y ≤ 2 * 0 * (sys.totalLineCost : Int) :=
  poset_ceiling_of_chain_dual_mixture 2 0 1 dualMixH2 (by decide) sys rk hrk

/-- **Theorem 1.5B (`poset_height_le_4_ceiling_1_15`)**:
    Every poset `(P, ≺_P)` of height `≤ 4` (including `2×2` and `2×3` grids and `{0, 1}^3`)
    has optimal 2-spin forced density `≤ 1/15` (`15 * payoff2 ≤ 2 * totalLineCost`). -/
theorem poset_height_le_4_ceiling_1_15 {P : Type}
    (sys : Weighted2SpinSystem P) (rk : P → Fin 4)
    (hrk : ∀ e ∈ sys.edgeWeights, (rk e.1).val < (rk e.2.1).val) :
    ∃ x y : P → Int,
      IsGlobalSignColoring x ∧ IsGlobalSignColoring y ∧
      15 * sys.payoff2 x y ≤ 2 * 1 * (sys.totalLineCost : Int) :=
  poset_ceiling_of_chain_dual_mixture 4 1 15 dualMixH4 (by decide) sys rk hrk

/-- **Theorem 1.5C (`poset_height_le_6_ceiling_1_13`)**:
    Every poset `(P, ≺_P)` of height `≤ 6` (including the `3×3` grid and `{0, 1}^4`, `{0, 1}^5`)
    has optimal 2-spin forced density `≤ 1/13` (`13 * payoff2 ≤ 2 * totalLineCost`). -/
theorem poset_height_le_6_ceiling_1_13 {P : Type}
    (sys : Weighted2SpinSystem P) (rk : P → Fin 6)
    (hrk : ∀ e ∈ sys.edgeWeights, (rk e.1).val < (rk e.2.1).val) :
    ∃ x y : P → Int,
      IsGlobalSignColoring x ∧ IsGlobalSignColoring y ∧
      13 * sys.payoff2 x y ≤ 2 * 1 * (sys.totalLineCost : Int) :=
  poset_ceiling_of_chain_dual_mixture 6 1 13 dualMixH6 (by decide) sys rk hrk

/-- Explicit alternating adversary on `ℕ` proving tightness of `ChainParityTheorem` for ALL `k ≥ 1`. -/
def altX (i : Nat) : Int := if i % 2 = 0 then 1 else -1
def altY (i : Nat) : Int := -(altX i)

/-- Strict upper-triangular sum `∑_{0 ≤ i < j ≤ m} g i j`. -/
def sumUpperPairs (g : Nat → Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 =>
    sumUpperPairs g m +
    intListSum (fun i => g i (m + 1)) (List.range (m + 1))

private theorem sum_alt_against_odd :
    ∀ (k : Nat),
      intListSum (fun i => 1 - altX i * altY (2 * k + 1)) (List.range (2 * k + 1)) = 2 * (k : Int)
  | 0 => rfl
  | k + 1 => by
    have hsplit : List.range (2 * (k + 1) + 1) =
        List.range (2 * k + 1) ++ [2 * k + 1, 2 * k + 2] := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [this, List.range_succ, List.range_succ]
      simp [List.append_assoc]
    rw [hsplit, intListSum_append]
    have ih := sum_alt_against_odd k
    have htail : intListSum (fun i => 1 - altX i * altY (2 * (k + 1) + 1)) [2 * k + 1, 2 * k + 2] = 2 := by
      have o1 : (2 * k + 1) % 2 = 1 := by omega
      have e2 : (2 * k + 2) % 2 = 0 := by omega
      have o3 : (2 * (k + 1) + 1) % 2 = 1 := by omega
      simp [intListSum, altY, altX, o1, e2, o3]
    have hsame : intListSum (fun i => 1 - altX i * altY (2 * (k + 1) + 1)) (List.range (2 * k + 1)) =
        intListSum (fun i => 1 - altX i * altY (2 * k + 1)) (List.range (2 * k + 1)) := by
      have hy : altY (2 * (k + 1) + 1) = altY (2 * k + 1) := by
        unfold altY altX
        have o1 : (2 * (k + 1) + 1) % 2 = 1 := by omega
        have o2 : (2 * k + 1) % 2 = 1 := by omega
        simp [o1, o2]
      simp [hy]
    rw [hsame, ih, htail]
    omega

private theorem sum_alt_against_even :
    ∀ (k : Nat),
      intListSum (fun i => 1 - altX i * altY (2 * k + 2)) (List.range (2 * k + 2)) = 2 * (k : Int) + 2
  | 0 => rfl
  | k + 1 => by
    have hsplit : List.range (2 * (k + 1) + 2) =
        List.range (2 * k + 2) ++ [2 * k + 2, 2 * k + 3] := by
      have : 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 := by omega
      rw [this, List.range_succ, List.range_succ]
      simp [List.append_assoc]
    rw [hsplit, intListSum_append]
    have ih := sum_alt_against_even k
    have htail : intListSum (fun i => 1 - altX i * altY (2 * (k + 1) + 2)) [2 * k + 2, 2 * k + 3] = 2 := by
      have e1 : (2 * k + 2) % 2 = 0 := by omega
      have o2 : (2 * k + 3) % 2 = 1 := by omega
      have e3 : (2 * (k + 1) + 2) % 2 = 0 := by omega
      simp [intListSum, altY, altX, e1, o2, e3]
    have hsame : intListSum (fun i => 1 - altX i * altY (2 * (k + 1) + 2)) (List.range (2 * k + 2)) =
        intListSum (fun i => 1 - altX i * altY (2 * k + 2)) (List.range (2 * k + 2)) := by
      have hy : altY (2 * (k + 1) + 2) = altY (2 * k + 2) := by
        unfold altY altX
        have e1 : (2 * (k + 1) + 2) % 2 = 0 := by omega
        have e2 : (2 * k + 2) % 2 = 0 := by omega
        simp [e1, e2]
      simp [hy]
    rw [hsame, ih, htail]
    omega

/-- **Theorem 1.6 (`canonical_chain_alternating_tight_all_k`)**:
    For EVERY `k ∈ ℕ`, `(altX, altY)` on `{0, ..., 2k}` has zero vertex payoff and edge payoff
    `2 * k^2`, matching `ChainParityTheorem`'s `k / (11k + 4)` bound at equality! -/
theorem canonical_chain_alternating_tight_all_k (k : Nat) :
    IsGlobalSignColoring altX ∧
    IsGlobalSignColoring altY ∧
    (∀ j : Nat, 1 + altX j * altY j = 0) ∧
    sumUpperPairs (fun i j => 1 - altX i * altY j) (2 * k) = 2 * (k : Int) * (k : Int) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; unfold altX; by_cases h : i % 2 = 0 <;> simp [h, IsSign]
  · intro i; unfold altY altX; by_cases h : i % 2 = 0 <;> simp [h, IsSign]
  · intro j; unfold altY altX; by_cases h : j % 2 = 0 <;> simp [h]
  · induction k with
    | zero => rfl
    | succ k ih =>
      have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hstep, sumUpperPairs, sumUpperPairs, ih, sum_alt_against_odd k, sum_alt_against_even k]
      have hsq : 2 * ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) =
          2 * (k : Int) * (k : Int) + 4 * (k : Int) + 2 := by
        have hc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
        rw [hc]
        simp only [Int.mul_add, Int.add_mul, Int.mul_one]
        omega
      omega

-- =============================================================================
-- SECTION 2: `F_2` SYZYGY BASIS `P_S` ON `[4]^d` — ANNIHILATION & INDEPENDENCE
-- =============================================================================

abbrev Word4 (d : Nat) := Fin d → Fin 4

structure Root4 (d : Nat) where
  coord : Fin d → Option (Fin 4)
  hasWild : ∃ i : Fin d, coord i = none

def Root4.eval {d : Nat} (τ : Root4 d) (t : Fin 4) : Word4 d :=
  fun i => match τ.coord i with
    | none => t
    | some a => a

def uBit : Fin 4 → Bool
  | ⟨0, _⟩ => false | ⟨1, _⟩ => false | ⟨2, _⟩ => true | ⟨3, _⟩ => true

def vBit : Fin 4 → Bool
  | ⟨0, _⟩ => false | ⟨1, _⟩ => true | ⟨2, _⟩ => false | ⟨3, _⟩ => true

def bitsToFin4 (bu bv : Bool) : Fin 4 :=
  match bu, bv with
  | false, false => ⟨0, by decide⟩
  | false, true  => ⟨1, by decide⟩
  | true,  false => ⟨2, by decide⟩
  | true,  true  => ⟨3, by decide⟩

theorem uBit_bitsToFin4 (bu bv : Bool) : uBit (bitsToFin4 bu bv) = bu := by
  cases bu <;> cases bv <;> rfl

theorem vBit_bitsToFin4 (bu bv : Bool) : vBit (bitsToFin4 bu bv) = bv := by
  cases bu <;> cases bv <;> rfl

abbrev Mask (d : Nat) := Fin d → Bool

def prodOnMask {d : Nat} (S : Mask d) (z : Fin d → Bool) : Bool :=
  (List.finRange d).all (fun i => !(S i) || z i)

def syzygyP {d : Nat} (S : Mask d) (u v : Fin d → Bool) : Bool :=
  xor (xor (prodOnMask S (fun i => xor (u i) (v i))) (prodOnMask S u)) (prodOnMask S v)

def syzygyWord {d : Nat} (S : Mask d) (w : Word4 d) : Bool :=
  syzygyP S (fun i => uBit (w i)) (fun i => vBit (w i))

private theorem factor_wild_step (si : Bool) (ci : Option (Fin 4))
    (bitFn : Fin 4 → Bool) (t : Fin 4) (rAll rAny : Bool) :
    ((!si || bitFn (match ci with | none => t | some a => a)) &&
      (rAll && if rAny then bitFn t else true)) =
    (((match ci with | none => true | some a => !si || bitFn a) && rAll) &&
      if (si && ci.isNone || rAny) then bitFn t else true) := by
  cases ci with
  | none =>
    dsimp only [Option.isNone]
    cases si <;> cases bitFn t <;> cases rAll <;> cases rAny <;> rfl
  | some a =>
    dsimp only [Option.isNone]
    cases si <;> cases bitFn a <;> cases bitFn t <;> cases rAll <;> cases rAny <;> rfl

private theorem list_all_factor_wild {d : Nat} (S : Mask d)
    (coord : Fin d → Option (Fin 4)) (bitFn : Fin 4 → Bool) (t : Fin 4) :
    ∀ (xs : List (Fin d)),
      xs.all (fun i => !(S i) || bitFn (match coord i with | none => t | some a => a)) =
      (xs.all (fun i => match coord i with | none => true | some a => !(S i) || bitFn a) &&
       if xs.any (fun i => S i && (coord i).isNone) then bitFn t else true)
  | [] => rfl
  | i :: rest => by
    simp only [List.all_cons, List.any_cons]
    rw [list_all_factor_wild S coord bitFn t rest]
    exact factor_wild_step (S i) (coord i) bitFn t _ _

private theorem four_point_xor_annihilation (hasW : Bool) (c_uv c_u c_v : Bool) :
    let evalT (t : Fin 4) : Bool :=
      xor (xor (c_uv && if hasW then xor (uBit t) (vBit t) else true)
               (c_u  && if hasW then uBit t else true))
          (c_v && if hasW then vBit t else true)
    xor (xor (xor (evalT ⟨0, by decide⟩) (evalT ⟨1, by decide⟩))
             (evalT ⟨2, by decide⟩))
        (evalT ⟨3, by decide⟩) = false := by
  cases hasW <;> cases c_uv <;> cases c_u <;> cases c_v <;> rfl

/-- **Theorem 2.1 (`syzygyP_annihilates_every_combinatorial_line`)**:
    For EVERY dimension `d ∈ ℕ`, EVERY coordinate mask `S : Mask d`, and EVERY combinatorial root
    `τ : Root4 d`, the 4-point XOR sum of `syzygyWord S` across `τ.eval 0 .. τ.eval 3` equals `false`! -/
theorem syzygyP_annihilates_every_combinatorial_line {d : Nat} (S : Mask d) (τ : Root4 d) :
    xor (xor (xor (syzygyWord S (τ.eval ⟨0, by decide⟩))
                  (syzygyWord S (τ.eval ⟨1, by decide⟩)))
             (syzygyWord S (τ.eval ⟨2, by decide⟩)))
        (syzygyWord S (τ.eval ⟨3, by decide⟩)) = false := by
  have hrew : ∀ t : Fin 4, syzygyWord S (τ.eval t) =
      let hasW := (List.finRange d).any (fun i => S i && (τ.coord i).isNone)
      let c_uv := (List.finRange d).all (fun i => match τ.coord i with | none => true | some a => !(S i) || xor (uBit a) (vBit a))
      let c_u  := (List.finRange d).all (fun i => match τ.coord i with | none => true | some a => !(S i) || uBit a)
      let c_v  := (List.finRange d).all (fun i => match τ.coord i with | none => true | some a => !(S i) || vBit a)
      xor (xor (c_uv && if hasW then xor (uBit t) (vBit t) else true)
               (c_u  && if hasW then uBit t else true))
          (c_v && if hasW then vBit t else true) := by
    intro t
    unfold syzygyWord syzygyP prodOnMask Root4.eval
    have f_uv := list_all_factor_wild S τ.coord (fun x => xor (uBit x) (vBit x)) t (List.finRange d)
    have f_u  := list_all_factor_wild S τ.coord uBit t (List.finRange d)
    have f_v  := list_all_factor_wild S τ.coord vBit t (List.finRange d)
    dsimp only at f_uv f_u f_v ⊢
    rw [f_uv, f_u, f_v]
  rw [hrew ⟨0, by decide⟩, hrew ⟨1, by decide⟩, hrew ⟨2, by decide⟩, hrew ⟨3, by decide⟩]
  exact four_point_xor_annihilation _ _ _ _

/-- **Theorem 2.2 (`syzygyP_vanishes_on_pure_axes`)**:
    Whenever `S` is non-empty (`S r₀ = true`), `P_S(0, v) = false` and `P_S(u, 0) = false`. -/
theorem syzygyP_vanishes_on_pure_axes {d : Nat} (S : Mask d) (r₀ : Fin d) (hr₀ : S r₀ = true)
    (u v : Fin d → Bool) :
    syzygyP S (fun _ => false) v = false ∧ syzygyP S u (fun _ => false) = false := by
  have hzero : prodOnMask S (fun _ => false) = false := by
    unfold prodOnMask
    cases hall : (List.finRange d).all (fun i => !(S i) || false) with
    | false => rfl
    | true =>
      have hm := List.all_eq_true.mp hall r₀ (List.mem_finRange r₀)
      rw [hr₀] at hm
      cases hm
  constructor
  · unfold syzygyP
    have heq : (fun i => xor false (v i)) = v := by funext i; cases v i <;> rfl
    rw [heq, hzero]
    cases prodOnMask S v <;> rfl
  · unfold syzygyP
    have heq : (fun i => xor (u i) false) = u := by funext i; cases u i <;> rfl
    rw [heq, hzero]
    cases prodOnMask S u <;> rfl

def maskCard {d : Nat} (S : Mask d) : Nat :=
  (List.finRange d).countP S

def HasAtLeastTwo {d : Nat} (S : Mask d) : Prop :=
  ∃ r₁ r₂ : Fin d, r₁ ≠ r₂ ∧ S r₁ = true ∧ S r₂ = true

def xorSyzygyFamily {d : Nat} (F : List (Mask d)) (w : Word4 d) : Bool :=
  match F with
  | [] => false
  | S :: rest => xor (syzygyWord S w) (xorSyzygyFamily rest w)

private theorem countP_le_of_imp {α : Type} (p q : α → Bool)
    (himp : ∀ x, p x = true → q x = true) :
    ∀ (xs : List α), xs.countP p ≤ xs.countP q
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.countP_cons]
    have ih := countP_le_of_imp p q himp xs
    cases hpx : p x with
    | false => cases q x <;> simp <;> omega
    | true => rw [himp x hpx]; simp; omega

private theorem eq_of_imp_of_countP_le {α : Type} (p q : α → Bool)
    (himp : ∀ x, p x = true → q x = true) :
    ∀ (xs : List α), xs.countP q ≤ xs.countP p → ∀ x ∈ xs, p x = q x
  | [], _, _, hx => nomatch hx
  | x :: xs, hle, y, hy => by
    simp only [List.countP_cons] at hle
    have htail_le : xs.countP p ≤ xs.countP q := countP_le_of_imp p q himp xs
    have hx_eq : p x = q x := by
      cases hpx : p x with
      | true => rw [himp x hpx]
      | false =>
        cases hqx : q x with
        | false => rfl
        | true => simp [hpx, hqx] at hle; omega
    have hrest_le : xs.countP q ≤ xs.countP p := by
      rw [hx_eq] at hle
      cases q x <;> simp at hle <;> omega
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact hx_eq
    · exact eq_of_imp_of_countP_le p q himp xs hrest_le y hmem

theorem syzygyP_isolating_witness_eval {d : Nat}
    (S₀ : Mask d) (h2S₀ : HasAtLeastTwo S₀) (r₁ : Fin d) (hr₁ : S₀ r₁ = true) :
    let wStar : Word4 d := fun i => bitsToFin4 (decide (i = r₁)) (S₀ i && !decide (i = r₁))
    syzygyWord S₀ wStar = true ∧
    (∀ T : Mask d, HasAtLeastTwo T → T ≠ S₀ → maskCard S₀ ≤ maskCard T →
      syzygyWord T wStar = false) := by
  intro wStar
  have hu : (fun i => uBit (wStar i)) = (fun i => decide (i = r₁)) := by
    funext i; exact uBit_bitsToFin4 _ _
  have hv : (fun i => vBit (wStar i)) = (fun i => S₀ i && !decide (i = r₁)) := by
    funext i; exact vBit_bitsToFin4 _ _
  have huv : (fun i => xor (decide (i = r₁)) (S₀ i && !decide (i = r₁))) = S₀ := by
    funext i
    by_cases h : i = r₁
    · subst h; simp [hr₁]
    · simp [h]
  have hprod_u_false : ∀ T : Mask d, HasAtLeastTwo T →
      prodOnMask T (fun i => decide (i = r₁)) = false := by
    intro T ⟨t₁, t₂, hne, ht₁, ht₂⟩
    unfold prodOnMask
    cases hall : (List.finRange d).all (fun i => !(T i) || decide (i = r₁)) with
    | false => rfl
    | true =>
      have m₁ := List.all_eq_true.mp hall t₁ (List.mem_finRange t₁)
      have m₂ := List.all_eq_true.mp hall t₂ (List.mem_finRange t₂)
      rw [ht₁] at m₁; rw [ht₂] at m₂
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at m₁ m₂
      exact absurd (m₁.trans m₂.symm) hne
  constructor
  · unfold syzygyWord syzygyP
    rw [hu, hv, huv, hprod_u_false S₀ h2S₀]
    have hself : prodOnMask S₀ S₀ = true := by
      unfold prodOnMask
      apply List.all_eq_true.mpr
      intro i _; cases S₀ i <;> rfl
    have hv_false : prodOnMask S₀ (fun i => S₀ i && !decide (i = r₁)) = false := by
      unfold prodOnMask
      cases hall : (List.finRange d).all (fun i => !(S₀ i) || (S₀ i && !decide (i = r₁))) with
      | false => rfl
      | true =>
        have hm := List.all_eq_true.mp hall r₁ (List.mem_finRange r₁)
        rw [hr₁] at hm
        simp at hm
    rw [hself, hv_false]
    rfl
  · intro T h2T hne hcard
    unfold syzygyWord syzygyP
    rw [hu, hv, huv, hprod_u_false T h2T]
    have hsub_false : prodOnMask T S₀ = false := by
      unfold prodOnMask
      cases hall : (List.finRange d).all (fun i => !(T i) || S₀ i) with
      | false => rfl
      | true =>
        have himp : ∀ i : Fin d, T i = true → S₀ i = true := by
          intro i hTi
          have hm := List.all_eq_true.mp hall i (List.mem_finRange i)
          rw [hTi] at hm
          simpa using hm
        have heq_all := eq_of_imp_of_countP_le T S₀ himp (List.finRange d) hcard
        have hTeq : T = S₀ := funext (fun i => heq_all i (List.mem_finRange i))
        exact absurd hTeq hne
    have hv_false : prodOnMask T (fun i => S₀ i && !decide (i = r₁)) = false := by
      unfold prodOnMask
      cases hall : (List.finRange d).all (fun i => !(T i) || (S₀ i && !decide (i = r₁))) with
      | false => rfl
      | true =>
        have hsub : prodOnMask T S₀ = true := by
          unfold prodOnMask
          apply List.all_eq_true.mpr
          intro i hi
          have hm := List.all_eq_true.mp hall i hi
          cases hTi : T i <;> cases hSi : S₀ i <;> simp [hTi, hSi] at hm ⊢
        rw [hsub] at hsub_false
        cases hsub_false
    rw [hsub_false, hv_false]
    rfl

def maskEq {d : Nat} (A B : Mask d) : Bool :=
  (List.finRange d).all (fun i => A i == B i)

private theorem maskEq_iff {d : Nat} (A B : Mask d) : maskEq A B = true ↔ A = B := by
  unfold maskEq
  constructor
  · intro h
    funext i
    have hi := List.all_eq_true.mp h i (List.mem_finRange i)
    exact eq_of_beq hi
  · rintro rfl
    apply List.all_eq_true.mpr
    intro i _; simp

def minCardMask {d : Nat} (cur : Mask d) : List (Mask d) → Mask d
  | [] => cur
  | x :: xs => if maskCard x < maskCard cur then minCardMask x xs else minCardMask cur xs

private theorem minCardMask_spec {d : Nat} :
    ∀ (tl : List (Mask d)) (cur : Mask d),
      minCardMask cur tl ∈ (cur :: tl) ∧
      (∀ T ∈ (cur :: tl), maskCard (minCardMask cur tl) ≤ maskCard T)
  | [], cur => ⟨List.Mem.head _, fun T hT => by
      rcases List.mem_cons.mp hT with rfl | h; exact Nat.le_refl _; nomatch h⟩
  | x :: xs, cur => by
    simp only [minCardMask]
    by_cases hlt : maskCard x < maskCard cur
    · simp only [hlt, ↓reduceIte]
      rcases minCardMask_spec xs x with ⟨hmem, hmin⟩
      refine ⟨List.Mem.tail _ hmem, ?_⟩
      intro T hT
      rcases List.mem_cons.mp hT with rfl | hrest
      · have hx := hmin x (List.Mem.head _); omega
      · exact hmin T hrest
    · simp only [hlt, ↓reduceIte]
      rcases minCardMask_spec xs cur with ⟨hmem, hmin⟩
      refine ⟨?_, ?_⟩
      · rcases List.mem_cons.mp hmem with heq | hxs
        · rw [heq]; exact List.Mem.head _
        · exact List.Mem.tail _ (List.Mem.tail _ hxs)
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hrest
        · exact hmin T (List.Mem.head _)
        · rcases List.mem_cons.mp hrest with rfl | hxs
          · have hc := hmin cur (List.Mem.head _); omega
          · exact hmin T (List.Mem.tail _ hxs)

private theorem xorSyzygyFamily_eq_true_of_unique {d : Nat} (w : Word4 d) (S₀ : Mask d)
    (hS₀ : syzygyWord S₀ w = true) :
    ∀ (F : List (Mask d)),
      ListNodup F →
      S₀ ∈ F →
      (∀ T ∈ F, T ≠ S₀ → syzygyWord T w = false) →
      xorSyzygyFamily F w = true
  | [], _, hmem, _ => nomatch hmem
  | hd :: tl, ⟨hnhd, hnd_tl⟩, hmem, hothers => by
    simp only [xorSyzygyFamily]
    by_cases heq : maskEq hd S₀ = true
    · have hhd : hd = S₀ := (maskEq_iff hd S₀).mp heq
      subst hhd
      have hall_zero : ∀ (ys : List (Mask d)),
          (∀ T ∈ ys, syzygyWord T w = false) → xorSyzygyFamily ys w = false := by
        intro ys hys
        induction ys with
        | nil => rfl
        | cons y rest ih =>
          simp [xorSyzygyFamily, hys y (List.Mem.head _),
            ih (fun T hT => hys T (List.Mem.tail _ hT))]
      have htl_zero : xorSyzygyFamily tl w = false := by
        apply hall_zero
        intro T hT
        have hne : T ≠ hd := fun h => hnhd (h ▸ hT)
        exact hothers T (List.Mem.tail _ hT) hne
      rw [hS₀, htl_zero]
      rfl
    · have hne : hd ≠ S₀ := fun h => absurd ((maskEq_iff hd S₀).mpr h) heq
      rcases List.mem_cons.mp hmem with rfl | hmem_tl
      · exact absurd rfl hne
      · have hhd_zero : syzygyWord hd w = false := hothers hd (List.Mem.head _) hne
        have ihtl := xorSyzygyFamily_eq_true_of_unique w S₀ hS₀ tl hnd_tl hmem_tl
          (fun T hT hTne => hothers T (List.Mem.tail _ hT) hTne)
        rw [hhd_zero, ihtl]
        rfl

/-- **Theorem 2.3 (`syzygyP_family_linearly_independent`, First-Principles `F_2` Linear Independence)**:
    For EVERY dimension `d ∈ ℕ` and EVERY non-empty duplicate-free list `F` of coordinate masks
    `S : Mask d` each having size `|S| ≥ 2` (`HasAtLeastTwo S`), there exists an explicit word
    `w* : Word4 d` at which `(⨁_{S ∈ F} P_S)(w*) = true ≠ false`! -/
theorem syzygyP_family_linearly_independent {d : Nat}
    (F : List (Mask d)) (hne : F ≠ []) (hnd : ListNodup F)
    (hcard2 : ∀ S ∈ F, HasAtLeastTwo S) :
    ∃ wStar : Word4 d, xorSyzygyFamily F wStar = true := by
  cases F with
  | nil => exact absurd rfl hne
  | cons hd tl =>
    let S₀ := minCardMask hd tl
    rcases minCardMask_spec tl hd with ⟨hS₀_mem, hS₀_min⟩
    have h2S₀ : HasAtLeastTwo S₀ := hcard2 S₀ hS₀_mem
    rcases h2S₀ with ⟨r₁, r₂, hrne, hr₁, hr₂⟩
    let wStar : Word4 d := fun i => bitsToFin4 (decide (i = r₁)) (S₀ i && !decide (i = r₁))
    rcases syzygyP_isolating_witness_eval S₀ ⟨r₁, r₂, hrne, hr₁, hr₂⟩ r₁ hr₁ with ⟨htrue, hfalse⟩
    refine ⟨wStar, ?_⟩
    exact xorSyzygyFamily_eq_true_of_unique wStar S₀ htrue (hd :: tl) hnd hS₀_mem
      (fun T hT hTne => hfalse T (hcard2 T hT) hTne (hS₀_min T hT))

-- =============================================================================
-- SECTION 3: CONSTRUCTIVE `T_10^(4)` LAYER-3 SEPARATION & ABELIAN MPS AUTOMATA
-- =============================================================================

abbrev SimplexPt4 := Nat × Nat × Nat × Nat

def simplexCornerLine (k : Nat) (u : SimplexPt4) : Line4 SimplexPt4 :=
  ((u.1 + k, u.2.1, u.2.2.1, u.2.2.2),
   (u.1, u.2.1 + k, u.2.2.1, u.2.2.2),
   (u.1, u.2.1, u.2.2.1 + k, u.2.2.2),
   (u.1, u.2.1, u.2.2.1, u.2.2.2 + k))

def allT10Corners : List (Line4 SimplexPt4) :=
  (List.range 10).flatMap (fun ki =>
    let k := ki + 1
    (List.range (11 - k)).flatMap (fun a =>
      (List.range (11 - k - a)).flatMap (fun b =>
        (List.range (11 - k - a - b)).map (fun c =>
          let d := 10 - k - a - b - c
          simplexCornerLine k (a, b, c, d)))))

def allT10T2Stars : List (List (Line4 SimplexPt4)) :=
  (List.range 5).flatMap (fun di =>
    let s := di + 1
    (List.range (11 - 2 * s)).flatMap (fun a =>
      (List.range (11 - 2 * s - a)).flatMap (fun b =>
        (List.range (11 - 2 * s - a - b)).map (fun c =>
          let d := 10 - 2 * s - a - b - c
          [ simplexCornerLine (2 * s) (a, b, c, d),
            simplexCornerLine s (a + s, b, c, d),
            simplexCornerLine s (a, b + s, c, d),
            simplexCornerLine s (a, b, c + s, d),
            simplexCornerLine s (a, b, c, d + s) ]))))

/-- Explicit 286-bit `F_2` witness on `T_10^(4)` as a direct 3D `Bool` table (zero `UInt64`, zero `Nat.div`!). -/
def t10Witness3D : List (List (List Bool)) := [
  [[false, false, false, false, true, true, true, true, true, false, true], [false, false, false, true, true, false, true, true, true, false], [false, true, true, true, true, true, false, true, true], [false, false, true, false, true, false, false, true], [false, true, false, false, true, false, false], [false, true, false, false, true, false], [true, false, true, false, false], [false, true, true, false], [false, true, true], [true, true], [false]],
  [[false, true, false, true, false, true, false, false, true, true], [true, false, true, false, false, true, false, false, true], [false, true, false, true, false, false, false, false], [true, true, true, false, false, true, false], [true, true, true, false, true, false], [true, false, true, false, false], [false, true, true, false], [false, false, true], [true, false], [false]],
  [[true, false, true, true, false, true, true, true, false], [true, true, false, false, false, false, true, false], [true, true, true, true, true, true, true], [false, false, true, true, true, false], [false, false, true, true, false], [false, true, true, true], [false, true, true], [true, false], [false]],
  [[true, false, true, false, false, true, false, false], [false, true, true, false, false, true, false], [true, true, false, false, false, true], [false, false, true, false, true], [true, true, false, true], [true, false, false], [true, false], [false]],
  [[false, true, true, false, false, false, true], [false, false, false, true, false, true], [true, true, false, false, true], [false, true, false, true], [false, true, false], [true, true], [false]],
  [[false, false, false, false, true, true], [false, false, true, false, false], [true, true, true, true], [false, true, true], [true, true], [false]],
  [[true, true, false, true, true], [false, true, true, false], [true, false, false], [false, false], [true]],
  [[true, true, true, true], [false, true, false], [false, false], [false]],
  [[true, true, true], [false, false], [true]],
  [[true, true], [true]],
  [[false]]
]

def z10Witness (u : SimplexPt4) : Bool :=
  listGetD false (listGetD [] (listGetD [] t10Witness3D u.1) u.2.1) u.2.2.1

/-- Fast pure-`Bool` balanced (`2+2`) and monochromatic (`4+0`) indicators matching `lineBal` and `lineMonoInd`. -/
def boolLineBal {V : Type} (z : V → Bool) (L : Line4 V) : Nat :=
  let s := (if z L.1 then 1 else 0) + (if z L.2.1 then 1 else 0) +
           (if z L.2.2.1 then 1 else 0) + (if z L.2.2.2 then 1 else 0)
  if s == 2 then 1 else 0

def boolLineMono {V : Type} (z : V → Bool) (L : Line4 V) : Nat :=
  let s := (if z L.1 then 1 else 0) + (if z L.2.1 then 1 else 0) +
           (if z L.2.2.1 then 1 else 0) + (if z L.2.2.2 then 1 else 0)
  if s == 0 || s == 4 then 1 else 0

theorem boolLineBal_eq_lineBal {V : Type} (z : V → Bool) (L : Line4 V) :
    boolLineBal z L = lineBal (fun u => boolToSign (z u)) L := by
  have h : ∀ b0 b1 b2 b3 : Bool,
      (if ((if b0 then 1 else 0) + (if b1 then 1 else 0) +
           (if b2 then 1 else 0) + (if b3 then 1 else 0)) == 2 then 1 else 0) =
      (if boolToSign b0 + boolToSign b1 + boolToSign b2 + boolToSign b3 = 0 then 1 else 0) := by
    intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  exact h (z L.1) (z L.2.1) (z L.2.2.1) (z L.2.2.2)

theorem boolLineMono_eq_lineMonoInd {V : Type} (z : V → Bool) (L : Line4 V) :
    boolLineMono z L = lineMonoInd (fun u => boolToSign (z u)) L := by
  have h : ∀ b0 b1 b2 b3 : Bool,
      (if ((if b0 then 1 else 0) + (if b1 then 1 else 0) +
           (if b2 then 1 else 0) + (if b3 then 1 else 0)) == 0 ||
          ((if b0 then 1 else 0) + (if b1 then 1 else 0) +
           (if b2 then 1 else 0) + (if b3 then 1 else 0)) == 4 then 1 else 0) =
      (if boolToSign b0 + boolToSign b1 + boolToSign b2 + boolToSign b3 = 4 ∨
          boolToSign b0 + boolToSign b1 + boolToSign b2 + boolToSign b3 = -4 then 1 else 0) := by
    intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  exact h (z L.1) (z L.2.1) (z L.2.2.1) (z L.2.2.2)

def checkT10F2AllT2AmoWitness : Bool :=
  (allT10Corners.length == 715) &&
  (allT10T2Stars.length == 295) &&
  allT10T2Stars.all (fun S =>
    (S.foldl (fun acc C => acc + f2LineEven z10Witness C) 0) == 1) &&
  (allT10Corners.foldl (fun acc C => acc + boolLineBal z10Witness C) 0 == 126) &&
  (allT10Corners.foldl (fun acc C => acc + boolLineMono z10Witness C) 0 == 43)

set_option maxRecDepth 200000 in
/-- **Theorem 3.1 (`t10_simplex_f2_all_t2_amo_witness`, Constructive `T_10^(4)` Layer-3 Separation)**:
    Pure-kernel verification that `z10Witness` achieves `∑_{C ∈ S} e_C^{F_2} = 1` across ALL `295`
    `T_2`-stars of `T_10^(4)` (`295/1475 = 1/5 < 297/1475`) via `126` `(2, 2)`-balanced corners
    and `43` `(4, 0)`-monochromatic catalyst corners! -/
theorem t10_simplex_f2_all_t2_amo_witness :
    checkT10F2AllT2AmoWitness = true := by
  decide

/-- Scale (number of wildcard coordinates) of a combinatorial root `τ : Root4 n`. -/
def Root4.scale {n : Nat} (τ : Root4 n) : Nat :=
  (List.finRange n).countP (fun i => (τ.coord i).isNone)

theorem Root4.scale_pos {n : Nat} (τ : Root4 n) : 1 ≤ τ.scale := by
  rcases τ.hasWild with ⟨i, hi⟩
  unfold Root4.scale
  have hpos : 0 < (List.finRange n).countP (fun j => (τ.coord j).isNone) :=
    List.countP_pos_iff.mpr ⟨i, List.mem_finRange i, by simp [hi]⟩
  omega

theorem Root4.scale_le {n : Nat} (τ : Root4 n) : τ.scale ≤ n := by
  unfold Root4.scale
  have hle := List.countP_le_length (l := List.finRange n) (p := fun i => (τ.coord i).isNone)
  rw [List.length_finRange] at hle
  exact hle

def wordWeight {n : Nat} (ω : Fin 4 → Nat) (w : Word4 n) : Nat :=
  ((List.finRange n).map (fun i => ω (w i))).sum

def rootBaseWeight {n : Nat} (ω : Fin 4 → Nat) (τ : Root4 n) : Nat :=
  ((List.finRange n).map (fun i => match τ.coord i with | none => 0 | some a => ω a)).sum

private theorem wordWeight_eval_aux {n : Nat} (ω : Fin 4 → Nat) (τ : Root4 n) (t : Fin 4) :
    ∀ (xs : List (Fin n)),
      (xs.map (fun i => ω (τ.eval t i))).sum =
      (xs.map (fun i => match τ.coord i with | none => 0 | some a => ω a)).sum +
      xs.countP (fun i => (τ.coord i).isNone) * ω t
  | [] => by simp
  | i :: rest => by
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    rw [wordWeight_eval_aux ω τ t rest]
    unfold Root4.eval
    cases τ.coord i with
    | none =>
      simp only [Option.isNone, ↓reduceIte]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    | some a =>
      simp only [Option.isNone, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega

theorem wordWeight_eval {n : Nat} (ω : Fin 4 → Nat) (τ : Root4 n) (t : Fin 4) :
    wordWeight ω (τ.eval t) = rootBaseWeight ω τ + τ.scale * ω t :=
  wordWeight_eval_aux ω τ t (List.finRange n)

def abelianAutomatonColoring {n : Nat} (M : Nat) (ω : Fin 4 → Nat) (colTable : List Bool)
    (w : Word4 n) : Int :=
  boolToSign (listGetD false colTable (wordWeight ω w % M))

def checkAbelianAutomatonScales (M K : Nat) (ω : Fin 4 → Nat) (colTable : List Bool) : Bool :=
  decide (0 < M) &&
  (List.range M).all (fun b =>
    (List.range K).all (fun ki =>
      let k := ki + 1
      let c0 := boolToSign (listGetD false colTable ((b + k * ω ⟨0, by decide⟩) % M))
      let c1 := boolToSign (listGetD false colTable ((b + k * ω ⟨1, by decide⟩) % M))
      let c2 := boolToSign (listGetD false colTable ((b + k * ω ⟨2, by decide⟩) % M))
      let c3 := boolToSign (listGetD false colTable ((b + k * ω ⟨3, by decide⟩) % M))
      decide (c0 + c1 + c2 + c3 ≠ 4 ∧ c0 + c1 + c2 + c3 ≠ -4)))

def Root4.toLine4 {n : Nat} (τ : Root4 n) : Line4 (Word4 n) :=
  (τ.eval ⟨0, by decide⟩, τ.eval ⟨1, by decide⟩, τ.eval ⟨2, by decide⟩, τ.eval ⟨3, by decide⟩)

/-- **Theorem 3.2 (`abelian_automaton_bracket_line_free_all_n`)**:
    Verified residue avoidance on `[0..M-1] × [1..K]` implies `[1..K]`-line-freeness on `[4]^n` for ALL `n ∈ ℕ`! -/
theorem abelian_automaton_bracket_line_free_all_n
    (M K : Nat) (ω : Fin 4 → Nat) (colTable : List Bool)
    (hok : checkAbelianAutomatonScales M K ω colTable = true) :
    ∀ (n : Nat) (τ : Root4 n), τ.scale ≤ K →
      LineFree4 (abelianAutomatonColoring M ω colTable) τ.toLine4 := by
  unfold checkAbelianAutomatonScales at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hM, hall⟩
  intro n τ hscale
  have hk_pos : 1 ≤ τ.scale := τ.scale_pos
  let b := rootBaseWeight ω τ % M
  have hb_lt : b < M := Nat.mod_lt _ hM
  have hki_lt : τ.scale - 1 < K := by omega
  have hb_ok := List.all_eq_true.mp hall b (List.mem_range.mpr hb_lt)
  have hk_ok := List.all_eq_true.mp hb_ok (τ.scale - 1) (List.mem_range.mpr hki_lt)
  have hk_eq : (τ.scale - 1) + 1 = τ.scale := by omega
  simp only [hk_eq, decide_eq_true_eq] at hk_ok
  have hmod : ∀ t : Fin 4,
      (rootBaseWeight ω τ + τ.scale * ω t) % M = (b + τ.scale * ω t) % M := by
    intro t
    dsimp [b]
    conv => rhs; rw [Nat.add_mod, Nat.mod_mod]
    rw [← Nat.add_mod]
  unfold LineFree4 lineSum4 Root4.toLine4 abelianAutomatonColoring
  dsimp only
  rw [wordWeight_eval, wordWeight_eval, wordWeight_eval, wordWeight_eval,
      hmod ⟨0, by decide⟩, hmod ⟨1, by decide⟩, hmod ⟨2, by decide⟩, hmod ⟨3, by decide⟩]
  exact hk_ok

def omegaMod8 : Fin 4 → Nat
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 4

def colMod8 : List Bool := [false, true, true, true, true, false, false, false]

def omegaLinear : Fin 4 → Nat
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3

def colMod11 : List Bool :=
  [false, true, true, true, false, true, false, false, true, false, false]

def omegaMod13 : Fin 4 → Nat
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 6

def colMod13 : List Bool :=
  [false, true, true, false, true, false, true, false, true, true, false, false, false]

/-- **Theorem 3.3A (`mod8_tm_line_free_scales_1_to_7_and_mono_scale_8`)** -/
theorem mod8_tm_line_free_scales_1_to_7_and_mono_scale_8 :
    (∀ (n : Nat) (τ : Root4 n), τ.scale ≤ 7 →
      LineFree4 (abelianAutomatonColoring 8 omegaMod8 colMod8) τ.toLine4) ∧
    (∀ (n : Nat) (τ : Root4 n), τ.scale = 8 →
      ¬ LineFree4 (abelianAutomatonColoring 8 omegaMod8 colMod8) τ.toLine4) := by
  constructor
  · exact abelian_automaton_bracket_line_free_all_n 8 7 omegaMod8 colMod8 (by decide)
  · intro n τ h8
    unfold LineFree4 lineSum4 Root4.toLine4 abelianAutomatonColoring
    dsimp only
    rw [wordWeight_eval, wordWeight_eval, wordWeight_eval, wordWeight_eval, h8]
    have hm : ∀ a : Nat, (rootBaseWeight omegaMod8 τ + 8 * a) % 8 = rootBaseWeight omegaMod8 τ % 8 := by
      intro a; omega
    rw [hm, hm, hm, hm]
    cases listGetD false colMod8 (rootBaseWeight omegaMod8 τ % 8) <;> simp [boolToSign]

/-- **Theorem 3.3B (`mod11_linear_globally_line_free_up_to_dim_10`)** -/
theorem mod11_linear_globally_line_free_up_to_dim_10 :
    (∀ (n : Nat) (τ : Root4 n), τ.scale ≤ 10 →
      LineFree4 (abelianAutomatonColoring 11 omegaLinear colMod11) τ.toLine4) ∧
    (∀ (n : Nat), n ≤ 10 → ∀ τ : Root4 n,
      LineFree4 (abelianAutomatonColoring 11 omegaLinear colMod11) τ.toLine4) := by
  have h10 := abelian_automaton_bracket_line_free_all_n 11 10 omegaLinear colMod11 (by decide)
  exact ⟨h10, fun n hn τ => h10 n τ (Nat.le_trans τ.scale_le hn)⟩

/-- **Theorem 3.3C (`mod13_automaton_globally_line_free_up_to_dim_12`)** -/
theorem mod13_automaton_globally_line_free_up_to_dim_12 :
    (∀ (n : Nat) (τ : Root4 n), τ.scale ≤ 12 →
      LineFree4 (abelianAutomatonColoring 13 omegaMod13 colMod13) τ.toLine4) ∧
    (∀ (n : Nat), n ≤ 12 → ∀ τ : Root4 n,
      LineFree4 (abelianAutomatonColoring 13 omegaMod13 colMod13) τ.toLine4) := by
  have h12 := abelian_automaton_bracket_line_free_all_n 13 12 omegaMod13 colMod13 (by decide)
  exact ⟨h12, fun n hn τ => h12 n τ (Nat.le_trans τ.scale_le hn)⟩

end HJ42.StructureAndRank
