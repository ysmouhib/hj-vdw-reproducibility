/-
  HJ42_ExactAttack_Formal.lean
  ============================
  Pure-kernel Lean 4.35.0 (Init-only, zero Mathlib, zero `sorry`, zero `native_decide`)
  formal foundations for the exact attack on `HJ_sym(4, 2)` and `HJ(4, 2)`:

  1. `cube_tree_unsat_sound`:
     Soundness of multi-level adaptive lookahead Cube-and-Conquer: if every leaf cube
     in a binary decision `CubeTree` makes a CNF `F` unsatisfiable, then `F` itself is
     globally unsatisfiable over all Boolean assignments `Nat → Bool`.

  2. `hj32_sym_unsat_T4` & `degenerate_oneweight_unsat_ge4`:
     Pure-kernel proof that `T_4^(3)` admits NO corner-free 2-colouring (`HJ_sym(3, 2) ≤ 4`),
     and consequently EVERY non-strict 4-weight tuple `(w_0, w_1, w_2, w_3)` (where any two
     weights coincide, for ANY span `D ∈ Nat`) admits NO corner-free colouring on `T_n^(4)`
     for ALL `n ≥ 4` (justifying restricting one-weight scans strictly to `0 < w_1 < w_2 < D`).

  3. `apex_zero_aux_symmetry_breaking`:
     Pure-kernel proof of our Zero-Auxiliary-Variable `S_4 × C_2` Symmetry-Breaking Theorem
     on `T_n^(4)` (`n ≥ 3`): every corner-free 2-colouring of `T_n^(4)` is equivalent under
     `S_4 × C_2` to a corner-free 2-colouring satisfying either the 6-clause Case A (3-vs-1 apex
     + `S_3`-sorted triple) or the 6-clause Case B (2-vs-2 apex + two disjoint `S_2` pairs).
-/

namespace HJBounds.HJ42ExactAttack

-- ============================================================================
-- Section 1: Soundness of Multi-Level Adaptive Lookahead Cube-and-Conquer
-- ============================================================================

def evalLit (l : Int) (τ : Nat → Bool) : Bool :=
  if 0 ≤ l then τ l.natAbs else !(τ l.natAbs)

def evalClause (cl : List Int) (τ : Nat → Bool) : Bool :=
  cl.any (fun l => evalLit l τ)

def evalCNF (F : List (List Int)) (τ : Nat → Bool) : Bool :=
  F.all (fun cl => evalClause cl τ)

def evalCube (cb : List Int) (τ : Nat → Bool) : Bool :=
  cb.all (fun l => evalLit l τ)

inductive CubeTree where
  | leaf : CubeTree
  | split (v : Nat) (posBranch negBranch : CubeTree) : CubeTree

def CubeTree.leaves : CubeTree → List Int → List (List Int)
  | .leaf, acc => [acc.reverse]
  | .split v posB negB, acc =>
      posB.leaves ((v : Int) :: acc) ++ negB.leaves (-(v : Int) :: acc)

private theorem evalCube_append (c1 c2 : List Int) (τ : Nat → Bool) :
    evalCube (c1 ++ c2) τ = (evalCube c1 τ && evalCube c2 τ) := by
  dsimp only [evalCube]
  exact List.all_append

private theorem evalCube_reverse (c : List Int) (τ : Nat → Bool) :
    evalCube c.reverse τ = evalCube c τ := by
  induction c with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.reverse_cons, evalCube_append, ih]
    dsimp only [evalCube, List.all]
    cases evalLit hd τ <;> cases List.all tl (fun l => evalLit l τ) <;> rfl

private theorem evalLit_pos_neg (v : Nat) (hv : 1 ≤ v) (τ : Nat → Bool) :
    evalLit (v : Int) τ = true ∨ evalLit (-(v : Int)) τ = true := by
  dsimp only [evalLit]
  have hpos : (0 : Int) ≤ (v : Int) := by omega
  have hneg : ¬ ((0 : Int) ≤ -(v : Int)) := by omega
  have habs1 : ((v : Int)).natAbs = v := rfl
  have habs2 : (-(v : Int)).natAbs = v := Int.natAbs_neg (v : Int)
  simp only [hpos, hneg, ↓reduceIte, habs1, habs2]
  cases τ v
  · right; rfl
  · left; rfl

/-- Validity of branching variables: every split variable `v` satisfies `1 ≤ v`. -/
def CubeTree.ValidVars : CubeTree → Prop
  | .leaf => True
  | .split v posB negB => 1 ≤ v ∧ posB.ValidVars ∧ negB.ValidVars

theorem exists_satisfied_leaf (T : CubeTree) (hV : T.ValidVars) :
    ∀ (acc : List Int) (τ : Nat → Bool),
      evalCube acc τ = true →
      ∃ cb ∈ T.leaves acc, evalCube cb τ = true := by
  induction T with
  | leaf =>
    intro acc τ hacc
    refine ⟨acc.reverse, List.mem_singleton.mpr rfl, ?_⟩
    rw [evalCube_reverse]; exact hacc
  | split v posB negB ihPos ihNeg =>
    intro acc τ hacc
    rcases hV with ⟨hv, hVp, hVn⟩
    dsimp only [CubeTree.leaves]
    rcases evalLit_pos_neg v hv τ with hpos | hneg
    · have hacc' : evalCube ((v : Int) :: acc) τ = true := by
        change (evalLit (v : Int) τ && evalCube acc τ) = true
        rw [hpos, hacc]; rfl
      obtain ⟨cb, hmem, hev⟩ := ihPos hVp _ τ hacc'
      exact ⟨cb, List.mem_append_left _ hmem, hev⟩
    · have hacc' : evalCube (-(v : Int) :: acc) τ = true := by
        change (evalLit (-(v : Int)) τ && evalCube acc τ) = true
        rw [hneg, hacc]; rfl
      obtain ⟨cb, hmem, hev⟩ := ihNeg hVn _ τ hacc'
      exact ⟨cb, List.mem_append_right _ hmem, hev⟩

/-- **THEOREM 1 (`cube_tree_unsat_sound`):**
    If every leaf cube `cb` in a `CubeTree` makes `F ∧ cb` unsatisfiable, then `F` is
    globally unsatisfiable for EVERY assignment `τ : Nat → Bool`. -/
theorem cube_tree_unsat_sound (F : List (List Int)) (T : CubeTree) (hV : T.ValidVars)
    (hLeaves : ∀ cb ∈ T.leaves [], ∀ τ : Nat → Bool,
      ¬ (evalCNF F τ = true ∧ evalCube cb τ = true)) :
    ∀ τ : Nat → Bool, evalCNF F τ = false := by
  intro τ
  cases hF : evalCNF F τ
  · rfl
  · obtain ⟨cb, hmem, hcb⟩ := exists_satisfied_leaf T hV [] τ rfl
    exfalso
    exact hLeaves cb hmem τ ⟨hF, hcb⟩

-- ============================================================================
-- Section 2: Kernel Proof of `HJ_sym(3, 2) ≤ 4` & Degenerate One-Weight Extinction
-- ============================================================================

private def mono3 (x y z : Bool) : Bool :=
  (x == y) && (y == z)

private theorem mono3_eq_true {x y z : Bool} (h : mono3 x y z = true) :
    x = y ∧ y = z := by
  cases x <;> cases y <;> cases z <;> simp [mono3] at h ⊢

private def bothBool (p : Bool → Bool) : Bool :=
  p false && p true

private theorem bothBool_elim {p : Bool → Bool} (h : bothBool p = true) (b : Bool) :
    p b = true := by
  dsimp only [bothBool] at h
  cases b
  · cases hp : p false
    · rw [hp] at h; cases h
    · rfl
  · cases hp : p false
    · rw [hp] at h; cases h
    · rw [hp] at h; exact h

/-- Short-circuiting pure-kernel search tree certifying that every 2-colouring of the
    15 points of `T_4^(3)` contains at least one monochromatic 3-point corner. -/
private def searchT43 : Bool :=
  bothBool fun b0 =>   -- (2,1,1)
  bothBool fun b1 =>   -- (1,2,1)
  bothBool fun b2 =>   -- (1,1,2)
    mono3 b0 b1 b2 ||
    (bothBool fun b6 =>  -- (3,1,0)
     bothBool fun b8 =>  -- (1,3,0)
       mono3 b6 b8 b2 ||
       (bothBool fun b3 => -- (2,2,0)
         mono3 b6 b3 b0 || (mono3 b3 b8 b1 ||
         (bothBool fun b7 =>  -- (3,0,1)
          bothBool fun b10 => -- (1,0,3)
            mono3 b7 b1 b10 ||
            (bothBool fun b4 => -- (2,0,2)
              mono3 b7 b0 b4 || (mono3 b4 b2 b10 ||
              (bothBool fun b9 =>  -- (0,3,1)
               bothBool fun b11 => -- (0,1,3)
                 mono3 b0 b9 b11 ||
                 (bothBool fun b5 => -- (0,2,2)
                   mono3 b1 b9 b5 || (mono3 b2 b5 b11 ||
                   (bothBool fun b12 => -- (4,0,0)
                    bothBool fun b13 => -- (0,4,0)
                    bothBool fun b14 => -- (0,0,4)
                      mono3 b12 b6 b7 || (mono3 b8 b13 b9 || (mono3 b10 b11 b14 ||
                      (mono3 b12 b3 b4 || (mono3 b3 b13 b5 || (mono3 b4 b5 b14 ||
                      (mono3 b12 b8 b10 || (mono3 b6 b13 b11 || (mono3 b7 b9 b14 ||
                       mono3 b12 b13 b14))))))))))))))))))

private theorem searchT43_true : searchT43 = true := rfl

private theorem or_elim_bool {a b : Bool} (h : (a || b) = true) :
    a = true ∨ b = true := by
  cases a
  · right; exact h
  · left; rfl

/-- Explicit pure-kernel proof that NO 2-colouring `g : Nat → Nat → Nat → Bool` of `T_4^(3)`
    is corner-free (`HJ_sym(3, 2) ≤ 4`). -/
theorem hj32_sym_unsat_T4 (g : Nat → Nat → Nat → Bool) :
    ∃ a b c k, 1 ≤ k ∧ a + b + c + k = 4 ∧
      g (a + k) b c = g a (b + k) c ∧ g a (b + k) c = g a b (c + k) := by
  have h0 := bothBool_elim (bothBool_elim (bothBool_elim searchT43_true (g 2 1 1)) (g 1 2 1)) (g 1 1 2)
  rcases or_elim_bool h0 with hm | h1
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨1, 1, 1, 1, by omega, by omega, e1, e2⟩
  have h2 := bothBool_elim (bothBool_elim h1 (g 3 1 0)) (g 1 3 0)
  rcases or_elim_bool h2 with hm | h3
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨1, 1, 0, 2, by omega, by omega, e1, e2⟩
  have h4 := bothBool_elim h3 (g 2 2 0)
  rcases or_elim_bool h4 with hm | h5
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨2, 1, 0, 1, by omega, by omega, e1, e2⟩
  rcases or_elim_bool h5 with hm | h6
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨1, 2, 0, 1, by omega, by omega, e1, e2⟩
  have h7 := bothBool_elim (bothBool_elim h6 (g 3 0 1)) (g 1 0 3)
  rcases or_elim_bool h7 with hm | h8
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨1, 0, 1, 2, by omega, by omega, e1, e2⟩
  have h9 := bothBool_elim h8 (g 2 0 2)
  rcases or_elim_bool h9 with hm | h10
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨2, 0, 1, 1, by omega, by omega, e1, e2⟩
  rcases or_elim_bool h10 with hm | h11
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨1, 0, 2, 1, by omega, by omega, e1, e2⟩
  have h12 := bothBool_elim (bothBool_elim h11 (g 0 3 1)) (g 0 1 3)
  rcases or_elim_bool h12 with hm | h13
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨0, 1, 1, 2, by omega, by omega, e1, e2⟩
  have h14 := bothBool_elim h13 (g 0 2 2)
  rcases or_elim_bool h14 with hm | h15
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨0, 2, 1, 1, by omega, by omega, e1, e2⟩
  rcases or_elim_bool h15 with hm | h16
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨0, 1, 2, 1, by omega, by omega, e1, e2⟩
  have h17 := bothBool_elim (bothBool_elim (bothBool_elim h16 (g 4 0 0)) (g 0 4 0)) (g 0 0 4)
  rcases or_elim_bool h17 with hm | h18
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨3, 0, 0, 1, by omega, by omega, e1, e2⟩
  rcases or_elim_bool h18 with hm | h19
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨0, 3, 0, 1, by omega, by omega, e1, e2⟩
  rcases or_elim_bool h19 with hm | h20
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨0, 0, 3, 1, by omega, by omega, e1, e2⟩
  rcases or_elim_bool h20 with hm | h21
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨2, 0, 0, 2, by omega, by omega, e1, e2⟩
  rcases or_elim_bool h21 with hm | h22
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨0, 2, 0, 2, by omega, by omega, e1, e2⟩
  rcases or_elim_bool h22 with hm | h23
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨0, 0, 2, 2, by omega, by omega, e1, e2⟩
  rcases or_elim_bool h23 with hm | h24
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨1, 0, 0, 3, by omega, by omega, e1, e2⟩
  rcases or_elim_bool h24 with hm | h25
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨0, 1, 0, 3, by omega, by omega, e1, e2⟩
  rcases or_elim_bool h25 with hm | hm
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨0, 0, 1, 3, by omega, by omega, e1, e2⟩
  · obtain ⟨e1, e2⟩ := mono3_eq_true hm; exact ⟨0, 0, 0, 4, by omega, by omega, e1, e2⟩

/-- **THEOREM 2 (`degenerate_oneweight_unsat_ge4`):**
    For EVERY `n ≥ 4`, EVERY `1D` colouring `f : Nat → Bool`, and EVERY sorted 4-weight tuple
    `w0 ≤ w1 ≤ w2 ≤ w3` where AT LEAST TWO weights coincide (`w0 = w1 ∨ w1 = w2 ∨ w2 = w3`),
    the induced colouring on `T_n^(4)` ALWAYS contains a monochromatic 4-point corner. -/
theorem degenerate_oneweight_unsat_ge4 (n w0 w1 w2 w3 : Nat) (hn : 4 ≤ n)
    (f : Nat → Bool)
    (hdeg : w0 = w1 ∨ w1 = w2 ∨ w2 = w3) :
    let col := fun x0 x1 x2 x3 => f (w0 * x0 + w1 * x1 + w2 * x2 + w3 * x3)
    ∃ a0 a1 a2 a3 k, 1 ≤ k ∧ a0 + a1 + a2 + a3 + k = n ∧
      col (a0 + k) a1 a2 a3 = col a0 (a1 + k) a2 a3 ∧
      col a0 (a1 + k) a2 a3 = col a0 a1 (a2 + k) a3 ∧
      col a0 a1 (a2 + k) a3 = col a0 a1 a2 (a3 + k) := by
  intro col
  rcases hdeg with h01 | h12 | h23
  · -- `w0 = w1`: embed `(a, b, c) ↦ (a, 0, b, c + (n - 4))`
    let g := fun a b c => col a 0 b (c + (n - 4))
    obtain ⟨a, b, c, k, hk, hsum, hg1, hg2⟩ := hj32_sym_unsat_T4 g
    refine ⟨a, 0, b, c + (n - 4), k, hk, by omega, ?_, ?_, ?_⟩
    · dsimp only [col]
      congr 1; simp only [h01, Nat.mul_add, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
    · dsimp only [g, col] at hg1 ⊢
      have heq : w0 * a + w1 * (0 + k) + w2 * b + w3 * (c + (n - 4)) =
                 w0 * (a + k) + w1 * 0 + w2 * b + w3 * (c + (n - 4)) := by
        simp only [h01, Nat.mul_add, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      rw [heq]; exact hg1
    · dsimp only [g, col] at hg2 ⊢
      have hc : c + (n - 4) + k = c + k + (n - 4) := by omega
      rw [hc]; exact hg2
  · -- `w1 = w2`: embed `(a, b, c) ↦ (a + (n - 4), b, 0, c)`
    let g := fun a b c => col (a + (n - 4)) b 0 c
    obtain ⟨a, b, c, k, hk, hsum, hg1, hg2⟩ := hj32_sym_unsat_T4 g
    refine ⟨a + (n - 4), b, 0, c, k, hk, by omega, ?_, ?_, ?_⟩
    · dsimp only [g, col] at hg1 ⊢
      have ha : a + (n - 4) + k = a + k + (n - 4) := by omega
      rw [ha]; exact hg1
    · dsimp only [col]
      congr 1; simp only [h12, Nat.mul_add, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.add_assoc]
    · dsimp only [g, col] at hg2 ⊢
      have heq : w0 * (a + (n - 4)) + w1 * b + w2 * (0 + k) + w3 * c =
                 w0 * (a + (n - 4)) + w1 * (b + k) + w2 * 0 + w3 * c := by
        simp only [h12, Nat.mul_add, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.add_assoc]
      rw [heq]; exact hg2
  · -- `w2 = w3`: embed `(a, b, c) ↦ (a + (n - 4), b, c, 0)`
    let g := fun a b c => col (a + (n - 4)) b c 0
    obtain ⟨a, b, c, k, hk, hsum, hg1, hg2⟩ := hj32_sym_unsat_T4 g
    refine ⟨a + (n - 4), b, c, 0, k, hk, by omega, ?_, ?_, ?_⟩
    · dsimp only [g, col] at hg1 ⊢
      have ha : a + (n - 4) + k = a + k + (n - 4) := by omega
      rw [ha]; exact hg1
    · dsimp only [g, col] at hg2 ⊢
      exact hg2
    · dsimp only [col]
      congr 1; simp only [h23, Nat.mul_add, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.add_assoc]

-- ============================================================================
-- Section 3: Zero-Auxiliary-Variable `S_4 × C_2` Apex Symmetry-Breaking Theorem
-- ============================================================================

def leBool (a b : Bool) : Prop := (a = true → b = true)

private theorem leBool_false_left {x y : Bool} (hx : x = false) : leBool x y := by
  intro h; rw [hx] at h; cases h

private theorem leBool_true_right {x y : Bool} (hy : y = true) : leBool x y := by
  intro _; exact hy

/-- Corner-freeness of a 2-colouring `c : Nat → Nat → Nat → Nat → Bool` on `T_n^(4)`. -/
def CornerFree4 (n : Nat) (c : Nat → Nat → Nat → Nat → Bool) : Prop :=
  ∀ a0 a1 a2 a3 k, 1 ≤ k → a0 + a1 + a2 + a3 + k = n →
    ¬ (c (a0 + k) a1 a2 a3 = c a0 (a1 + k) a2 a3 ∧
       c a0 (a1 + k) a2 a3 = c a0 a1 (a2 + k) a3 ∧
       c a0 a1 (a2 + k) a3 = c a0 a1 a2 (a3 + k))

private abbrev flipCol (f : Nat → Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool :=
  fun x0 x1 x2 x3 => !(f x0 x1 x2 x3)

private abbrev swap01 (f : Nat → Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool :=
  fun x0 x1 x2 x3 => f x1 x0 x2 x3

private abbrev swap12 (f : Nat → Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool :=
  fun x0 x1 x2 x3 => f x0 x2 x1 x3

private abbrev swap23 (f : Nat → Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool :=
  fun x0 x1 x2 x3 => f x0 x1 x3 x2

private abbrev swap02 (f : Nat → Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool :=
  fun x0 x1 x2 x3 => f x2 x1 x0 x3

private abbrev swap03 (f : Nat → Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool :=
  fun x0 x1 x2 x3 => f x3 x1 x2 x0

private abbrev swap13 (f : Nat → Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool :=
  fun x0 x1 x2 x3 => f x0 x3 x2 x1

/-- **THEOREM 3 (`apex_zero_aux_symmetry_breaking`):**
    For EVERY `n ≥ 3`, if `T_n^(4)` admits ANY corner-free 2-colouring `c`, then `T_n^(4)`
    admits a corner-free 2-colouring `c'` satisfying our exact 6-clause **Zero-Auxiliary-Variable**
    Case A (3-vs-1 apex + sorted `S_3` triple) OR Case B (2-vs-2 apex + two independent `S_2` pairs). -/
theorem apex_zero_aux_symmetry_breaking (n : Nat) (hn : 3 ≤ n)
    (c : Nat → Nat → Nat → Nat → Bool) (hcf : CornerFree4 n c) :
    ∃ c' : Nat → Nat → Nat → Nat → Bool,
      CornerFree4 n c' ∧
      ((c' n 0 0 0 = false ∧ c' 0 n 0 0 = false ∧ c' 0 0 n 0 = false ∧ c' 0 0 0 n = true ∧
        leBool (c' (n - 1) 0 0 1) (c' 0 (n - 1) 0 1) ∧
        leBool (c' 0 (n - 1) 0 1) (c' 0 0 (n - 1) 1)) ∨
       (c' n 0 0 0 = false ∧ c' 0 n 0 0 = false ∧ c' 0 0 n 0 = true ∧ c' 0 0 0 n = true ∧
        leBool (c' (n - 2) 0 1 1) (c' 0 (n - 2) 1 1) ∧
        leBool (c' 1 1 (n - 2) 0) (c' 1 1 0 (n - 2)))) := by
  have h_flip : ∀ f, CornerFree4 n f → CornerFree4 n (flipCol f) := by
    intro f hf a0 a1 a2 a3 k hk hsum ⟨e1, e2, e3⟩
    apply hf a0 a1 a2 a3 k hk hsum
    have b_inj : ∀ u v : Bool, (!u) = (!v) → u = v := by
      intros u v h; cases u <;> cases v <;> simp_all
    exact ⟨b_inj _ _ e1, b_inj _ _ e2, b_inj _ _ e3⟩
  have h_swap01 : ∀ f, CornerFree4 n f → CornerFree4 n (swap01 f) := by
    intro f hf a0 a1 a2 a3 k hk hsum ⟨e1, e2, e3⟩
    dsimp only [swap01] at e1 e2 e3
    apply hf a1 a0 a2 a3 k hk (by omega)
    exact ⟨e1.symm, e1.trans e2, e3⟩
  have h_swap12 : ∀ f, CornerFree4 n f → CornerFree4 n (swap12 f) := by
    intro f hf a0 a1 a2 a3 k hk hsum ⟨e1, e2, e3⟩
    dsimp only [swap12] at e1 e2 e3
    apply hf a0 a2 a1 a3 k hk (by omega)
    exact ⟨e1.trans e2, e2.symm, e2.trans e3⟩
  have h_swap23 : ∀ f, CornerFree4 n f → CornerFree4 n (swap23 f) := by
    intro f hf a0 a1 a2 a3 k hk hsum ⟨e1, e2, e3⟩
    dsimp only [swap23] at e1 e2 e3
    apply hf a0 a1 a3 a2 k hk (by omega)
    exact ⟨e1, by rw [e2, e3], e3.symm⟩
  have h_swap02 : ∀ f, CornerFree4 n f → CornerFree4 n (swap02 f) := by
    intro f hf
    exact h_swap01 _ (h_swap12 _ (h_swap01 _ hf))
  have h_swap03 : ∀ f, CornerFree4 n f → CornerFree4 n (swap03 f) := by
    intro f hf
    exact h_swap01 _ (h_swap12 _ (h_swap23 _ (h_swap12 _ (h_swap01 _ hf))))
  have h_swap13 : ∀ f, CornerFree4 n f → CornerFree4 n (swap13 f) := by
    intro f hf
    exact h_swap12 _ (h_swap23 _ (h_swap12 _ hf))

  have h_apex_nonmono := hcf 0 0 0 0 n (by omega) (by omega)
  simp only [Nat.zero_add] at h_apex_nonmono

  have h_norm_apex : ∃ g1, CornerFree4 n g1 ∧
      ((g1 n 0 0 0 = false ∧ g1 0 n 0 0 = false ∧ g1 0 0 n 0 = false ∧ g1 0 0 0 n = true) ∨
       (g1 n 0 0 0 = false ∧ g1 0 n 0 0 = false ∧ g1 0 0 n 0 = true  ∧ g1 0 0 0 n = true)) := by
    cases p0 : c n 0 0 0 <;> cases p1 : c 0 n 0 0 <;> cases p2 : c 0 0 n 0 <;> cases p3 : c 0 0 0 n
    · exfalso; exact h_apex_nonmono ⟨by rw [p0, p1], by rw [p1, p2], by rw [p2, p3]⟩
    · exact ⟨c, hcf, Or.inl ⟨p0, p1, p2, p3⟩⟩
    · exact ⟨swap23 c, h_swap23 c hcf, Or.inl ⟨p0, p1, p3, p2⟩⟩
    · exact ⟨c, hcf, Or.inr ⟨p0, p1, p2, p3⟩⟩
    · exact ⟨swap13 c, h_swap13 c hcf, Or.inl ⟨p0, p3, p2, p1⟩⟩
    · exact ⟨swap12 c, h_swap12 c hcf, Or.inr ⟨p0, p2, p1, p3⟩⟩
    · exact ⟨swap13 c, h_swap13 c hcf, Or.inr ⟨p0, p3, p2, p1⟩⟩
    · exact ⟨flipCol (swap03 c), h_flip _ (h_swap03 c hcf),
             Or.inl ⟨by simp [flipCol, swap03, p3], by simp [flipCol, swap03, p1],
                     by simp [flipCol, swap03, p2], by simp [flipCol, swap03, p0]⟩⟩
    · exact ⟨swap03 c, h_swap03 c hcf, Or.inl ⟨p3, p1, p2, p0⟩⟩
    · exact ⟨swap02 c, h_swap02 c hcf, Or.inr ⟨p2, p1, p0, p3⟩⟩
    · exact ⟨swap03 c, h_swap03 c hcf, Or.inr ⟨p3, p1, p2, p0⟩⟩
    · exact ⟨flipCol (swap13 c), h_flip _ (h_swap13 c hcf),
             Or.inl ⟨by simp [flipCol, swap13, p0], by simp [flipCol, swap13, p3],
                     by simp [flipCol, swap13, p2], by simp [flipCol, swap13, p1]⟩⟩
    · exact ⟨swap02 (swap13 c), h_swap02 _ (h_swap13 c hcf), Or.inr ⟨p2, p3, p0, p1⟩⟩
    · exact ⟨flipCol (swap23 c), h_flip _ (h_swap23 c hcf),
             Or.inl ⟨by simp [flipCol, swap23, p0], by simp [flipCol, swap23, p1],
                     by simp [flipCol, swap23, p3], by simp [flipCol, swap23, p2]⟩⟩
    · exact ⟨flipCol c, h_flip c hcf,
             Or.inl ⟨by simp [flipCol, p0], by simp [flipCol, p1],
                     by simp [flipCol, p2], by simp [flipCol, p3]⟩⟩
    · exfalso; exact h_apex_nonmono ⟨by rw [p0, p1], by rw [p1, p2], by rw [p2, p3]⟩

  obtain ⟨g1, hg1, hCases⟩ := h_norm_apex
  rcases hCases with ⟨a0, a1, a2, a3⟩ | ⟨b0, b1, b2, b3⟩
  · -- Case A: `(F, F, F, T)` — sort `(g1 (n-1) 0 0 1, g1 0 (n-1) 0 1, g1 0 0 (n-1) 1)` via `{0,1,2}` swaps
    cases u0 : g1 (n - 1) 0 0 1 <;> cases u1 : g1 0 (n - 1) 0 1 <;> cases u2 : g1 0 0 (n - 1) 1
    · exact ⟨g1, hg1, Or.inl ⟨a0, a1, a2, a3, leBool_false_left u0, leBool_false_left u1⟩⟩
    · exact ⟨g1, hg1, Or.inl ⟨a0, a1, a2, a3, leBool_false_left u0, leBool_true_right u2⟩⟩
    · exact ⟨swap12 g1, h_swap12 g1 hg1, Or.inl ⟨a0, a2, a1, a3, leBool_false_left u0, leBool_true_right u1⟩⟩
    · exact ⟨g1, hg1, Or.inl ⟨a0, a1, a2, a3, leBool_false_left u0, leBool_true_right u2⟩⟩
    · exact ⟨swap02 g1, h_swap02 g1 hg1, Or.inl ⟨a2, a1, a0, a3, leBool_false_left u2, leBool_true_right u0⟩⟩
    · exact ⟨swap01 g1, h_swap01 g1 hg1, Or.inl ⟨a1, a0, a2, a3, leBool_false_left u1, leBool_true_right u2⟩⟩
    · exact ⟨swap02 g1, h_swap02 g1 hg1, Or.inl ⟨a2, a1, a0, a3, leBool_false_left u2, leBool_true_right u0⟩⟩
    · exact ⟨g1, hg1, Or.inl ⟨a0, a1, a2, a3, leBool_true_right u1, leBool_true_right u2⟩⟩
  · -- Case B: `(F, F, T, T)` — sort `(0 <-> 1)` first, then `(2 <-> 3)` independently
    obtain ⟨g2, hg2, hb0, hb1, hb2, hb3, hw⟩ : ∃ g2, CornerFree4 n g2 ∧
        g2 n 0 0 0 = false ∧ g2 0 n 0 0 = false ∧ g2 0 0 n 0 = true ∧ g2 0 0 0 n = true ∧
        leBool (g2 (n - 2) 0 1 1) (g2 0 (n - 2) 1 1) := by
      cases w0 : g1 (n - 2) 0 1 1 <;> cases w1 : g1 0 (n - 2) 1 1
      · exact ⟨g1, hg1, b0, b1, b2, b3, leBool_false_left w0⟩
      · exact ⟨g1, hg1, b0, b1, b2, b3, leBool_true_right w1⟩
      · exact ⟨swap01 g1, h_swap01 g1 hg1, b1, b0, b2, b3, leBool_false_left w1⟩
      · exact ⟨g1, hg1, b0, b1, b2, b3, leBool_true_right w1⟩
    cases z0 : g2 1 1 (n - 2) 0 <;> cases z1 : g2 1 1 0 (n - 2)
    · exact ⟨g2, hg2, Or.inr ⟨hb0, hb1, hb2, hb3, hw, leBool_false_left z0⟩⟩
    · exact ⟨g2, hg2, Or.inr ⟨hb0, hb1, hb2, hb3, hw, leBool_true_right z1⟩⟩
    · exact ⟨swap23 g2, h_swap23 g2 hg2, Or.inr ⟨hb0, hb1, hb3, hb2, hw, leBool_false_left z1⟩⟩
    · exact ⟨g2, hg2, Or.inr ⟨hb0, hb1, hb2, hb3, hw, leBool_true_right z1⟩⟩

-- ============================================================================
-- Section 4: Zero-Aux `V_4 × C_2` Normalizer Symmetry-Breaking for `C_2^diag`
-- ============================================================================

/-- Invariance of `c` under `C_2^diag = <(0 1)(2 3)>` (the final open subgroup `t14_C2d_inv`). -/
def C2dInv (c : Nat → Nat → Nat → Nat → Bool) : Prop :=
  ∀ x0 x1 x2 x3, c x1 x0 x3 x2 = c x0 x1 x2 x3

private abbrev g2FlipPairs (f : Nat → Nat → Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool :=
  fun x0 x1 x2 x3 => !(f x2 x3 x0 x1)

/-- **THEOREM 4 (`c2d_zero_aux_symmetry_breaking`):**
    For EVERY even `n = 2 * h` (`h ≥ 2`, specifically `n = 14, h = 7`), every `C_2^diag`-invariant
    corner-free 2-colouring of `T_{2h}^(4)` is equivalent under the normalizer `V_4 × C_2` to a
    `C_2^diag`-invariant corner-free 2-colouring `c'` satisfying our **Zero-Auxiliary-Variable**
    apex, fixed-point-pair, and `swap01`-pair symmetry-breaking clauses. -/
theorem c2d_zero_aux_symmetry_breaking (h : Nat) (hh : 2 ≤ h)
    (c : Nat → Nat → Nat → Nat → Bool)
    (hcf : CornerFree4 (2 * h) c) (hinv : C2dInv c) :
    ∃ c' : Nat → Nat → Nat → Nat → Bool,
      CornerFree4 (2 * h) c' ∧ C2dInv c' ∧
      c' (2 * h) 0 0 0 = false ∧ c' 0 0 (2 * h) 0 = true ∧
      (c' h h 0 0 = false ∨ c' 0 0 h h = false) ∧
      ((c' h h 0 0 = true ∨ c' 0 0 h h = true) →
        (c' (h - 1) (h - 1) 1 1 = false ∨ c' 1 1 (h - 1) (h - 1) = false)) ∧
      leBool (c' (2 * h - 1) 0 1 0) (c' 0 (2 * h - 1) 1 0) ∧
      (c' (2 * h - 1) 0 1 0 = c' 0 (2 * h - 1) 1 0 →
        leBool (c' (2 * h - 2) 0 2 0) (c' 0 (2 * h - 2) 2 0)) := by
  let n := 2 * h
  have h_flip_cf : ∀ f, CornerFree4 n f → CornerFree4 n (flipCol f) := by
    intro f hf a0 a1 a2 a3 k hk hsum ⟨e1, e2, e3⟩
    apply hf a0 a1 a2 a3 k hk hsum
    have b_inj : ∀ u v : Bool, (!u) = (!v) → u = v := by
      intros u v hq; cases u <;> cases v <;> simp_all
    exact ⟨b_inj _ _ e1, b_inj _ _ e2, b_inj _ _ e3⟩
  have h_flip_inv : ∀ f, C2dInv f → C2dInv (flipCol f) := by
    intro f hI x0 x1 x2 x3; dsimp only [flipCol]; rw [hI x0 x1 x2 x3]
  have h_s01_cf : ∀ f, CornerFree4 n f → CornerFree4 n (swap01 f) := by
    intro f hf a0 a1 a2 a3 k hk hsum ⟨e1, e2, e3⟩
    dsimp only [swap01] at e1 e2 e3
    apply hf a1 a0 a2 a3 k hk (by omega)
    exact ⟨e1.symm, e1.trans e2, e3⟩
  have h_s01_inv : ∀ f, C2dInv f → C2dInv (swap01 f) := by
    intro f hI x0 x1 x2 x3; dsimp only [swap01]; exact (hI x0 x1 x3 x2).symm
  have h_g2_cf : ∀ f, CornerFree4 n f → CornerFree4 n (g2FlipPairs f) := by
    intro f hf a0 a1 a2 a3 k hk hsum ⟨e1, e2, e3⟩
    dsimp only [g2FlipPairs] at e1 e2 e3
    have b_inj : ∀ u v : Bool, (!u) = (!v) → u = v := by
      intros u v hq; cases u <;> cases v <;> simp_all
    have f1 := b_inj _ _ e1
    have f2 := b_inj _ _ e2
    have f3 := b_inj _ _ e3
    apply hf a2 a3 a0 a1 k hk (by omega)
    exact ⟨f3, (f1.trans (f2.trans f3)).symm, f1⟩
  have h_g2_inv : ∀ f, C2dInv f → C2dInv (g2FlipPairs f) := by
    intro f hI x0 x1 x2 x3; dsimp only [g2FlipPairs]; rw [hI x2 x3 x0 x1]

  -- Step 1: Normalize apex `(c1 n 0 0 0 = false, c1 0 0 n 0 = true)` via `flipCol`
  have h_apex := hcf 0 0 0 0 n (by omega) (by omega)
  simp only [Nat.zero_add] at h_apex
  have h01_c : c 0 n 0 0 = c n 0 0 0 := hinv n 0 0 0
  have h23_c : c 0 0 0 n = c 0 0 n 0 := hinv 0 0 n 0

  obtain ⟨c1, hcf1, hinv1, ha0, ha2⟩ : ∃ c1, CornerFree4 n c1 ∧ C2dInv c1 ∧
      c1 n 0 0 0 = false ∧ c1 0 0 n 0 = true := by
    cases p0 : c n 0 0 0 <;> cases p2 : c 0 0 n 0
    · exfalso; exact h_apex ⟨h01_c.symm, by rw [h01_c, p0, p2], h23_c.symm⟩
    · exact ⟨c, hcf, hinv, p0, p2⟩
    · exact ⟨flipCol c, h_flip_cf c hcf, h_flip_inv c hinv,
             by simp [flipCol, p0], by simp [flipCol, p2]⟩
    · exfalso; exact h_apex ⟨h01_c.symm, by rw [h01_c, p0, p2], h23_c.symm⟩

  -- Step 2: Break `g2FlipPairs` across fixed-point pairs `(h,h,0,0), (0,0,h,h)` and `(h-1,h-1,1,1), (1,1,h-1,h-1)`
  obtain ⟨c2, hcf2, hinv2, hb0, hb2, hfp0, hfp1⟩ : ∃ c2, CornerFree4 n c2 ∧ C2dInv c2 ∧
      c2 n 0 0 0 = false ∧ c2 0 0 n 0 = true ∧
      (c2 h h 0 0 = false ∨ c2 0 0 h h = false) ∧
      ((c2 h h 0 0 = true ∨ c2 0 0 h h = true) →
        (c2 (h - 1) (h - 1) 1 1 = false ∨ c2 1 1 (h - 1) (h - 1) = false)) := by
    cases f0 : c1 h h 0 0 <;> cases f1 : c1 0 0 h h
    · refine ⟨c1, hcf1, hinv1, ha0, ha2, Or.inl f0, ?_⟩
      intro hor; rcases hor with hL | hL <;> simp [f0, f1] at hL
    · cases q0 : c1 (h - 1) (h - 1) 1 1 <;> cases q1 : c1 1 1 (h - 1) (h - 1)
      · exact ⟨c1, hcf1, hinv1, ha0, ha2, Or.inl f0, fun _ => Or.inl q0⟩
      · exact ⟨c1, hcf1, hinv1, ha0, ha2, Or.inl f0, fun _ => Or.inl q0⟩
      · exact ⟨c1, hcf1, hinv1, ha0, ha2, Or.inl f0, fun _ => Or.inr q1⟩
      · exact ⟨g2FlipPairs c1, h_g2_cf c1 hcf1, h_g2_inv c1 hinv1,
               by simp [g2FlipPairs, ha2], by simp [g2FlipPairs, ha0],
               Or.inl (by simp [g2FlipPairs, f1]),
               fun _ => Or.inl (by simp [g2FlipPairs, q1])⟩
    · cases q0 : c1 (h - 1) (h - 1) 1 1 <;> cases q1 : c1 1 1 (h - 1) (h - 1)
      · exact ⟨c1, hcf1, hinv1, ha0, ha2, Or.inr f1, fun _ => Or.inl q0⟩
      · exact ⟨c1, hcf1, hinv1, ha0, ha2, Or.inr f1, fun _ => Or.inl q0⟩
      · exact ⟨c1, hcf1, hinv1, ha0, ha2, Or.inr f1, fun _ => Or.inr q1⟩
      · exact ⟨g2FlipPairs c1, h_g2_cf c1 hcf1, h_g2_inv c1 hinv1,
               by simp [g2FlipPairs, ha2], by simp [g2FlipPairs, ha0],
               Or.inr (by simp [g2FlipPairs, f0]),
               fun _ => Or.inl (by simp [g2FlipPairs, q1])⟩
    · refine ⟨g2FlipPairs c1, h_g2_cf c1 hcf1, h_g2_inv c1 hinv1,
              by simp [g2FlipPairs, ha2], by simp [g2FlipPairs, ha0],
              Or.inl (by simp [g2FlipPairs, f1]), ?_⟩
      intro hor; dsimp only [g2FlipPairs] at hor
      rcases hor with hL | hL <;> simp [f0, f1] at hL

  -- Step 3: Break `swap01` independently (preserves apex via `C2dInv` and fixes all `(a,a,b,b)` pointwise!)
  have hs01_b0 : (swap01 c2) n 0 0 0 = false := by
    dsimp only [swap01]; rw [hinv2 n 0 0 0]; exact hb0
  cases s0 : c2 (n - 1) 0 1 0 <;> cases s1 : c2 0 (n - 1) 1 0
  · cases t0 : c2 (n - 2) 0 2 0 <;> cases t1 : c2 0 (n - 2) 2 0
    · exact ⟨c2, hcf2, hinv2, hb0, hb2, hfp0, hfp1, leBool_false_left s0, fun _ => leBool_false_left t0⟩
    · exact ⟨c2, hcf2, hinv2, hb0, hb2, hfp0, hfp1, leBool_false_left s0, fun _ => leBool_true_right t1⟩
    · exact ⟨swap01 c2, h_s01_cf c2 hcf2, h_s01_inv c2 hinv2, hs01_b0, hb2, hfp0, hfp1,
             leBool_false_left s1, fun _ => leBool_false_left t1⟩
    · exact ⟨c2, hcf2, hinv2, hb0, hb2, hfp0, hfp1, leBool_false_left s0, fun _ => leBool_true_right t1⟩
  · refine ⟨c2, hcf2, hinv2, hb0, hb2, hfp0, hfp1, leBool_false_left s0, ?_⟩
    intro heq; rw [s0, s1] at heq; cases heq
  · refine ⟨swap01 c2, h_s01_cf c2 hcf2, h_s01_inv c2 hinv2, hs01_b0, hb2, hfp0, hfp1,
            leBool_false_left s1, ?_⟩
    intro heq; dsimp only [swap01] at heq; rw [s0, s1] at heq; cases heq
  · cases t0 : c2 (n - 2) 0 2 0 <;> cases t1 : c2 0 (n - 2) 2 0
    · exact ⟨c2, hcf2, hinv2, hb0, hb2, hfp0, hfp1, leBool_true_right s1, fun _ => leBool_false_left t0⟩
    · exact ⟨c2, hcf2, hinv2, hb0, hb2, hfp0, hfp1, leBool_true_right s1, fun _ => leBool_true_right t1⟩
    · exact ⟨swap01 c2, h_s01_cf c2 hcf2, h_s01_inv c2 hinv2, hs01_b0, hb2, hfp0, hfp1,
             leBool_true_right s0, fun _ => leBool_false_left t1⟩
    · exact ⟨c2, hcf2, hinv2, hb0, hb2, hfp0, hfp1, leBool_true_right s1, fun _ => leBool_true_right t1⟩


-- ============================================================================
-- Section 5: Pure-Kernel `T_2^(4)` Odd-Balanced-Corner Parity Theorem (`{1, 3, 5}`)
-- ============================================================================

/-- Boolean indicator that a 4-point corner `(a, b, c, d)` is balanced (`2-vs-2`, i.e., 2 True and 2 False). -/
def isBalanced4 (a b c d : Bool) : Bool :=
  let s := (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0)
  s == 2

/-- Boolean indicator that a 4-point corner `(a, b, c, d)` is monochromatic (`4-vs-0`). -/
def isMono4 (a b c d : Bool) : Bool :=
  (a == b) && (b == c) && (c == d)

private def checkT2OddParity : Bool :=
  bothBool fun v2000 =>
  bothBool fun v0200 =>
  bothBool fun v0020 =>
  bothBool fun v0002 =>
    isMono4 v2000 v0200 v0020 v0002 ||
    (bothBool fun v1100 =>
     bothBool fun v1010 =>
     bothBool fun v1001 =>
       isMono4 v2000 v1100 v1010 v1001 ||
       (bothBool fun v0110 =>
        bothBool fun v0101 =>
          isMono4 v1100 v0200 v0110 v0101 ||
          (bothBool fun v0011 =>
            isMono4 v1010 v0110 v0020 v0011 ||
            (isMono4 v1001 v0101 v0011 v0002 ||
            (let bc :=
              (if isBalanced4 v2000 v1100 v1010 v1001 then 1 else 0) +
              (if isBalanced4 v1100 v0200 v0110 v0101 then 1 else 0) +
              (if isBalanced4 v1010 v0110 v0020 v0011 then 1 else 0) +
              (if isBalanced4 v1001 v0101 v0011 v0002 then 1 else 0) +
              (if isBalanced4 v2000 v0200 v0020 v0002 then 1 else 0)
             (bc == 1) || (bc == 3) || (bc == 5))))))

private theorem checkT2OddParity_true : checkT2OddParity = true := rfl

private theorem isMono4_eq_true {a b c d : Bool} (h : isMono4 a b c d = true) :
    a = b ∧ b = c ∧ c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [isMono4] at h ⊢

/-- **THEOREM 6 (`t2_balanced_corners_odd_parity`):**
    In EVERY corner-free 2-colouring `c` of ANY embedded `T_2^(4)` star (base `(u0, u1, u2, u3)`,
    scale `d ≥ 1` inside `T_n^(4)` with `u0 + u1 + u2 + u3 + 2 * d = n`), the count of balanced
    (`2-vs-2`) corners among its 5 corners ALWAYS lies in `{1, 3, 5}` (odd and `≥ 1`).
    Consequently, whenever any `T_2^(4)` star violates `sum ≤ 1`, its balanced count is `≥ 3` (`+2` surplus!). -/
theorem t2_balanced_corners_odd_parity (n u0 u1 u2 u3 d : Nat)
    (hd : 1 ≤ d) (hsum : u0 + u1 + u2 + u3 + 2 * d = n)
    (c : Nat → Nat → Nat → Nat → Bool) (hcf : CornerFree4 n c) :
    let e1 := if isBalanced4 (c (u0 + 2*d) u1 u2 u3) (c (u0 + d) (u1 + d) u2 u3)
                             (c (u0 + d) u1 (u2 + d) u3) (c (u0 + d) u1 u2 (u3 + d)) then 1 else 0
    let e2 := if isBalanced4 (c (u0 + d) (u1 + d) u2 u3) (c u0 (u1 + 2*d) u2 u3)
                             (c u0 (u1 + d) (u2 + d) u3) (c u0 (u1 + d) u2 (u3 + d)) then 1 else 0
    let e3 := if isBalanced4 (c (u0 + d) u1 (u2 + d) u3) (c u0 (u1 + d) (u2 + d) u3)
                             (c u0 u1 (u2 + 2*d) u3) (c u0 u1 (u2 + d) (u3 + d)) then 1 else 0
    let e4 := if isBalanced4 (c (u0 + d) u1 u2 (u3 + d)) (c u0 (u1 + d) u2 (u3 + d))
                             (c u0 u1 (u2 + d) (u3 + d)) (c u0 u1 u2 (u3 + 2*d)) then 1 else 0
    let e5 := if isBalanced4 (c (u0 + 2*d) u1 u2 u3) (c u0 (u1 + 2*d) u2 u3)
                             (c u0 u1 (u2 + 2*d) u3) (c u0 u1 u2 (u3 + 2*d)) then 1 else 0
    e1 + e2 + e3 + e4 + e5 = 1 ∨ e1 + e2 + e3 + e4 + e5 = 3 ∨ e1 + e2 + e3 + e4 + e5 = 5 := by
  intro e1 e2 e3 e4 e5
  have h0 := bothBool_elim (bothBool_elim (bothBool_elim (bothBool_elim checkT2OddParity_true
    (c (u0 + 2*d) u1 u2 u3)) (c u0 (u1 + 2*d) u2 u3)) (c u0 u1 (u2 + 2*d) u3)) (c u0 u1 u2 (u3 + 2*d))
  rcases or_elim_bool h0 with hm5 | h1
  · exfalso; exact hcf u0 u1 u2 u3 (2*d) (by omega) (by omega) (isMono4_eq_true hm5)
  have h2 := bothBool_elim (bothBool_elim (bothBool_elim h1
    (c (u0 + d) (u1 + d) u2 u3)) (c (u0 + d) u1 (u2 + d) u3)) (c (u0 + d) u1 u2 (u3 + d))
  rcases or_elim_bool h2 with hm1 | h3
  · exfalso
    have hrew : u0 + d + d = u0 + 2 * d := by omega
    have hm1' := isMono4_eq_true hm1
    rw [← hrew] at hm1'
    exact hcf (u0 + d) u1 u2 u3 d hd (by omega) hm1'
  have h4 := bothBool_elim (bothBool_elim h3
    (c u0 (u1 + d) (u2 + d) u3)) (c u0 (u1 + d) u2 (u3 + d))
  rcases or_elim_bool h4 with hm2 | h5
  · exfalso
    have hrew : u1 + d + d = u1 + 2 * d := by omega
    have hm2' := isMono4_eq_true hm2
    rw [← hrew] at hm2'
    exact hcf u0 (u1 + d) u2 u3 d hd (by omega) hm2'
  have h6 := bothBool_elim h5 (c u0 u1 (u2 + d) (u3 + d))
  rcases or_elim_bool h6 with hm3 | h7
  · exfalso
    have hrew : u2 + d + d = u2 + 2 * d := by omega
    have hm3' := isMono4_eq_true hm3
    rw [← hrew] at hm3'
    exact hcf u0 u1 (u2 + d) u3 d hd (by omega) hm3'
  rcases or_elim_bool h7 with hm4 | h8
  · exfalso
    have hrew : u3 + d + d = u3 + 2 * d := by omega
    have hm4' := isMono4_eq_true hm4
    rw [← hrew] at hm4'
    exact hcf u0 u1 u2 (u3 + d) d hd (by omega) hm4'
  change (((e1 + e2 + e3 + e4 + e5 == 1) || (e1 + e2 + e3 + e4 + e5 == 3)) || (e1 + e2 + e3 + e4 + e5 == 5)) = true at h8
  rcases or_elim_bool h8 with h13 | h5_eq
  · rcases or_elim_bool h13 with h1_eq | h3_eq
    · left; exact Nat.eq_of_beq_eq_true h1_eq
    · right; left; exact Nat.eq_of_beq_eq_true h3_eq
  · right; right; exact Nat.eq_of_beq_eq_true h5_eq


-- ============================================================================
-- Section 6: Universal `(1, p)` 8-Corner `F_2`-Cohomology Theorem & `K + 2` Surplus Theorem
-- ============================================================================

private def b2n (b : Bool) : Nat := if b then 1 else 0

private theorem isMono4_false_of_not_eq {a b c d : Bool}
    (h : ¬ (a = b ∧ b = c ∧ c = d)) : isMono4 a b c d = false := by
  cases hm : isMono4 a b c d
  · rfl
  · exfalso; exact h (isMono4_eq_true hm)

private theorem isBalanced4_eq_not_xor4 (a b c d : Bool) (hnm : isMono4 a b c d = false) :
    isBalanced4 a b c d = !(xor (xor a b) (xor c d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> (first | rfl | contradiction)

private theorem grid4x4_row_col_xor_cancel
    (v00 v01 v02 v03 v10 v11 v12 v13 v20 v21 v22 v23 v30 v31 v32 v33 : Bool) :
    let r0 := !(xor (xor v00 v01) (xor v02 v03))
    let r1 := !(xor (xor v10 v11) (xor v12 v13))
    let r2 := !(xor (xor v20 v21) (xor v22 v23))
    let r3 := !(xor (xor v30 v31) (xor v32 v33))
    let c0 := !(xor (xor v00 v10) (xor v20 v30))
    let c1 := !(xor (xor v01 v11) (xor v21 v31))
    let c2 := !(xor (xor v02 v12) (xor v22 v32))
    let c3 := !(xor (xor v03 v13) (xor v23 v33))
    xor (xor (xor r0 r1) (xor r2 r3)) (xor (xor c0 c1) (xor c2 c3)) = false := by
  -- Cancel via associativity/commutativity of `Bool.xor` (`!` pairs cancel: `(!x) ^^ (!y) = x ^^ y`)!
  have hnot : ∀ x y : Bool, xor (!x) (!y) = xor x y := by intros x y; cases x <;> cases y <;> rfl
  have hcomm : ∀ x y : Bool, xor x y = xor y x := by intros x y; cases x <;> cases y <;> rfl
  have hassoc : ∀ x y z : Bool, xor (xor x y) z = xor x (xor y z) := by
    intros x y z; cases x <;> cases y <;> cases z <;> rfl
  have hself : ∀ x : Bool, xor x x = false := by intro x; cases x <;> rfl
  have hfalse : ∀ x : Bool, xor false x = x := by intro x; cases x <;> rfl
  dsimp only
  simp only [hnot]
  -- Prove row-xor == col-xor by normalizing 4-by-4 inner transpositions `(v01, v10)`, `(v02, v20)`, etc.
  have hswap_mid : ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
    intros a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
  rw [hswap_mid (xor v00 v01) (xor v02 v03) (xor v10 v11) (xor v12 v13)]
  rw [hswap_mid (xor v20 v21) (xor v22 v23) (xor v30 v31) (xor v32 v33)]
  rw [hswap_mid v00 v01 v10 v11, hswap_mid v02 v03 v12 v13]
  rw [hswap_mid v20 v21 v30 v31, hswap_mid v22 v23 v32 v33]
  rw [hswap_mid (xor (xor v00 v10) (xor v01 v11)) (xor (xor v02 v12) (xor v03 v13))
                (xor (xor v20 v30) (xor v21 v31)) (xor (xor v22 v32) (xor v23 v33))]
  rw [hswap_mid (xor v00 v10) (xor v01 v11) (xor v20 v30) (xor v21 v31)]
  rw [hswap_mid (xor v02 v12) (xor v03 v13) (xor v22 v32) (xor v23 v33)]
  exact hself _

private theorem even_sum8_of_xor_false (b1 b2 b3 b4 b5 b6 b7 b8 : Bool)
    (hx : xor (xor (xor b1 b2) (xor b3 b4)) (xor (xor b5 b6) (xor b7 b8)) = false) :
    (b2n b1 + b2n b2 + b2n b3 + b2n b4 + b2n b5 + b2n b6 + b2n b7 + b2n b8) % 2 = 0 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    cases b5 <;> cases b6 <;> cases b7 <;> cases b8 <;> (first | rfl | contradiction)

/-- **THEOREM 7 (`b1p_eight_corner_even_parity`):**
    Universal `(1, p)` 8-Corner `F_2`-Cohomology Law on `T_n^(4)`:
    For EVERY `n, u0, u1, u2, u3`, scale `d ≥ 1`, and ratio `p ≥ 1` with
    `u0 + u1 + u2 + u3 + (p + 1) * d = n`, in EVERY corner-free 2-colouring `c` of `T_n^(4)`,
    the total number of balanced (`2-vs-2`) corners across the 4 scale-`d` tip corners
    `(u + p*d*e_i, d)` and the 4 scale-`(p*d)` sub-apex corners `(u + d*e_i, p*d)` is ALWAYS EVEN! -/
theorem b1p_eight_corner_even_parity (n u0 u1 u2 u3 d p : Nat)
    (hd : 1 ≤ d) (hp : 1 ≤ p) (hsum : u0 + u1 + u2 + u3 + (p + 1) * d = n)
    (c : Nat → Nat → Nat → Nat → Bool) (hcf : CornerFree4 n c) :
    let pd := p * d
    let r0 := isBalanced4 (c (u0 + pd + d) u1 u2 u3) (c (u0 + pd) (u1 + d) u2 u3)
                          (c (u0 + pd) u1 (u2 + d) u3) (c (u0 + pd) u1 u2 (u3 + d))
    let r1 := isBalanced4 (c (u0 + d) (u1 + pd) u2 u3) (c u0 (u1 + pd + d) u2 u3)
                          (c u0 (u1 + pd) (u2 + d) u3) (c u0 (u1 + pd) u2 (u3 + d))
    let r2 := isBalanced4 (c (u0 + d) u1 (u2 + pd) u3) (c u0 (u1 + d) (u2 + pd) u3)
                          (c u0 u1 (u2 + pd + d) u3) (c u0 u1 (u2 + pd) (u3 + d))
    let r3 := isBalanced4 (c (u0 + d) u1 u2 (u3 + pd)) (c u0 (u1 + d) u2 (u3 + pd))
                          (c u0 u1 (u2 + d) (u3 + pd)) (c u0 u1 u2 (u3 + pd + d))
    let c0 := isBalanced4 (c (u0 + d + pd) u1 u2 u3) (c (u0 + d) (u1 + pd) u2 u3)
                          (c (u0 + d) u1 (u2 + pd) u3) (c (u0 + d) u1 u2 (u3 + pd))
    let c1 := isBalanced4 (c (u0 + pd) (u1 + d) u2 u3) (c u0 (u1 + d + pd) u2 u3)
                          (c u0 (u1 + d) (u2 + pd) u3) (c u0 (u1 + d) u2 (u3 + pd))
    let c2 := isBalanced4 (c (u0 + pd) u1 (u2 + d) u3) (c u0 (u1 + pd) (u2 + d) u3)
                          (c u0 u1 (u2 + d + pd) u3) (c u0 u1 (u2 + d) (u3 + pd))
    let c3 := isBalanced4 (c (u0 + pd) u1 u2 (u3 + d)) (c u0 (u1 + pd) u2 (u3 + d))
                          (c u0 u1 (u2 + pd) (u3 + d)) (c u0 u1 u2 (u3 + d + pd))
    (b2n r0 + b2n r1 + b2n r2 + b2n r3 + b2n c0 + b2n c1 + b2n c2 + b2n c3) % 2 = 0 := by
  intro pd r0 r1 r2 r3 c0 c1 c2 c3
  have hpd_pos : 1 ≤ pd := by
    have : 1 * 1 ≤ p * d := Nat.mul_le_mul hp hd
    omega
  have hsum_eq : pd + d = (p + 1) * d := by
    dsimp only [pd]
    rw [Nat.add_mul, Nat.one_mul]
  have h_comm0 : u0 + d + pd = u0 + pd + d := by omega
  have h_comm1 : u1 + d + pd = u1 + pd + d := by omega
  have h_comm2 : u2 + d + pd = u2 + pd + d := by omega
  have h_comm3 : u3 + d + pd = u3 + pd + d := by omega
  have hr0 := isBalanced4_eq_not_xor4 _ _ _ _ (isMono4_false_of_not_eq (hcf (u0 + pd) u1 u2 u3 d hd (by omega)))
  have hr1 := isBalanced4_eq_not_xor4 _ _ _ _ (isMono4_false_of_not_eq (hcf u0 (u1 + pd) u2 u3 d hd (by omega)))
  have hr2 := isBalanced4_eq_not_xor4 _ _ _ _ (isMono4_false_of_not_eq (hcf u0 u1 (u2 + pd) u3 d hd (by omega)))
  have hr3 := isBalanced4_eq_not_xor4 _ _ _ _ (isMono4_false_of_not_eq (hcf u0 u1 u2 (u3 + pd) d hd (by omega)))
  have hc0 := isBalanced4_eq_not_xor4 _ _ _ _ (isMono4_false_of_not_eq (hcf (u0 + d) u1 u2 u3 pd hpd_pos (by omega)))
  have hc1 := isBalanced4_eq_not_xor4 _ _ _ _ (isMono4_false_of_not_eq (hcf u0 (u1 + d) u2 u3 pd hpd_pos (by omega)))
  have hc2 := isBalanced4_eq_not_xor4 _ _ _ _ (isMono4_false_of_not_eq (hcf u0 u1 (u2 + d) u3 pd hpd_pos (by omega)))
  have hc3 := isBalanced4_eq_not_xor4 _ _ _ _ (isMono4_false_of_not_eq (hcf u0 u1 u2 (u3 + d) pd hpd_pos (by omega)))
  apply even_sum8_of_xor_false
  dsimp only [r0, r1, r2, r3, c0, c1, c2, c3]
  rw [hr0, hr1, hr2, hr3, hc0, hc1, hc2, hc3]
  rw [h_comm0, h_comm1, h_comm2, h_comm3]
  exact grid4x4_row_col_xor_cancel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **THEOREM 8 (`odd_star_amo_unsat_k_plus_2_surplus`):**
    Algebraic `K + 2` Surplus Theorem: for ANY list `vals : List Nat` of `T_2^(4)` star balanced
    counts where every star satisfies the odd-parity law `v = 1 ∨ v = 3 ∨ v = 5` (Theorem 6)
    and NOT ALL stars satisfy `v ≤ 1` (`¬ vals.all (· ≤ 1)`), the total sum of balanced corners
    across the `K = vals.length` stars is AT LEAST `K + 2`! -/
theorem odd_star_amo_unsat_k_plus_2_surplus (vals : List Nat)
    (hOdd : ∀ v ∈ vals, v = 1 ∨ v = 3 ∨ v = 5)
    (hNotAll1 : ¬ (∀ v ∈ vals, v ≤ 1)) :
    vals.length + 2 ≤ vals.foldr (· + ·) 0 := by
  induction vals with
  | nil =>
    exfalso; apply hNotAll1; intro v hv; cases hv
  | cons hd tl ih =>
    have h_hd := hOdd hd (List.Mem.head _)
    have h_tl_odd : ∀ v ∈ tl, v = 1 ∨ v = 3 ∨ v = 5 :=
      fun v hv => hOdd v (List.Mem.tail _ hv)
    have h_tl_lb : ∀ l : List Nat, (∀ v ∈ l, v = 1 ∨ v = 3 ∨ v = 5) → l.length ≤ l.foldr (· + ·) 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ihx =>
        have hx := hl x (List.Mem.head _)
        have hxs := ihx (fun v hv => hl v (List.Mem.tail _ hv))
        simp only [List.length_cons, List.foldr_cons]
        rcases hx with rfl | rfl | rfl <;> omega
    simp only [List.length_cons, List.foldr_cons]
    rcases h_hd with rfl | rfl | rfl
    · have hNotTl : ¬ (∀ v ∈ tl, v ≤ 1) := by
        intro hAllTl; apply hNotAll1
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hmem
        · omega
        · exact hAllTl v hmem
      have h_ih := ih h_tl_odd hNotTl
      omega
    · have h_lb := h_tl_lb tl h_tl_odd
      omega
    · have h_lb := h_tl_lb tl h_tl_odd
      omega


-- ============================================================================
-- Section 7: Full 24-Clause Zero-Aux `V_4 × C_2` Normalizer Theorem (`full4x3`)
-- ============================================================================

private theorem g2_pair_chain4 {α : Type} (c g : α → Bool)
    (u0 w0 u1 w1 u2 w2 u3 w3 : α)
    (hg0 : g u0 = !(c w0) ∧ g w0 = !(c u0))
    (hg1 : g u1 = !(c w1) ∧ g w1 = !(c u1))
    (hg2 : g u2 = !(c w2) ∧ g w2 = !(c u2))
    (hg3 : g u3 = !(c w3) ∧ g w3 = !(c u3)) :
    ∃ f : α → Bool, (f = c ∨ f = g) ∧
      (f u0 = false ∨ f w0 = false) ∧
      ((f u0 = true ∨ f w0 = true) → (f u1 = false ∨ f w1 = false)) ∧
      (((f u0 = true ∨ f w0 = true) ∧ (f u1 = true ∨ f w1 = true)) → (f u2 = false ∨ f w2 = false)) ∧
      (((f u0 = true ∨ f w0 = true) ∧ (f u1 = true ∨ f w1 = true) ∧ (f u2 = true ∨ f w2 = true)) →
        (f u3 = false ∨ f w3 = false)) := by
  have step_ff : ∀ {x y : Bool}, x = false → y = false → ¬ (x = true ∨ y = true) := by
    intros x y hx hy hor; rcases hor with h | h <;> rw [hx, hy] at * <;> cases h
  cases p0 : c u0 <;> cases q0 : c w0
  · refine ⟨c, Or.inl rfl, Or.inl p0, ?_, ?_, ?_⟩
    · intro h0; exfalso; exact step_ff p0 q0 h0
    · intro ⟨h0, _⟩; exfalso; exact step_ff p0 q0 h0
    · intro ⟨h0, _, _⟩; exfalso; exact step_ff p0 q0 h0
  · have gu0 : g u0 = false := by rw [hg0.1, q0]; rfl
    cases p1 : c u1 <;> cases q1 : c w1
    · refine ⟨c, Or.inl rfl, Or.inl p0, fun _ => Or.inl p1, ?_, ?_⟩
      · intro ⟨_, h1⟩; exfalso; exact step_ff p1 q1 h1
      · intro ⟨_, h1, _⟩; exfalso; exact step_ff p1 q1 h1
    · have gu1 : g u1 = false := by rw [hg1.1, q1]; rfl
      cases p2 : c u2 <;> cases q2 : c w2
      · refine ⟨c, Or.inl rfl, Or.inl p0, fun _ => Or.inl p1, fun _ => Or.inl p2, ?_⟩
        intro ⟨_, _, h2⟩; exfalso; exact step_ff p2 q2 h2
      · have gu2 : g u2 = false := by rw [hg2.1, q2]; rfl
        cases p3 : c u3 <;> cases q3 : c w3
        · exact ⟨c, Or.inl rfl, Or.inl p0, fun _ => Or.inl p1, fun _ => Or.inl p2, fun _ => Or.inl p3⟩
        · exact ⟨c, Or.inl rfl, Or.inl p0, fun _ => Or.inl p1, fun _ => Or.inl p2, fun _ => Or.inl p3⟩
        · exact ⟨c, Or.inl rfl, Or.inl p0, fun _ => Or.inl p1, fun _ => Or.inl p2, fun _ => Or.inr q3⟩
        · exact ⟨g, Or.inr rfl, Or.inl gu0, fun _ => Or.inl gu1, fun _ => Or.inl gu2,
                 fun _ => Or.inl (by rw [hg3.1, q3]; rfl)⟩
      · have gw2 : g w2 = false := by rw [hg2.2, p2]; rfl
        cases p3 : c u3 <;> cases q3 : c w3
        · exact ⟨c, Or.inl rfl, Or.inl p0, fun _ => Or.inl p1, fun _ => Or.inr q2, fun _ => Or.inl p3⟩
        · exact ⟨c, Or.inl rfl, Or.inl p0, fun _ => Or.inl p1, fun _ => Or.inr q2, fun _ => Or.inl p3⟩
        · exact ⟨c, Or.inl rfl, Or.inl p0, fun _ => Or.inl p1, fun _ => Or.inr q2, fun _ => Or.inr q3⟩
        · exact ⟨g, Or.inr rfl, Or.inl gu0, fun _ => Or.inl gu1, fun _ => Or.inr gw2,
                 fun _ => Or.inl (by rw [hg3.1, q3]; rfl)⟩
      · refine ⟨g, Or.inr rfl, Or.inl gu0, fun _ => Or.inl gu1,
                fun _ => Or.inl (by rw [hg2.1, q2]; rfl), ?_⟩
        intro ⟨_, _, h2⟩; exfalso
        exact step_ff (by rw [hg2.1, q2]; rfl) (by rw [hg2.2, p2]; rfl) h2
    · have gw1 : g w1 = false := by rw [hg1.2, p1]; rfl
      cases p2 : c u2 <;> cases q2 : c w2
      · refine ⟨c, Or.inl rfl, Or.inl p0, fun _ => Or.inr q1, fun _ => Or.inl p2, ?_⟩
        intro ⟨_, _, h2⟩; exfalso; exact step_ff p2 q2 h2
      · have gu2 : g u2 = false := by rw [hg2.1, q2]; rfl
        cases p3 : c u3 <;> cases q3 : c w3
        · exact ⟨c, Or.inl rfl, Or.inl p0, fun _ => Or.inr q1, fun _ => Or.inl p2, fun _ => Or.inl p3⟩
        · exact ⟨c, Or.inl rfl, Or.inl p0, fun _ => Or.inr q1, fun _ => Or.inl p2, fun _ => Or.inl p3⟩
        · exact ⟨c, Or.inl rfl, Or.inl p0, fun _ => Or.inr q1, fun _ => Or.inl p2, fun _ => Or.inr q3⟩
        · exact ⟨g, Or.inr rfl, Or.inl gu0, fun _ => Or.inr gw1, fun _ => Or.inl gu2,
                 fun _ => Or.inl (by rw [hg3.1, q3]; rfl)⟩
      · have gw2 : g w2 = false := by rw [hg2.2, p2]; rfl
        cases p3 : c u3 <;> cases q3 : c w3
        · exact ⟨c, Or.inl rfl, Or.inl p0, fun _ => Or.inr q1, fun _ => Or.inr q2, fun _ => Or.inl p3⟩
        · exact ⟨c, Or.inl rfl, Or.inl p0, fun _ => Or.inr q1, fun _ => Or.inr q2, fun _ => Or.inl p3⟩
        · exact ⟨c, Or.inl rfl, Or.inl p0, fun _ => Or.inr q1, fun _ => Or.inr q2, fun _ => Or.inr q3⟩
        · exact ⟨g, Or.inr rfl, Or.inl gu0, fun _ => Or.inr gw1, fun _ => Or.inr gw2,
                 fun _ => Or.inl (by rw [hg3.1, q3]; rfl)⟩
      · refine ⟨g, Or.inr rfl, Or.inl gu0, fun _ => Or.inr gw1,
                fun _ => Or.inl (by rw [hg2.1, q2]; rfl), ?_⟩
        intro ⟨_, _, h2⟩; exfalso
        exact step_ff (by rw [hg2.1, q2]; rfl) (by rw [hg2.2, p2]; rfl) h2
    · refine ⟨g, Or.inr rfl, Or.inl gu0, fun _ => Or.inl (by rw [hg1.1, q1]; rfl), ?_, ?_⟩
      · intro ⟨_, h1⟩; exfalso; exact step_ff (by rw [hg1.1, q1]; rfl) (by rw [hg1.2, p1]; rfl) h1
      · intro ⟨_, h1, _⟩; exfalso; exact step_ff (by rw [hg1.1, q1]; rfl) (by rw [hg1.2, p1]; rfl) h1
  · have gw0 : g w0 = false := by rw [hg0.2, p0]; rfl
    cases p1 : c u1 <;> cases q1 : c w1
    · refine ⟨c, Or.inl rfl, Or.inr q0, fun _ => Or.inl p1, ?_, ?_⟩
      · intro ⟨_, h1⟩; exfalso; exact step_ff p1 q1 h1
      · intro ⟨_, h1, _⟩; exfalso; exact step_ff p1 q1 h1
    · have gu1 : g u1 = false := by rw [hg1.1, q1]; rfl
      cases p2 : c u2 <;> cases q2 : c w2
      · refine ⟨c, Or.inl rfl, Or.inr q0, fun _ => Or.inl p1, fun _ => Or.inl p2, ?_⟩
        intro ⟨_, _, h2⟩; exfalso; exact step_ff p2 q2 h2
      · have gu2 : g u2 = false := by rw [hg2.1, q2]; rfl
        cases p3 : c u3 <;> cases q3 : c w3
        · exact ⟨c, Or.inl rfl, Or.inr q0, fun _ => Or.inl p1, fun _ => Or.inl p2, fun _ => Or.inl p3⟩
        · exact ⟨c, Or.inl rfl, Or.inr q0, fun _ => Or.inl p1, fun _ => Or.inl p2, fun _ => Or.inl p3⟩
        · exact ⟨c, Or.inl rfl, Or.inr q0, fun _ => Or.inl p1, fun _ => Or.inl p2, fun _ => Or.inr q3⟩
        · exact ⟨g, Or.inr rfl, Or.inr gw0, fun _ => Or.inl gu1, fun _ => Or.inl gu2,
                 fun _ => Or.inl (by rw [hg3.1, q3]; rfl)⟩
      · have gw2 : g w2 = false := by rw [hg2.2, p2]; rfl
        cases p3 : c u3 <;> cases q3 : c w3
        · exact ⟨c, Or.inl rfl, Or.inr q0, fun _ => Or.inl p1, fun _ => Or.inr q2, fun _ => Or.inl p3⟩
        · exact ⟨c, Or.inl rfl, Or.inr q0, fun _ => Or.inl p1, fun _ => Or.inr q2, fun _ => Or.inl p3⟩
        · exact ⟨c, Or.inl rfl, Or.inr q0, fun _ => Or.inl p1, fun _ => Or.inr q2, fun _ => Or.inr q3⟩
        · exact ⟨g, Or.inr rfl, Or.inr gw0, fun _ => Or.inl gu1, fun _ => Or.inr gw2,
                 fun _ => Or.inl (by rw [hg3.1, q3]; rfl)⟩
      · refine ⟨g, Or.inr rfl, Or.inr gw0, fun _ => Or.inl gu1,
                fun _ => Or.inl (by rw [hg2.1, q2]; rfl), ?_⟩
        intro ⟨_, _, h2⟩; exfalso
        exact step_ff (by rw [hg2.1, q2]; rfl) (by rw [hg2.2, p2]; rfl) h2
    · have gw1 : g w1 = false := by rw [hg1.2, p1]; rfl
      cases p2 : c u2 <;> cases q2 : c w2
      · refine ⟨c, Or.inl rfl, Or.inr q0, fun _ => Or.inr q1, fun _ => Or.inl p2, ?_⟩
        intro ⟨_, _, h2⟩; exfalso; exact step_ff p2 q2 h2
      · have gu2 : g u2 = false := by rw [hg2.1, q2]; rfl
        cases p3 : c u3 <;> cases q3 : c w3
        · exact ⟨c, Or.inl rfl, Or.inr q0, fun _ => Or.inr q1, fun _ => Or.inl p2, fun _ => Or.inl p3⟩
        · exact ⟨c, Or.inl rfl, Or.inr q0, fun _ => Or.inr q1, fun _ => Or.inl p2, fun _ => Or.inl p3⟩
        · exact ⟨c, Or.inl rfl, Or.inr q0, fun _ => Or.inr q1, fun _ => Or.inl p2, fun _ => Or.inr q3⟩
        · exact ⟨g, Or.inr rfl, Or.inr gw0, fun _ => Or.inr gw1, fun _ => Or.inl gu2,
                 fun _ => Or.inl (by rw [hg3.1, q3]; rfl)⟩
      · have gw2 : g w2 = false := by rw [hg2.2, p2]; rfl
        cases p3 : c u3 <;> cases q3 : c w3
        · exact ⟨c, Or.inl rfl, Or.inr q0, fun _ => Or.inr q1, fun _ => Or.inr q2, fun _ => Or.inl p3⟩
        · exact ⟨c, Or.inl rfl, Or.inr q0, fun _ => Or.inr q1, fun _ => Or.inr q2, fun _ => Or.inl p3⟩
        · exact ⟨c, Or.inl rfl, Or.inr q0, fun _ => Or.inr q1, fun _ => Or.inr q2, fun _ => Or.inr q3⟩
        · exact ⟨g, Or.inr rfl, Or.inr gw0, fun _ => Or.inr gw1, fun _ => Or.inr gw2,
                 fun _ => Or.inl (by rw [hg3.1, q3]; rfl)⟩
      · refine ⟨g, Or.inr rfl, Or.inr gw0, fun _ => Or.inr gw1,
                fun _ => Or.inl (by rw [hg2.1, q2]; rfl), ?_⟩
        intro ⟨_, _, h2⟩; exfalso
        exact step_ff (by rw [hg2.1, q2]; rfl) (by rw [hg2.2, p2]; rfl) h2
    · refine ⟨g, Or.inr rfl, Or.inr gw0, fun _ => Or.inl (by rw [hg1.1, q1]; rfl), ?_, ?_⟩
      · intro ⟨_, h1⟩; exfalso; exact step_ff (by rw [hg1.1, q1]; rfl) (by rw [hg1.2, p1]; rfl) h1
      · intro ⟨_, h1, _⟩; exfalso; exact step_ff (by rw [hg1.1, q1]; rfl) (by rw [hg1.2, p1]; rfl) h1
  · refine ⟨g, Or.inr rfl, Or.inl (by rw [hg0.1, q0]; rfl), ?_, ?_, ?_⟩
    · intro h0; exfalso; exact step_ff (by rw [hg0.1, q0]; rfl) (by rw [hg0.2, p0]; rfl) h0
    · intro ⟨h0, _⟩; exfalso; exact step_ff (by rw [hg0.1, q0]; rfl) (by rw [hg0.2, p0]; rfl) h0
    · intro ⟨h0, _, _⟩; exfalso; exact step_ff (by rw [hg0.1, q0]; rfl) (by rw [hg0.2, p0]; rfl) h0

private theorem swap_pair_chain3 {α : Type} (c s : α → Bool)
    (l0 r0 l1 r1 l2 r2 : α)
    (hs0 : s l0 = c r0 ∧ s r0 = c l0)
    (hs1 : s l1 = c r1 ∧ s r1 = c l1)
    (hs2 : s l2 = c r2 ∧ s r2 = c l2) :
    ∃ f : α → Bool, (f = c ∨ f = s) ∧
      leBool (f l0) (f r0) ∧
      (f l0 = f r0 → leBool (f l1) (f r1)) ∧
      ((f l0 = f r0 ∧ f l1 = f r1) → leBool (f l2) (f r2)) := by
  have step_lt : ∀ (f : α → Bool) (x y : α), f x = false → f y = true → leBool (f x) (f y) ∧ (f x = f y → False) := by
    intros f x y hx hy
    refine ⟨leBool_false_left hx, ?_⟩
    intro heq; rw [hx, hy] at heq; cases heq
  cases a0 : c l0 <;> cases b0 : c r0
  · cases a1 : c l1 <;> cases b1 : c r1
    · cases a2 : c l2 <;> cases b2 : c r2
      · exact ⟨c, Or.inl rfl, leBool_false_left a0, fun _ => leBool_false_left a1, fun _ => leBool_false_left a2⟩
      · exact ⟨c, Or.inl rfl, leBool_false_left a0, fun _ => leBool_false_left a1, fun _ => leBool_true_right b2⟩
      · exact ⟨s, Or.inr rfl, leBool_false_left (by rw [hs0.1, b0]),
               fun _ => leBool_false_left (by rw [hs1.1, b1]),
               fun _ => leBool_false_left (by rw [hs2.1, b2])⟩
      · exact ⟨c, Or.inl rfl, leBool_false_left a0, fun _ => leBool_false_left a1, fun _ => leBool_true_right b2⟩
    · refine ⟨c, Or.inl rfl, leBool_false_left a0, fun _ => (step_lt c l1 r1 a1 b1).1, ?_⟩
      intro ⟨_, h1⟩; exfalso; exact (step_lt c l1 r1 a1 b1).2 h1
    · refine ⟨s, Or.inr rfl, leBool_false_left (by rw [hs0.1, b0]),
              fun _ => (step_lt s l1 r1 (by rw [hs1.1, b1]) (by rw [hs1.2, a1])).1, ?_⟩
      intro ⟨_, h1⟩; exfalso; exact (step_lt s l1 r1 (by rw [hs1.1, b1]) (by rw [hs1.2, a1])).2 h1
    · cases a2 : c l2 <;> cases b2 : c r2
      · exact ⟨c, Or.inl rfl, leBool_false_left a0, fun _ => leBool_true_right b1, fun _ => leBool_false_left a2⟩
      · exact ⟨c, Or.inl rfl, leBool_false_left a0, fun _ => leBool_true_right b1, fun _ => leBool_true_right b2⟩
      · exact ⟨s, Or.inr rfl, leBool_false_left (by rw [hs0.1, b0]),
               fun _ => leBool_true_right (by rw [hs1.2, a1]),
               fun _ => leBool_false_left (by rw [hs2.1, b2])⟩
      · exact ⟨c, Or.inl rfl, leBool_false_left a0, fun _ => leBool_true_right b1, fun _ => leBool_true_right b2⟩
  · refine ⟨c, Or.inl rfl, (step_lt c l0 r0 a0 b0).1, ?_, ?_⟩
    · intro h0; exfalso; exact (step_lt c l0 r0 a0 b0).2 h0
    · intro ⟨h0, _⟩; exfalso; exact (step_lt c l0 r0 a0 b0).2 h0
  · refine ⟨s, Or.inr rfl, (step_lt s l0 r0 (by rw [hs0.1, b0]) (by rw [hs0.2, a0])).1, ?_, ?_⟩
    · intro h0; exfalso; exact (step_lt s l0 r0 (by rw [hs0.1, b0]) (by rw [hs0.2, a0])).2 h0
    · intro ⟨h0, _⟩; exfalso; exact (step_lt s l0 r0 (by rw [hs0.1, b0]) (by rw [hs0.2, a0])).2 h0
  · cases a1 : c l1 <;> cases b1 : c r1
    · cases a2 : c l2 <;> cases b2 : c r2
      · exact ⟨c, Or.inl rfl, leBool_true_right b0, fun _ => leBool_false_left a1, fun _ => leBool_false_left a2⟩
      · exact ⟨c, Or.inl rfl, leBool_true_right b0, fun _ => leBool_false_left a1, fun _ => leBool_true_right b2⟩
      · exact ⟨s, Or.inr rfl, leBool_true_right (by rw [hs0.2, a0]),
               fun _ => leBool_false_left (by rw [hs1.1, b1]),
               fun _ => leBool_false_left (by rw [hs2.1, b2])⟩
      · exact ⟨c, Or.inl rfl, leBool_true_right b0, fun _ => leBool_false_left a1, fun _ => leBool_true_right b2⟩
    · refine ⟨c, Or.inl rfl, leBool_true_right b0, fun _ => (step_lt c l1 r1 a1 b1).1, ?_⟩
      intro ⟨_, h1⟩; exfalso; exact (step_lt c l1 r1 a1 b1).2 h1
    · refine ⟨s, Or.inr rfl, leBool_true_right (by rw [hs0.2, a0]),
              fun _ => (step_lt s l1 r1 (by rw [hs1.1, b1]) (by rw [hs1.2, a1])).1, ?_⟩
      intro ⟨_, h1⟩; exfalso; exact (step_lt s l1 r1 (by rw [hs1.1, b1]) (by rw [hs1.2, a1])).2 h1
    · cases a2 : c l2 <;> cases b2 : c r2
      · exact ⟨c, Or.inl rfl, leBool_true_right b0, fun _ => leBool_true_right b1, fun _ => leBool_false_left a2⟩
      · exact ⟨c, Or.inl rfl, leBool_true_right b0, fun _ => leBool_true_right b1, fun _ => leBool_true_right b2⟩
      · exact ⟨s, Or.inr rfl, leBool_true_right (by rw [hs0.2, a0]),
               fun _ => leBool_true_right (by rw [hs1.2, a1]),
               fun _ => leBool_false_left (by rw [hs2.1, b2])⟩
      · exact ⟨c, Or.inl rfl, leBool_true_right b0, fun _ => leBool_true_right b1, fun _ => leBool_true_right b2⟩

/-- **THEOREM 9 (`c2d_full4x3_zero_aux_symmetry_breaking`):**
    Complete 24-clause Zero-Auxiliary-Variable `V_4 × C_2` Normalizer Symmetry-Breaking Theorem
    for `C_2^diag`-invariant `T_{2h}^(4)` with `h ≥ 4` (specifically `n = 14, h = 7`, `t14_C2d_inv`
    in `--sb-mode full4x3`): every single one of the `2 + 15 + 7 = 24` zero-aux clauses preserves
    satisfiability over `344` primary orbit variables! -/
theorem c2d_full4x3_zero_aux_symmetry_breaking (h : Nat) (hh : 4 ≤ h)
    (c : Nat → Nat → Nat → Nat → Bool)
    (hcf : CornerFree4 (2 * h) c) (hinv : C2dInv c) :
    ∃ c' : Nat → Nat → Nat → Nat → Bool,
      CornerFree4 (2 * h) c' ∧ C2dInv c' ∧
      c' (2 * h) 0 0 0 = false ∧ c' 0 0 (2 * h) 0 = true ∧
      (c' h h 0 0 = false ∨ c' 0 0 h h = false) ∧
      ((c' h h 0 0 = true ∨ c' 0 0 h h = true) →
        (c' (h - 1) (h - 1) 1 1 = false ∨ c' 1 1 (h - 1) (h - 1) = false)) ∧
      (((c' h h 0 0 = true ∨ c' 0 0 h h = true) ∧
        (c' (h - 1) (h - 1) 1 1 = true ∨ c' 1 1 (h - 1) (h - 1) = true)) →
        (c' (h - 2) (h - 2) 2 2 = false ∨ c' 2 2 (h - 2) (h - 2) = false)) ∧
      (((c' h h 0 0 = true ∨ c' 0 0 h h = true) ∧
        (c' (h - 1) (h - 1) 1 1 = true ∨ c' 1 1 (h - 1) (h - 1) = true) ∧
        (c' (h - 2) (h - 2) 2 2 = true ∨ c' 2 2 (h - 2) (h - 2) = true)) →
        (c' (h - 3) (h - 3) 3 3 = false ∨ c' 3 3 (h - 3) (h - 3) = false)) ∧
      leBool (c' (2 * h - 1) 0 1 0) (c' 0 (2 * h - 1) 1 0) ∧
      (c' (2 * h - 1) 0 1 0 = c' 0 (2 * h - 1) 1 0 →
        leBool (c' (2 * h - 2) 0 2 0) (c' 0 (2 * h - 2) 2 0)) ∧
      ((c' (2 * h - 1) 0 1 0 = c' 0 (2 * h - 1) 1 0 ∧
        c' (2 * h - 2) 0 2 0 = c' 0 (2 * h - 2) 2 0) →
        leBool (c' (2 * h - 2) 1 1 0) (c' 1 (2 * h - 2) 1 0)) := by
  let n := 2 * h
  let tup (f : Nat → Nat → Nat → Nat → Bool) (p : Nat × Nat × Nat × Nat) : Bool :=
    f p.1 p.2.1 p.2.2.1 p.2.2.2
  have h_flip_cf : ∀ f, CornerFree4 n f → CornerFree4 n (flipCol f) := by
    intro f hf a0 a1 a2 a3 k hk hsum ⟨e1, e2, e3⟩
    apply hf a0 a1 a2 a3 k hk hsum
    have b_inj : ∀ u v : Bool, (!u) = (!v) → u = v := by
      intros u v hq; cases u <;> cases v <;> (first | rfl | contradiction)
    exact ⟨b_inj _ _ e1, b_inj _ _ e2, b_inj _ _ e3⟩
  have h_flip_inv : ∀ f, C2dInv f → C2dInv (flipCol f) := by
    intro f hI x0 x1 x2 x3; dsimp only [flipCol]; rw [hI x0 x1 x2 x3]
  have h_s01_cf : ∀ f, CornerFree4 n f → CornerFree4 n (swap01 f) := by
    intro f hf a0 a1 a2 a3 k hk hsum ⟨e1, e2, e3⟩
    dsimp only [swap01] at e1 e2 e3
    apply hf a1 a0 a2 a3 k hk (by omega)
    exact ⟨e1.symm, e1.trans e2, e3⟩
  have h_s01_inv : ∀ f, C2dInv f → C2dInv (swap01 f) := by
    intro f hI x0 x1 x2 x3; dsimp only [swap01]; exact (hI x0 x1 x3 x2).symm
  have h_g2_cf : ∀ f, CornerFree4 n f → CornerFree4 n (g2FlipPairs f) := by
    intro f hf a0 a1 a2 a3 k hk hsum ⟨e1, e2, e3⟩
    dsimp only [g2FlipPairs] at e1 e2 e3
    have b_inj : ∀ u v : Bool, (!u) = (!v) → u = v := by
      intros u v hq; cases u <;> cases v <;> (first | rfl | contradiction)
    have f1 := b_inj _ _ e1; have f2 := b_inj _ _ e2; have f3 := b_inj _ _ e3
    apply hf a2 a3 a0 a1 k hk (by omega)
    exact ⟨f3, (f1.trans (f2.trans f3)).symm, f1⟩
  have h_g2_inv : ∀ f, C2dInv f → C2dInv (g2FlipPairs f) := by
    intro f hI x0 x1 x2 x3; dsimp only [g2FlipPairs]; rw [hI x2 x3 x0 x1]

  have h_apex := hcf 0 0 0 0 n (by omega) (by omega)
  simp only [Nat.zero_add] at h_apex
  have h01_c : c 0 n 0 0 = c n 0 0 0 := hinv n 0 0 0
  have h23_c : c 0 0 0 n = c 0 0 n 0 := hinv 0 0 n 0
  obtain ⟨c1, hcf1, hinv1, ha0, ha2⟩ : ∃ c1, CornerFree4 n c1 ∧ C2dInv c1 ∧
      c1 n 0 0 0 = false ∧ c1 0 0 n 0 = true := by
    cases p0 : c n 0 0 0 <;> cases p2 : c 0 0 n 0
    · exfalso; exact h_apex ⟨h01_c.symm, by rw [h01_c, p0, p2], h23_c.symm⟩
    · exact ⟨c, hcf, hinv, p0, p2⟩
    · exact ⟨flipCol c, h_flip_cf c hcf, h_flip_inv c hinv,
             by dsimp only [flipCol]; rw [p0]; rfl, by dsimp only [flipCol]; rw [p2]; rfl⟩
    · exfalso; exact h_apex ⟨h01_c.symm, by rw [h01_c, p0, p2], h23_c.symm⟩

  obtain ⟨ft2, hchoice2, hfp0, hfp1, hfp2, hfp3⟩ := g2_pair_chain4 (tup c1) (tup (g2FlipPairs c1))
    (h, h, 0, 0) (0, 0, h, h)
    (h - 1, h - 1, 1, 1) (1, 1, h - 1, h - 1)
    (h - 2, h - 2, 2, 2) (2, 2, h - 2, h - 2)
    (h - 3, h - 3, 3, 3) (3, 3, h - 3, h - 3)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

  obtain ⟨c2, hcf2, hinv2, hb0, hb2, hc2_eq⟩ : ∃ c2, CornerFree4 n c2 ∧ C2dInv c2 ∧
      c2 n 0 0 0 = false ∧ c2 0 0 n 0 = true ∧ tup c2 = ft2 := by
    rcases hchoice2 with rfl | rfl
    · exact ⟨c1, hcf1, hinv1, ha0, ha2, rfl⟩
    · exact ⟨g2FlipPairs c1, h_g2_cf c1 hcf1, h_g2_inv c1 hinv1,
             by dsimp only [g2FlipPairs]; rw [ha2]; rfl,
             by dsimp only [g2FlipPairs]; rw [ha0]; rfl, rfl⟩
  rw [← hc2_eq] at hfp0 hfp1 hfp2 hfp3

  obtain ⟨ft3, hchoice3, hs0, hs1, hs2⟩ := swap_pair_chain3 (tup c2) (tup (swap01 c2))
    (n - 1, 0, 1, 0) (0, n - 1, 1, 0)
    (n - 2, 0, 2, 0) (0, n - 2, 2, 0)
    (n - 2, 1, 1, 0) (1, n - 2, 1, 0)
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

  rcases hchoice3 with rfl | rfl
  · exact ⟨c2, hcf2, hinv2, hb0, hb2, hfp0, hfp1, hfp2, hfp3, hs0, hs1, hs2⟩
  · have hs_b0 : (swap01 c2) n 0 0 0 = false := by dsimp only [swap01]; rw [hinv2 n 0 0 0]; exact hb0
    exact ⟨swap01 c2, h_s01_cf c2 hcf2, h_s01_inv c2 hinv2, hs_b0, hb2,
           hfp0, hfp1, hfp2, hfp3, hs0, hs1, hs2⟩


end HJBounds.HJ42ExactAttack
