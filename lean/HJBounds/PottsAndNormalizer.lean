/-!
# HJBounds.PottsAndNormalizer

Pure-kernel Lean 4.35.0 formalization (ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`) of:
1. **Exact Rational 120-Degree Potts Simplex Geometry & 2D Spectral Gram Bridge**:
   Under the integer norm form `dotP u v = u.x * v.x + 3 * u.y * v.y` on `Int^2`, the three
   Potts colour vectors `P0 = (2, 0)`, `P1 = (-1, 1)`, `P2 = (-1, -1)` satisfy `dotP(P_a, P_a) = 4`,
   `dotP(P_a, P_b) = -2` (`a ≠ b`), exact corner-sum dichotomy (`-6` on rainbow corners vs `0`
   on two-colour corners), and the 2D Cholesky Gram PSD inequality `0 ≤ ∑_{i,j} (L L^T)_{i,j} dotP(v_i, v_j)`.
2. **Normalizer `D_4` Symmetry-Breaking Soundness on `T_n^(4)`**:
   The reflection `tau02 : (a, b, c, d) ↦ (c, b, a, d)` normalizes `C_4 = ⟨rot4⟩` via
   `tau02 (rot4 x) = rot4Inv (tau02 x)`, fixes the canonical anchor `(0, 0, 0, n)`, preserves
   `C_4`-flip equivariance (`tau02_preserves_c4flip`), and preserves upward-corner-freeness
   (`tau02_preserves_upCornerFree4`), while `swap01` and `swap02_13` generate the normalizer of
   `C2d = ⟨(01)(23)⟩` preserving both `C2d_inv` and `C2d_flip`.
-/

namespace HJBounds.PottsAndNormalizer

-- =============================================================================
-- PART I: 120-DEGREE POTTS GEOMETRY & 2D SPECTRAL GRAM LOWER BOUND
-- =============================================================================

inductive Color3 : Type
  | col0 | col1 | col2
  deriving DecidableEq

structure PVec2 where
  x : Int
  y : Int
  deriving DecidableEq

def pottsVec : Color3 → PVec2
  | .col0 => ⟨2, 0⟩
  | .col1 => ⟨-1, 1⟩
  | .col2 => ⟨-1, -1⟩

def dotP (u v : PVec2) : Int := u.x * v.x + 3 * u.y * v.y

theorem pottsVec_norm4 (c : Color3) : dotP (pottsVec c) (pottsVec c) = 4 := by
  cases c <;> decide

theorem pottsVec_diff_neg2 {u v : Color3} (hne : u ≠ v) :
    dotP (pottsVec u) (pottsVec v) = -2 := by
  cases u <;> cases v <;> simp_all <;> decide

def cornerFree3 (a b c : Color3) : Prop :=
  ¬ (a = b ∧ b = c)

def isRainbow3 (a b c : Color3) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c

def pottsCornerSum (a b c : Color3) : Int :=
  let va := pottsVec a
  let vb := pottsVec b
  let vc := pottsVec c
  dotP va vb + dotP va vc + dotP vb vc

/-- **Potts Corner Dichotomy**: on EVERY corner-free 3-colouring corner,
    `pottsCornerSum = -6` if rainbow (`J = -1/2`) and `0` if two-coloured (`J = 0`). -/
theorem pottsCornerSum_dichotomy (a b c : Color3) (hf : cornerFree3 a b c) :
    (isRainbow3 a b c ∧ pottsCornerSum a b c = -6) ∨
    (¬ isRainbow3 a b c ∧ pottsCornerSum a b c = 0) := by
  unfold cornerFree3 at hf
  unfold isRainbow3 pottsCornerSum
  cases a <;> cases b <;> cases c <;> simp_all <;> decide

theorem pottsCornerSum_bounds (a b c : Color3) (hf : cornerFree3 a b c) :
    -6 ≤ pottsCornerSum a b c ∧ pottsCornerSum a b c ≤ 0 := by
  rcases pottsCornerSum_dichotomy a b c hf with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

def finSum {N : Nat} (f : Fin N → Int) : Int :=
  ((List.finRange N).map f).sum

theorem finSum_nonneg {N : Nat} (f : Fin N → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  unfold finSum
  suffices ∀ l : List (Fin N), (l.map f).sum ≥ 0 from this (List.finRange N)
  intro l
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have hh := h hd
    omega

theorem finSum_add {N : Nat} (f g : Fin N → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  unfold finSum
  suffices ∀ l : List (Fin N), (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum
    from this (List.finRange N)
  intro l
  induction l with
  | nil => rfl
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem finSum_mul_left {N : Nat} (c : Int) (f : Fin N → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  unfold finSum
  suffices ∀ l : List (Fin N), (l.map (fun i => c * f i)).sum = c * (l.map f).sum
    from this (List.finRange N)
  intro l
  induction l with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem finSum_congr {N : Nat} (f g : Fin N → Int) (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  have heq : f = g := funext h
  rw [heq]

theorem finSum_le {N : Nat} (f g : Fin N → Int) (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  have hnonneg : 0 ≤ finSum (fun i => g i - f i) := by
    apply finSum_nonneg
    intro i; have hi := h i; omega
  have hadd : finSum f + finSum (fun i => g i - f i) = finSum g := by
    rw [← finSum_add]
    apply finSum_congr
    intro i; omega
  omega

theorem finSum_mul_right {N : Nat} (c : Int) (f : Fin N → Int) :
    finSum f * c = finSum (fun i => f i * c) := by
  rw [Int.mul_comm, ← finSum_mul_left]
  apply finSum_congr; intro i
  exact Int.mul_comm c (f i)

theorem finSum_swap {N : Nat} (g : Fin N → Fin N → Int) :
    finSum (fun i => finSum (fun j => g i j)) =
    finSum (fun j => finSum (fun i => g i j)) := by
  unfold finSum
  suffices ∀ (xs ys : List (Fin N)),
      (xs.map (fun i => (ys.map (fun j => g i j)).sum)).sum =
      (ys.map (fun j => (xs.map (fun i => g i j)).sum)).sum
    from this (List.finRange N) (List.finRange N)
  intro xs ys
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction ys with
    | nil => rfl
    | cons _ tl ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; omega
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons b bs ihy =>
      simp only [List.map_cons, List.sum_cons]
      omega

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with ha | ha
  · exact Int.mul_nonneg ha ha
  · have hneg : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [← hneg]
    exact Int.mul_nonneg (by omega) (by omega)

/-- **Scalar Cholesky Gram Lower Bound**: `0 ≤ ∑_{i,j} (L L^T)_{i,j} y_i y_j`. -/
theorem psd_gram_nonneg {N : Nat} (L : Fin N → Fin N → Int) (y : Fin N → Int) :
    0 ≤ finSum (fun i => finSum (fun j =>
      (finSum (fun r => L i r * L j r)) * (y i * y j))) := by
  have h1 : finSum (fun i => finSum (fun j => (finSum (fun r => L i r * L j r)) * (y i * y j)))
      = finSum (fun r => (finSum (fun i => L i r * y i)) * (finSum (fun j => L j r * y j))) := by
    have hstep1 : finSum (fun i => finSum (fun j => (finSum (fun r => L i r * L j r)) * (y i * y j)))
        = finSum (fun i => finSum (fun j => finSum (fun r => (L i r * y i) * (L j r * y j)))) := by
      apply finSum_congr; intro i
      apply finSum_congr; intro j
      rw [finSum_mul_right]
      apply finSum_congr; intro r
      have hm1 : (L i r * L j r) * (y i * y j) = L i r * (L j r * (y i * y j)) :=
        Int.mul_assoc _ _ _
      have hm2 : L j r * (y i * y j) = y i * (L j r * y j) := by
        rw [← Int.mul_assoc (L j r) (y i) (y j), Int.mul_comm (L j r) (y i), Int.mul_assoc]
      rw [hm1, hm2, ← Int.mul_assoc (L i r) (y i) (L j r * y j)]
    rw [hstep1]
    have hswap1 : finSum (fun i => finSum (fun j => finSum (fun r => (L i r * y i) * (L j r * y j))))
        = finSum (fun i => finSum (fun r => finSum (fun j => (L i r * y i) * (L j r * y j)))) := by
      apply finSum_congr; intro i
      exact finSum_swap (fun j r => (L i r * y i) * (L j r * y j))
    rw [hswap1, finSum_swap (fun i r => finSum (fun j => (L i r * y i) * (L j r * y j)))]
    apply finSum_congr; intro r
    rw [finSum_mul_right]
    apply finSum_congr; intro i
    exact finSum_mul_left (L i r * y i) (fun j => L j r * y j)
  rw [h1]
  exact finSum_nonneg _ (fun r => int_sq_nonneg _)

/-- **2D Potts Spectral Gram Theorem (`potts_2d_psd_gram`)**:
    For ANY integer factor `L : Fin N → Fin N → Int` and ANY 2D Potts spin assignment
    `v : Fin N → PVec2`, `0 ≤ ∑_{i,j} (L L^T)_{i,j} dotP(v_i, v_j)`. -/
theorem potts_2d_psd_gram {N : Nat} (L : Fin N → Fin N → Int) (v : Fin N → PVec2) :
    0 ≤ finSum (fun i => finSum (fun j =>
      (finSum (fun r => L i r * L j r)) * dotP (v i) (v j))) := by
  have hx := psd_gram_nonneg L (fun i => (v i).x)
  have hy := psd_gram_nonneg L (fun i => (v i).y)
  have heq : finSum (fun i => finSum (fun j => (finSum (fun r => L i r * L j r)) * dotP (v i) (v j)))
      = finSum (fun i => finSum (fun j => (finSum (fun r => L i r * L j r)) * ((v i).x * (v j).x))) +
        3 * finSum (fun i => finSum (fun j => (finSum (fun r => L i r * L j r)) * ((v i).y * (v j).y))) := by
    rw [← finSum_mul_left, ← finSum_add]
    apply finSum_congr; intro i
    rw [← finSum_mul_left, ← finSum_add]
    apply finSum_congr; intro j
    unfold dotP
    rw [Int.mul_add]
    have h3 : 3 * ((finSum fun r => L i r * L j r) * ((v i).y * (v j).y))
        = (finSum fun r => L i r * L j r) * (3 * (v i).y * (v j).y) := by
      rw [Int.mul_left_comm 3 (finSum fun r => L i r * L j r) ((v i).y * (v j).y),
          Int.mul_assoc 3 ((v i).y) ((v j).y)]
    omega
  rw [heq]
  omega


-- =============================================================================
-- PART II: NORMALIZER D_4 SYMMETRY-BREAKING SOUNDNESS ON T_n^(4)
-- =============================================================================

structure Simplex4 (n : Nat) where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  sum_eq : a + b + c + d = n
  deriving DecidableEq

theorem simplex4_ext {n : Nat} {u v : Simplex4 n}
    (ha : u.a = v.a) (hb : u.b = v.b) (hc : u.c = v.c) (hd : u.d = v.d) : u = v := by
  cases u; cases v; simp_all

def rot4 {n : Nat} (x : Simplex4 n) : Simplex4 n :=
  ⟨x.b, x.c, x.d, x.a, by have := x.sum_eq; omega⟩

def rot4Inv {n : Nat} (x : Simplex4 n) : Simplex4 n :=
  ⟨x.d, x.a, x.b, x.c, by have := x.sum_eq; omega⟩

def tau02 {n : Nat} (x : Simplex4 n) : Simplex4 n :=
  ⟨x.c, x.b, x.a, x.d, by have := x.sum_eq; omega⟩

def swap01 {n : Nat} (x : Simplex4 n) : Simplex4 n :=
  ⟨x.b, x.a, x.c, x.d, by have := x.sum_eq; omega⟩

def swap01_23 {n : Nat} (x : Simplex4 n) : Simplex4 n :=
  ⟨x.b, x.a, x.d, x.c, by have := x.sum_eq; omega⟩

def swap02_13 {n : Nat} (x : Simplex4 n) : Simplex4 n :=
  ⟨x.c, x.d, x.a, x.b, by have := x.sum_eq; omega⟩

theorem rot4_inv_right {n : Nat} (x : Simplex4 n) : rot4 (rot4Inv x) = x := by
  cases x; rfl

theorem tau02_invol {n : Nat} (x : Simplex4 n) : tau02 (tau02 x) = x := by
  cases x; rfl

/-- **Dihedral `D_4` Conjugacy Relation**: `tau02 (rot4 x) = rot4Inv (tau02 x)`. -/
theorem d4_conjugacy {n : Nat} (x : Simplex4 n) :
    tau02 (rot4 x) = rot4Inv (tau02 x) := by
  cases x; rfl

private theorem bool_not_symm (a b : Bool) (h : a = Bool.not b) : b = Bool.not a := by
  cases a <;> cases b <;> cases h <;> rfl

theorem c4flip_implies_rot4Inv {n : Nat} (χ : Simplex4 n → Bool)
    (h : ∀ x : Simplex4 n, χ (rot4 x) = Bool.not (χ x)) :
    ∀ x : Simplex4 n, χ (rot4Inv x) = Bool.not (χ x) := by
  intro x
  have h1 := h (rot4Inv x)
  rw [rot4_inv_right x] at h1
  exact bool_not_symm (χ x) (χ (rot4Inv x)) h1

/-- **`tau02` Preserves `C_4`-Flip Equivariance & Anchor Colour**:
    Whenever `χ` is `C_4`-flip equivariant, `χ ∘ tau02` is also `C_4`-flip equivariant
    and takes the exact same colour on the symmetry-breaking anchor `(0, 0, 0, n)`. -/
theorem tau02_preserves_c4flip {n : Nat} (χ : Simplex4 n → Bool)
    (h : ∀ x : Simplex4 n, χ (rot4 x) = Bool.not (χ x)) :
    (∀ x : Simplex4 n, χ (tau02 (rot4 x)) = Bool.not (χ (tau02 x))) ∧
    (χ (tau02 ⟨0, 0, 0, n, by omega⟩) = χ ⟨0, 0, 0, n, by omega⟩) := by
  refine ⟨fun x => ?_, rfl⟩
  rw [d4_conjugacy x]
  exact c4flip_implies_rot4Inv χ h (tau02 x)

def upCornerFree4 (n : Nat) (χ : Simplex4 n → Bool) : Prop :=
  ∀ (k a b c d : Nat) (_ : 0 < k) (hsum : a + b + c + d + k = n),
    ¬ (χ ⟨a + k, b, c, d, by omega⟩ = χ ⟨a, b + k, c, d, by omega⟩ ∧
       χ ⟨a, b + k, c, d, by omega⟩ = χ ⟨a, b, c + k, d, by omega⟩ ∧
       χ ⟨a, b, c + k, d, by omega⟩ = χ ⟨a, b, c, d + k, by omega⟩)

/-- **`tau02` Preserves Upward-Corner-Freeness on `T_n^(4)`**:
    Completing the full `D_4` normalizer symmetry-breaking soundness theorem! -/
theorem tau02_preserves_upCornerFree4 {n : Nat} (χ : Simplex4 n → Bool)
    (hfree : upCornerFree4 n χ) :
    upCornerFree4 n (fun x => χ (tau02 x)) := by
  intro k a b c d hk hsum hmono
  apply hfree k c b a d hk (by omega)
  have e0 : tau02 (⟨a + k, b, c, d, by omega⟩ : Simplex4 n) = ⟨c, b, a + k, d, by omega⟩ := rfl
  have e1 : tau02 (⟨a, b + k, c, d, by omega⟩ : Simplex4 n) = ⟨c, b + k, a, d, by omega⟩ := rfl
  have e2 : tau02 (⟨a, b, c + k, d, by omega⟩ : Simplex4 n) = ⟨c + k, b, a, d, by omega⟩ := rfl
  have e3 : tau02 (⟨a, b, c, d + k, by omega⟩ : Simplex4 n) = ⟨c, b, a, d + k, by omega⟩ := rfl
  dsimp at hmono
  rw [e0, e1, e2, e3] at hmono
  rcases hmono with ⟨h01, h12, h23⟩
  exact ⟨h12.symm, h01.symm, (h01.trans h12).trans h23⟩

/-- **`C2d` Normalizer Soundness**: `swap01` and `swap02_13` commute with `swap01_23`
    and preserve both `C2d_flip` and `C2d_inv` equivariance. -/
theorem normalizer_preserves_c2d_flip {n : Nat} (χ : Simplex4 n → Bool)
    (h : ∀ x : Simplex4 n, χ (swap01_23 x) = Bool.not (χ x)) :
    (∀ x : Simplex4 n, χ (swap01 (swap01_23 x)) = Bool.not (χ (swap01 x))) ∧
    (∀ x : Simplex4 n, χ (swap02_13 (swap01_23 x)) = Bool.not (χ (swap02_13 x))) := by
  have c1 : ∀ x : Simplex4 n, swap01 (swap01_23 x) = swap01_23 (swap01 x) := by intro x; cases x; rfl
  have c2 : ∀ x : Simplex4 n, swap02_13 (swap01_23 x) = swap01_23 (swap02_13 x) := by intro x; cases x; rfl
  exact ⟨fun x => by rw [c1]; exact h (swap01 x), fun x => by rw [c2]; exact h (swap02_13 x)⟩

theorem normalizer_preserves_c2d_inv {n : Nat} (χ : Simplex4 n → Bool)
    (h : ∀ x : Simplex4 n, χ (swap01_23 x) = χ x) :
    (∀ x : Simplex4 n, χ (swap01 (swap01_23 x)) = χ (swap01 x)) ∧
    (∀ x : Simplex4 n, χ (swap02_13 (swap01_23 x)) = χ (swap02_13 x)) := by
  have c1 : ∀ x : Simplex4 n, swap01 (swap01_23 x) = swap01_23 (swap01 x) := by intro x; cases x; rfl
  have c2 : ∀ x : Simplex4 n, swap02_13 (swap01_23 x) = swap01_23 (swap02_13 x) := by intro x; cases x; rfl
  exact ⟨fun x => by rw [c1]; exact h (swap01 x), fun x => by rw [c2]; exact h (swap02_13 x)⟩

end HJBounds.PottsAndNormalizer
