import HJBounds.Basic

/-!
# HJBounds.SpectralBridge

Formal machine-checked proofs of the exact Cholesky + Gershgorin PSD spectral lower bound
used to certify `HJ(4, 2) ≤ n` without trusting floating-point LAPACK factorizations:

1. **Gershgorin Quadratic Form Bound (`gershgorin_quad_bound`)**:
   For ANY symmetric error matrix `E` with row `ℓ₁`-sums `≤ ε` and ANY vector `y : Fin N → Int`,
     `-(ε * ∑ y_i^2) ≤ ∑_{i, j} E_{i,j} y_i y_j ≤ ε * ∑ y_i^2`.
2. **Cholesky + Gershgorin PSD Theorem (`cholesky_gershgorin_psd`)**:
   If `E_{i,j} = (L L^T)_{i,j} - (Λ δ_{i,j} + H_{i,j})` is symmetric with all row `ℓ₁`-sums `≤ ε`,
   then for EVERY vector `y : Fin N → Int`:
     `0 ≤ (Λ + ε) * ∑ y_i^2 + ∑_{i, j} H_{i,j} y_i y_j`.
3. **Chain Monochromatic-Pair Spectral Bound (`chain_pair_lower_bound`)**:
   Substituting `y_i = s_i * x_i` with `x_i ∈ {-1, +1}` (`x_i^2 = 1`) and `W_{i,j} = H_{i,j} * s_i * s_j`
   (symmetric, zero diagonal) proves:
     `2 * (∑_{i,j} W_{i,j} * (1 + x_i * x_j) / 2) ≥ ∑_{i,j} W_{i,j} - (Λ + ε) * ∑ s_i^2`.
4. **Master Contradiction Bridge (`hj42_contradiction_bridge`)**:
   If a finite certificate yields `LHS_lower > RHS_upper` for a colouring assumption `¬ HasMonoLine 4 2 n c`,
   then `HasMonoLine 4 2 n c` holds (certifying `HJ(4, 2) ≤ n`).
-/

namespace HJBounds

/-- Sum of an `Int`-valued function over `Fin N`. -/
def finSum {N : Nat} (f : Fin N → Int) : Int :=
  ((List.finRange N).map f).sum

theorem list_sum_add {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem list_sum_sub {α : Type} (l : List α) (f g : α → Int) :
    (l.map (fun x => f x - g x)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem list_sum_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem list_sum_mul_right {α : Type} (l : List α) (c : Int) (f : α → Int) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]

theorem list_sum_nonneg {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h hd (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

theorem list_sum_le_sum {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h hd (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

private theorem list_map_zero_int {α : Type} (ys : List α) :
    (ys.map (fun _ => (0 : Int))).sum = 0 := by
  induction ys with
  | nil => rfl
  | cons _ tl ih => simp [ih]

theorem list_sum_swap {α β : Type} (xs : List α) (ys : List β) (g : α → β → Int) :
    (xs.map (fun a => (ys.map (fun b => g a b)).sum)).sum =
    (ys.map (fun b => (xs.map (fun a => g a b)).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (list_map_zero_int ys).symm
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons b bs ihy =>
      simp only [List.map_cons, List.sum_cons]
      omega

theorem finSum_add {N : Nat} (f g : Fin N → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g :=
  list_sum_add _ f g

theorem finSum_sub {N : Nat} (f g : Fin N → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g :=
  list_sum_sub _ f g

theorem finSum_mul_left {N : Nat} (c : Int) (f : Fin N → Int) :
    finSum (fun i => c * f i) = c * finSum f :=
  list_sum_mul_left _ c f

theorem finSum_nonneg {N : Nat} (f : Fin N → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f :=
  list_sum_nonneg _ f (fun i _ => h i)

theorem finSum_le {N : Nat} (f g : Fin N → Int) (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g :=
  list_sum_le_sum _ f g (fun i _ => h i)

theorem finSum_swap {M N : Nat} (g : Fin M → Fin N → Int) :
    finSum (fun i => finSum (fun j => g i j)) =
    finSum (fun j => finSum (fun i => g i j)) :=
  list_sum_swap _ _ g

/-- Elementary square nonnegativity over `Int`. -/
theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have hmul := Int.mul_nonneg h' h'
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    omega

/-- Elementary AM-GM inequality `2 * (a * b) ≤ a * a + b * b` and `-2 * (a * b) ≤ a * a + b * b`. -/
theorem two_mul_le_sq_add_sq (a b : Int) : 2 * (a * b) ≤ a * a + b * b := by
  have h := int_sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    calc (a - b) * (a - b)
        = a * a - a * b - (b * a - b * b) := by rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      _ = a * a - 2 * (a * b) + b * b := by
          have hc : b * a = a * b := Int.mul_comm b a
          omega
  omega

theorem neg_two_mul_le_sq_add_sq (a b : Int) : -(2 * (a * b)) ≤ a * a + b * b := by
  have h := int_sq_nonneg (a + b)
  have hexp : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    calc (a + b) * (a + b)
        = a * a + a * b + (b * a + b * b) := by rw [Int.add_mul, Int.mul_add, Int.mul_add]
      _ = a * a + 2 * (a * b) + b * b := by
          have hc : b * a = a * b := Int.mul_comm b a
          omega
  omega

/-- Key pointwise bound: `2 * (e * (u * v)) ≤ |e| * (u * u + v * v)` for all integers `e, u, v`. -/
theorem two_mul_entry_le_abs (e u v : Int) :
    2 * (e * (u * v)) ≤ (Int.natAbs e : Int) * (u * u + v * v) := by
  have hpos := two_mul_le_sq_add_sq u v
  have hneg := neg_two_mul_le_sq_add_sq u v
  rcases Int.le_total 0 e with he | he
  · have habs : (Int.natAbs e : Int) = e := Int.natAbs_of_nonneg he
    rw [habs]
    have hmul := Int.mul_le_mul_of_nonneg_left hpos he
    have hl : e * (2 * (u * v)) = 2 * (e * (u * v)) := by
      rw [← Int.mul_assoc, Int.mul_comm e 2, Int.mul_assoc]
    omega
  · have hne : 0 ≤ -e := by omega
    have habs : (Int.natAbs e : Int) = -e := by
      have h1 := Int.natAbs_of_nonneg hne
      rw [Int.natAbs_neg] at h1
      exact h1
    rw [habs]
    have hmul := Int.mul_le_mul_of_nonneg_left hneg hne
    have hl : (-e) * -(2 * (u * v)) = 2 * (e * (u * v)) := by
      grind
    omega

/-- **Gershgorin Quadratic Form Bound**:
    For any symmetric error matrix `E : Fin N → Fin N → Int` whose row `ℓ₁`-sums are all `≤ ε`,
    and any vector `y : Fin N → Int`,
      `∑_{i, j} E i j * (y i * y j) ≤ ε * ∑_i (y i * y i)`. -/
theorem gershgorin_quad_bound {N : Nat} (E : Fin N → Fin N → Int) (ε : Int)
    (hsym : ∀ i j, E i j = E j i)
    (hrow : ∀ i, finSum (fun j => (Int.natAbs (E i j) : Int)) ≤ ε)
    (y : Fin N → Int) :
    finSum (fun i => finSum (fun j => E i j * (y i * y j))) ≤
      ε * finSum (fun i => y i * y i) := by
  have h2 :
      2 * finSum (fun i => finSum (fun j => E i j * (y i * y j))) ≤
      2 * (ε * finSum (fun i => y i * y i)) := by
    have hl : 2 * finSum (fun i => finSum (fun j => E i j * (y i * y j))) =
        finSum (fun i => finSum (fun j => 2 * (E i j * (y i * y j)))) := by
      rw [← finSum_mul_left]
      congr 1; funext i
      rw [← finSum_mul_left]
    rw [hl]
    have hstep1 :
        finSum (fun i => finSum (fun j => 2 * (E i j * (y i * y j)))) ≤
        finSum (fun i => finSum (fun j => (Int.natAbs (E i j) : Int) * (y i * y i + y j * y j))) := by
      apply finSum_le; intro i
      apply finSum_le; intro j
      exact two_mul_entry_le_abs (E i j) (y i) (y j)
    have hsplit :
        finSum (fun i => finSum (fun j => (Int.natAbs (E i j) : Int) * (y i * y i + y j * y j))) =
        finSum (fun i => finSum (fun j => (Int.natAbs (E i j) : Int) * (y i * y i))) +
        finSum (fun i => finSum (fun j => (Int.natAbs (E i j) : Int) * (y j * y j))) := by
      rw [← finSum_add]
      congr 1; funext i
      rw [← finSum_add]
      congr 1; funext j
      rw [Int.mul_add]
    have hsym_sum :
        finSum (fun i => finSum (fun j => (Int.natAbs (E i j) : Int) * (y j * y j))) =
        finSum (fun i => finSum (fun j => (Int.natAbs (E i j) : Int) * (y i * y i))) := by
      rw [finSum_swap]
      congr 1; funext j; congr 1; funext i
      rw [hsym i j]
    have hrow_bound :
        finSum (fun i => finSum (fun j => (Int.natAbs (E i j) : Int) * (y i * y i))) ≤
        ε * finSum (fun i => y i * y i) := by
      rw [← finSum_mul_left]
      apply finSum_le; intro i
      have hfac : finSum (fun j => (Int.natAbs (E i j) : Int) * (y i * y i)) =
          finSum (fun j => (Int.natAbs (E i j) : Int)) * (y i * y i) :=
        list_sum_mul_right _ (y i * y i) _
      rw [hfac]
      exact Int.mul_le_mul_of_nonneg_right (hrow i) (int_sq_nonneg (y i))
    omega
  omega

/-- Quadratic form of a Gram matrix `L L^T` is a sum of squares, hence nonnegative! -/
theorem gram_quad_nonneg {N : Nat} (L : Fin N → Fin N → Int) (y : Fin N → Int) :
    0 ≤ finSum (fun i => finSum (fun j =>
          finSum (fun k => L i k * L j k) * (y i * y j))) := by
  have heq :
      finSum (fun i => finSum (fun j =>
        finSum (fun k => L i k * L j k) * (y i * y j))) =
      finSum (fun k => (finSum (fun i => L i k * y i)) * (finSum (fun j => L j k * y j))) := by
    have h1 :
        finSum (fun i => finSum (fun j =>
          finSum (fun k => L i k * L j k) * (y i * y j))) =
        finSum (fun i => finSum (fun j =>
          finSum (fun k => (L i k * y i) * (L j k * y j)))) := by
      congr 1; funext i; congr 1; funext j
      unfold finSum
      rw [← list_sum_mul_right]
      congr 1
      exact List.map_congr_left (fun k _ => by grind)
    rw [h1]
    -- Swap k to the outside
    have h2 :
        finSum (fun i => finSum (fun j => finSum (fun k => (L i k * y i) * (L j k * y j)))) =
        finSum (fun i => finSum (fun k => finSum (fun j => (L i k * y i) * (L j k * y j)))) := by
      congr 1; funext i
      exact finSum_swap _
    rw [h2, finSum_swap]
    congr 1; funext k
    have h3 :
        finSum (fun i => finSum (fun j => (L i k * y i) * (L j k * y j))) =
        finSum (fun i => (L i k * y i) * finSum (fun j => L j k * y j)) := by
      congr 1; funext i
      exact finSum_mul_left (L i k * y i) (fun j => L j k * y j)
    rw [h3]
    exact list_sum_mul_right _ (finSum (fun j => L j k * y j)) (fun i => L i k * y i)
  rw [heq]
  apply finSum_nonneg
  intro k
  exact int_sq_nonneg (finSum (fun i => L i k * y i))

/-- Kronecker delta `δ_{i,j}` over `Int`. -/
def deltaInt {N : Nat} (i j : Fin N) : Int :=
  if i = j then 1 else 0

private theorem finSum_delta_mul {N : Nat} (i : Fin N) (f : Fin N → Int) :
    finSum (fun j => deltaInt i j * f j) = f i := by
  unfold finSum deltaInt
  have hnd : (List.finRange N).Nodup := List.nodup_finRange N
  have hmem : i ∈ List.finRange N := List.mem_finRange i
  suffices ∀ (xs : List (Fin N)), xs.Nodup →
      (xs.map (fun j => (if i = j then (1 : Int) else 0) * f j)).sum =
      if i ∈ xs then f i else 0 by
    rw [this (List.finRange N) hnd, ite_eq_left hmem]
  intro xs hnd'
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd'
    simp only [List.map_cons, List.sum_cons, ih hnd'.2]
    by_cases h : i = hd
    · subst h
      simp [hnd'.1]
    · simp [h]

/-- **Main Cholesky + Gershgorin PSD Certification Theorem**:
    Given symmetric matrix `H`, approximate Cholesky factor `L`, shift `Λ`, and error bound `ε`
    such that the residual matrix `E i j := (L L^T)_{i,j} - (Λ δ_{i,j} + H_{i,j})` has every
    row `ℓ₁`-sum `≤ ε`, we have for EVERY vector `y : Fin N → Int`:
      `0 ≤ (Λ + ε) * ∑_i y_i^2 + ∑_{i, j} H_{i,j} y_i y_j`.
    This mathematically eliminates all trust in LAPACK's Cholesky factorization! -/
theorem cholesky_gershgorin_psd {N : Nat}
    (H L : Fin N → Fin N → Int) (Λ ε : Int)
    (hHsym : ∀ i j, H i j = H j i)
    (hrow : ∀ i, finSum (fun j =>
      (Int.natAbs (finSum (fun k => L i k * L j k) - (Λ * deltaInt i j + H i j)) : Int)) ≤ ε)
    (y : Fin N → Int) :
    0 ≤ (Λ + ε) * finSum (fun i => y i * y i) +
        finSum (fun i => finSum (fun j => H i j * (y i * y j))) := by
  let E : Fin N → Fin N → Int :=
    fun i j => finSum (fun k => L i k * L j k) - (Λ * deltaInt i j + H i j)
  have hEsym : ∀ i j, E i j = E j i := by
    intro i j
    unfold E
    have hg : finSum (fun k => L i k * L j k) = finSum (fun k => L j k * L i k) := by
      congr 1; funext k; exact Int.mul_comm _ _
    have hd : deltaInt i j = deltaInt j i := by
      unfold deltaInt; by_cases h : i = j <;> simp [h, eq_comm]
    rw [hg, hd, hHsym i j]
  have hgersh := gershgorin_quad_bound E ε hEsym hrow y
  have hgram := gram_quad_nonneg L y
  -- Algebraic identity: y^T (L L^T) y - y^T E y = Λ * ||y||^2 + y^T H y!
  have hident :
      finSum (fun i => finSum (fun j => finSum (fun k => L i k * L j k) * (y i * y j))) -
      finSum (fun i => finSum (fun j => E i j * (y i * y j))) =
      Λ * finSum (fun i => y i * y i) +
      finSum (fun i => finSum (fun j => H i j * (y i * y j))) := by
    rw [← finSum_sub]
    have hstep :
        finSum (fun i =>
          finSum (fun j => finSum (fun k => L i k * L j k) * (y i * y j)) -
          finSum (fun j => E i j * (y i * y j))) =
        finSum (fun i =>
          finSum (fun j => (Λ * deltaInt i j) * (y i * y j)) +
          finSum (fun j => H i j * (y i * y j))) := by
      congr 1; funext i
      rw [← finSum_sub, ← finSum_add]
      congr 1; funext j
      unfold E
      rw [← Int.sub_mul, ← Int.add_mul]
      congr 1
      omega
    rw [hstep, finSum_add]
    congr 1
    rw [← finSum_mul_left]
    congr 1; funext i
    have hdelta : finSum (fun j => (Λ * deltaInt i j) * (y i * y j)) =
        Λ * finSum (fun j => deltaInt i j * (y i * y j)) := by
      rw [← finSum_mul_left]
      congr 1; funext j
      exact Int.mul_assoc Λ (deltaInt i j) (y i * y j)
    rw [hdelta, finSum_delta_mul i (fun j => y i * y j)]
  have hmul_add : (Λ + ε) * finSum (fun i => y i * y i) =
      Λ * finSum (fun i => y i * y i) + ε * finSum (fun i => y i * y i) :=
    Int.add_mul Λ ε _
  omega

/-- **Chain Monochromatic-Pair Lower Bound**:
    For any sign colouring `x : Fin N → Int` with `x_i * x_i = 1` (`x_i ∈ {-1, +1}`),
    any positive scaling vector `s : Fin N → Int` (representing `√d_i`), and any off-diagonal
    weight matrix `W_{i,j} = H_{i,j} * (s_i * s_j)` satisfying the Cholesky+Gershgorin bound:
      `∑_{i, j} W_{i,j} * (1 + x_i * x_j) ≥ ∑_{i, j} W_{i,j} - (Λ + ε) * ∑_i s_i^2`. -/
theorem chain_pair_lower_bound {N : Nat}
    (H L : Fin N → Fin N → Int) (Λ ε : Int) (s x : Fin N → Int)
    (hHsym : ∀ i j, H i j = H j i)
    (hrow : ∀ i, finSum (fun j =>
      (Int.natAbs (finSum (fun k => L i k * L j k) - (Λ * deltaInt i j + H i j)) : Int)) ≤ ε)
    (hx : ∀ i, x i * x i = 1) :
    finSum (fun i => finSum (fun j => (H i j * (s i * s j)))) -
      (Λ + ε) * finSum (fun i => s i * s i) ≤
    finSum (fun i => finSum (fun j => (H i j * (s i * s j)) * (1 + x i * x j))) := by
  let y : Fin N → Int := fun i => s i * x i
  have hpsd := cholesky_gershgorin_psd H L Λ ε hHsym hrow y
  have hy_sq : finSum (fun i => y i * y i) = finSum (fun i => s i * s i) := by
    congr 1; funext i
    unfold y
    calc (s i * x i) * (s i * x i)
        = (s i * s i) * (x i * x i) := by grind
      _ = s i * s i := by rw [hx i, Int.mul_one]
  have hy_quad :
      finSum (fun i => finSum (fun j => H i j * (y i * y j))) =
      finSum (fun i => finSum (fun j => (H i j * (s i * s j)) * (x i * x j))) := by
    congr 1; funext i; congr 1; funext j
    unfold y
    grind
  have hsplit :
      finSum (fun i => finSum (fun j => (H i j * (s i * s j)) * (1 + x i * x j))) =
      finSum (fun i => finSum (fun j => H i j * (s i * s j))) +
      finSum (fun i => finSum (fun j => (H i j * (s i * s j)) * (x i * x j))) := by
    rw [← finSum_add]
    congr 1; funext i
    rw [← finSum_add]
    congr 1; funext j
    rw [Int.mul_add, Int.mul_one]
  rw [hy_sq, hy_quad] at hpsd
  rw [hsplit]
  omega

/-- **Master Contradiction Bridge for `HJ(4, 2) ≤ n`**:
    If every line-free 2-colouring `c` of `[4]^n` forces some weighted collinear-pair quantity `Q`
    to satisfy `LHS_lower ≤ Q` (via `[2]^m` Cholesky+Gershgorin chains) and `Q ≤ RHS_upper`
    (via generalized `(a1,a2,a3,a4)` Lavrov 15-line parity + SOS quartic Lemma 4.2 TV + slack `R`),
    and the certified margin satisfies `RHS_upper < LHS_lower`, then `HJ(4, 2) ≤ n` holds! -/
theorem hj42_contradiction_bridge {n : Nat}
    (Q : (Word 4 n → Fin 2) → Int) (LHS_lower RHS_upper : Int)
    (h_lower : ∀ c, ¬ HasMonoLine 4 2 n c → LHS_lower ≤ Q c)
    (h_upper : ∀ c, ¬ HasMonoLine 4 2 n c → Q c ≤ RHS_upper)
    (h_margin : RHS_upper < LHS_lower) :
    HJUpper 4 2 n := by
  intro c
  exact Classical.byContradiction fun hnf => by
    have hl := h_lower c hnf
    have hu := h_upper c hnf
    omega

end HJBounds
