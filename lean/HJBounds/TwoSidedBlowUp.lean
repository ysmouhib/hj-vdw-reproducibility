import HJBounds.NOFCommunication
import HJBounds.PottsAndNormalizer

/-!
# HJBounds.TwoSidedBlowUp

Pure-kernel Lean 4.35.0 formalization (ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`)
of:
1. **Two-Sided Asymmetric Simplex Quotient Projection (`pi3_maps_upCorner` & `pi3_maps_downCorner`)**
2. **Lagrangian Dual Pooled-TV Weak Duality Inequality (`lagrangian_dual_tv_bound`)**
-/

namespace HJBounds.TwoSidedBlowUp

open HJBounds.NOFCommunication
open HJBounds.PottsAndNormalizer

/-- Euclidean division uniqueness from `a = q * m + r` and `r < q`. -/
private theorem div_eq_of_mul_add_lt {a q m r : Nat}
    (hq : 0 < q) (hr : r < q) (h : a = q * m + r) :
    a / q = m := by
  have hdm := Nat.div_add_mod a q
  have hmod : a % q < q := Nat.mod_lt a hq
  rcases Nat.lt_trichotomy (a / q) m with hlt | heq | hgt
  · have hle : a / q + 1 ≤ m := hlt
    have hmul : q * (a / q + 1) ≤ q * m := Nat.mul_le_mul_left q hle
    have hsucc : q * (a / q + 1) = q * (a / q) + q := Nat.mul_succ q (a / q)
    omega
  · exact heq
  · have hle : m + 1 ≤ a / q := hgt
    have hmul : q * (m + 1) ≤ q * (a / q) := Nat.mul_le_mul_left q hle
    have hsucc : q * (m + 1) = q * m + q := Nat.mul_succ q m
    omega

/-- Adding a multiple `q * k` increments the quotient by `k`. -/
private theorem add_mul_div_self {x q k : Nat} (hq : 0 < q) :
    (x + q * k) / q = x / q + k := by
  apply div_eq_of_mul_add_lt hq (Nat.mod_lt x hq)
  have hdm := Nat.div_add_mod x q
  have hmul : q * (x / q + k) = q * (x / q) + q * k := Nat.mul_add q (x / q) k
  omega

/-- Subtracting a multiple `q * k` (when `q * k ≤ u`) decrements the quotient by `k`. -/
private theorem sub_mul_div_self {u q k : Nat} (hq : 0 < q) (hle : q * k ≤ u) :
    (u - q * k) / q = u / q - k := by
  have hup : (u - q * k + q * k) / q = (u - q * k) / q + k := add_mul_div_self hq
  rw [Nat.sub_add_cancel hle] at hup
  rw [hup, Nat.add_sub_cancel]

/-- Key simplex quotient inequality: `b + c ≤ n` implies `b / q + c / q ≤ n / q`. -/
theorem quotient_sum_le {b c n q : Nat} (hq : 0 < q) (hbc : b + c ≤ n) :
    b / q + c / q ≤ n / q := by
  apply Classical.byContradiction
  intro hnot
  have hgt : n / q + 1 ≤ b / q + c / q := by omega
  have hmul : q * (n / q + 1) ≤ q * (b / q + c / q) := Nat.mul_le_mul_left q hgt
  have hsucc : q * (n / q + 1) = q * (n / q) + q := Nat.mul_succ q (n / q)
  have hadd : q * (b / q + c / q) = q * (b / q) + q * (c / q) := Nat.mul_add q (b / q) (c / q)
  have hb := Nat.div_add_mod b q
  have hc := Nat.div_add_mod c q
  have hn := Nat.div_add_mod n q
  have hrm : n % q < q := Nat.mod_lt n hq
  omega

/-- Asymmetric quotient projection `pi_q : Simplex3 n → Simplex3 (n / q)`. -/
def pi3 (n q : Nat) (hq : 0 < q) (x : Simplex3 n) : Simplex3 (n / q) :=
  let hsum : x.b + x.c ≤ n := by have := x.sum_eq; omega
  have hle : x.b / q + x.c / q ≤ n / q := quotient_sum_le hq hsum
  ⟨n / q - (x.b / q + x.c / q), x.b / q, x.c / q, by omega⟩

/-- Helper lemma for `pi3_maps_upCorner`: `b / q + c / q + k1 ≤ n / q`. -/
private theorem up_qsum_le {n q k1 b c : Nat} (hq : 0 < q) (hbc : b + c + q * k1 ≤ n) :
    b / q + c / q + k1 ≤ n / q := by
  have h1 : (b + q * k1) / q + c / q ≤ n / q := quotient_sum_le hq (by omega)
  rw [add_mul_div_self hq] at h1
  omega

/-- **Two-Sided Blow-Up Upward Projection Theorem**:
    `pi3` sends EVERY scale-`(q * k1)` upward corner on `Simplex3 n`
    to an exact scale-`k1` upward corner on `Simplex3 (n / q)`. -/
theorem pi3_maps_upCorner (n q k1 a b c : Nat) (hq : 0 < q)
    (hsum : a + b + c + q * k1 = n) :
    let u'a := n / q - k1 - (b / q + c / q)
    let u'b := b / q
    let u'c := c / q
    u'a + u'b + u'c + k1 = n / q ∧
    pi3 n q hq ⟨a + q * k1, b, c, by omega⟩ =
      ⟨u'a + k1, u'b, u'c, by have := up_qsum_le hq (n := n) (b := b) (c := c) (k1 := k1) (by omega); omega⟩ ∧
    pi3 n q hq ⟨a, b + q * k1, c, by omega⟩ =
      ⟨u'a, u'b + k1, u'c, by have := up_qsum_le hq (n := n) (b := b) (c := c) (k1 := k1) (by omega); omega⟩ ∧
    pi3 n q hq ⟨a, b, c + q * k1, by omega⟩ =
      ⟨u'a, u'b, u'c + k1, by have := up_qsum_le hq (n := n) (b := b) (c := c) (k1 := k1) (by omega); omega⟩ := by
  have hqsum : b / q + c / q + k1 ≤ n / q := up_qsum_le hq (by omega)
  refine ⟨by omega, ?_, ?_, ?_⟩
  · unfold pi3
    dsimp only
    congr 1
    omega
  · unfold pi3
    dsimp only
    simp only [add_mul_div_self hq]
    congr 1
    omega
  · unfold pi3
    dsimp only
    simp only [add_mul_div_self hq]
    congr 1
    omega

/-- Helper lemma: `q * k1 ≤ u` implies `k1 ≤ u / q`. -/
private theorem le_div_of_mul_le {u q k1 : Nat} (hq : 0 < q) (hle : q * k1 ≤ u) :
    k1 ≤ u / q := by
  have h1 : (0 + q * k1) / q + 0 / q ≤ u / q := quotient_sum_le hq (by omega)
  rw [add_mul_div_self hq, Nat.zero_div] at h1
  omega

/-- **Two-Sided Blow-Up Downward Projection Theorem**:
    `pi3` sends EVERY scale-`(q * k1)` downward corner on `Simplex3 n`
    to an exact scale-`k1` downward corner on `Simplex3 (n / q)`. -/
theorem pi3_maps_downCorner (n q k1 u0 u1 u2 : Nat) (hq : 0 < q)
    (h0 : q * k1 ≤ u0) (h1 : q * k1 ≤ u1) (h2 : q * k1 ≤ u2)
    (hsum : u0 + u1 + u2 = n + q * k1) :
    let u'1 := u1 / q
    let u'2 := u2 / q
    let u'0 := n / q + k1 - (u'1 + u'2)
    k1 ≤ u'0 ∧ k1 ≤ u'1 ∧ k1 ≤ u'2 ∧ u'0 + u'1 + u'2 = n / q + k1 ∧
    pi3 n q hq ⟨u0 - q * k1, u1, u2, by omega⟩ =
      ⟨u'0 - k1, u'1, u'2, by have := quotient_sum_le hq (b := u1) (c := u2) (n := n) (by omega); omega⟩ ∧
    pi3 n q hq ⟨u0, u1 - q * k1, u2, by omega⟩ =
      ⟨u'0, u'1 - k1, u'2, by
        have := quotient_sum_le hq (b := u1) (c := u2) (n := n) (by omega)
        have := le_div_of_mul_le hq h1
        omega⟩ ∧
    pi3 n q hq ⟨u0, u1, u2 - q * k1, by omega⟩ =
      ⟨u'0, u'1, u'2 - k1, by
        have := quotient_sum_le hq (b := u1) (c := u2) (n := n) (by omega)
        have := le_div_of_mul_le hq h2
        omega⟩ := by
  have hsub1 : (u1 - q * k1) / q = u1 / q - k1 := sub_mul_div_self hq h1
  have hsub2 : (u2 - q * k1) / q = u2 / q - k1 := sub_mul_div_self hq h2
  have hk1_u1 : k1 ≤ u1 / q := le_div_of_mul_le hq h1
  have hk1_u2 : k1 ≤ u2 / q := le_div_of_mul_le hq h2
  have hq_le : u1 / q + u2 / q ≤ n / q := quotient_sum_le hq (by omega)
  refine ⟨by omega, hk1_u1, hk1_u2, by omega, ?_, ?_, ?_⟩
  · unfold pi3
    dsimp only
    congr 1; omega
  · unfold pi3
    dsimp only
    simp only [hsub1]
    congr 1; omega
  · unfold pi3
    dsimp only
    simp only [hsub2]
    congr 1; omega

def posDiff (x : Int) : Int := if 0 ≤ x then x else 0

/-- **Lagrangian Dual Weak-Duality Bound (Integer / Rational Exact Form)**:
    For ANY dual multipliers `0 ≤ y i ≤ M` (`0 ≤ M`), the dual functional satisfies
    `∑_i y_i (p_i - μ_i) ≤ M * ∑_i max(0, p_i - μ_i)`. -/
theorem lagrangian_dual_tv_bound {N : Nat} (p mu y : Fin N → Int) (M : Int)
    (_hM : 0 ≤ M) (hy0 : ∀ i, 0 ≤ y i) (hyM : ∀ i, y i ≤ M) :
    finSum (fun i => y i * (p i - mu i)) ≤ M * finSum (fun i => posDiff (p i - mu i)) := by
  rw [← finSum_mul_left]
  apply finSum_le
  intro i
  unfold posDiff
  split
  · rename_i hpos
    have hmul : (p i - mu i) * y i ≤ (p i - mu i) * M :=
      Int.mul_le_mul_of_nonneg_left (hyM i) hpos
    rw [Int.mul_comm (p i - mu i) (y i), Int.mul_comm (p i - mu i) M] at hmul
    exact hmul
  · rename_i hneg_not
    have hneg : p i - mu i ≤ 0 := by omega
    have hyl : y i * (p i - mu i) ≤ y i * 0 :=
      Int.mul_le_mul_of_nonneg_left hneg (hy0 i)
    omega

end HJBounds.TwoSidedBlowUp
