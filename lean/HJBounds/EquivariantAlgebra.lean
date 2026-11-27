/-!
# HJBounds.EquivariantAlgebra

Formal algebraic proofs of the exact orbit-inconsistency obstructions in the `S_4`
equivariant atlas on the 3-simplex `T_n^(4)`:
  1. No transposition-flip colouring (`C2s_flip`, `V4p_flip1`, `V4p_flip2`) exists for ANY `n : Nat`.
  2. No double-transposition-flip colouring (`C2d_flip`, `V4_flip`) exists for ANY EVEN `n = 2k`
     (in particular `n = 14`).
-/

namespace HJBounds

/-- A point of the discrete 3-simplex `T_n^(4)`. -/
structure Simplex4 (n : Nat) where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  sum_eq : a + b + c + d = n

/-- Transposition `(0 1)` acting on `T_n^(4)`. -/
def swap01 {n : Nat} (x : Simplex4 n) : Simplex4 n :=
  ⟨x.b, x.a, x.c, x.d, by have := x.sum_eq; omega⟩

/-- Double transposition `(0 1)(2 3)` acting on `T_n^(4)`. -/
def swap01_23 {n : Nat} (x : Simplex4 n) : Simplex4 n :=
  ⟨x.b, x.a, x.d, x.c, by have := x.sum_eq; omega⟩

/-- No Boolean value equals its own negation. -/
private theorem bool_ne_not (b : Bool) : b ≠ !b := by
  cases b <;> decide

/-- **Theorem 1 (`C2s_flip`, `V4p_flip1`, `V4p_flip2` Algebraic Obstruction):**
    For EVERY `n : Nat`, there is NO 2-colouring `χ : Simplex4 n → Bool` that flips
    colour under the transposition `(0 1)` (i.e. `χ (swap01 x) = !χ x`). -/
theorem no_transposition_flip (n : Nat) :
    ¬ ∃ χ : Simplex4 n → Bool, ∀ x : Simplex4 n, χ (swap01 x) = !χ x := by
  rintro ⟨χ, hflip⟩
  let fp : Simplex4 n := ⟨0, 0, n, 0, by omega⟩
  have hfix : swap01 fp = fp := rfl
  have h := hflip fp
  rw [hfix] at h
  exact bool_ne_not (χ fp) h

/-- **Theorem 2 (`C2d_flip` and `V4_flip` Even-`n` Algebraic Obstruction):**
    For EVERY even `n = 2 * k`, there is NO 2-colouring `χ : Simplex4 (2 * k) → Bool`
    that flips colour under the double transposition `(0 1)(2 3)`.
    In particular, `C2d_flip` and `V4_flip` are algebraically impossible on `T_14^(4)`. -/
theorem no_double_transposition_flip_even (k : Nat) :
    ¬ ∃ χ : Simplex4 (2 * k) → Bool, ∀ x : Simplex4 (2 * k), χ (swap01_23 x) = !χ x := by
  rintro ⟨χ, hflip⟩
  let fp : Simplex4 (2 * k) := ⟨k, k, 0, 0, by omega⟩
  have hfix : swap01_23 fp = fp := rfl
  have h := hflip fp
  rw [hfix] at h
  exact bool_ne_not (χ fp) h

/-- Corollary specifically for `n = 14`. -/
theorem t14_no_C2d_flip :
    ¬ ∃ χ : Simplex4 14 → Bool, ∀ x : Simplex4 14, χ (swap01_23 x) = !χ x :=
  no_double_transposition_flip_even 7

end HJBounds
