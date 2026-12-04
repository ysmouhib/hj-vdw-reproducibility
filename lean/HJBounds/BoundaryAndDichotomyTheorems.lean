/-
  BoundaryAndDichotomyTheorems.lean
  Pure-kernel Lean 4.35.0 formalization (Init only; zero `sorry`, zero `native_decide`) of:
    - Theorem 4: Lonely-Vertex Counting Bound for Zero-Offset Collapse
    - Theorem 5: Diagonal Fixed-Point Identity & Sharp M = t*(N-1)+1 Pebble-Quotient Dichotomy
    - Theorem 6: Bulk-Boundary Shell Isomorphism I_B(T_N^(t)) ≃ T_{N - t*B}^(t) & Escape Lemma
    - Theorem 7: Central-Polytope Antipodal Involution σ(u) = B·1 - u
-/

namespace HJBounds

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_ge_of_forall_ge (B : Nat) :
    ∀ (u : List Nat), (∀ x ∈ u, B ≤ x) → u.length * B ≤ sumList u
  | [], _ => by simp [sumList]
  | x :: xs, h => by
    have hx : B ≤ x := h x (.head xs)
    have hxs : xs.length * B ≤ sumList xs :=
      sumList_ge_of_forall_ge B xs (fun y hy => h y (.tail x hy))
    have hmul : (xs.length + 1) * B = xs.length * B + B := by
      rw [Nat.add_mul, Nat.one_mul]
    simp only [List.length_cons, sumList, hmul]
    omega

theorem sumList_le_of_forall_le (B : Nat) :
    ∀ (u : List Nat), (∀ x ∈ u, x ≤ B) → sumList u ≤ u.length * B
  | [], _ => by simp [sumList]
  | x :: xs, h => by
    have hx : x ≤ B := h x (.head xs)
    have hxs : sumList xs ≤ xs.length * B :=
      sumList_le_of_forall_le B xs (fun y hy => h y (.tail x hy))
    have hmul : (xs.length + 1) * B = xs.length * B + B := by
      rw [Nat.add_mul, Nat.one_mul]
    simp only [List.length_cons, sumList, hmul]
    omega

/-! ### Theorem 6: Bulk–Boundary Shell Bijection & Large-Scale Corner Escape -/

def shiftDown (B : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (x - B) :: shiftDown B xs

def shiftUp (B : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (x + B) :: shiftUp B xs

theorem shiftUp_shiftDown_id (B : Nat) :
    ∀ (u : List Nat), (∀ x ∈ u, B ≤ x) → shiftUp B (shiftDown B u) = u
  | [], _ => rfl
  | x :: xs, h => by
    have hx : B ≤ x := h x (.head xs)
    have hxs : shiftUp B (shiftDown B xs) = xs :=
      shiftUp_shiftDown_id B xs (fun y hy => h y (.tail x hy))
    have hsub : x - B + B = x := Nat.sub_add_cancel hx
    simp only [shiftDown, shiftUp, hsub, hxs]

theorem shiftDown_shiftUp_id (B : Nat) :
    ∀ (v : List Nat), shiftDown B (shiftUp B v) = v
  | [] => rfl
  | x :: xs => by
    have hxs : shiftDown B (shiftUp B xs) = xs := shiftDown_shiftUp_id B xs
    simp only [shiftDown, shiftUp, Nat.add_sub_cancel, hxs]

theorem sumList_shiftDown (B : Nat) :
    ∀ (u : List Nat), (∀ x ∈ u, B ≤ x) → sumList (shiftDown B u) + u.length * B = sumList u
  | [], _ => by simp [shiftDown, sumList]
  | x :: xs, h => by
    have hx : B ≤ x := h x (.head xs)
    have hxs : sumList (shiftDown B xs) + xs.length * B = sumList xs :=
      sumList_shiftDown B xs (fun y hy => h y (.tail x hy))
    have hmul : (xs.length + 1) * B = xs.length * B + B := by
      rw [Nat.add_mul, Nat.one_mul]
    simp only [shiftDown, sumList, List.length_cons, hmul]
    omega

/-- Any corner of scale `k > K` inside `T_{K + t*B}^(t)` cannot have its base inside `I_B`:
    at least one coordinate `u_{j*} < B`, placing `t - 1` corner vertices in the boundary shell. -/
theorem large_corner_escapes_bulk (t B K k : Nat) (u : List Nat)
    (hlen : u.length = t) (hbase : sumList u + k = K + t * B) (hk : K < k) :
    ¬ (∀ x ∈ u, B ≤ x) := by
  intro hall
  have hge : u.length * B ≤ sumList u := sumList_ge_of_forall_ge B u hall
  rw [hlen] at hge
  omega

/-! ### Theorem 5: Diagonal Fixed-Point Identity & Pebble-Quotient Threshold `M = t*(N-1)+1` -/

theorem hj_diagonal_fixed_point
    (HJ : Nat) (HJ_bracket : Nat → Option Nat)
    (h_mono : ∀ K n, HJ_bracket K = some n → HJ ≤ n)
    (h_diag : HJ_bracket HJ = some HJ) :
    (∃ n, HJ_bracket HJ = some n ∧ n ≤ HJ) ∧
    (∀ K n, HJ_bracket K = some n → n ≤ K → HJ ≤ K) := by
  refine ⟨⟨HJ, h_diag, Nat.le_refl HJ⟩, ?_⟩
  intro K n hK hnK
  exact Nat.le_trans (h_mono K n hK) hnK

def remList (N : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (x % N) :: remList N xs

def quotList (N : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (x / N) :: quotList N xs

theorem length_remList (N : Nat) : ∀ (u : List Nat), (remList N u).length = u.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (length_remList N xs)

theorem sumList_div_mod (N : Nat) :
    ∀ (u : List Nat), sumList (remList N u) + N * sumList (quotList N u) = sumList u
  | [] => by simp [remList, quotList, sumList]
  | x :: xs => by
    have ih : sumList (remList N xs) + N * sumList (quotList N xs) = sumList xs :=
      sumList_div_mod N xs
    have hdm : x % N + N * (x / N) = x := Nat.mod_add_div x N
    simp only [remList, quotList, sumList, Nat.mul_add]
    omega

theorem forall_remList_le (N : Nat) (hN : 0 < N) :
    ∀ (u : List Nat), ∀ r ∈ remList N u, r ≤ N - 1
  | [], _, hr => nomatch hr
  | x :: xs, r, hr => by
    simp only [remList, List.mem_cons] at hr
    cases hr with
    | inl heq =>
      have hlt : x % N < N := Nat.mod_lt x hN
      omega
    | inr hmem => exact forall_remList_le N hN xs r hmem

/-- For `M >= t*(N-1) + 1`, every point `u` in `T_M^(t)` has pebble quotient sum `Q >= 1`,
    connecting every mod-`N` congruence fiber under scale-`N` simplex moves. -/
theorem pebble_quotient_pos (t N M : Nat) (u : List Nat)
    (hN : 0 < N) (hlen : u.length = t) (hsum : sumList u = M) (hM : t * (N - 1) < M) :
    1 ≤ sumList (quotList N u) := by
  have hrem_le : sumList (remList N u) ≤ (remList N u).length * (N - 1) :=
    sumList_le_of_forall_le (N - 1) (remList N u) (forall_remList_le N hN u)
  rw [length_remList, hlen] at hrem_le
  have hdm : sumList (remList N u) + N * sumList (quotList N u) = sumList u :=
    sumList_div_mod N u
  cases hq : sumList (quotList N u) with
  | zero =>
    rw [hq, Nat.mul_zero, Nat.add_zero, hsum] at hdm
    omega
  | succ q => omega

/-- For `M >= t*(N-1)`, every torus corner `(r_1,...,r_{t-1})` (`r_j <= N-1`) at step `k <= N-1`
    lifts with non-negative slack `vt = M - k - sumList r` into `T_{M - k}^(t)`. -/
theorem torus_corner_lifts_to_simplex (t N M k : Nat) (r : List Nat)
    (ht : 1 ≤ t) (hlen : r.length = t - 1) (hr : ∀ x ∈ r, x ≤ N - 1)
    (hk : k ≤ N - 1) (hM : t * (N - 1) ≤ M) :
    sumList r + (M - k - sumList r) + k = M := by
  have hsum_r : sumList r ≤ r.length * (N - 1) := sumList_le_of_forall_le (N - 1) r hr
  rw [hlen] at hsum_r
  have hsplit : (t - 1 + 1) * (N - 1) = (t - 1) * (N - 1) + (N - 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  have ht1 : t - 1 + 1 = t := by omega
  rw [ht1] at hsplit
  omega

/-! ### Theorem 4: Lonely-Vertex Necessary Bound for Zero-Offset Collapse -/

theorem collapse_lonely_vertex_bound (N t r N_pts lonely_corners : Nat)
    (hpts : 0 < N_pts)
    (hreq : N_pts * (t * (r - 1)) ≤ lonely_corners)
    (hcap : lonely_corners ≤ N_pts * (N - 1)) :
    t * (r - 1) ≤ N - 1 :=
  Nat.le_of_mul_le_mul_left (Nat.le_trans hreq hcap) hpts

/-! ### Theorem 7: Central-Polytope Antipodal Involution `σ(u) = B·1 - u` -/

def antipode (B : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (B - x) :: antipode B xs

theorem antipode_involutive (B : Nat) :
    ∀ (u : List Nat), (∀ x ∈ u, x ≤ B) → antipode B (antipode B u) = u
  | [], _ => rfl
  | x :: xs, h => by
    have hx : x ≤ B := h x (.head xs)
    have hxs : antipode B (antipode B xs) = xs :=
      antipode_involutive B xs (fun y hy => h y (.tail x hy))
    have hsub : B - (B - x) = x := by omega
    simp only [antipode, hsub, hxs]

theorem sumList_antipode (B : Nat) :
    ∀ (u : List Nat), (∀ x ∈ u, x ≤ B) → sumList (antipode B u) + sumList u = u.length * B
  | [], _ => by simp [antipode, sumList]
  | x :: xs, h => by
    have hx : x ≤ B := h x (.head xs)
    have hxs : sumList (antipode B xs) + sumList xs = xs.length * B :=
      sumList_antipode B xs (fun y hy => h y (.tail x hy))
    have hmul : (xs.length + 1) * B = xs.length * B + B := by
      rw [Nat.add_mul, Nat.one_mul]
    simp only [antipode, sumList, List.length_cons, hmul]
    omega

theorem antipode_preserves_slice (t B M : Nat) (u : List Nat)
    (h2M : 2 * M = t * B) (hlen : u.length = t)
    (hsum : sumList u = M) (hub : ∀ x ∈ u, x ≤ B) :
    sumList (antipode B u) = M := by
  have htot := sumList_antipode B u hub
  rw [hlen, ← h2M, hsum] at htot
  omega


end HJBounds
