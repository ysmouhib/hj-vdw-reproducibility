/-!
# HJBounds.NOFCommunication

Pure-kernel Lean 4.35.0 formalization (ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`)
of the **NOF Cylinder Bijection & Two-Sided Corner Equivalence Theorem**:

For the `3`-player Number-On-Forehead (`Exactly-N_3`) communication problem over `Nat^3`:
1. Player `a` sees the two coordinates of `x : Vec3` other than `a` and evaluates whether
   the unique projected point on `T_N^(3)` lies in `A : Simplex3 N → Prop`.
2. Every on-plane target input `v : Simplex3 N` inside `A` is accepted (`yes_point_in_cylinder3`).
3. **Upward NOF Direction (`cylinder_no_lt_N_iff_up_free`)**:
   `inCylinder3 N A` accepts zero false positives with `x.a + x.b + x.c < N` if and only if
   `A` avoids all **upward corners** (`upCornerFree3 N A`, the `HJ_sym` hypergraph).
4. **Downward NOF Direction (`cylinder_no_gt_N_iff_down_free`)**:
   `inCylinder3 N A` accepts zero false positives with `x.a + x.b + x.c > N` if and only if
   `A` avoids all **downward corners** (`downCornerFree3 N A`).
5. **Two-Sided NOF Equivalence Theorem (`nof_cylinder_bijection_3`)**:
   `inCylinder3 N A` has zero off-plane false positives across all `x : Vec3` if and only if
   `A` is simultaneously upward- and downward-corner-free on `T_N^(3)`.
-/

namespace HJBounds.NOFCommunication

structure Vec3 where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq

def vecSum (x : Vec3) : Nat := x.a + x.b + x.c

structure Simplex3 (N : Nat) where
  a : Nat
  b : Nat
  c : Nat
  sum_eq : a + b + c = N
  deriving DecidableEq

theorem simplex3_ext {N : Nat} {u v : Simplex3 N}
    (ha : u.a = v.a) (hb : u.b = v.b) (hc : u.c = v.c) : u = v := by
  cases u; cases v; simp_all

def inCylinder3 (N : Nat) (A : Simplex3 N → Prop) (x : Vec3) : Prop :=
  ∃ (h0 : x.b + x.c ≤ N) (h1 : x.a + x.c ≤ N) (h2 : x.a + x.b ≤ N),
    A ⟨N - (x.b + x.c), x.b, x.c, by omega⟩ ∧
    A ⟨x.a, N - (x.a + x.c), x.c, by omega⟩ ∧
    A ⟨x.a, x.b, N - (x.a + x.b), by omega⟩

def upCornerFree3 (N : Nat) (A : Simplex3 N → Prop) : Prop :=
  ∀ (k a b c : Nat) (_ : 0 < k) (hsum : a + b + c + k = N),
    ¬ (A ⟨a + k, b, c, by omega⟩ ∧
       A ⟨a, b + k, c, by omega⟩ ∧
       A ⟨a, b, c + k, by omega⟩)

def downCornerFree3 (N : Nat) (A : Simplex3 N → Prop) : Prop :=
  ∀ (k u0 u1 u2 : Nat) (_ : 0 < k) (h0 : k ≤ u0) (h1 : k ≤ u1) (h2 : k ≤ u2)
    (hsum : u0 + u1 + u2 = N + k),
    ¬ (A ⟨u0 - k, u1, u2, by omega⟩ ∧
       A ⟨u0, u1 - k, u2, by omega⟩ ∧
       A ⟨u0, u1, u2 - k, by omega⟩)

/-- Every point on `T_N^(3)` inside `A` is accepted by the cylinder intersection `inCylinder3 N A`. -/
theorem yes_point_in_cylinder3 (N : Nat) (A : Simplex3 N → Prop)
    (v : Simplex3 N) (hv : A v) :
    inCylinder3 N A ⟨v.a, v.b, v.c⟩ := by
  have hs := v.sum_eq
  refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_, ?_, ?_⟩
  · have hv' : (⟨N - (v.b + v.c), v.b, v.c, by omega⟩ : Simplex3 N) = v :=
      simplex3_ext (by dsimp; omega) rfl rfl
    rw [hv']; exact hv
  · have hv' : (⟨v.a, N - (v.a + v.c), v.c, by omega⟩ : Simplex3 N) = v :=
      simplex3_ext rfl (by dsimp; omega) rfl
    rw [hv']; exact hv
  · have hv' : (⟨v.a, v.b, N - (v.a + v.b), by omega⟩ : Simplex3 N) = v :=
      simplex3_ext rfl rfl (by dsimp; omega)
    rw [hv']; exact hv

/-- **Upward NOF Direction**: no false-positive cylinder exists with `sum < N` iff `upCornerFree3`. -/
theorem cylinder_no_lt_N_iff_up_free (N : Nat) (A : Simplex3 N → Prop) :
    (∀ x : Vec3, vecSum x < N → ¬ inCylinder3 N A x) ↔ upCornerFree3 N A := by
  constructor
  · intro hno k a b c hk hsum htri
    have hlt : vecSum ⟨a, b, c⟩ < N := by unfold vecSum; dsimp; omega
    apply hno ⟨a, b, c⟩ hlt
    refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_, ?_, ?_⟩
    · have eq0 : (⟨N - (b + c), b, c, by omega⟩ : Simplex3 N) = ⟨a + k, b, c, by omega⟩ :=
        simplex3_ext (by dsimp; omega) rfl rfl
      dsimp; rw [eq0]; exact htri.1
    · have eq1 : (⟨a, N - (a + c), c, by omega⟩ : Simplex3 N) = ⟨a, b + k, c, by omega⟩ :=
        simplex3_ext rfl (by dsimp; omega) rfl
      dsimp; rw [eq1]; exact htri.2.1
    · have eq2 : (⟨a, b, N - (a + b), by omega⟩ : Simplex3 N) = ⟨a, b, c + k, by omega⟩ :=
        simplex3_ext rfl rfl (by dsimp; omega)
      dsimp; rw [eq2]; exact htri.2.2
  · intro hup x hx hcyl
    rcases hcyl with ⟨h0, h1, h2, ha, hb, hc⟩
    unfold vecSum at hx
    let k := N - (x.a + x.b + x.c)
    have hk : 0 < k := by omega
    have hsum : x.a + x.b + x.c + k = N := by omega
    apply hup k x.a x.b x.c hk hsum
    have eq0 : (⟨x.a + k, x.b, x.c, by omega⟩ : Simplex3 N) = ⟨N - (x.b + x.c), x.b, x.c, by omega⟩ :=
      simplex3_ext (by dsimp; omega) rfl rfl
    have eq1 : (⟨x.a, x.b + k, x.c, by omega⟩ : Simplex3 N) = ⟨x.a, N - (x.a + x.c), x.c, by omega⟩ :=
      simplex3_ext rfl (by dsimp; omega) rfl
    have eq2 : (⟨x.a, x.b, x.c + k, by omega⟩ : Simplex3 N) = ⟨x.a, x.b, N - (x.a + x.b), by omega⟩ :=
      simplex3_ext rfl rfl (by dsimp; omega)
    rw [eq0, eq1, eq2]
    exact ⟨ha, hb, hc⟩

/-- **Downward NOF Direction**: no false-positive cylinder exists with `sum > N` iff `downCornerFree3`. -/
theorem cylinder_no_gt_N_iff_down_free (N : Nat) (A : Simplex3 N → Prop) :
    (∀ x : Vec3, N < vecSum x → ¬ inCylinder3 N A x) ↔ downCornerFree3 N A := by
  constructor
  · intro hno k u0 u1 u2 hk hu0 hu1 hu2 hsum htri
    have hgt : N < vecSum ⟨u0, u1, u2⟩ := by unfold vecSum; dsimp; omega
    apply hno ⟨u0, u1, u2⟩ hgt
    refine ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, ?_, ?_, ?_⟩
    · have eq0 : (⟨N - (u1 + u2), u1, u2, by omega⟩ : Simplex3 N) = ⟨u0 - k, u1, u2, by omega⟩ :=
        simplex3_ext (by dsimp; omega) rfl rfl
      dsimp; rw [eq0]; exact htri.1
    · have eq1 : (⟨u0, N - (u0 + u2), u2, by omega⟩ : Simplex3 N) = ⟨u0, u1 - k, u2, by omega⟩ :=
        simplex3_ext rfl (by dsimp; omega) rfl
      dsimp; rw [eq1]; exact htri.2.1
    · have eq2 : (⟨u0, u1, N - (u0 + u1), by omega⟩ : Simplex3 N) = ⟨u0, u1, u2 - k, by omega⟩ :=
        simplex3_ext rfl rfl (by dsimp; omega)
      dsimp; rw [eq2]; exact htri.2.2
  · intro hdn x hx hcyl
    rcases hcyl with ⟨h0, h1, h2, ha, hb, hc⟩
    unfold vecSum at hx
    let k := x.a + x.b + x.c - N
    have hk : 0 < k := by omega
    have hsum : x.a + x.b + x.c = N + k := by omega
    apply hdn k x.a x.b x.c hk (by omega) (by omega) (by omega) hsum
    have eq0 : (⟨x.a - k, x.b, x.c, by omega⟩ : Simplex3 N) = ⟨N - (x.b + x.c), x.b, x.c, by omega⟩ :=
      simplex3_ext (by dsimp; omega) rfl rfl
    have eq1 : (⟨x.a, x.b - k, x.c, by omega⟩ : Simplex3 N) = ⟨x.a, N - (x.a + x.c), x.c, by omega⟩ :=
      simplex3_ext rfl (by dsimp; omega) rfl
    have eq2 : (⟨x.a, x.b, x.c - k, by omega⟩ : Simplex3 N) = ⟨x.a, x.b, N - (x.a + x.b), by omega⟩ :=
      simplex3_ext rfl rfl (by dsimp; omega)
    rw [eq0, eq1, eq2]
    exact ⟨ha, hb, hc⟩

/-- **Two-Sided NOF Equivalence Theorem**:
    `inCylinder3 N A` has ZERO off-plane false positives on `Nat^3` if and only if
    `A` avoids both upward corners and downward corners on `T_N^(3)`. -/
theorem nof_cylinder_bijection_3 (N : Nat) (A : Simplex3 N → Prop) :
    (∀ x : Vec3, vecSum x ≠ N → ¬ inCylinder3 N A x) ↔
    (upCornerFree3 N A ∧ downCornerFree3 N A) := by
  have hup := cylinder_no_lt_N_iff_up_free N A
  have hdn := cylinder_no_gt_N_iff_down_free N A
  constructor
  · intro hne
    refine ⟨hup.mp ?_, hdn.mp ?_⟩
    · intro x hx; exact hne x (by omega)
    · intro x hx; exact hne x (by omega)
  · rintro ⟨hu, hd⟩ x hx
    rcases Nat.lt_trichotomy (vecSum x) N with hlt | heq | hgt
    · exact hup.mpr hu x hlt
    · exact False.elim (hx heq)
    · exact hdn.mpr hd x hgt

end HJBounds.NOFCommunication
