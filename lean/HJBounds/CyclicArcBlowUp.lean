import HJBounds.NOFCommunication
import HJBounds.TwoSidedBlowUp

/-!
# HJBounds.CyclicArcBlowUp

Pure-kernel Lean 4.35.0 formalization (ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`)
of **Generalized Cyclic-Arc (Kneser) Palette Lifting & Two-Sided Transfer**:

1. **`arc_shift_injective` & `arc_scale_multiple_nonmono`**:
   For `0 < s ≤ r`, the cyclic arc map `b ↦ (c + b) % r` on `{0, ..., s - 1}` is
   injective for EVERY residue shift `c`. Hence on any scale-`(q * k1)` upward or downward
   corner whose residues mod `q` lie in a constant coset, non-monochromaticity of the
   base `s`-colouring on `Simplex3 (n / q)` forces non-monochromaticity of the lifted
   `r`-colouring.
2. **`cyclicArc_iff_not_coArc` & `coarc_hit_forbids_common_colour`**:
   Exact Kneser duality between cyclic `s`-arcs `inCyclicArc r s c γ` and cyclic
   `(r - s)`-co-arcs `inCyclicCoArc r s ((γ + 1) % r) c`: hitting every `(r - s)`-co-arc
   modulo `r` forces the intersection of vertex palettes to be empty across ALL
   `γ < r`.
3. **`universal_zero_coarc_lemma`**:
   If the nonzero residues of a `t`-tuple already hit every `(r - s)`-co-arc modulo `r`,
   then EVERY multiplicative dilation shift `τ` AND EVERY zero-colour `z0` still
   forbids every common output colour `γ < r` (justifying simultaneous `HJ_sym`,
   `kappa_ow`, and two-sided NOF `HJ_sym^{+-}` blow-ups).
-/


namespace HJBounds.CyclicArcBlowUp

open HJBounds.NOFCommunication
open HJBounds.TwoSidedBlowUp

/-- Modular reduction on `[r, 2r)` equals subtracting `r`. -/
theorem mod_eq_of_ge_lt {x r : Nat} (hr : 0 < r) (hge : r ≤ x) (hlt : x < r + r) :
    x % r = x - r := by
  have hdm := Nat.div_add_mod x r
  have hmod : x % r < r := Nat.mod_lt x hr
  rcases Nat.lt_trichotomy (x / r) 1 with h0 | h1 | h2
  · have hq0 : x / r = 0 := Nat.lt_one_iff.mp h0
    rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
    omega
  · rw [h1, Nat.mul_one] at hdm
    omega
  · have hmul : r * 2 ≤ r * (x / r) := Nat.mul_le_mul_left r (by omega)
    have hr2 : r * 2 = r + r := by rw [Nat.mul_succ, Nat.mul_one]
    omega

/-- Adding a constant shift modulo `r` is injective on `[0, s)` whenever `s ≤ r`. -/
theorem arc_shift_injective {r s c b1 b2 : Nat}
    (hr : 0 < r) (hs : s ≤ r) (hb1 : b1 < s) (hb2 : b2 < s)
    (heq : (c + b1) % r = (c + b2) % r) :
    b1 = b2 := by
  have h1r : b1 < r := by omega
  have h2r : b2 < r := by omega
  have hcr : c % r < r := Nat.mod_lt c hr
  have hm1 : (c + b1) % r = (c % r + b1) % r := by
    rw [Nat.add_mod c b1 r, Nat.mod_eq_of_lt h1r]
  have hm2 : (c + b2) % r = (c % r + b2) % r := by
    rw [Nat.add_mod c b2 r, Nat.mod_eq_of_lt h2r]
  rw [hm1, hm2] at heq
  by_cases hc1 : c % r + b1 < r
  · rw [Nat.mod_eq_of_lt hc1] at heq
    by_cases hc2 : c % r + b2 < r
    · rw [Nat.mod_eq_of_lt hc2] at heq
      omega
    · have hge2 : r ≤ c % r + b2 := by omega
      have hlt2 : c % r + b2 < r + r := by omega
      rw [mod_eq_of_ge_lt hr hge2 hlt2] at heq
      omega
  · have hge1 : r ≤ c % r + b1 := by omega
    have hlt1 : c % r + b1 < r + r := by omega
    rw [mod_eq_of_ge_lt hr hge1 hlt1] at heq
    by_cases hc2 : c % r + b2 < r
    · rw [Nat.mod_eq_of_lt hc2] at heq
      omega
    · have hge2 : r ≤ c % r + b2 := by omega
      have hlt2 : c % r + b2 < r + r := by omega
      rw [mod_eq_of_ge_lt hr hge2 hlt2] at heq
      omega

/-- **Corner Non-Monochromaticity Under Arc Lift (`arc_scale_multiple_nonmono`)**:
    On any scale-`(q * k1)` corner (upward or downward) whose vertices project via `pi3`
    onto `Simplex3 (n / q)` with distinct base colours `< s` (`s ≤ r`) and a shared
    modular residue shift `c_res`, the lifted `r`-colouring is also non-monochromatic. -/
theorem arc_scale_multiple_nonmono {n q r s : Nat}
    (hq : 0 < q) (hr : 0 < r) (hs : s ≤ r)
    (res : Simplex3 n → Nat) (base : Simplex3 (n / q) → Nat)
    (hbase_lt : ∀ y : Simplex3 (n / q), base y < s)
    (x : Fin 3 → Simplex3 n)
    (c_res : Nat) (hconst_res : ∀ i : Fin 3, res (x i) = c_res)
    (i j : Fin 3) (hdiff_base : base (pi3 n q hq (x i)) ≠ base (pi3 n q hq (x j))) :
    (res (x i) + base (pi3 n q hq (x i))) % r ≠
    (res (x j) + base (pi3 n q hq (x j))) % r := by
  intro heq
  rw [hconst_res i, hconst_res j] at heq
  exact hdiff_base (arc_shift_injective hr hs (hbase_lt _) (hbase_lt _) heq)

/-- Membership of colour `γ` in the cyclic `s`-arc anchored at `c` modulo `r`. -/
def inCyclicArc (r s c gamma : Nat) : Prop :=
  (gamma + r - (c % r)) % r < s

/-- Membership of center `c` in the cyclic `(r - s)`-co-arc anchored at `a` modulo `r`. -/
def inCyclicCoArc (r s a c : Nat) : Prop :=
  (c % r + r - (a % r)) % r < r - s

/-- Complement-sum identity `(γ - c') % r + (c' - a) % r = r - 1` for `a = (γ + 1) % r`. -/
private theorem cyclic_arc_coarc_sum {r gamma c : Nat}
    (hr : 0 < r) (hgam : gamma < r) :
    (gamma + r - (c % r)) % r + (c % r + r - ((gamma + 1) % r)) % r = r - 1 := by
  have hc : c % r < r := Nat.mod_lt c hr
  by_cases hwrap : gamma + 1 < r
  · have ha : (gamma + 1) % r = gamma + 1 := Nat.mod_eq_of_lt hwrap
    rw [ha]
    by_cases hle : c % r ≤ gamma
    · have h1 : (gamma + r - c % r) % r = gamma - c % r := by
        have hge : r ≤ gamma + r - c % r := by omega
        have hlt : gamma + r - c % r < r + r := by omega
        rw [mod_eq_of_ge_lt hr hge hlt]
        omega
      have h2 : (c % r + r - (gamma + 1)) % r = c % r + r - (gamma + 1) :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]
      omega
    · have hgt : gamma + 1 ≤ c % r := by omega
      have h1 : (gamma + r - c % r) % r = gamma + r - c % r :=
        Nat.mod_eq_of_lt (by omega)
      have h2 : (c % r + r - (gamma + 1)) % r = c % r - (gamma + 1) := by
        have hge : r ≤ c % r + r - (gamma + 1) := by omega
        have hlt : c % r + r - (gamma + 1) < r + r := by omega
        rw [mod_eq_of_ge_lt hr hge hlt]
        omega
      rw [h1, h2]
      omega
  · have hlast : gamma + 1 = r := by omega
    rw [hlast, Nat.mod_self, Nat.sub_zero]
    have h1 : (gamma + r - c % r) % r = gamma - c % r := by
      have hge : r ≤ gamma + r - c % r := by omega
      have hlt : gamma + r - c % r < r + r := by omega
      rw [mod_eq_of_ge_lt hr hge hlt]
      omega
    have h2 : (c % r + r) % r = c % r := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hc]
    rw [h1, h2]
    omega

/-- **Exact Kneser Duality (`cyclicArc_iff_not_coArc`)**:
    Colour `γ < r` belongs to the `s`-arc at `c` iff `c` avoids the complementary
    `(r - s)`-co-arc anchored at `(γ + 1) % r`. -/
theorem cyclicArc_iff_not_coArc {r s c gamma : Nat}
    (hr : 0 < r) (hs_le : s ≤ r) (hgam : gamma < r) :
    inCyclicArc r s c gamma ↔ ¬ inCyclicCoArc r s ((gamma + 1) % r) c := by
  unfold inCyclicArc inCyclicCoArc
  have hsum := cyclic_arc_coarc_sum hr hgam (c := c)
  rw [Nat.mod_mod]
  omega

/-- Hitting every `(r - s)`-co-arc modulo `r` guarantees an empty palette intersection
    for EVERY colour `γ < r`. -/
theorem coarc_hit_forbids_common_colour {t r s : Nat}
    (hr : 0 < r) (hs_le : s ≤ r)
    (cls : Fin t → Nat)
    (hcov : ∀ a : Nat, a < r → ∃ i : Fin t, inCyclicCoArc r s a (cls i)) :
    ∀ gamma : Nat, gamma < r → ¬ (∀ i : Fin t, inCyclicArc r s (cls i) gamma) := by
  intro gamma hgam hall
  let a := (gamma + 1) % r
  have ha : a < r := Nat.mod_lt (gamma + 1) hr
  obtain ⟨i, hco⟩ := hcov a ha
  have harc := hall i
  exact ((cyclicArc_iff_not_coArc hr hs_le hgam).mp harc) hco

/-- Shifting an `r`-residue by `tau` shifts co-arc membership identically modulo `r`. -/
private theorem coarc_shift_invariance {r s tau cval gamma1 : Nat}
    (hr : 0 < r) (hg1 : gamma1 < r) :
    inCyclicCoArc r s ((gamma1 + r - (tau % r)) % r) cval ↔
    inCyclicCoArc r s gamma1 ((tau + cval) % r) := by
  unfold inCyclicCoArc
  have ht : tau % r < r := Nat.mod_lt tau hr
  have hc : cval % r < r := Nat.mod_lt cval hr
  have hgam_eq : gamma1 % r = gamma1 := Nat.mod_eq_of_lt hg1
  have hmod_a : ((gamma1 + r - tau % r) % r) < r := Nat.mod_lt _ hr
  have hmod_a2 : ((gamma1 + r - tau % r) % r) % r = (gamma1 + r - tau % r) % r :=
    Nat.mod_eq_of_lt hmod_a
  have hmod_tc : ((tau + cval) % r) % r = (tau % r + cval % r) % r := by
    rw [Nat.mod_mod, Nat.add_mod tau cval r]
  rw [hmod_a2, hmod_tc, hgam_eq]
  have hinner :
      (cval % r + r - (gamma1 + r - tau % r) % r) % r =
      ((tau % r + cval % r) % r + r - gamma1) % r := by
    by_cases htg : tau % r ≤ gamma1
    · have ha1 : (gamma1 + r - tau % r) % r = gamma1 - tau % r := by
        have hge : r ≤ gamma1 + r - tau % r := by omega
        have hlt : gamma1 + r - tau % r < r + r := by omega
        rw [mod_eq_of_ge_lt hr hge hlt]
        omega
      rw [ha1]
      by_cases htc : tau % r + cval % r < r
      · rw [Nat.mod_eq_of_lt htc]
        exact congrArg (· % r) (by omega)
      · have hge : r ≤ tau % r + cval % r := by omega
        have hlt : tau % r + cval % r < r + r := by omega
        rw [mod_eq_of_ge_lt hr hge hlt]
        have hstep :
            cval % r + r - (gamma1 - tau % r) =
            (tau % r + cval % r - r + r - gamma1) + r := by omega
        rw [hstep, Nat.add_mod_right]
    · have ha2 : (gamma1 + r - tau % r) % r = gamma1 + r - tau % r :=
        Nat.mod_eq_of_lt (by omega)
      rw [ha2]
      by_cases htc : tau % r + cval % r < r
      · rw [Nat.mod_eq_of_lt htc]
        have hstep :
            tau % r + cval % r + r - gamma1 =
            (cval % r + r - (gamma1 + r - tau % r)) + r := by omega
        rw [hstep, Nat.add_mod_right]
      · have hge : r ≤ tau % r + cval % r := by omega
        have hlt : tau % r + cval % r < r + r := by omega
        rw [mod_eq_of_ge_lt hr hge hlt]
        exact congrArg (· % r) (by omega)
  rw [hinner]

/-- **Universal Zero-Slot & Multiplier Invariance (`universal_zero_coarc_lemma`)**:
    Whenever nonzero vertices (`isNZ i = true`) alone cover every `(r - s)`-co-arc
    modulo `r`, EVERY dilation residue shift `tau` and EVERY zero-slot palette `z0`
    leaves zero common colours `γ < r` across the `t` vertex palettes. -/
theorem universal_zero_coarc_lemma {t r s : Nat}
    (hr : 0 < r) (hs_le : s ≤ r)
    (isNZ : Fin t → Bool) (cls : Fin t → Nat)
    (hcov : ∀ a : Nat, a < r → ∃ i : Fin t, isNZ i = true ∧ inCyclicCoArc r s a (cls i)) :
    ∀ (tau z0 gamma : Nat), gamma < r →
      ¬ (∀ i : Fin t,
          inCyclicArc r s (if isNZ i then (tau + cls i) % r else z0) gamma) := by
  intro tau z0 gamma hgam hall
  let g1 := (gamma + 1) % r
  have hg1 : g1 < r := Nat.mod_lt (gamma + 1) hr
  let a := (g1 + r - (tau % r)) % r
  have ha : a < r := Nat.mod_lt _ hr
  obtain ⟨i, hnz, hco⟩ := hcov a ha
  have hco_shifted : inCyclicCoArc r s g1 ((tau + cls i) % r) :=
    (coarc_shift_invariance hr hg1).mp hco
  have harc := hall i
  simp [hnz] at harc
  exact ((cyclicArc_iff_not_coArc hr hs_le hgam).mp harc) hco_shifted

end HJBounds.CyclicArcBlowUp
