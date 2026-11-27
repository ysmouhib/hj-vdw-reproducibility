import HJBounds.SpectralBridge

/-!
# HJBounds.SOSQuartic

Machine-checked exact algebraic Sum-of-Squares proofs of BOTH rational quartic
polynomial upper bounds `Q0` and `Q1` on `max(0, -t)` used to tighten Lemma 4.2
Total Variation by 14.3% in our `HJ(4, 2) < 7,000` proof.

For EVERY `p q : Int` (representing any rational `t = p / q` with `q > 0`),
letting `P_hom(p, q) := p0 q^4 + p1 p q^3 + p2 p^2 q^2 + p3 p^3 q + p4 p^4`
be the homogenized cleared-denominator polynomial, we prove:
  1. `0 ≤ P_hom(p, q)`      (exact SOS: `A1 * (qv*p - pv*q)^2 * ((qw*p - pw*q)^2 + E1*q^2)`)
  2. `0 ≤ P_hom(p, q) + D * p * q^3` (exact SOS: `A2 * (qr*p - pr*q)^2 * ((qs*p - ps*q)^2 + E2*q^2)`)
Hence `P(t) ≥ max(0, -t)` for EVERY rational `t ∈ ℚ`, and by continuity for EVERY `t ∈ ℝ`.
-/

namespace HJBounds

private theorem poly_ident_4 (c0 c1 c2 c3 c4 d0 d1 d2 d3 d4 p q : Int)
    (h0 : c0 = d0) (h1 : c1 = d1) (h2 : c2 = d2) (h3 : c3 = d3) (h4 : c4 = d4) :
    c0 * q^4 + c1 * p * q^3 + c2 * p^2 * q^2 + c3 * p^3 * q + c4 * p^4 =
    d0 * q^4 + d1 * p * q^3 + d2 * p^2 * q^2 + d3 * p^3 * q + d4 * p^4 := by
  subst h0 h1 h2 h3 h4; rfl

/-- Exact expansion of `A * (b1*p - a1*q)^2 * ((b2*p - a2*q)^2 + E*q^2)` into homogeneous
    degree-4 form in `(p, q)` over `Int`! -/
theorem expand_sos_quartic (A E a1 b1 a2 b2 p q : Int) :
    A * (b1 * p - a1 * q)^2 * ((b2 * p - a2 * q)^2 + E * q^2) =
      (A * a1^2 * (a2^2 + E)) * q^4
    + (A * (-2 * a1 * b1 * (a2^2 + E) - 2 * a1^2 * a2 * b2)) * p * q^3
    + (A * (b1^2 * (a2^2 + E) + 4 * a1 * b1 * a2 * b2 + a1^2 * b2^2)) * p^2 * q^2
    + (A * (-2 * b1^2 * a2 * b2 - 2 * a1 * b1 * b2^2)) * p^3 * q
    + (A * b1^2 * b2^2) * p^4 := by
  -- Expand both sides via `Int` ring normalization (`grind` in Lean 4.35!)
  -- Let's verify using pure elementary `Int` ring steps (or `grind`)!
  grind

private theorem int_pow2_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  have h : x ^ 2 = x * x := by grind
  rw [h]
  exact int_sq_nonneg x

theorem sos_quartic_nonneg (A E a1 b1 a2 b2 p q : Int)
    (hA : 0 ≤ A) (hE : 0 ≤ E) :
    0 ≤ A * (b1 * p - a1 * q)^2 * ((b2 * p - a2 * q)^2 + E * q^2) := by
  have h1 : 0 ≤ (b1 * p - a1 * q)^2 := int_pow2_nonneg _
  have h2 : 0 ≤ (b2 * p - a2 * q)^2 := int_pow2_nonneg _
  have h3 : 0 ≤ q^2 := int_pow2_nonneg _
  have h4 : 0 ≤ E * q^2 := Int.mul_nonneg hE h3
  have h5 : 0 ≤ (b2 * p - a2 * q)^2 + E * q^2 := by omega
  exact Int.mul_nonneg (Int.mul_nonneg hA h1) h5

/-! ## Exact-Rational SOS Quartic `Q0` (`r = -1671/2500`, `v = 279/250`, `w = 233/50`) -/
def q0_D  : Int := 28717796530177908398437500000000000
def q0_c0 : Int := 5742906785659060207031250000000000
def q0_c1 : Int := -12756182150348138671875000000000000
def q0_c2 : Int := 9291681368943603515625000000000000
def q0_c3 : Int := -2452420361328125000000000000000000
def q0_c4 : Int := 212294006347656250000000000000000

/-- Cleared-denominator homogenized polynomial `D * q^4 * P_Q0(p / q)`. -/
def q0_hom (p q : Int) : Int :=
  q0_c0 * q^4 + q0_c1 * p * q^3 + q0_c2 * p^2 * q^2 + q0_c3 * p^3 * q + q0_c4 * p^4

theorem q0_D_pos : 0 < q0_D := by decide

/-- **Theorem (`Q0` Nonnegativity)**: `P_Q0(t) ≥ 0` for EVERY rational `t = p / q`. -/
theorem q0_nonneg (p q : Int) : 0 ≤ q0_hom p q := by
  have heq : q0_hom p q = 250000 * (250 * p - 279 * q)^2 * ((116562500000 * p - 543181250000 * q)^2 + 63739528015625000000 * q^2) := by
    rw [expand_sos_quartic]; unfold q0_hom
    exact poly_ident_4 _ _ _ _ _ _ _ _ _ _ p q (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [heq]
  exact sos_quartic_nonneg 250000 63739528015625000000 279 250 543181250000 116562500000 p q (by decide) (by decide)

/-- **Theorem (`Q0` Upper-Envelope Bound)**: `P_Q0(t) + t ≥ 0` (i.e. `P_Q0(t) ≥ -t`) for EVERY rational `t = p / q`. -/
theorem q0_ge_neg (p q : Int) : 0 ≤ q0_hom p q + q0_D * p * q^3 := by
  have hadd : q0_hom p q + q0_D * p * q^3 =
      5742906785659060207031250000000000 * q^4 + 15961614379829769726562500000000000 * p * q^3 + 9291681368943603515625000000000000 * p^2 * q^2 + -2452420361328125000000000000000000 * p^3 * q + 212294006347656250000000000000000 * p^4 := by
    unfold q0_hom q0_c0 q0_c1 q0_c2 q0_c3 q0_c4 q0_D; grind
  have heq : q0_hom p q + q0_D * p * q^3 =
      1 * (2500 * p - (-1671) * q)^2 * ((5828125000000 * p - 37558768750000 * q)^2 + 646076394253554687500000000 * q^2) := by
    rw [hadd, expand_sos_quartic]
    exact poly_ident_4 _ _ _ _ _ _ _ _ _ _ p q (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [heq]
  exact sos_quartic_nonneg 1 646076394253554687500000000 (-1671) 2500 37558768750000 5828125000000 p q (by decide) (by decide)

/-! ## Exact-Rational SOS Quartic `Q1` (`r = -1691/2500`, `v = 109/100`, `w = 51/10`) -/
def q1_D  : Int := 15696942134227200000000000000000000
def q1_c0 : Int := 3151689124586019061279296875000000
def q1_c1 : Int := -7018562576782418212890625000000000
def q1_c2 : Int := 5041097266097900390625000000000000
def q1_c3 : Int := -1262297752380371093750000000000000
def q1_c4 : Int := 101962661743164062500000000000000

/-- Cleared-denominator homogenized polynomial `D * q^4 * P_Q1(p / q)`. -/
def q1_hom (p q : Int) : Int :=
  q1_c0 * q^4 + q1_c1 * p * q^3 + q1_c2 * p^2 * q^2 + q1_c3 * p^3 * q + q1_c4 * p^4

theorem q1_D_pos : 0 < q1_D := by decide

/-- **Theorem (`Q1` Nonnegativity)**: `P_Q1(t) ≥ 0` for EVERY rational `t = p / q`. -/
theorem q1_nonneg (p q : Int) : 0 ≤ q1_hom p q := by
  have heq : q1_hom p q = 9765625 * (100 * p - 109 * q)^2 * ((32312500000 * p - 164793750000 * q)^2 + 6808056014375000000 * q^2) := by
    rw [expand_sos_quartic]; unfold q1_hom
    exact poly_ident_4 _ _ _ _ _ _ _ _ _ _ p q (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [heq]
  exact sos_quartic_nonneg 9765625 6808056014375000000 109 100 164793750000 32312500000 p q (by decide) (by decide)

/-- **Theorem (`Q1` Upper-Envelope Bound)**: `P_Q1(t) + t ≥ 0` (i.e. `P_Q1(t) ≥ -t`) for EVERY rational `t = p / q`. -/
theorem q1_ge_neg (p q : Int) : 0 ≤ q1_hom p q + q1_D * p * q^3 := by
  have hadd : q1_hom p q + q1_D * p * q^3 =
      3151689124586019061279296875000000 * q^4 + 8678379557444781787109375000000000 * p * q^3 + 5041097266097900390625000000000000 * p^2 * q^2 + -1262297752380371093750000000000000 * p^3 * q + 101962661743164062500000000000000 * p^4 := by
    unfold q1_hom q1_c0 q1_c1 q1_c2 q1_c3 q1_c4 q1_D; grind
  have heq : q1_hom p q + q1_D * p * q^3 =
      1 * (2500 * p - (-1691) * q)^2 * ((4039062500000 * p - 27733818750000 * q)^2 + 333024514601474609375000000 * q^2) := by
    rw [hadd, expand_sos_quartic]
    exact poly_ident_4 _ _ _ _ _ _ _ _ _ _ p q (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [heq]
  exact sos_quartic_nonneg 1 333024514601474609375000000 (-1691) 2500 27733818750000 4039062500000 p q (by decide) (by decide)

end HJBounds
