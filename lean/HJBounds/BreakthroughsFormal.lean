import HJBounds.KummerAndParityTheorems

/-!
# HJBounds.BreakthroughsFormal

Pure-kernel Lean 4.35.0 formalization (Init only, ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`)
of the algebraic, geometric, equivariant, and discrete-cut theorems powering the Round-7 breakthroughs:

1. **Signed Odd-`L₁` Boolean Cut Theorem (`signed_odd_l1_sq_ge_one`)**:
   For any list of pairs `(σᵢ, xᵢ)` with `σᵢ ∈ {-1, 0, 1}`, `xᵢ ∈ {-1, 1}`, and odd `∑ |σᵢ|`,
   the signed inner product `∑ σᵢ xᵢ` has odd parity and therefore `(∑ σᵢ xᵢ)² ≥ 1` identically.
2. **Eisenstein Mod-3 Potts Norm Lower Bound (`eisenstein_potts_dotP_ge_four`)**:
   Under the integer-scaled 120-degree Potts form `dotP u v = u.x * v.x + 3 * u.y * v.y`,
   whenever `(z₀ + z₁ + z₂) % 3 ≠ 0`, `dotP (pottsComb z₀ z₁ z₂) ≥ 4`.
3. **Two-Sided Hexagonal & Rhombic Simplex Embeddings & Downward-Slice Identity**:
   `hexEmbed`, `rhomEmbed`, and `downward_corner_slice_edge_eq_upward` grounding the Two-Sided
   Zero-TV 1D-Slice Potts SDP (`HJ_sym^±(3,3) ≤ 150`).
4. **Constructive Pure-Kernel PR Block Verification (`decide`)**:
   Kernel-checked witnesses `PR_t11_h4_q113`, `PR_t12_h4_q181`, and `PR_t19_h7_q71`.
5. **Quotient Character Invariance, Kneser Palette Obstruction, `S₃` Venn Reduction,
   Coordinate Duplication & Shelah `(t - 1)` Reduction**:
   `two_orbit_quotient_color_invariance`, `kneser_palette_disjoint_no_mono`,
   `venn_s3_unique_interior_case`, `coord_dup_preserves_comb_line`, `shelah_base_t_minus_1_step`.
-/

namespace HJBounds.BreakthroughsFormal

-- =============================================================================
-- PART I: SIGNED ODD-L1 BOOLEAN CUT THEOREM
-- =============================================================================

def isSignedCoeff (s : Int) : Prop := s = -1 ∨ s = 0 ∨ s = 1
def isBoolSpin (x : Int) : Prop := x = -1 ∨ x = 1

def signedInner : List (Int × Int) → Int
  | [] => 0
  | (s, x) :: rest => s * x + signedInner rest

def l1Norm : List (Int × Int) → Int
  | [] => 0
  | (s, _) :: rest => Int.ofNat s.natAbs + l1Norm rest

theorem term_mod2_eq_natAbs (s x : Int) (hs : isSignedCoeff s) (hx : isBoolSpin x) :
    (s * x) % 2 = Int.ofNat s.natAbs % 2 := by
  rcases hs with rfl | rfl | rfl <;> rcases hx with rfl | rfl <;> decide

theorem signedInner_mod2_eq_l1Norm :
    ∀ (pairs : List (Int × Int)),
      (∀ p ∈ pairs, isSignedCoeff p.1 ∧ isBoolSpin p.2) →
      (signedInner pairs) % 2 = (l1Norm pairs) % 2
  | [], _ => rfl
  | (s, x) :: rest, h => by
    have hhead := h (s, x) (List.Mem.head rest)
    have htail : ∀ p ∈ rest, isSignedCoeff p.1 ∧ isBoolSpin p.2 :=
      fun p hp => h p (List.Mem.tail (s, x) hp)
    have ih := signedInner_mod2_eq_l1Norm rest htail
    have hterm := term_mod2_eq_natAbs s x hhead.1 hhead.2
    unfold signedInner l1Norm
    rw [Int.add_emod (s * x), Int.add_emod (Int.ofNat s.natAbs), hterm, ih]

theorem odd_int_sq_ge_one (z : Int) (hodd : z % 2 ≠ 0) : 1 ≤ z * z := by
  have hne : z ≠ 0 := by
    intro hz
    rw [hz] at hodd
    exact hodd rfl
  exact HJBounds.int_sq_ge_one_of_ne_zero z hne

/-- **Signed Odd-`L₁` Boolean Cut Theorem**: Every `{-1, 0, +1}` vector with odd `L₁` support
    satisfies `(⟨σ, x⟩)² ≥ 1` on every Boolean configuration `x ∈ {-1, +1}^V`. -/
theorem signed_odd_l1_sq_ge_one
    (pairs : List (Int × Int))
    (hvalid : ∀ p ∈ pairs, isSignedCoeff p.1 ∧ isBoolSpin p.2)
    (hodd : (l1Norm pairs) % 2 ≠ 0) :
    1 ≤ (signedInner pairs) * (signedInner pairs) := by
  have hmod := signedInner_mod2_eq_l1Norm pairs hvalid
  apply odd_int_sq_ge_one
  omega

/-- **5-Point Alternating Collinear AP Cut (`AP5alt`)**:
    `(x₀ - x₁ + x₂ - x₃ + x₄)² ≥ 1` for every Boolean assignment `x₀..x₄ ∈ {-1, +1}`. -/
theorem ap5_alternating_sq_ge_one (x0 x1 x2 x3 x4 : Int)
    (h0 : isBoolSpin x0) (h1 : isBoolSpin x1) (h2 : isBoolSpin x2)
    (h3 : isBoolSpin x3) (h4 : isBoolSpin x4) :
    1 ≤ (x0 - x1 + x2 - x3 + x4) * (x0 - x1 + x2 - x3 + x4) := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> decide

/-- **5-Point Central-Pivot Collinear AP Cut (`AP5piv`)**:
    `(x₀ + x₁ - x₂ + x₃ + x₄)² ≥ 1` for every Boolean assignment `x₀..x₄ ∈ {-1, +1}`. -/
theorem ap5_pivot_sq_ge_one (x0 x1 x2 x3 x4 : Int)
    (h0 : isBoolSpin x0) (h1 : isBoolSpin x1) (h2 : isBoolSpin x2)
    (h3 : isBoolSpin x3) (h4 : isBoolSpin x4) :
    1 ≤ (x0 + x1 - x2 + x3 + x4) * (x0 + x1 - x2 + x3 + x4) := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> decide

-- =============================================================================
-- PART II: EISENSTEIN MOD-3 POTTS NORM LOWER BOUND
-- =============================================================================

structure PVec2 where
  x : Int
  y : Int
  deriving DecidableEq

def dotP (u v : PVec2) : Int := u.x * v.x + 3 * u.y * v.y

def pottsComb (z0 z1 z2 : Int) : PVec2 :=
  ⟨2 * z0 - z1 - z2, z1 - z2⟩

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have hm := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hm
    exact hm

theorem dotP_pottsComb_eq (z0 z1 z2 : Int) :
    dotP (pottsComb z0 z1 z2) (pottsComb z0 z1 z2) =
      2 * ((z0 - z1) * (z0 - z1) + (z1 - z2) * (z1 - z2) + (z2 - z0) * (z2 - z0)) := by
  unfold dotP pottsComb
  simp only
  have expand_sub (u v : Int) : (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]
    omega
  have expand_neg_add (u v : Int) :
      (-(u + v)) * (-(u + v)) = u * u + 2 * (u * v) + v * v := by
    rw [Int.neg_mul_neg, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]
    omega
  have e1 : 2 * z0 - z1 - z2 = (z0 - z1) - (z2 - z0) := by omega
  have e2 : z1 - z2 = -((z0 - z1) + (z2 - z0)) := by omega
  rw [e1, expand_sub (z0 - z1) (z2 - z0)]
  rw [e2, expand_neg_add (z0 - z1) (z2 - z0)]
  omega

/-- **Eisenstein Mod-3 Potts Norm Lower Bound**: Whenever `(z₀ + z₁ + z₂) % 3 ≠ 0`,
    `dotP(z₀ P₀ + z₁ P₁ + z₂ P₂) ≥ 4` (i.e. unit-scaled Potts squared norm `≥ 1`). -/
theorem eisenstein_potts_dotP_ge_four (z0 z1 z2 : Int) (hmod : (z0 + z1 + z2) % 3 ≠ 0) :
    4 ≤ dotP (pottsComb z0 z1 z2) (pottsComb z0 z1 z2) := by
  rw [dotP_pottsComb_eq]
  have hnotall : ¬ (z0 = z1 ∧ z1 = z2) := by
    intro hall
    rcases hall with ⟨h01, h12⟩
    have hsum : (z0 + z1 + z2) % 3 = 0 := by omega
    exact hmod hsum
  by_cases h01 : z0 = z1
  · have h12 : z1 ≠ z2 := fun h => hnotall ⟨h01, h⟩
    have h20 : z2 ≠ z0 := by omega
    have s1 := int_sq_nonneg (z0 - z1)
    have s2 := HJBounds.int_sq_ge_one_of_ne_zero (z1 - z2) (by omega)
    have s3 := HJBounds.int_sq_ge_one_of_ne_zero (z2 - z0) (by omega)
    omega
  · have s1 := HJBounds.int_sq_ge_one_of_ne_zero (z0 - z1) (by omega)
    by_cases h12 : z1 = z2
    · have s2 := int_sq_nonneg (z1 - z2)
      have s3 := HJBounds.int_sq_ge_one_of_ne_zero (z2 - z0) (by omega)
      omega
    · have s2 := HJBounds.int_sq_ge_one_of_ne_zero (z1 - z2) (by omega)
      have s3 := int_sq_nonneg (z2 - z0)
      omega

-- =============================================================================
-- PART III: TWO-SIDED HEX & RHOM SIMPLEX EMBEDDINGS & SLICE IDENTITY
-- =============================================================================

structure Pt3 where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq

def onSimplex3 (n : Int) (p : Pt3) : Prop :=
  0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.c ∧ p.a + p.b + p.c = n

def upCorner3 (u : Pt3) (k : Int) : Pt3 × Pt3 × Pt3 :=
  (⟨u.a + k, u.b, u.c⟩, ⟨u.a, u.b + k, u.c⟩, ⟨u.a, u.b, u.c + k⟩)

def dnCorner3 (y : Pt3) (k : Int) : Pt3 × Pt3 × Pt3 :=
  (⟨y.a, y.b + k, y.c + k⟩, ⟨y.a + k, y.b, y.c + k⟩, ⟨y.a + k, y.b + k, y.c⟩)

def hexEmbed (r x y : Int) : Pt3 := ⟨r + x, r + y, r - x - y⟩

theorem hexEmbed_onSimplex (r x y : Int)
    (hx : -r ≤ x ∧ x ≤ r) (hy : -r ≤ y ∧ y ≤ r) (hxy : -r ≤ x + y ∧ x + y ≤ r) :
    onSimplex3 (3 * r) (hexEmbed r x y) := by
  unfold onSimplex3 hexEmbed
  simp only
  omega

theorem hex_up_corner_eq_simplex_up (r x y k : Int) :
    let u : Pt3 := ⟨r + x, r + y, r - x - y - k⟩
    (hexEmbed r (x + k) y, hexEmbed r x (y + k), hexEmbed r x y) = upCorner3 u k := by
  unfold hexEmbed upCorner3
  simp only [Prod.mk.injEq, Pt3.mk.injEq]
  omega

theorem hex_dn_corner_eq_simplex_dn (r x y k : Int) :
    let yBase : Pt3 := ⟨r + x - k, r + y - k, r - x - y⟩
    (hexEmbed r (x - k) y, hexEmbed r x (y - k), hexEmbed r x y) = dnCorner3 yBase k := by
  unfold hexEmbed dnCorner3
  simp only [Prod.mk.injEq, Pt3.mk.injEq]
  omega

def rhomEmbed (L0 x y : Int) : Pt3 := ⟨x, y, 2 * L0 - x - y⟩

theorem rhomEmbed_onSimplex (L0 x y : Int)
    (hx : 0 ≤ x ∧ x ≤ L0) (hy : 0 ≤ y ∧ y ≤ L0) :
    onSimplex3 (2 * L0) (rhomEmbed L0 x y) := by
  unfold onSimplex3 rhomEmbed
  simp only
  omega

/-- **Two-Sided Slice Edge Coincidence**: On horizontal slice `c = s` (`s ≥ k`), the two vertices
    of downward corner `dnCorner3 ⟨a, b, s - k⟩ k` lying on slice `c = s` are IDENTICAL (in swapped
    order) to the two vertices of upward corner `upCorner3 ⟨a, b, s⟩ k` lying on slice `c = s`. -/
theorem downward_corner_slice_edge_eq_upward (a b s k : Int) :
    let up := upCorner3 ⟨a, b, s⟩ k
    let dn := dnCorner3 ⟨a, b, s - k⟩ k
    dn.1 = up.2.1 ∧ dn.2.1 = up.1 := by
  unfold upCorner3 dnCorner3
  simp only [Pt3.mk.injEq]
  omega

-- =============================================================================
-- PART IV: KERNEL-CHECKED LEMMA-4.3 POWER-RESIDUE BLOCK VERIFICATION
-- =============================================================================

/-- Build bit-packed 4-bit-per-residue `ind_g(x) % h` lookup table in a single GMP `Nat` (`h < 15`),
    storing `1 + (idx % h)` at bit offset `4 * x` and leaving `0` reserved for `x = 0`. -/
def buildPackedModH (q g h : Nat) : Nat :=
  let rec go (fuel idx x mask : Nat) : Nat :=
    match fuel with
    | 0 => mask
    | fuel' + 1 =>
      let cls1 := 1 + (idx % h)
      go fuel' (idx + 1) ((x * g) % q) (mask ||| (cls1 <<< (4 * x)))
  go (q - 1) 0 1 0

/-- Pure-kernel decidable Lemma-4.3 check: for every `y ∈ Z_q`, the nonzero elements of
    `y + S (mod q)` cover all `h` cosets of `ind_g (mod h)` (`2 ≤ h < 15`), certifying
    every choice of shift `c ∈ Z_h` and zero-value `z₀ = m(0) ∈ Z_h`. -/
def checkPowerResidueAllZ0 (q h g : Nat) (S : List Nat) : Bool :=
  if h < 2 || h ≥ 15 || q < 3 then false
  else
    let packed := buildPackedModH q g h
    (List.range q).all fun y =>
      (List.range h).all fun target =>
        S.any fun s =>
          let v := (y + s) % q
          v != 0 && ((packed >>> (4 * v)) &&& 15) == target + 1

/-- Kernel-verified new block `PR_t11_h4_q113` (`t=11, h=4, q=113`, lifting `HJ(11,4..6)`). -/
theorem block_PR_t11_h4_q113_valid :
    checkPowerResidueAllZ0 113 4 3 [0, 1, 7, 18, 42, 43, 47, 48, 59, 78, 84] = true := by
  decide

/-- Kernel-verified new block `PR_t12_h4_q181` (`t=12, h=4, q=181`). -/
theorem block_PR_t12_h4_q181_valid :
    checkPowerResidueAllZ0 181 4 2 [0, 55, 65, 96, 117, 132, 134, 145, 150, 151, 167, 171] = true := by
  decide

/-- Kernel-verified world-record block `PR_t19_h7_q71` (`t=19, h=7, q=71`, lifting `HJ(19,7)`). -/
theorem block_PR_t19_h7_q71_valid :
    checkPowerResidueAllZ0 71 7 7 [0, 7, 10, 18, 23, 25, 26, 27, 29, 30, 37, 50, 52, 57, 58, 61, 66, 69, 70] = true := by
  decide

-- =============================================================================
-- PART V: 2-ORBIT QUOTIENT INVARIANCE, KNESER PALETTE, VENN S3, DUP & SHELAH
-- =============================================================================

/-- **2-Orbit `μ_{d₀}` Quotient Character Invariance & Odd-Coset Parity Flip**:
    Multiplying by `ζ ∈ ker(χ)` preserves color parity identically while multiplying by `gʲ`
    (`χ(gʲ) % 2 = 1`) flips parity, grounding the 1D-FFT quotient reduction for `t = 15, 19, 20`. -/
theorem two_orbit_quotient_color_invariance
    (chi : Nat → Nat)
    (hmul : ∀ a b : Nat, chi (a * b) % 2 = (chi a + chi b) % 2)
    (zeta gj v : Nat)
    (hzeta : chi zeta % 2 = 0)
    (hgj : chi gj % 2 = 1) :
    chi (zeta * v) % 2 = chi v % 2 ∧ chi (gj * v) % 2 = (1 + chi v) % 2 := by
  have hz := hmul zeta v
  have hg := hmul gj v
  omega

/-- **Kneser Disjoint-Palette Blow-Up Obstruction**:
    If a palette assignment has empty color intersection along `{topCol s | s ∈ S}`,
    no color `γ < r` can agree across all vertices `s ∈ S`. -/
theorem kneser_palette_disjoint_no_mono
    (r : Nat)
    (S : List Nat)
    (topCol : Nat → Nat)
    (pal : Nat → Nat → Bool)
    (hdisj : ∀ γ : Nat, γ < r → ∃ s ∈ S, pal (topCol s) γ = false)
    (col : Nat → Nat)
    (hpal : ∀ s ∈ S, pal (topCol s) (col s) = true)
    (γ : Nat) (hγ : γ < r) :
    ¬ (∀ s ∈ S, col s = γ) := by
  intro hmono
  rcases hdisj γ hγ with ⟨s, hs, hfalse⟩
  have htrue := hpal s hs
  have hcs := hmono s hs
  rw [hcs] at htrue
  rw [htrue] at hfalse
  contradiction

def sort2 (a b : Nat) : Nat × Nat :=
  if a ≤ b then (a, b) else (b, a)

def sort3 (a b c : Nat) : Nat × Nat × Nat :=
  let (x, y) := sort2 a b
  let (y', z) := sort2 y c
  let (x', y'') := sort2 x y'
  (x', y'', z)

/-- **`S₃` Orbit Reduction & Unique Interior Case (`T10_s6_p ≥ 3`)**:
    Canonical sorting of 3-color multiplicity signatures under `S₃` preserves order and total count
    while isolating the unique symmetric interior partition `(1, 1, 1)` when `a + b + c = 3`. -/
theorem venn_s3_unique_interior_case (a b c : Nat) :
    let s := sort3 a b c
    s.1 ≤ s.2.1 ∧ s.2.1 ≤ s.2.2 ∧ s.1 + s.2.1 + s.2.2 = a + b + c ∧
    (a + b + c = 3 → s = (0, 0, 3) ∨ s = (0, 1, 2) ∨ s = (1, 1, 1)) := by
  unfold sort3 sort2
  split <;> split <;> split <;> omega

def linePoint (n : Nat) (wild : Fin n → Bool) (passive : Fin n → Nat) (a : Nat) (i : Fin n) : Nat :=
  if wild i then a else passive i

/-- **Coordinate Duplication Comb-Line Preservation**:
    Pulling back words along any coordinate map `idx : Fin m → Fin n` (including coordinate
    duplication) preserves combinatorial line evaluation pointwise for every letter `a`. -/
theorem coord_dup_preserves_comb_line {m n : Nat} (idx : Fin m → Fin n)
    (wild : Fin n → Bool) (passive : Fin n → Nat) (a : Nat) (j : Fin m) :
    linePoint m (fun k => wild (idx k)) (fun k => passive (idx k)) a j =
      linePoint n wild passive a (idx j) := by
  rfl

/-- **Shelah Base `(t - 1)`-Step**:
    Any pair of distinct colors witnessed on the restricted alphabet `[t - 1]` automatically
    witnesses non-monochromaticity on the full alphabet `[t]`. -/
theorem shelah_base_t_minus_1_step (t : Nat) (col : Nat → Nat)
    (hpair : ∃ a b : Nat, a < t - 1 ∧ b < t - 1 ∧ col a ≠ col b) :
    ∃ a b : Nat, a < t ∧ b < t ∧ col a ≠ col b := by
  rcases hpair with ⟨a, b, ha, hb, hne⟩
  exact ⟨a, b, by omega, by omega, hne⟩

end HJBounds.BreakthroughsFormal
