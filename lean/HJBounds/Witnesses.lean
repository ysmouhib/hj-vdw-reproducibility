import HJBounds.Basic

/-!
# HJBounds.Witnesses

Direct Lean 4 kernel-verified (`decide`, ZERO `native_decide`, ZERO `sorry`) lower-bound witnesses:
  1. **`hj42_ge_14_oneweight`**: 79-bit one-weight palette `ω = (0, 1, 5, 6)` on `[4]^13`,
     formally proving `HJLower 4 2 13` (i.e., `HJ(4, 2) ≥ HJ_ow(4, 2) ≥ 14`).
  2. **`hj42_c4flip_ge_14`**: 560-cell `C_4`-flip symmetric colouring on `T_13^(4)`,
     formally verifying BOTH zero monochromatic corners across all 1,820 corners AND
     exact `C_4`-flip equivariance `c(b, c, d, a) = !c(a, b, c, d)` across all 560 cells
     (another proof of `HJ(4, 2) ≥ 14`; a 64-cube 2WL RUP-verified CaDiCaL 1.9.5 run finds no
     such colouring of `T_14^(4)`, while the class is empty whenever `4 ∣ n` and is not monotone
     in `n`, so no threshold `HJ_{C_4-flip}(4, 2) = 14` is claimed).
  3. **`hj33_sym_ge_22`**: 253-cell 3-colouring on `T_21^(3)`,
     formally proving `HJLower 3 3 21` (i.e., `HJ(3, 3) ≥ HJ_sym(3, 3) ≥ 22`).

All lookup tables are bit-packed into single `Nat` constants so Lean's GMP kernel evaluates
bit lookups in O(1) time without list traversal, while remaining 100% pure kernel `decide`.
-/

namespace HJBounds

/-- Bounded universal quantifier over `{0, ..., n - 1}` with recursion depth `n` (zero list allocation). -/
def allLt (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | m + 1 => f m && allLt m f

theorem allLt_spec (n : Nat) (f : Nat → Bool) (h : allLt n f = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ m ih =>
    simp only [allLt, Bool.and_eq_true] at h
    intro i hi
    by_cases heq : i = m
    · subst heq; exact h.1
    · exact ih h.2 i (by omega)

def boolToFin2 (b : Bool) : Fin 2 :=
  if b then ⟨1, by decide⟩ else ⟨0, by decide⟩

theorem boolToFin2_inj {x y : Bool} (h : boolToFin2 x = boolToFin2 y) : x = y := by
  cases x <;> cases y <;> simp_all [boolToFin2]

/-- Extract bit `i` of a bit-packed `Nat` as a `Bool`. -/
def bitAt (bits i : Nat) : Bool :=
  ((bits >>> i) &&& 1) == 1

/-! ## 1. One-Weight Witness for `HJ(4, 2) ≥ 14` (`ω = (0, 1, 5, 6)`) -/

def ow42Weight : Fin 4 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 6

/-- Bit-packed 79-bit palette from `certificates/simplex/WCERT_t4r2n13_0-1-5-6.json`. -/
def ow42Bits : Nat := 0x53c89e54f2a7953c89e4

def ow42Palette (x : Nat) : Fin 2 :=
  boolToFin2 (bitAt ow42Bits x)

/-- Exhaustive kernel check: NO homothet `{b, b+k, b+5k, b+6k}` with `1 ≤ k ≤ 13` and
    `0 ≤ b ≤ 6*(13-k)` is monochromatic in `ow42Bits`. -/
def checkOW42 : Bool :=
  allLt 13 fun km1 =>
    let k := km1 + 1
    let maxB := 6 * (13 - k)
    allLt (maxB + 1) fun b =>
      let c0 := bitAt ow42Bits b
      let c1 := bitAt ow42Bits (b + k)
      let c2 := bitAt ow42Bits (b + 5 * k)
      let c3 := bitAt ow42Bits (b + 6 * k)
      !(c0 == c1 && c1 == c2 && c2 == c3)

theorem checkOW42_true : checkOW42 = true := by decide

/-- **Formal Theorem (`HJ(4, 2) ≥ 14`)**: There exists a line-free one-weight 2-colouring of `[4]^13`. -/
theorem hj42_ge_14_oneweight : HJLower 4 2 13 := by
  apply oneWeight_lift ow42Weight ow42Palette
  intro k base hk hsum hmono
  obtain ⟨col, hcol⟩ := hmono
  have hsum_exp : base ⟨0, by decide⟩ + base ⟨1, by decide⟩ +
                  base ⟨2, by decide⟩ + base ⟨3, by decide⟩ + k = 13 := by
    have h' : base ⟨0, by decide⟩ + (base ⟨1, by decide⟩ + (base ⟨2, by decide⟩ + base ⟨3, by decide⟩)) + k = 13 := by
      simpa [List.finRange] using hsum
    omega
  have h1 := allLt_spec 13 _ checkOW42_true (k - 1) (by omega)
  have hkm1 : k - 1 + 1 = k := by omega
  rw [hkm1] at h1
  let b := ((List.finRange 4).map (fun j => ow42Weight j * base j)).sum
  have hb_def : b = base ⟨1, by decide⟩ + 5 * base ⟨2, by decide⟩ + 6 * base ⟨3, by decide⟩ := by
    have h' : b = base ⟨1, by decide⟩ + (5 * base ⟨2, by decide⟩ + 6 * base ⟨3, by decide⟩) := by
      simp [b, List.finRange, ow42Weight]
    omega
  have h2 := allLt_spec (6 * (13 - k) + 1) _ h1 b (by omega)
  have heq01 : bitAt ow42Bits b = bitAt ow42Bits (b + k) := by
    apply boolToFin2_inj
    have h0 : boolToFin2 (bitAt ow42Bits b) = col := by
      simpa [ow42Palette, ow42Weight, b] using hcol ⟨0, by decide⟩
    have h1' : boolToFin2 (bitAt ow42Bits (b + k)) = col := by
      simpa [ow42Palette, ow42Weight, b] using hcol ⟨1, by decide⟩
    exact h0.trans h1'.symm
  have heq12 : bitAt ow42Bits (b + k) = bitAt ow42Bits (b + 5 * k) := by
    apply boolToFin2_inj
    have h1' : boolToFin2 (bitAt ow42Bits (b + k)) = col := by
      simpa [ow42Palette, ow42Weight, b] using hcol ⟨1, by decide⟩
    have h2' : boolToFin2 (bitAt ow42Bits (b + 5 * k)) = col := by
      have hm : k * 5 = 5 * k := Nat.mul_comm k 5
      simpa [ow42Palette, ow42Weight, b, hm] using hcol ⟨2, by decide⟩
    exact h1'.trans h2'.symm
  have heq23 : bitAt ow42Bits (b + 5 * k) = bitAt ow42Bits (b + 6 * k) := by
    apply boolToFin2_inj
    have h2' : boolToFin2 (bitAt ow42Bits (b + 5 * k)) = col := by
      have hm : k * 5 = 5 * k := Nat.mul_comm k 5
      simpa [ow42Palette, ow42Weight, b, hm] using hcol ⟨2, by decide⟩
    have h3' : boolToFin2 (bitAt ow42Bits (b + 6 * k)) = col := by
      have hm : k * 6 = 6 * k := Nat.mul_comm k 6
      simpa [ow42Palette, ow42Weight, b, hm] using hcol ⟨3, by decide⟩
    exact h2'.trans h3'.symm
  simp [heq01, heq12, heq23] at h2

/-! ## 2. `C_4`-Flip Symmetric Witness on `T_13^(4)` (another proof of `HJ(4, 2) ≥ 14`) -/

/-- Bit-packed 560-bit `C_4`-flip colouring from `certificates/simplex/CERT_t13c4_cms.json`. -/
def t13C4Bits : Nat :=
  0xe6e9ac170c530d736c32339b61dd614ceb0eab01afa2ec1bac06aecb86ac1a6c86ead61878dd8355b0cddac30dd8f1ab06bb619ab5861bb7602b1ab87ab611b95c61bb76361a

/-- Closed-form lexicographic index of `(a, b, c, 13-a-b-c) ∈ T_13^(4)`. -/
def idxT13 (a b c : Nat) : Nat :=
  let m := 13 - a
  (560 - (14 - a) * (15 - a) * (16 - a) / 6) + b * (2 * (m + 1) - b + 1) / 2 + c

def t13C4Color (a b c : Nat) : Bool :=
  bitAt t13C4Bits (idxT13 a b c)

/-- Kernel check of ALL 1,820 corners in `T_13^(4)`: zero monochromatic corners. -/
def checkT13Corners : Bool :=
  allLt 13 fun km1 =>
    let k := km1 + 1
    let rem := 13 - k
    allLt (rem + 1) fun a =>
      allLt (rem + 1 - a) fun b =>
        allLt (rem + 1 - a - b) fun c =>
          let x0 := t13C4Color (a + k) b c
          let x1 := t13C4Color a (b + k) c
          let x2 := t13C4Color a b (c + k)
          let x3 := t13C4Color a b c
          !(x0 == x1 && x1 == x2 && x2 == x3)

/-- Kernel check of EXACT `C_4`-flip equivariance `c(b, c, d, a) = !c(a, b, c, d)` on ALL 560 cells. -/
def checkT13C4Equiv : Bool :=
  allLt 14 fun a =>
    allLt (14 - a) fun b =>
      allLt (14 - a - b) fun c =>
        let d := 13 - a - b - c
        t13C4Color b c d == !(t13C4Color a b c)

theorem checkT13Corners_true : checkT13Corners = true := by decide

theorem checkT13C4Equiv_true : checkT13C4Equiv = true := by decide

/-- **Formal Theorem (`HJ(4, 2) ≥ 14` via a `C_4`-flip symmetric colouring)**:
    There exists a `C_4`-flip symmetric line-free 2-colouring of `[4]^13`. -/
theorem hj42_c4flip_ge_14 : HJLower 4 2 13 := by
  let f : (Fin 4 → Nat) → Fin 2 := fun v =>
    boolToFin2 (t13C4Color (v ⟨0, by decide⟩) (v ⟨1, by decide⟩) (v ⟨2, by decide⟩))
  apply simplex_lift f
  intro k base hk hsum hmono
  obtain ⟨col, hcol⟩ := hmono
  have hsum_exp : base ⟨0, by decide⟩ + base ⟨1, by decide⟩ +
                  base ⟨2, by decide⟩ + base ⟨3, by decide⟩ + k = 13 := by
    have h' : base ⟨0, by decide⟩ + (base ⟨1, by decide⟩ + (base ⟨2, by decide⟩ + base ⟨3, by decide⟩)) + k = 13 := by
      simpa [List.finRange] using hsum
    omega
  have h1 := allLt_spec 13 _ checkT13Corners_true (k - 1) (by omega)
  have hkm1 : k - 1 + 1 = k := by omega
  rw [hkm1] at h1
  let a := base ⟨0, by decide⟩
  let b := base ⟨1, by decide⟩
  let c := base ⟨2, by decide⟩
  have h2 := allLt_spec (13 - k + 1) _ h1 a (by omega)
  have h3 := allLt_spec (13 - k + 1 - a) _ h2 b (by omega)
  have h4 := allLt_spec (13 - k + 1 - a - b) _ h3 c (by omega)
  have hc0 : boolToFin2 (t13C4Color (a + k) b c) = col := by simpa [f, a, b, c] using hcol ⟨0, by decide⟩
  have hc1 : boolToFin2 (t13C4Color a (b + k) c) = col := by simpa [f, a, b, c] using hcol ⟨1, by decide⟩
  have hc2 : boolToFin2 (t13C4Color a b (c + k)) = col := by simpa [f, a, b, c] using hcol ⟨2, by decide⟩
  have hc3 : boolToFin2 (t13C4Color a b c) = col := by simpa [f, a, b, c] using hcol ⟨3, by decide⟩
  have heq01 := boolToFin2_inj (hc0.trans hc1.symm)
  have heq12 := boolToFin2_inj (hc1.trans hc2.symm)
  have heq23 := boolToFin2_inj (hc2.trans hc3.symm)
  simp [heq01, heq12, heq23] at h4

/-! ## 3. Symmetric Witness on `T_21^(3)` (`HJ(3, 3) ≥ HJ_sym(3, 3) ≥ 22`) -/

/-- 2-bit-per-cell packed 253-trit colouring from `certificates/simplex/HJ33_T21_calibration.json`. -/
def t21Trits : Nat :=
  0xa5104518a264904a262552642a412942865284a91106452129090982454a91a29191488a4489099964212a405129a922524924991509209248902924924919

/-- Closed-form lexicographic index of `(a, b, 21-a-b) ∈ T_21^(3)`. -/
def idxT21 (a b : Nat) : Nat :=
  a * (45 - a) / 2 + b

def t21ColorNat (a b : Nat) : Nat :=
  ((t21Trits >>> (2 * idxT21 a b)) &&& 3) % 3

def t21ColorFin (a b : Nat) : Fin 3 :=
  ⟨t21ColorNat a b, Nat.mod_lt _ (by decide)⟩

/-- Kernel check of ALL 1,771 corners in `T_21^(3)`: zero monochromatic corners. -/
def checkT21Corners : Bool :=
  allLt 21 fun km1 =>
    let k := km1 + 1
    let rem := 21 - k
    allLt (rem + 1) fun a =>
      allLt (rem + 1 - a) fun b =>
        let x0 := t21ColorNat (a + k) b
        let x1 := t21ColorNat a (b + k)
        let x2 := t21ColorNat a b
        !(x0 == x1 && x1 == x2)

theorem checkT21Corners_true : checkT21Corners = true := by decide

/-- **Formal Theorem (`HJ(3, 3) ≥ 22`)**:
    There exists a symmetric line-free 3-colouring of `[3]^21`. -/
theorem hj33_sym_ge_22 : HJLower 3 3 21 := by
  let f : (Fin 3 → Nat) → Fin 3 := fun v =>
    t21ColorFin (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)
  apply simplex_lift f
  intro k base hk hsum hmono
  obtain ⟨col, hcol⟩ := hmono
  have hsum_exp : base ⟨0, by decide⟩ + base ⟨1, by decide⟩ + base ⟨2, by decide⟩ + k = 21 := by
    have h' : base ⟨0, by decide⟩ + (base ⟨1, by decide⟩ + base ⟨2, by decide⟩) + k = 21 := by
      simpa [List.finRange] using hsum
    omega
  have h1 := allLt_spec 21 _ checkT21Corners_true (k - 1) (by omega)
  have hkm1 : k - 1 + 1 = k := by omega
  rw [hkm1] at h1
  let a := base ⟨0, by decide⟩
  let b := base ⟨1, by decide⟩
  have h2 := allLt_spec (21 - k + 1) _ h1 a (by omega)
  have h3 := allLt_spec (21 - k + 1 - a) _ h2 b (by omega)
  have hc0 : t21ColorFin (a + k) b = col := by simpa [f, a, b] using hcol ⟨0, by decide⟩
  have hc1 : t21ColorFin a (b + k) = col := by simpa [f, a, b] using hcol ⟨1, by decide⟩
  have hc2 : t21ColorFin a b = col := by simpa [f, a, b] using hcol ⟨2, by decide⟩
  have heq01 : t21ColorNat (a + k) b = t21ColorNat a (b + k) :=
    congrArg Fin.val (hc0.trans hc1.symm)
  have heq12 : t21ColorNat a (b + k) = t21ColorNat a b :=
    congrArg Fin.val (hc1.trans hc2.symm)
  simp [heq01, heq12] at h3

end HJBounds
