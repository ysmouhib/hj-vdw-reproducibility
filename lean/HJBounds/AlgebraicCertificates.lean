import HJBounds.RadixAndBlowUp

/-!
# HJBounds.AlgebraicCertificates

Executable Lean 4.35.0 certificate verifiers for:
  1. All 23 Subgroup `m`-Fold Cyclic Zipper certificates (`verifyMfoldZipper`), checking both
     Condition `(Z)` and Condition `(G)` (`s₁ = ε₁ = 0`, and `qε₂, …, qεₜ mod m` not all equal
     for `1 ≤ q < m`), including the direct algebraic records `HJ(4, 5) ≥ 1,556`,
     `HJ(4, 6) ≥ 3,838`, `HJ(4, 7) ≥ 4,908`, `HJ(4, 8) ≥ 14,373`, `HJ(4, 9) ≥ 22,468`,
     `HJ(5, 7) ≥ 16,374`, and `HJ(5, 8) ≥ 14,217`.
  2. 55 Higher Power-Residue Polychromatic Blocks (`t = 6..22`, `h = 3..9`, including
     septimic `h = 7`, octic `h = 8`, and nonic `h = 9` safe-prime blocks) underlying
     the Decoupled Simplex Blow-Up records (`verifyPolychromaticBlock`).

Note on axiom hygiene: This optional module uses `native_decide` for fast evaluation over primes up
to `p = 19,507`. All core theoretical and witness modules imported by `HJBounds.lean` use strictly
pure kernel `decide` (ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).
-/

namespace HJBounds.AlgebraicCertificates

/-- Modular exponentiation `(base ^ exp) % mod`. -/
def powMod (base exp mod : Nat) : Nat :=
  if mod <= 1 then 0
  else
    let rec loop (fuel b e acc : Nat) : Nat :=
      match fuel with
      | 0 => acc
      | fuel' + 1 =>
        if e == 0 then acc
        else
          let acc' := if e % 2 == 1 then (acc * b) % mod else acc
          loop fuel' ((b * b) % mod) (e / 2) acc'
    loop (exp + 1) (base % mod) exp 1

/-- Trial-division primality test up to `√n`. -/
def isPrime (n : Nat) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else
    let rec check (fuel d : Nat) : Bool :=
      match fuel with
      | 0 => true
      | fuel' + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else check fuel' (d + 2)
    check n 3

/-- Extract distinct prime factors of `n`. -/
def primeFactors (n : Nat) : List Nat :=
  let rec loop (fuel m d : Nat) (acc : List Nat) : List Nat :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      if m <= 1 then acc
      else if d * d > m then
        if acc.contains m then acc else m :: acc
      else if m % d == 0 then
        let acc' := if acc.contains d then acc else d :: acc
        loop fuel' (m / d) d acc'
      else
        loop fuel' m (if d == 2 then 3 else d + 2) acc
  loop (n + 1) n 2 []

/-- Check whether `g` is a primitive root modulo prime `p`. -/
def isPrimitiveRoot (p g : Nat) : Bool :=
  if g < 1 || g >= p then false
  else
    let pfs := primeFactors (p - 1)
    pfs.all (fun q => powMod g ((p - 1) / q) p != 1)

/-- Build the `r`-th power character table `χ[x] = ind_g(x) % r` for `x ∈ F_p`. -/
def buildChiTable (p r g : Nat) : Array Nat :=
  let init := Array.replicate p r
  let rec fill (fuel exp x : Nat) (arr : Array Nat) : Array Nat :=
    match fuel with
    | 0 => arr
    | fuel' + 1 =>
      let arr' := arr.set! x (exp % r)
      fill fuel' (exp + 1) ((x * g) % p) arr'
  fill (p - 1) 0 1 init

/-- Check if a list has at least `k` distinct elements. -/
def hasAtLeastKDistinct (xs : List Nat) (k : Nat) : Bool :=
  let distinct := xs.foldl (fun acc x => if acc.contains x then acc else x :: acc) []
  distinct.length >= k

/-- Full executable verifier for Conditions `(Z_{p,r}^{(m)})` and `(G)` plus CRT lift congruences. -/
def verifyMfoldZipper (t r m p g : Nat) (S eps : List Nat) : Bool :=
  if !(isPrime p) then false
  else if (p - 1) % r != 0 || r % m != 0 || m == 0 || t < 3 then false
  else if !(isPrimitiveRoot p g) then false
  else if S.length != t || eps.length != t then false
  else if S.headD 1 != 0 || eps.headD 1 != 0 then false
  else if !(hasAtLeastKDistinct S t) || !(S.all (· < p)) || !(eps.all (· < m)) then false
  else
    let condGOk : Bool :=
      if m == 1 then
        true
      else
        let gEps := eps.foldl (fun acc e => Nat.gcd acc e) m
        gEps == 1 &&
          (List.range (m - 1)).all fun qm1 =>
            let q := qm1 + 1
            hasAtLeastKDistinct (eps.tail.map (fun e => (q * e) % m)) 2
    if !condGOk then false
    else
      let chi := buildChiTable p r g
      let step := r / m
      let pairs := List.zip S eps
      let translatesOk := (List.range p).all fun y =>
        (List.range m).all fun q =>
          let cols := pairs.filterMap fun (s, e) =>
            let z := (y + s) % p
            if z == 0 then none
            else some ((chi.getD z 0 + step * q * e) % r)
          hasAtLeastKDistinct cols 2
      let crtOk : Bool :=
        if m == 1 then true
        else
          pairs.all fun (s, e) =>
            let w := HJBounds.crtLift p m s e
            w < m * p && w % p == s && w % m == e
      translatesOk && crtOk

/-- Verify that `S ⊆ F_q` meets all `h` power-residue classes under every shift `y ∈ F_q`. -/
def verifyPolychromaticBlock (t h q g : Nat) (S : List Nat) : Bool :=
  if !(isPrime q) || (q - 1) % h != 0 || !(isPrimitiveRoot q g) then false
  else if S.length != t || !(hasAtLeastKDistinct S t) || !(S.all (· < q)) then false
  else
    let chi := buildChiTable q h g
    (List.range q).all fun y =>
      let cols := S.filterMap fun s =>
        let z := (y + s) % q
        if z == 0 then none else some (chi.getD z 0)
      hasAtLeastKDistinct cols h

theorem thm_HJ_4_5_ge_1556 : verifyMfoldZipper 4 5 5 311 17 [0, 1, 22, 23] [0, 1, 2, 3] = true := by native_decide
theorem thm_HJ_4_6_ge_3838 : verifyMfoldZipper 4 6 3 1279 3 [0, 1, 23, 24] [0, 1, 1, 2] = true := by native_decide
theorem thm_HJ_4_3_m3_ge_112 : verifyMfoldZipper 4 3 3 37 2 [0, 1, 2, 36] [0, 0, 1, 2] = true := by native_decide
theorem thm_HJ_4_4_m2_ge_483 : verifyMfoldZipper 4 4 2 241 7 [0, 1, 108, 109] [0, 0, 1, 1] = true := by native_decide
theorem thm_HJ_4_4_m4_ge_405 : verifyMfoldZipper 4 4 4 101 2 [0, 1, 41, 19] [0, 0, 1, 2] = true := by native_decide
theorem thm_HJ_4_6_m2_ge_3495 : verifyMfoldZipper 4 6 2 1747 2 [0, 1, 189, 1559] [0, 0, 1, 1] = true := by native_decide
theorem thm_HJ_4_6_m6_ge_2923 : verifyMfoldZipper 4 6 6 487 3 [0, 1, 358, 359] [0, 1, 2, 3] = true := by native_decide
theorem thm_HJ_5_2_m2_ge_75 : verifyMfoldZipper 5 2 2 37 2 [0, 1, 2, 13, 18] [0, 0, 0, 1, 1] = true := by native_decide
theorem thm_HJ_5_3_m3_ge_1120 : verifyMfoldZipper 5 3 3 373 2 [0, 1, 147, 227, 187] [0, 1, 1, 0, 2] = true := by native_decide
theorem thm_HJ_5_4_m2_ge_4683 : verifyMfoldZipper 5 4 2 2341 7 [0, 1, 680, 1662, 1171] [0, 0, 1, 1, 0] = true := by native_decide
theorem thm_HJ_5_4_m4_ge_4853 : verifyMfoldZipper 5 4 4 1213 2 [0, 1, 268, 946, 607] [0, 0, 1, 3, 0] = true := by native_decide
theorem thm_HJ_5_5_m1_ge_15512 : verifyMfoldZipper 5 5 1 15511 3 [0, 1, 277, 15235, 7756] [0, 0, 0, 0, 0] = true := by native_decide
theorem thm_HJ_5_5_m5_ge_11906 : verifyMfoldZipper 5 5 5 2381 3 [0, 1, 611, 1771, 1191] [0, 1, 0, 1, 3] = true := by native_decide
theorem thm_HJ_5_6_m3_ge_35194 : verifyMfoldZipper 5 6 3 11731 3 [0, 1, 3740, 7992, 5866] [0, 0, 1, 2, 0] = true := by native_decide
theorem thm_HJ_5_6_m6_ge_36439 : verifyMfoldZipper 5 6 6 6073 10 [0, 1, 817, 5257, 3037] [0, 2, 3, 5, 1] = true := by native_decide
theorem thm_HJ_5_6_m2_ge_39015 : verifyMfoldZipper 5 6 2 19507 2 [0, 1, 8253, 11255, 9754] [0, 0, 1, 1, 0] = true := by native_decide
theorem thm_HJ_3_4_m2_ge_27 : verifyMfoldZipper 3 4 2 13 2 [0, 1, 2] [0, 1, 0] = true := by native_decide
theorem thm_HJ_4_4_m4_ge_389 : verifyMfoldZipper 4 4 4 97 5 [0, 1, 2, 28] [0, 1, 2, 0] = true := by native_decide
theorem thm_HJ_4_7_m7_ge_4908 : verifyMfoldZipper 4 7 7 701 2 [0, 1, 426, 427] [0, 1, 2, 3] = true := by native_decide
theorem thm_HJ_4_8_m4_ge_14373 : verifyMfoldZipper 4 8 4 3593 3 [0, 1, 1299, 1300] [0, 1, 1, 2] = true := by native_decide
theorem thm_HJ_4_9_m3_ge_22468 : verifyMfoldZipper 4 9 3 7489 7 [0, 1, 5639, 5640] [0, 1, 1, 2] = true := by native_decide
theorem thm_HJ_5_7_m7_ge_16374 : verifyMfoldZipper 5 7 7 2339 2 [0, 1796, 2099, 699, 530] [0, 0, 0, 1, 2] = true := by native_decide
theorem thm_HJ_5_8_m8_ge_14217 : verifyMfoldZipper 5 8 8 1777 5 [0, 1562, 984, 5, 994] [0, 0, 0, 1, 2] = true := by native_decide

/-- Negative control: `S = [0, 1, 2, 3] ⊆ F_13` with `ε = [0, 1, 3, 1] ∈ Z_4^4` satisfies Condition `(Z)`
    and `gcd(ε₂, ε₃, ε₄, 4) = 1`, yet violates Condition `(G)` at `q = 2` (`2 · [1, 3, 1] ≡ [2, 2, 2] mod 4`). -/
theorem thm_zipper_missing_G_rejected : verifyMfoldZipper 4 4 4 13 2 [0, 1, 2, 3] [0, 1, 3, 1] = false := by native_decide

theorem thm_poly_block_6_3_13 : verifyPolychromaticBlock 6 3 13 2 [0, 1, 2, 3, 6, 10] = true := by native_decide
theorem thm_poly_block_7_3_37 : verifyPolychromaticBlock 7 3 37 2 [0, 1, 4, 9, 24, 29, 33] = true := by native_decide
theorem thm_poly_block_8_3_109 : verifyPolychromaticBlock 8 3 109 6 [0, 1, 6, 12, 21, 81, 92, 94] = true := by native_decide
theorem thm_poly_block_8_4_13 : verifyPolychromaticBlock 8 4 13 2 [0, 1, 2, 3, 4, 5, 8, 10] = true := by native_decide
theorem thm_poly_block_9_3_241 : verifyPolychromaticBlock 9 3 241 7 [0, 1, 23, 61, 127, 165, 184, 229, 238] = true := by native_decide
theorem thm_poly_block_10_3_499 : verifyPolychromaticBlock 10 3 499 7 [0, 1, 52, 71, 135, 254, 285, 328, 335, 371] = true := by native_decide
theorem thm_poly_block_9_4_37 : verifyPolychromaticBlock 9 4 37 2 [0, 1, 9, 13, 19, 21, 27, 30, 31] = true := by native_decide
theorem thm_poly_block_10_4_61 : verifyPolychromaticBlock 10 4 61 2 [0, 1, 22, 27, 30, 32, 35, 49, 52, 57] = true := by native_decide
theorem thm_poly_block_11_4_89 : verifyPolychromaticBlock 11 4 89 3 [0, 5, 22, 29, 37, 41, 48, 52, 60, 67, 84] = true := by native_decide
theorem thm_poly_block_12_4_113 : verifyPolychromaticBlock 12 4 113 3 [12, 27, 36, 39, 43, 56, 57, 70, 74, 77, 86, 101] = true := by native_decide
theorem thm_poly_block_13_4_137 : verifyPolychromaticBlock 13 4 137 3 [0, 35, 37, 46, 53, 59, 63, 74, 78, 84, 91, 100, 102] = true := by native_decide
theorem thm_poly_block_14_4_257 : verifyPolychromaticBlock 14 4 257 3 [68, 77, 84, 88, 97, 116, 117, 140, 141, 160, 169, 173, 180, 189] = true := by native_decide
theorem thm_poly_block_15_4_313 : verifyPolychromaticBlock 15 4 313 10 [0, 13, 50, 66, 82, 114, 131, 154, 159, 182, 199, 231, 247, 263, 300] = true := by native_decide
theorem thm_poly_block_13_5_71 : verifyPolychromaticBlock 13 5 71 7 [0, 8, 11, 14, 18, 30, 35, 36, 41, 53, 57, 60, 63] = true := by native_decide
theorem thm_poly_block_14_5_71 : verifyPolychromaticBlock 14 5 71 7 [4, 6, 8, 13, 25, 26, 34, 37, 45, 46, 58, 63, 65, 67] = true := by native_decide
theorem thm_poly_block_15_5_71 : verifyPolychromaticBlock 15 5 71 7 [0, 3, 4, 5, 9, 13, 16, 23, 48, 55, 58, 62, 66, 67, 68] = true := by native_decide
theorem thm_poly_block_16_5_131 : verifyPolychromaticBlock 16 5 131 2 [10, 16, 36, 39, 41, 54, 55, 61, 70, 76, 77, 90, 92, 95, 115, 121] = true := by native_decide
theorem thm_poly_block_17_5_151 : verifyPolychromaticBlock 17 5 151 6 [0, 9, 17, 30, 33, 47, 63, 72, 73, 78, 79, 88, 104, 118, 121, 134, 142] = true := by native_decide
theorem thm_poly_block_18_5_241 : verifyPolychromaticBlock 18 5 241 7 [17, 23, 29, 55, 58, 75, 76, 77, 105, 136, 164, 165, 166, 183, 186, 212, 218, 224] = true := by native_decide
theorem thm_poly_block_13_6_19 : verifyPolychromaticBlock 13 6 19 2 [0, 1, 3, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18] = true := by native_decide
theorem thm_poly_block_14_6_31 : verifyPolychromaticBlock 14 6 31 3 [1, 2, 6, 7, 8, 9, 13, 18, 22, 23, 24, 25, 29, 30] = true := by native_decide
theorem thm_poly_block_15_6_67 : verifyPolychromaticBlock 15 6 67 2 [8, 15, 22, 26, 28, 29, 31, 35, 37, 38, 44, 49, 51, 56, 58] = true := by native_decide
theorem thm_poly_block_16_6_79 : verifyPolychromaticBlock 16 6 79 3 [3, 5, 10, 12, 20, 25, 26, 28, 51, 53, 54, 59, 67, 69, 74, 76] = true := by native_decide
theorem thm_poly_block_17_6_157 : verifyPolychromaticBlock 17 6 157 5 [2, 12, 27, 47, 51, 55, 62, 65, 97, 98, 107, 111, 115, 130, 135, 150, 152] = true := by native_decide
theorem thm_poly_block_18_6_199 : verifyPolychromaticBlock 18 6 199 3 [7, 19, 28, 31, 40, 57, 68, 92, 99, 100, 107, 131, 142, 159, 168, 171, 180, 192] = true := by native_decide
theorem thm_poly_block_14_5_101 : verifyPolychromaticBlock 14 5 101 2 [1, 7, 24, 26, 39, 48, 57, 63, 64, 76, 79, 95, 96, 97] = true := by native_decide
theorem thm_poly_block_15_5_151 : verifyPolychromaticBlock 15 5 151 6 [14, 31, 38, 44, 53, 61, 91, 92, 95, 97, 105, 128, 129, 132, 138] = true := by native_decide
theorem thm_poly_block_16_5_211 : verifyPolychromaticBlock 16 5 211 2 [5, 22, 46, 48, 51, 64, 102, 124, 130, 133, 135, 146, 184, 197, 200, 208] = true := by native_decide
theorem thm_poly_block_17_5_311 : verifyPolychromaticBlock 17 5 311 17 [3, 5, 6, 23, 91, 125, 147, 151, 160, 187, 203, 213, 239, 246, 275, 278, 296] = true := by native_decide
theorem thm_poly_block_18_5_401 : verifyPolychromaticBlock 18 5 401 3 [26, 35, 51, 65, 67, 171, 178, 192, 214, 216, 297, 303, 305, 308, 317, 327, 341, 366] = true := by native_decide
theorem thm_poly_block_18_4_1321 : verifyPolychromaticBlock 18 4 1321 13 [60, 168, 215, 236, 348, 469, 486, 493, 759, 815, 1029, 1037, 1052, 1079, 1094, 1146, 1225, 1303] = true := by native_decide
theorem thm_poly_block_12_3_1213 : verifyPolychromaticBlock 12 3 1213 2 [4, 199, 249, 268, 298, 502, 723, 874, 913, 1007, 1011, 1199] = true := by native_decide
theorem thm_poly_block_13_3_1759 : verifyPolychromaticBlock 13 3 1759 6 [48, 72, 467, 487, 538, 542, 910, 929, 1070, 1367, 1380, 1499, 1558] = true := by native_decide
theorem thm_poly_block_14_3_2557 : verifyPolychromaticBlock 14 3 2557 2 [48, 88, 509, 681, 692, 1086, 1263, 1520, 1608, 1828, 1836, 1901, 2263, 2555] = true := by native_decide
theorem thm_poly_block_17_3_9619 : verifyPolychromaticBlock 17 3 9619 2 [404, 1024, 3178, 3239, 3438, 4057, 4200, 4315, 4599, 4634, 5339, 5593, 6133, 6192, 6589, 8608, 8996] = true := by native_decide

theorem thm_poly_block_16_7_29 : verifyPolychromaticBlock 16 7 29 2 [0, 1, 3, 4, 5, 7, 9, 10, 12, 13, 15, 17, 18, 19, 21, 22] = true := by native_decide

theorem thm_poly_block_17_7_43 : verifyPolychromaticBlock 17 7 43 3 [2, 5, 6, 7, 11, 12, 13, 14, 20, 23, 25, 29, 31, 33, 37, 39, 42] = true := by native_decide

theorem thm_poly_block_18_7_43 : verifyPolychromaticBlock 18 7 43 3 [0, 2, 5, 7, 9, 13, 21, 22, 23, 24, 27, 28, 29, 30, 33, 35, 40, 41] = true := by native_decide

theorem thm_poly_block_12_6_13 : verifyPolychromaticBlock 12 6 13 2 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12] = true := by native_decide

theorem thm_poly_block_12_5_31 : verifyPolychromaticBlock 12 5 31 3 [0, 4, 5, 7, 9, 10, 13, 15, 17, 23, 27, 28] = true := by native_decide

theorem thm_poly_block_10_5_11 : verifyPolychromaticBlock 10 5 11 2 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] = true := by native_decide

theorem thm_poly_block_16_8_17 : verifyPolychromaticBlock 16 8 17 3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] = true := by native_decide

theorem thm_poly_block_17_8_17 : verifyPolychromaticBlock 17 8 17 3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] = true := by native_decide

theorem thm_poly_block_18_9_19 : verifyPolychromaticBlock 18 9 19 2 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] = true := by native_decide
theorem thm_poly_block_11_4_113 : verifyPolychromaticBlock 11 4 113 3 [0, 1, 7, 18, 42, 43, 47, 48, 59, 78, 84] = true := by native_decide
theorem thm_poly_block_12_4_181 : verifyPolychromaticBlock 12 4 181 2 [0, 55, 65, 96, 117, 132, 134, 145, 150, 151, 167, 171] = true := by native_decide
theorem thm_poly_block_12_4_229 : verifyPolychromaticBlock 12 4 229 6 [0, 1, 3, 7, 9, 105, 107, 114, 122, 151, 205, 212] = true := by native_decide
theorem thm_poly_block_16_5_281 : verifyPolychromaticBlock 16 5 281 3 [0, 1, 48, 62, 84, 119, 122, 129, 140, 153, 160, 189, 198, 214, 220, 234] = true := by native_decide
theorem thm_poly_block_16_6_103 : verifyPolychromaticBlock 16 6 103 5 [0, 1, 6, 20, 23, 32, 37, 43, 49, 50, 60, 67, 73, 78, 87, 90] = true := by native_decide
theorem thm_poly_block_18_6_211 : verifyPolychromaticBlock 18 6 211 2 [0, 1, 10, 21, 32, 36, 38, 49, 53, 64, 86, 124, 131, 135, 141, 155, 166, 172] = true := by native_decide
theorem thm_poly_block_19_7_71 : verifyPolychromaticBlock 19 7 71 7 [0, 7, 10, 18, 23, 25, 26, 27, 29, 30, 37, 50, 52, 57, 58, 61, 66, 69, 70] = true := by native_decide
theorem thm_poly_block_21_7_127 : verifyPolychromaticBlock 21 7 127 3 [0, 1, 6, 31, 32, 37, 38, 40, 49, 63, 64, 69, 70, 72, 93, 95, 96, 101, 102, 109, 125] = true := by native_decide
theorem thm_poly_block_21_8_73 : verifyPolychromaticBlock 21 8 73 5 [0, 1, 4, 9, 10, 16, 20, 28, 32, 38, 39, 44, 47, 48, 49, 57, 58, 62, 63, 64, 72] = true := by native_decide
theorem thm_poly_block_22_7_211 : verifyPolychromaticBlock 22 7 211 2 [0, 1, 5, 7, 42, 52, 56, 59, 72, 92, 94, 108, 117, 126, 135, 141, 169, 182, 187, 195, 204, 206] = true := by native_decide
theorem thm_poly_block_22_8_89 : verifyPolychromaticBlock 22 8 89 3 [0, 1, 4, 10, 11, 13, 19, 27, 32, 33, 43, 45, 50, 56, 57, 60, 64, 68, 74, 79, 81, 87] = true := by native_decide

end HJBounds.AlgebraicCertificates
