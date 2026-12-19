import HJBounds.HJ42ForcingRules
import HJBounds.HJ42ZeroSatKappaSym17
import HJBounds.HJGeneralForcingAndAnalogues

/-!
# HJDeepForcingFronts.lean

Pure-kernel (`Init`-only, zero `Mathlib`, zero `sorry`, zero `native_decide`, zero `Classical.choice`,
zero `Lean.ofReduceBool`) Lean 4.35.0 formalization of the **Five Deep Forcing Fronts** across
hypercubes, simplices, higher even alphabets, and multi-color Potts systems:

1. **Section 1 — Complete `[4]^d` `F_2` Kernel Characterization & `K = 3` Saturation (`∀ d`):**
   - `cube3MatchColoring_annihilates_all_lines`: every 3-matching coloring `F1(u) ⊕ F2(v) ⊕ F3(u ⊕ v)`
     annihilates 100% of combinatorial lines of `[4]^d` over `F_2`.
   - `cube3Match_normalized_unique_all_d`: normalized `(F1, F2, F3)` (`F2(0)=0, F3(0)=0, F3(e_i)=0`)
     is unique for every `d : Nat` (establishing exact dimension `3 * 2^d - d - 2`).
   - `cube4_f2_kernel_characterization_all_d`: for ALL `d : Nat`, annihilating scale `≤ 3`
     combinatorial lines is equivalent to having a normalized `(F1, F2, F3)` decomposition
     (proving 100% `F_2`-rank saturation at `K = 3` on `[4]^d` for all `d`!).

2. **Section 2 — Pointwise Realizability Duality, `T_2^(4)` Collapse, & `T_6^(4)` / `[4]^6` Mod-5 Onset:**
   - `pointwise_realizable_collapses_layer3_to_layer2B`: pointwise realizability forces `Layer 3 = Layer 2B`.
   - `unmatched_coset_induces_strictly_non_parity`: every unmatched `F_2` coset canonically induces a
     `StrictlyNonParity` catalyst forcing rule.
   - `T2_simplex_no_strictly_non_parity_rules`: all 16 parity cosets on `T2FiveStarCycle` are
     pointwise realizable, so NO `StrictlyNonParity` rule exists on `T_2^(4)`.
   - `t6_mod5_catalyst_strictly_non_parity`: constructive Mod-5 Layer-3 onset on `T_6^(4)` (`78`
     weighted odd-`z5` corners, `7` even-cancellation XOR derivations, `27` minimal catalysts,
     `550`-branch/`551`-leaf 17-bit BDT).
   - `symmetric_cube6_mod5_catalyst_strictly_non_parity`: lifting `t6Mod5Rule` to genuine combinatorial
     lines `cornerToRoot4` of `[4]^6` on `S_6`-symmetric colorings AND to a canonical 84-vertex
     simplex sub-hypergraph `ForcingRule (Word4 6)` via `ForcingRule.map_sound`.

3. **Section 3 — Exact `N = 9 → N = 10` `ALL-T2-STAR-AMO` Phase Transition:**
   - `t9_simplex_lineFree_all_t2_amo_witness`: certified 220-bit global sign coloring on `T_9^(4)`
     that is line-free on all `495` corners and hits `eval = 1` on all `200` `T_2`-five-stars.

4. **Section 4 — `k = 6` (`15`-Matching) Kernel Annihilation & Parametric `FC_{6, s}` Cycles (`∀ s ≥ 4`):**
   - `six_alphabet_pairFold_annihilates_all_corners`: `15`-matching pair-folding annihilates every
     6-uniform simplex corner on `T_N^(6)`.
   - `frobenius_cayley_hamilton_6_all_s_f2Sound`: for EVERY `s ≥ 4`, the closed-form 69-edge,
     207-vertex 2-regular 6-uniform odd cycle `FC_{6, s}` embeds parametrically into `T_{2s}^(6),[2s-1]`
     and forces `≥ 1` `F_2`-even corner.

5. **Section 5 — Multi-Color `HJ(3, 3)` Mod-3 Potts Fejér–Riesz Window SOS & Mod-5 Zero-Slack Saturation:**
   - `potts3_mod3_window_norm_ge_two`: `(a-b)^2 + (a-d)^2 + (b-d)^2 ≥ 2` whenever `(a+b+d) % 3 ≠ 0`.
   - `potts3_fejer_riesz_1d`: exact 1D Mod-3 Potts Fejér–Riesz window inequality.
   - `potts3_simplex_rainbow_upper_bound`: exact 2D simplex `T_N^(3)` rainbow-corner upper bound
     `tri2(N - L) + 2 * ∑ Q_k R_k(c) ≤ Q_0 * tri2(N)`.
   - `mod5_potts3_saturates_window_zero_slack`: Mod-5 3-coloring `(0, 0, 1, 1, 2)` is `[1..4]`-corner-free
     on `T_N^(3)` for all `N`, hits `W_{[1^5]} = 2` everywhere, and achieves `[1, 3, 3, 1]/5` with `5 + 20 = 25`.
-/

namespace HJ42.DeepForcingFronts

open HJ42.ForcingRules
open HJ42.ZeroSatKappaSym17 (Word4 Root4 fin4_0 fin4_1 fin4_2 fin4_3 letterCount4 cornerToRoot4
  isum qAt qSq qAutoCorr padSpin
  isum_congr isum_zero isum_eq_zero isum_const isum_add isum_sub isum_mul_left isum_mul_right
  isum_nonneg isum_le isum_comm isum_split isum_peel_zero isum_rev isum_diag_to_triangle)
open HJ42.GeneralAndAnalogues (SimplexPt ptSum simplexCorner cornerXor pairFoldColoring
  Line3 pottsPair3 pottsCorr3 LineFree3 rainbowInd3)

private theorem mem_of_getElem? {α : Type} : ∀ (l : List α) (n : Nat) (x : α), l[n]? = some x → x ∈ l
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => by injection h with h; subst h; exact List.Mem.head _
  | _ :: xs, n + 1, x, h => List.Mem.tail _ (mem_of_getElem? xs n x h)

/-- 4-point Boolean XOR along a `Line4 V`. -/
def lineXor4 {V : Type} (z : V → Bool) (L : Line4 V) : Bool :=
  xor (xor (z L.1) (z L.2.1)) (xor (z L.2.2.1) (z L.2.2.2))

theorem f2LineEven_eq_ite_lineXor4 {V : Type} (z : V → Bool) (L : Line4 V) :
    f2LineEven z L = if lineXor4 z L = false then 1 else 0 := by
  unfold f2LineEven lineXor4
  cases z L.1 <;> cases z L.2.1 <;> cases z L.2.2.1 <;> cases z L.2.2.2 <;> rfl

theorem lineXor4_xor {V : Type} (z₁ z₂ : V → Bool) (L : Line4 V) :
    lineXor4 (fun v => xor (z₁ v) (z₂ v)) L = xor (lineXor4 z₁ L) (lineXor4 z₂ L) := by
  unfold lineXor4; dsimp only
  cases z₁ L.1 <;> cases z₂ L.1 <;> cases z₁ L.2.1 <;> cases z₂ L.2.1 <;>
  cases z₁ L.2.2.1 <;> cases z₂ L.2.2.1 <;> cases z₁ L.2.2.2 <;> cases z₂ L.2.2.2 <;> rfl

private theorem cornerXor_eq_lineXor4 (z : SimplexPt → Bool) (k : Nat) (b : SimplexPt) :
    cornerXor z k b = lineXor4 z (simplexCorner k b) := by
  unfold cornerXor lineXor4 simplexCorner; dsimp only
  cases z (b.1 + k, b.2.1, b.2.2.1, b.2.2.2) <;>
  cases z (b.1, b.2.1 + k, b.2.2.1, b.2.2.2) <;>
  cases z (b.1, b.2.1, b.2.2.1 + k, b.2.2.2) <;>
  cases z (b.1, b.2.1, b.2.2.1, b.2.2.2 + k) <;> rfl

-- =============================================================================
-- SECTION 1: COMPLETE `[4]^d` `F_2` KERNEL CHARACTERIZATION & `K = 3` SATURATION
-- =============================================================================

/-- Boolean vector in `F_2^d`. -/
abbrev BitVecD (d : Nat) := Fin d → Bool

def zeroVec (d : Nat) : BitVecD d := fun _ => false

def unitVec (d : Nat) (i : Fin d) : BitVecD d := fun j => decide (j = i)

def xorVec {d : Nat} (a b : BitVecD d) : BitVecD d := fun j => xor (a j) (b j)

def setBit {d : Nat} (x : BitVecD d) (i : Fin d) : BitVecD d :=
  fun j => if j = i then true else x j

/-- 2-bit decomposition of `Fin 4` (`a = 2*u + v`). -/
def uBit (a : Fin 4) : Bool := decide (2 ≤ a.val)

def vBit (a : Fin 4) : Bool := decide (a.val % 2 = 1)

def bitsToFin4 (u v : Bool) : Fin 4 :=
  match u, v with
  | false, false => fin4_0
  | false, true  => fin4_1
  | true,  false => fin4_2
  | true,  true  => fin4_3

private theorem fin4_cases (P : Fin 4 → Prop)
    (h0 : P fin4_0) (h1 : P fin4_1) (h2 : P fin4_2) (h3 : P fin4_3) : ∀ a : Fin 4, P a
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨_ + 4, h⟩ => absurd h (by omega)

theorem bitsToFin4_uBit_vBit (a : Fin 4) : bitsToFin4 (uBit a) (vBit a) = a := by
  revert a; apply fin4_cases <;> rfl

theorem uBit_bitsToFin4 (u v : Bool) : uBit (bitsToFin4 u v) = u := by
  cases u <;> cases v <;> rfl

theorem vBit_bitsToFin4 (u v : Bool) : vBit (bitsToFin4 u v) = v := by
  cases u <;> cases v <;> rfl

/-- Coordinatewise `u`, `v`, and `u ⊕ v` projections of `w : Word4 d`. -/
def uVec {d : Nat} (w : Word4 d) : BitVecD d := fun i => uBit (w i)
def vVec {d : Nat} (w : Word4 d) : BitVecD d := fun i => vBit (w i)
def uvVec {d : Nat} (w : Word4 d) : BitVecD d := fun i => xor (uBit (w i)) (vBit (w i))

def wordOfBits {d : Nat} (u v : BitVecD d) : Word4 d :=
  fun i => bitsToFin4 (u i) (v i)

theorem uVec_wordOfBits {d : Nat} (u v : BitVecD d) : uVec (wordOfBits u v) = u := by
  funext i; exact uBit_bitsToFin4 (u i) (v i)

theorem vVec_wordOfBits {d : Nat} (u v : BitVecD d) : vVec (wordOfBits u v) = v := by
  funext i; exact vBit_bitsToFin4 (u i) (v i)

theorem uvVec_wordOfBits {d : Nat} (u v : BitVecD d) : uvVec (wordOfBits u v) = xorVec u v := by
  funext i; unfold uvVec wordOfBits xorVec; rw [uBit_bitsToFin4, vBit_bitsToFin4]

theorem wordOfBits_uVec_vVec {d : Nat} (w : Word4 d) : wordOfBits (uVec w) (vVec w) = w := by
  funext i; exact bitsToFin4_uBit_vBit (w i)

/-- The 3-matching cube `F_2` coloring `F1(u) ⊕ F2(v) ⊕ F3(u ⊕ v)` on `[4]^d`. -/
def cube3MatchColoring {d : Nat} (F1 F2 F3 : BitVecD d → Bool) (w : Word4 d) : Bool :=
  xor (xor (F1 (uVec w)) (F2 (vVec w))) (F3 (uvVec w))

/-- Canonical normalization fixing the `d + 2` gauge symmetries (`F2(0)=0, F3(0)=0, F3(e_i)=0`),
    leaving exactly `3 * 2^d - d - 2` free Boolean coordinates! -/
def IsNormalizedCube3Match {d : Nat} (F2 F3 : BitVecD d → Bool) : Prop :=
  F2 (zeroVec d) = false ∧ F3 (zeroVec d) = false ∧ ∀ i : Fin d, F3 (unitVec d i) = false

/-- **Theorem 1.1 (`cube3MatchColoring_annihilates_all_lines`)**:
    For EVERY dimension `d : Nat`, EVERY triple `(F1, F2, F3)` on `F_2^d`, and EVERY combinatorial
    line `τ : Root4 d` (of any scale `1 ≤ k ≤ d`), `cube3MatchColoring F1 F2 F3` has even XOR
    along `τ.toLine4`. -/
theorem cube3MatchColoring_annihilates_all_lines {d : Nat}
    (F1 F2 F3 : BitVecD d → Bool) (τ : Root4 d) :
    lineXor4 (cube3MatchColoring F1 F2 F3) τ.toLine4 = false ∧
    f2LineEven (cube3MatchColoring F1 F2 F3) τ.toLine4 = 1 := by
  have hu01 : uVec (τ.eval fin4_0) = uVec (τ.eval fin4_1) := by
    funext i; unfold uVec HJ42.ZeroSatKappaSym17.Root4.eval; cases τ.coord i <;> rfl
  have hu23 : uVec (τ.eval fin4_2) = uVec (τ.eval fin4_3) := by
    funext i; unfold uVec HJ42.ZeroSatKappaSym17.Root4.eval; cases τ.coord i <;> rfl
  have hv02 : vVec (τ.eval fin4_0) = vVec (τ.eval fin4_2) := by
    funext i; unfold vVec HJ42.ZeroSatKappaSym17.Root4.eval; cases τ.coord i <;> rfl
  have hv13 : vVec (τ.eval fin4_1) = vVec (τ.eval fin4_3) := by
    funext i; unfold vVec HJ42.ZeroSatKappaSym17.Root4.eval; cases τ.coord i <;> rfl
  have huv03 : uvVec (τ.eval fin4_0) = uvVec (τ.eval fin4_3) := by
    funext i; unfold uvVec HJ42.ZeroSatKappaSym17.Root4.eval; cases τ.coord i <;> rfl
  have huv12 : uvVec (τ.eval fin4_1) = uvVec (τ.eval fin4_2) := by
    funext i; unfold uvVec HJ42.ZeroSatKappaSym17.Root4.eval; cases τ.coord i <;> rfl
  have hxor : lineXor4 (cube3MatchColoring F1 F2 F3) τ.toLine4 = false := by
    unfold lineXor4 HJ42.ZeroSatKappaSym17.Root4.toLine4 cube3MatchColoring
    dsimp only
    rw [← hu01, ← hu23, ← hv02, ← hv13, ← huv03, ← huv12]
    cases F1 (uVec (τ.eval fin4_0)) <;> cases F1 (uVec (τ.eval fin4_2)) <;>
    cases F2 (vVec (τ.eval fin4_0)) <;> cases F2 (vVec (τ.eval fin4_1)) <;>
    cases F3 (uvVec (τ.eval fin4_0)) <;> cases F3 (uvVec (τ.eval fin4_1)) <;> rfl
  refine ⟨hxor, ?_⟩
  rw [f2LineEven_eq_ite_lineXor4, hxor]; rfl

private def truncVec {d : Nat} (k : Nat) (x : BitVecD d) : BitVecD d :=
  fun j => if j.val < k then x j else false

private theorem truncVec_zero {d : Nat} (x : BitVecD d) : truncVec 0 x = zeroVec d := by
  funext j; unfold truncVec zeroVec; simp

private theorem truncVec_self {d : Nat} (x : BitVecD d) : truncVec d x = x := by
  funext j; unfold truncVec; simp [j.isLt]

private theorem truncVec_succ_false {d : Nat} (x : BitVecD d) (k : Nat) (hk : k < d)
    (hxf : x ⟨k, hk⟩ = false) :
    truncVec (k + 1) x = truncVec k x := by
  funext j; unfold truncVec
  by_cases h1 : j.val < k
  · have h2 : j.val < k + 1 := by omega
    simp [h1, h2]
  · by_cases h2 : j.val < k + 1
    · have hj : j = ⟨k, hk⟩ := Fin.ext (show j.val = k by omega)
      rw [hj, hxf]; simp
    · simp [h1, h2]

private theorem truncVec_succ_true {d : Nat} (x : BitVecD d) (k : Nat) (hk : k < d)
    (hxt : x ⟨k, hk⟩ = true) :
    truncVec (k + 1) x = setBit (truncVec k x) ⟨k, hk⟩ := by
  funext j; unfold truncVec setBit
  by_cases heq : j = ⟨k, hk⟩
  · subst heq
    have hlt : k < k + 1 := by omega
    simp [hlt, hxt]
  · have hne : j.val ≠ k := fun h => heq (Fin.ext h)
    by_cases h1 : j.val < k
    · have h2 : j.val < k + 1 := by omega
      simp [heq, h1, h2]
    · have h2 : ¬ (j.val < k + 1) := by omega
      simp [heq, h1, h2]

private theorem bitVec_peel_induction {d : Nat} (P : BitVecD d → Prop)
    (h0 : P (zeroVec d))
    (hstep : ∀ (x : BitVecD d) (i : Fin d), x i = false → P x → P (setBit x i)) :
    ∀ x : BitVecD d, P x := by
  intro x
  have haux : ∀ k, k ≤ d → P (truncVec k x) := by
    intro k hk
    induction k with
    | zero => rw [truncVec_zero]; exact h0
    | succ r ih =>
      have hr : r < d := by omega
      cases hxr : x ⟨r, hr⟩ with
      | false => rw [truncVec_succ_false x r hr hxr]; exact ih (by omega)
      | true =>
        rw [truncVec_succ_true x r hr hxr]
        have hrf : truncVec r x ⟨r, hr⟩ = false := by unfold truncVec; simp
        exact hstep (truncVec r x) ⟨r, hr⟩ hrf (ih (by omega))
  rw [← truncVec_self x]
  exact haux d (Nat.le_refl d)

private theorem setBit_eq_xorVec_unit {d : Nat} (x : BitVecD d) (i : Fin d) (hxi : x i = false) :
    setBit x i = xorVec x (unitVec d i) := by
  funext j; unfold setBit xorVec unitVec
  by_cases h : j = i
  · subst h; simp [hxi]
  · simp [h]

private theorem xorVec_zero_left {d : Nat} (x : BitVecD d) : xorVec (zeroVec d) x = x := by
  funext j; unfold xorVec zeroVec; simp

private theorem xorVec_zero_right {d : Nat} (x : BitVecD d) : xorVec x (zeroVec d) = x := by
  funext j; unfold xorVec zeroVec; simp

private theorem xorVec_self {d : Nat} (x : BitVecD d) : xorVec x x = zeroVec d := by
  funext j; unfold xorVec zeroVec; cases x j <;> rfl

private theorem linear_vanishes_of_basis {d : Nat} (H : BitVecD d → Bool)
    (h0 : H (zeroVec d) = false)
    (hunit : ∀ i : Fin d, H (unitVec d i) = false)
    (hadd : ∀ a b : BitVecD d, H (xorVec a b) = xor (H a) (H b)) :
    ∀ x : BitVecD d, H x = false := by
  apply bitVec_peel_induction (fun x => H x = false) h0
  intro x i hxi ih
  rw [setBit_eq_xorVec_unit x i hxi, hadd, ih, hunit i]; rfl

/-- **Theorem 1.2 (`cube3Match_normalized_unique_all_d`)**:
    For EVERY dimension `d : Nat`, the normalized `(F1, F2, F3)` representation of a `[4]^d`
    3-matching function is unique (proving exact `F_2`-kernel dimension `3 * 2^d - d - 2` for all `d`). -/
theorem cube3Match_normalized_unique_all_d {d : Nat}
    (F1 F2 F3 G1 G2 G3 : BitVecD d → Bool)
    (hF : IsNormalizedCube3Match F2 F3)
    (hG : IsNormalizedCube3Match G2 G3)
    (heq : ∀ w : Word4 d, cube3MatchColoring F1 F2 F3 w = cube3MatchColoring G1 G2 G3 w) :
    (∀ x, F1 x = G1 x) ∧ (∀ x, F2 x = G2 x) ∧ (∀ x, F3 x = G3 x) := by
  let D1 : BitVecD d → Bool := fun x => xor (F1 x) (G1 x)
  let D2 : BitVecD d → Bool := fun x => xor (F2 x) (G2 x)
  let D3 : BitVecD d → Bool := fun x => xor (F3 x) (G3 x)
  have hD : ∀ u v : BitVecD d, xor (xor (D1 u) (D2 v)) (D3 (xorVec u v)) = false := by
    intro u v
    have hw := heq (wordOfBits u v)
    unfold cube3MatchColoring at hw
    rw [uVec_wordOfBits, vVec_wordOfBits, uvVec_wordOfBits] at hw
    dsimp [D1, D2, D3]
    revert hw
    cases F1 u <;> cases F2 v <;> cases F3 (xorVec u v) <;>
    cases G1 u <;> cases G2 v <;> cases G3 (xorVec u v) <;> decide
  have hD2_0 : D2 (zeroVec d) = false := by dsimp [D2]; rw [hF.1, hG.1]; rfl
  have hD3_0 : D3 (zeroVec d) = false := by dsimp [D3]; rw [hF.2.1, hG.2.1]; rfl
  have hD3_e : ∀ i : Fin d, D3 (unitVec d i) = false := fun i => by
    dsimp [D3]; rw [hF.2.2 i, hG.2.2 i]; rfl
  have hD1_0 : D1 (zeroVec d) = false := by
    have h := hD (zeroVec d) (zeroVec d)
    rw [xorVec_zero_left, hD2_0, hD3_0] at h
    cases hx : D1 (zeroVec d) with
    | false => rfl
    | true => rw [hx] at h; cases h
  have hD1_eq : ∀ u : BitVecD d, D1 u = D3 u := by
    intro u
    have h := hD u (zeroVec d)
    rw [xorVec_zero_right, hD2_0] at h
    revert h; cases D1 u <;> cases D3 u <;> decide
  have hD2_eq : ∀ v : BitVecD d, D2 v = D3 v := by
    intro v
    have h := hD (zeroVec d) v
    rw [xorVec_zero_left, hD1_0] at h
    revert h; cases D2 v <;> cases D3 v <;> decide
  have hD3_add : ∀ u v : BitVecD d, D3 (xorVec u v) = xor (D3 u) (D3 v) := by
    intro u v
    have h := hD u v
    rw [hD1_eq u, hD2_eq v] at h
    revert h; cases D3 u <;> cases D3 v <;> cases D3 (xorVec u v) <;> decide
  have hD3_zero : ∀ x : BitVecD d, D3 x = false :=
    linear_vanishes_of_basis D3 hD3_0 hD3_e hD3_add
  have hD1_zero : ∀ x : BitVecD d, D1 x = false := fun x => by rw [hD1_eq x, hD3_zero x]
  have hD2_zero : ∀ x : BitVecD d, D2 x = false := fun x => by rw [hD2_eq x, hD3_zero x]
  have xor_false_eq : ∀ a b : Bool, xor a b = false → a = b := by
    intro a b h; revert h; cases a <;> cases b <;> decide
  exact ⟨fun x => xor_false_eq _ _ (hD1_zero x),
         fun x => xor_false_eq _ _ (hD2_zero x),
         fun x => xor_false_eq _ _ (hD3_zero x)⟩

-- Helpers for `d → d + 1` slice induction on `[4]^d`:
private def snocWord {d : Nat} (w : Word4 d) (c : Fin 4) : Word4 (d + 1) :=
  fun i => if h : i.val < d then w ⟨i.val, h⟩ else c

private def initVec {d : Nat} (x : BitVecD (d + 1)) : BitVecD d :=
  fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

private def lastBit {d : Nat} (x : BitVecD (d + 1)) : Bool :=
  x ⟨d, Nat.lt_succ_self d⟩

private theorem countP_finRange_succ_last (d : Nat) (p : Fin (d + 1) → Bool) :
    (List.finRange (d + 1)).countP p =
    (List.finRange d).countP (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
    (if p ⟨d, Nat.lt_succ_self d⟩ then 1 else 0) := by
  have haux : ∀ m (hm : m ≤ d),
      (List.range (m + 1)).countP (fun k => if h : k < d + 1 then p ⟨k, h⟩ else false) =
      (List.range m).countP (fun k => if h : k < d then p ⟨k, Nat.lt_succ_of_lt h⟩ else false) +
      (if p ⟨m, by omega⟩ then 1 else 0) := by
    intro m hm
    rw [List.range_succ, List.countP_append]
    simp only [List.countP_cons, List.countP_nil]
    have hlt : m < d + 1 := by omega
    simp only [hlt, ↓reduceDIte]
    have hcongr : (List.range m).countP (fun k => if h : k < d + 1 then p ⟨k, h⟩ else false) =
        (List.range m).countP (fun k => if h : k < d then p ⟨k, Nat.lt_succ_of_lt h⟩ else false) := by
      clear hlt
      induction m with
      | zero => rfl
      | succ r ihr =>
        rw [List.range_succ, List.countP_append, List.countP_append, ihr (by omega)]
        simp only [List.countP_cons, List.countP_nil]
        have h1 : r < d + 1 := by omega
        have h2 : r < d := by omega
        simp [h1, h2]
    rw [hcongr]; omega
  have hfin : ∀ n (q : Fin n → Bool),
      (List.finRange n).countP q =
      (List.range n).countP (fun k => if h : k < n then q ⟨k, h⟩ else false) := by
    intro n q
    have hmap : (List.finRange n).map Fin.val = List.range n := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp
    rw [← hmap, List.countP_map]
    have hfn : ((fun k => if h : k < n then q ⟨k, h⟩ else false) ∘ Fin.val) = q := by
      funext i; dsimp [Function.comp]; simp [i.isLt]
    rw [hfn]
  rw [hfin (d + 1) p, hfin d (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
  exact haux d (Nat.le_refl d)

private theorem countP_finRange_eq_zero (d : Nat) :
    (List.finRange d).countP (fun _ => false) = 0 := by
  induction d with
  | zero => rfl
  | succ r ih => rw [countP_finRange_succ_last, ih]; rfl

private theorem countP_finRange_eq_one (d : Nat) (a : Fin d) :
    (List.finRange d).countP (fun k => decide (k = a)) = 1 := by
  induction d with
  | zero => exact Fin.elim0 a
  | succ r ih =>
    rw [countP_finRange_succ_last]
    by_cases hlast : a.val = r
    · have ha : a = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hlast
      subst ha
      have h0 : (List.finRange r).countP (fun i => decide ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩)) = 0 := by
        rw [← countP_finRange_eq_zero r]
        have hf : (fun i : Fin r => decide ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩)) = (fun _ => false) := by
          funext i
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) ≠ ⟨r, Nat.lt_succ_self r⟩ := by
            intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
          simp [hne]
        rw [hf]
      rw [h0]; simp
    · have hlt : a.val < r := by omega
      let a' : Fin r := ⟨a.val, hlt⟩
      have hneq : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) ≠ a := fun h => hlast (congrArg Fin.val h).symm
      have hf : (fun i : Fin r => decide ((⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) = a)) =
          (fun i : Fin r => decide (i = a')) := by
        funext i
        by_cases h : i = a'
        · subst h
          have heq : (⟨a'.val, Nat.lt_succ_of_lt a'.isLt⟩ : Fin (r + 1)) = a := Fin.ext rfl
          simp [heq]
        · have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (r + 1)) ≠ a := by
            intro heq; apply h; apply Fin.ext; exact (congrArg Fin.val heq : i.val = a.val)
          simp [h, hne]
      rw [hf, ih a']; simp [hneq]

private theorem countP_finRange_eq_two (d : Nat) (a b : Fin d) (hab : a ≠ b) :
    (List.finRange d).countP (fun k => decide (k = a) || decide (k = b)) = 2 := by
  have hadd : ∀ (xs : List (Fin d)),
      (∀ x ∈ xs, ¬ (x = a ∧ x = b)) →
      xs.countP (fun k => decide (k = a) || decide (k = b)) =
      xs.countP (fun k => decide (k = a)) + xs.countP (fun k => decide (k = b)) := by
    intro xs hdisj
    induction xs with
    | nil => rfl
    | cons x rest ihr =>
      simp only [List.countP_cons]
      rw [ihr (fun y hy => hdisj y (List.Mem.tail _ hy))]
      have hd := hdisj x (List.Mem.head _)
      by_cases h1 : x = a <;> by_cases h2 : x = b
      · exact absurd ⟨h1, h2⟩ hd
      · have hb1 : decide (x = a) = true := decide_eq_true h1
        have hb2 : decide (x = b) = false := decide_eq_false h2
        rw [hb1, hb2]; simp; omega
      · have hb1 : decide (x = a) = false := decide_eq_false h1
        have hb2 : decide (x = b) = true := decide_eq_true h2
        rw [hb1, hb2]; simp; omega
      · have hb1 : decide (x = a) = false := decide_eq_false h1
        have hb2 : decide (x = b) = false := decide_eq_false h2
        rw [hb1, hb2]; simp
  rw [hadd (List.finRange d) (fun x _ h => hab (h.1.symm.trans h.2)),
      countP_finRange_eq_one d a, countP_finRange_eq_one d b]

private def snocRoot {d : Nat} (τ : Root4 d) (c : Fin 4) : Root4 (d + 1) where
  coord := fun i => if h : i.val < d then τ.coord ⟨i.val, h⟩ else some c
  hasWild := by
    rcases τ.hasWild with ⟨i, hi⟩
    refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
    simp [i.isLt, hi]

private theorem snocRoot_scale {d : Nat} (τ : Root4 d) (c : Fin 4) :
    (snocRoot τ c).scale = τ.scale := by
  unfold HJ42.ZeroSatKappaSym17.Root4.scale
  rw [countP_finRange_succ_last]
  have hlast : ((snocRoot τ c).coord ⟨d, Nat.lt_succ_self d⟩).isNone = false := by
    unfold snocRoot; simp
  have hbody : (fun i : Fin d => ((snocRoot τ c).coord ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isNone) =
      (fun i : Fin d => (τ.coord i).isNone) := by
    funext i; unfold snocRoot; simp [i.isLt]
  rw [hlast, hbody]; simp

private theorem snocRoot_eval {d : Nat} (τ : Root4 d) (c x : Fin 4) :
    (snocRoot τ c).eval x = snocWord (τ.eval x) c := by
  funext i; unfold HJ42.ZeroSatKappaSym17.Root4.eval snocRoot snocWord
  by_cases h : i.val < d
  · simp [h]
  · simp [h]

private def scale1LastRoot {d : Nat} (w : Word4 d) : Root4 (d + 1) where
  coord := fun i => if h : i.val < d then some (w ⟨i.val, h⟩) else none
  hasWild := ⟨⟨d, Nat.lt_succ_self d⟩, by simp⟩

private theorem scale1LastRoot_scale {d : Nat} (w : Word4 d) :
    (scale1LastRoot w).scale = 1 := by
  unfold HJ42.ZeroSatKappaSym17.Root4.scale
  rw [countP_finRange_succ_last]
  have hlast : ((scale1LastRoot w).coord ⟨d, Nat.lt_succ_self d⟩).isNone = true := by
    unfold scale1LastRoot; simp
  have hbody : (fun i : Fin d => ((scale1LastRoot w).coord ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isNone) =
      (fun _ => false) := by
    funext i; unfold scale1LastRoot; simp [i.isLt]
  rw [hlast, hbody, countP_finRange_eq_zero]; rfl

private theorem scale1LastRoot_eval {d : Nat} (w : Word4 d) (c : Fin 4) :
    (scale1LastRoot w).eval c = snocWord w c := by
  funext i; unfold HJ42.ZeroSatKappaSym17.Root4.eval scale1LastRoot snocWord
  by_cases h : i.val < d
  · simp [h]
  · simp [h]

private def scale2Root {d : Nat} (i0 : Fin d) (w : Word4 d) : Root4 (d + 1) where
  coord := fun k =>
    if h : k.val < d then
      if (⟨k.val, h⟩ : Fin d) = i0 then none else some (w ⟨k.val, h⟩)
    else none
  hasWild := ⟨⟨d, Nat.lt_succ_self d⟩, by simp⟩

private theorem scale2Root_scale {d : Nat} (i0 : Fin d) (w : Word4 d) :
    (scale2Root i0 w).scale = 2 := by
  unfold HJ42.ZeroSatKappaSym17.Root4.scale
  rw [countP_finRange_succ_last]
  have hlast : ((scale2Root i0 w).coord ⟨d, Nat.lt_succ_self d⟩).isNone = true := by
    unfold scale2Root; simp
  have hbody : (fun k : Fin d => ((scale2Root i0 w).coord ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).isNone) =
      (fun k : Fin d => decide (k = i0)) := by
    funext k; unfold scale2Root; dsimp only
    simp only [k.isLt, ↓reduceDIte]
    by_cases h : k = i0 <;> simp [h]
  rw [hlast, hbody, countP_finRange_eq_one]; rfl

private def scale3Root {d : Nat} (i0 j0 : Fin d) : Root4 (d + 1) where
  coord := fun k =>
    if h : k.val < d then
      if (⟨k.val, h⟩ : Fin d) = i0 ∨ (⟨k.val, h⟩ : Fin d) = j0 then none else some fin4_0
    else none
  hasWild := ⟨⟨d, Nat.lt_succ_self d⟩, by simp⟩

private theorem scale3Root_scale {d : Nat} (i0 j0 : Fin d) (hij : i0 ≠ j0) :
    (scale3Root i0 j0).scale = 3 := by
  unfold HJ42.ZeroSatKappaSym17.Root4.scale
  rw [countP_finRange_succ_last]
  have hlast : ((scale3Root i0 j0).coord ⟨d, Nat.lt_succ_self d⟩).isNone = true := by
    unfold scale3Root; simp
  have hbody : (fun k : Fin d => ((scale3Root i0 j0).coord ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).isNone) =
      (fun k : Fin d => decide (k = i0) || decide (k = j0)) := by
    funext k; unfold scale3Root; dsimp only
    simp only [k.isLt, ↓reduceDIte]
    by_cases h1 : k = i0 <;> by_cases h2 : k = j0 <;> simp [h1, h2]
  rw [hlast, hbody, countP_finRange_eq_two d i0 j0 hij]; rfl

private def linFunc {d : Nat} (c : Fin d → Bool) (x : BitVecD d) : Bool :=
  (List.finRange d).foldl (fun acc i => if x i then xor acc (c i) else acc) false

private theorem foldl_xor_step {α : Type} (f : α → Bool) :
    ∀ (xs : List α) (init : Bool),
      xs.foldl (fun acc a => xor acc (f a)) init =
      xor init (xs.foldl (fun acc a => xor acc (f a)) false)
  | [], init => by simp
  | a :: rest, init => by
    simp only [List.foldl_cons]
    rw [foldl_xor_step f rest (xor init (f a)), foldl_xor_step f rest (xor false (f a))]
    cases init <;> cases f a <;> cases rest.foldl (fun acc x => xor acc (f x)) false <;> rfl

private theorem linFunc_eq_foldl_and {d : Nat} (c : Fin d → Bool) (x : BitVecD d) :
    linFunc c x = (List.finRange d).foldl (fun acc i => xor acc (x i && c i)) false := by
  unfold linFunc
  have h : ∀ (xs : List (Fin d)) (init : Bool),
      xs.foldl (fun acc i => if x i then xor acc (c i) else acc) init =
      xs.foldl (fun acc i => xor acc (x i && c i)) init := by
    intro xs; induction xs with
    | nil => intro init; rfl
    | cons a rest ih =>
      intro init; simp only [List.foldl_cons]
      have h1 : (if x a then xor init (c a) else init) = xor init (x a && c a) := by
        cases x a <;> cases init <;> cases c a <;> rfl
      rw [h1, ih]
  exact h (List.finRange d) false

private theorem linFunc_zero {d : Nat} (c : Fin d → Bool) : linFunc c (zeroVec d) = false := by
  rw [linFunc_eq_foldl_and]
  have h : ∀ (xs : List (Fin d)), xs.foldl (fun acc i => xor acc (zeroVec d i && c i)) false = false := by
    intro xs; induction xs with
    | nil => rfl
    | cons a rest ih => simpa [zeroVec] using ih
  exact h (List.finRange d)

private theorem linFunc_xorVec {d : Nat} (c : Fin d → Bool) (a b : BitVecD d) :
    linFunc c (xorVec a b) = xor (linFunc c a) (linFunc c b) := by
  rw [linFunc_eq_foldl_and, linFunc_eq_foldl_and, linFunc_eq_foldl_and]
  have h : ∀ (xs : List (Fin d)),
      xs.foldl (fun acc i => xor acc (xorVec a b i && c i)) false =
      xor (xs.foldl (fun acc i => xor acc (a i && c i)) false)
          (xs.foldl (fun acc i => xor acc (b i && c i)) false) := by
    intro xs; induction xs with
    | nil => rfl
    | cons u rest ih =>
      simp only [List.foldl_cons]
      rw [foldl_xor_step (fun i => xorVec a b i && c i) rest,
          foldl_xor_step (fun i => a i && c i) rest,
          foldl_xor_step (fun i => b i && c i) rest, ih]
      unfold xorVec
      cases a u <;> cases b u <;> cases c u <;>
      cases rest.foldl (fun acc i => xor acc (a i && c i)) false <;>
      cases rest.foldl (fun acc i => xor acc (b i && c i)) false <;> rfl
  exact h (List.finRange d)

private theorem linFunc_unit {d : Nat} (c : Fin d → Bool) (i0 : Fin d) :
    linFunc c (unitVec d i0) = c i0 := by
  rw [linFunc_eq_foldl_and]
  have hcnt : ∀ (xs : List (Fin d)),
      xs.foldl (fun acc i => xor acc (decide (i = i0) && c i)) false =
      (if xs.countP (fun i => decide (i = i0)) % 2 = 1 then c i0 else false) := by
    intro xs; induction xs with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.foldl_cons, List.countP_cons]
      rw [foldl_xor_step (fun i => decide (i = i0) && c i) rest, ih]
      by_cases ha : a = i0
      · subst ha
        simp only [decide_true, Bool.true_and, Bool.false_xor, ↓reduceIte]
        by_cases hp : rest.countP (fun i => decide (i = a)) % 2 = 1
        · have hp2 : (rest.countP (fun i => decide (i = a)) + 1) % 2 ≠ 1 := by omega
          simp only [hp, hp2, ↓reduceIte]; cases c a <;> rfl
        · have hp2 : (rest.countP (fun i => decide (i = a)) + 1) % 2 = 1 := by omega
          simp only [hp, hp2, ↓reduceIte]; cases c a <;> rfl
      · simp [ha]
  have h := hcnt (List.finRange d)
  rw [countP_finRange_eq_one d i0] at h
  exact h

private theorem bitVec_peel_avoid {d : Nat} (i0 : Fin d) (P : BitVecD d → Prop)
    (h0 : P (zeroVec d))
    (hstep : ∀ (x : BitVecD d) (j : Fin d), j ≠ i0 → x i0 = false → x j = false → P x → P (setBit x j)) :
    ∀ x : BitVecD d, x i0 = false → P x := by
  intro x hxi0
  have haux : ∀ k, k ≤ d → P (truncVec k x) := by
    intro k hk
    induction k with
    | zero => rw [truncVec_zero]; exact h0
    | succ r ih =>
      have hr : r < d := by omega
      cases hxr : x ⟨r, hr⟩ with
      | false => rw [truncVec_succ_false x r hr hxr]; exact ih (by omega)
      | true =>
        have hne : (⟨r, hr⟩ : Fin d) ≠ i0 := by
          intro heq; rw [heq] at hxr; rw [hxi0] at hxr; cases hxr
        rw [truncVec_succ_true x r hr hxr]
        have hrf : truncVec r x ⟨r, hr⟩ = false := by unfold truncVec; simp
        have hi0f : truncVec r x i0 = false := by
          unfold truncVec; by_cases hlt : i0.val < r <;> simp [hlt, hxi0]
        exact hstep (truncVec r x) ⟨r, hr⟩ hne hi0f hrf (ih (by omega))
  rw [← truncVec_self x]
  exact haux d (Nat.le_refl d)

private theorem setBit_xorVec_comm {d : Nat} (a b : BitVecD d) (i : Fin d)
    (ha : a i = false) (hb : b i = false) :
    setBit (xorVec a b) i = xorVec (setBit a i) b := by
  funext j; unfold setBit xorVec
  by_cases h : j = i
  · subst h; simp [hb]
  · simp [h]

private theorem xorVec_unit_comm {d : Nat} (x : BitVecD d) (i j : Fin d)
    (hij : i ≠ j) (hxi : x i = false) (hxj : x j = false) :
    setBit (setBit x j) i = xorVec (setBit x i) (unitVec d j) := by
  funext k; unfold setBit xorVec unitVec
  by_cases h1 : k = i
  · subst h1; simp [hij]
  · by_cases h2 : k = j
    · subst h2; simp [h1, hxj]
    · simp [h1, h2]

private theorem xor4_cancel_a {a b c d : Bool}
    (h : xor (xor a b) (xor c d) = false) :
    d = xor (xor a b) c := by
  revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem scale2_bool_cancel
    (a0 a0i a1 a1i a2i b0 b0i b1i b2 b2i c0 c1 c1i c2 c2i : Bool)
    (h : xor (xor (xor (xor a0 b0) c0) (xor (xor a1 b1i) c1i))
             (xor (xor (xor a2i b2) c2i)
                  (xor (xor (xor (xor a0i b0i) c0) (xor (xor a1i b1i) c1))
                       (xor (xor a2i b2i) c2))) = false) :
    xor (xor (xor (xor a0 a1) (xor a0i a1i)) (xor (xor b0 b2) (xor b0i b2i)))
        (xor (xor c1 c2) (xor c1i c2i)) = false := by
  have hrew :
      xor (xor (xor (xor a0 b0) c0) (xor (xor a1 b1i) c1i))
          (xor (xor (xor a2i b2) c2i)
               (xor (xor (xor (xor a0i b0i) c0) (xor (xor a1i b1i) c1))
                    (xor (xor a2i b2i) c2))) =
      xor (xor (xor (xor a0 a1) (xor a0i a1i)) (xor (xor b0 b2) (xor b0i b2i)))
          (xor (xor c1 c2) (xor c1i c2i)) := by
    have h1 : ∀ x y z w : Bool, xor (xor x y) (xor z w) = xor (xor x z) (xor y w) := by
      intro x y z w; cases x <;> cases y <;> cases z <;> cases w <;> rfl
    have h2 : ∀ x y z : Bool, xor (xor x y) (xor x z) = xor y z := by
      intro x y z; cases x <;> cases y <;> cases z <;> rfl
    have h3 : ∀ x y z : Bool, xor (xor x y) (xor z y) = xor x z := by
      intro x y z; cases x <;> cases y <;> cases z <;> rfl
    have h4 : ∀ x y z : Bool, xor x (xor y z) = xor y (xor x z) := by
      intro x y z; cases x <;> cases y <;> cases z <;> rfl
    -- Eliminate `a2i`, `b1i`, `c0` algebraically with zero exponential case split:
    have ha2 : xor (xor (xor a2i b2) c2i)
                   (xor (xor (xor (xor a0i b0i) c0) (xor (xor a1i b1i) c1)) (xor (xor a2i b2i) c2)) =
               xor (xor (xor b2 c2i) (xor b2i c2))
                   (xor (xor (xor a0i b0i) c0) (xor (xor a1i b1i) c1)) := by
      rw [h4 (xor (xor a2i b2) c2i) (xor (xor (xor a0i b0i) c0) (xor (xor a1i b1i) c1)),
          Bool.xor_comm (xor (xor (xor a0i b0i) c0) (xor (xor a1i b1i) c1))]
      congr 1
      rw [h1 (xor a2i b2) c2i (xor a2i b2i) c2, h2 a2i b2 b2i, h1 b2 b2i c2i c2]
    rw [ha2]
    -- Now cancel `b1i` and `c0` between left and right halves:
    have hL : xor (xor (xor a0 b0) c0) (xor (xor a1 b1i) c1i) =
              xor (xor c0 b1i) (xor (xor a0 a1) (xor b0 c1i)) := by
      cases a0 <;> cases b0 <;> cases c0 <;> cases a1 <;> cases b1i <;> cases c1i <;> rfl
    have hR : xor (xor (xor a0i b0i) c0) (xor (xor a1i b1i) c1) =
              xor (xor c0 b1i) (xor (xor a0i a1i) (xor b0i c1)) := by
      cases a0i <;> cases b0i <;> cases c0 <;> cases a1i <;> cases b1i <;> cases c1 <;> rfl
    rw [hL, hR,
        h4 (xor (xor c0 b1i) (xor (xor a0 a1) (xor b0 c1i))) (xor (xor b2 c2i) (xor b2i c2)),
        h2 (xor c0 b1i)]
    -- Only 6 composite values remain (`a0⊕a1`, `a0i⊕a1i`, `b0`, `b0i`, `b2`, `b2i`, `c1`, `c1i`, `c2`, `c2i`)!
    -- Group `b0, b2, b0i, b2i` and `c1, c2, c1i, c2i`:
    have hf : ∀ p pi q0 q0i q2 q2i r1 r1i r2 r2i : Bool,
        xor (xor (xor q2 r2i) (xor q2i r2)) (xor (xor p (xor q0 r1i)) (xor pi (xor q0i r1))) =
        xor (xor (xor p pi) (xor (xor q0 q2) (xor q0i q2i))) (xor (xor r1 r2) (xor r1i r2i)) := by
      intro p pi q0 q0i q2 q2i r1 r1i r2 r2i
      rw [h1 p (xor q0 r1i) pi (xor q0i r1),
          Bool.xor_comm (xor (xor q2 r2i) (xor q2i r2)),
          Bool.xor_assoc (xor p pi), Bool.xor_assoc (xor p pi)]
      congr 1
      rw [h1 q0 r1i q0i r1, h1 q2 r2i q2i r2,
          h1 (xor q0 q0i) (xor r1i r1) (xor q2 q2i) (xor r2i r2)]
      congr 1
      · cases q0 <;> cases q0i <;> cases q2 <;> cases q2i <;> rfl
      · cases r1 <;> cases r1i <;> cases r2 <;> cases r2i <;> rfl
    exact hf (xor a0 a1) (xor a0i a1i) b0 b0i b2 b2i c1 c1i c2 c2i
  rw [← hrew]; exact h

private theorem scale3_hC12_cancel
    (a00 a10 a0e a1e a2e b0e b1e b2e c1e c2e : Bool)
    (h : xor (xor (xor (xor a00 false) false) (xor (xor a10 b1e) c1e))
             (xor (xor (xor a2e false) c2e)
                  (xor (xor (xor (xor a0e b0e) false) (xor (xor a1e b1e) false))
                       (xor (xor a2e b2e) false))) = false)
    (hp : xor a0e a1e = xor (xor b0e b2e) (xor a00 a10)) :
    xor c1e c2e = false := by
  have hsimp :
      xor (xor (xor (xor a00 false) false) (xor (xor a10 b1e) c1e))
          (xor (xor (xor a2e false) c2e)
               (xor (xor (xor (xor a0e b0e) false) (xor (xor a1e b1e) false))
                    (xor (xor a2e b2e) false))) =
      xor (xor (xor (xor a00 a10) (xor a0e a1e)) (xor b0e b2e)) (xor c1e c2e) := by
    simp only [Bool.xor_false]
    have h1 : ∀ x y z w : Bool, xor (xor x y) (xor z w) = xor (xor x z) (xor y w) := by
      intro x y z w; cases x <;> cases y <;> cases z <;> cases w <;> rfl
    have h2 : ∀ x y z : Bool, xor (xor x y) (xor x z) = xor y z := by
      intro x y z; cases x <;> cases y <;> cases z <;> rfl
    have h4 : ∀ x y z : Bool, xor x (xor y z) = xor y (xor x z) := by
      intro x y z; cases x <;> cases y <;> cases z <;> rfl
    have ha2 : xor (xor a2e c2e) (xor (xor (xor a0e b0e) (xor a1e b1e)) (xor a2e b2e)) =
               xor (xor c2e b2e) (xor (xor a0e b0e) (xor a1e b1e)) := by
      rw [h4 (xor a2e c2e) (xor (xor a0e b0e) (xor a1e b1e)),
          Bool.xor_comm (xor (xor a0e b0e) (xor a1e b1e)), h2 a2e c2e b2e]
    rw [ha2]
    have hL : xor a00 (xor (xor a10 b1e) c1e) = xor b1e (xor (xor a00 a10) c1e) := by
      cases a00 <;> cases a10 <;> cases b1e <;> cases c1e <;> rfl
    have hR : xor (xor a0e b0e) (xor a1e b1e) = xor b1e (xor (xor a0e a1e) b0e) := by
      cases a0e <;> cases b0e <;> cases a1e <;> cases b1e <;> rfl
    rw [hL, hR, h4 (xor b1e (xor (xor a00 a10) c1e)) (xor c2e b2e), h2 b1e]
    cases xor a00 a10 <;> cases xor a0e a1e <;> cases b0e <;> cases b2e <;> cases c1e <;> cases c2e <;> rfl
  rw [hsimp, hp] at h
  revert h; cases xor a00 a10 <;> cases xor b0e b2e <;> cases xor c1e c2e <;> decide

/-- **Theorem 1.3 (`cube4_f2_kernel_characterization_all_d`, Complete `[4]^d` `K = 3` Saturation Theorem)**:
    For EVERY dimension `d : Nat` and EVERY Boolean coloring `z : Word4 d → Bool`, `z` annihilates
    all combinatorial lines of scale `≤ 3` on `[4]^d` IF AND ONLY IF there exist normalized
    `(F1, F2, F3)` (`F2(0) = false`, `F3(0) = false`, `F3(e_i) = false`) such that
    `z w = F1(u(w)) ⊕ F2(v(w)) ⊕ F3(u(w) ⊕ v(w))` everywhere (and consequently `z` annihilates
    100% of combinatorial lines of `[4]^d` across ALL scales `1 ≤ k ≤ d`!). -/
theorem cube4_f2_kernel_characterization_all_d (d : Nat) (z : Word4 d → Bool) :
    (∀ τ : Root4 d, τ.scale ≤ 3 → lineXor4 z τ.toLine4 = false) ↔
    (∃ F1 F2 F3 : BitVecD d → Bool,
      IsNormalizedCube3Match F2 F3 ∧
      (∀ w : Word4 d, z w = cube3MatchColoring F1 F2 F3 w) ∧
      (∀ τ : Root4 d, lineXor4 z τ.toLine4 = false)) := by
  constructor
  · intro hle3
    suffices ∃ F1 F2 F3 : BitVecD d → Bool,
        IsNormalizedCube3Match F2 F3 ∧ (∀ w : Word4 d, z w = cube3MatchColoring F1 F2 F3 w) by
      rcases this with ⟨F1, F2, F3, hnorm, heq⟩
      refine ⟨F1, F2, F3, hnorm, heq, ?_⟩
      intro τ
      have hall := (cube3MatchColoring_annihilates_all_lines F1 F2 F3 τ).1
      unfold lineXor4 at hall ⊢
      rw [heq, heq, heq, heq]
      exact hall
    induction d with
    | zero =>
      refine ⟨fun _ => z Fin.elim0, fun _ => false, fun _ => false, ⟨rfl, rfl, fun i => Fin.elim0 i⟩, ?_⟩
      intro w
      have hw : w = Fin.elim0 := funext (fun i => Fin.elim0 i)
      rw [hw]; unfold cube3MatchColoring; simp
    | succ d ih =>
      -- Slice colorings `z_c w' := z (snocWord w' c)` for `c ∈ {0, 1, 2, 3}`:
      have hslice : ∀ c : Fin 4, ∀ τ : Root4 d, τ.scale ≤ 3 →
          lineXor4 (fun w' => z (snocWord w' c)) τ.toLine4 = false := by
        intro c τ hτ
        have h := hle3 (snocRoot τ c) (by rw [snocRoot_scale]; exact hτ)
        unfold lineXor4 HJ42.ZeroSatKappaSym17.Root4.toLine4 at h ⊢
        dsimp only at h ⊢
        rw [snocRoot_eval, snocRoot_eval, snocRoot_eval, snocRoot_eval] at h
        exact h
      rcases ih (fun w' => z (snocWord w' fin4_0)) (hslice fin4_0) with ⟨A0, B0, C0, hN0, hz0⟩
      rcases ih (fun w' => z (snocWord w' fin4_1)) (hslice fin4_1) with ⟨A1, B1, C1, hN1, hz1⟩
      rcases ih (fun w' => z (snocWord w' fin4_2)) (hslice fin4_2) with ⟨A2, B2, C2, hN2, hz2⟩
      -- Scale-1 line `(w', *)` fixes slice `c = 3` as `z0 ⊕ z1 ⊕ z2`:
      have hz3 : ∀ w' : Word4 d,
          z (snocWord w' fin4_3) =
          xor (xor (z (snocWord w' fin4_0)) (z (snocWord w' fin4_1))) (z (snocWord w' fin4_2)) := by
        intro w'
        have h := hle3 (scale1LastRoot w') (by rw [scale1LastRoot_scale]; decide)
        unfold lineXor4 HJ42.ZeroSatKappaSym17.Root4.toLine4 at h
        dsimp only at h
        rw [scale1LastRoot_eval, scale1LastRoot_eval, scale1LastRoot_eval, scale1LastRoot_eval] at h
        exact xor4_cancel_a h
      let P : BitVecD d → Bool := fun x => xor (A0 x) (A1 x)
      let Q : BitVecD d → Bool := fun x => xor (B0 x) (B2 x)
      let C12 : BitVecD d → Bool := fun x => xor (C1 x) (C2 x)
      have hQ0 : Q (zeroVec d) = false := by dsimp [Q]; rw [hN0.1, hN2.1]; rfl
      have hC12_0 : C12 (zeroVec d) = false := by dsimp [C12]; rw [hN1.2.1, hN2.2.1]; rfl
      have hC12_e : ∀ i : Fin d, C12 (unitVec d i) = false := fun i => by
        dsimp [C12]; rw [hN1.2.2 i, hN2.2.2 i]; rfl
      -- Fundamental Scale-2 identity on wildcards `{i, d}`:
      have hScale2 : ∀ (i : Fin d) (u' v' : BitVecD d), u' i = false → v' i = false →
          xor (xor (xor (P u') (P (setBit u' i))) (xor (Q v') (Q (setBit v' i))))
              (xor (C12 (xorVec u' v')) (C12 (setBit (xorVec u' v') i))) = false := by
        intro i u' v' hui hvi
        let w' := wordOfBits u' v'
        have h := hle3 (scale2Root i w') (by rw [scale2Root_scale]; decide)
        -- Identify the 4 endpoints of `scale2Root i w'`:
        have hev : ∀ (a b : Bool),
            (scale2Root i w').eval (bitsToFin4 a b) =
            snocWord (wordOfBits (if a then setBit u' i else u') (if b then setBit v' i else v')) (bitsToFin4 a b) := by
          intro a b; funext k
          unfold HJ42.ZeroSatKappaSym17.Root4.eval scale2Root snocWord wordOfBits setBit
          by_cases hk : k.val < d
          · simp only [hk, ↓reduceDIte]
            by_cases hki : (⟨k.val, hk⟩ : Fin d) = i
            · rw [hki]; cases a <;> cases b <;> simp [hui, hvi]
            · simp only [hki, ↓reduceIte]
              cases a <;> cases b <;> simp [hki, w', wordOfBits]
          · simp [hk]
        have he0 := hev false false
        have he1 := hev false true
        have he2 := hev true false
        have he3 := hev true true
        dsimp only [bitsToFin4] at he0 he1 he2 he3
        simp only [Bool.false_eq_true, ↓reduceIte] at he0 he1 he2 he3
        unfold lineXor4 HJ42.ZeroSatKappaSym17.Root4.toLine4 at h
        dsimp only at h
        rw [he0, he1, he2, he3, hz3, hz0, hz1, hz2, hz0, hz1, hz2] at h
        unfold cube3MatchColoring at h
        rw [uVec_wordOfBits, vVec_wordOfBits, uvVec_wordOfBits,
            uVec_wordOfBits, vVec_wordOfBits, uvVec_wordOfBits,
            uVec_wordOfBits, vVec_wordOfBits, uvVec_wordOfBits,
            uVec_wordOfBits, vVec_wordOfBits, uvVec_wordOfBits] at h
        have hxi : xorVec u' v' i = false := by unfold xorVec; rw [hui, hvi]; rfl
        have huv_01 : xorVec u' (setBit v' i) = setBit (xorVec u' v') i := by
          funext j; unfold xorVec setBit
          by_cases hj : j = i
          · subst hj; simp [hui]
          · simp [hj]
        have huv_10 : xorVec (setBit u' i) v' = setBit (xorVec u' v') i := by
          funext j; unfold xorVec setBit
          by_cases hj : j = i
          · subst hj; simp [hvi]
          · simp [hj]
        have huv_11 : xorVec (setBit u' i) (setBit v' i) = xorVec u' v' := by
          funext j; unfold xorVec setBit
          by_cases hj : j = i
          · subst hj; simp [hui, hvi]
          · simp [hj]
        rw [huv_01, huv_10, huv_11] at h
        dsimp [P, Q, C12]
        exact scale2_bool_cancel
          (A0 u') (A0 (setBit u' i)) (A1 u') (A1 (setBit u' i)) (A2 (setBit u' i))
          (B0 v') (B0 (setBit v' i)) (B1 (setBit v' i)) (B2 v') (B2 (setBit v' i))
          (C0 (xorVec u' v')) (C1 (xorVec u' v')) (C1 (setBit (xorVec u' v') i))
          (C2 (xorVec u' v')) (C2 (setBit (xorVec u' v') i)) h
      -- Step 1: Set `v' = u'` ⇒ `(P ⊕ Q)(y) = P(0)` everywhere!
      have hPQ_const : ∀ y : BitVecD d, xor (P y) (Q y) = P (zeroVec d) := by
        apply bitVec_peel_induction (fun y => xor (P y) (Q y) = P (zeroVec d))
        · rw [hQ0]; cases P (zeroVec d) <;> rfl
        · intro y i hyi ih
          have hs := hScale2 i y y hyi hyi
          rw [xorVec_self] at hs
          have hset0 : setBit (zeroVec d) i = unitVec d i := by
            funext j; unfold setBit zeroVec unitVec; by_cases hj : j = i <;> simp [hj]
          rw [hset0, hC12_0, hC12_e i] at hs
          revert hs ih
          cases P y <;> cases P (setBit y i) <;> cases Q y <;> cases Q (setBit y i) <;>
          cases P (zeroVec d) <;> decide
      have hP_eq : ∀ y : BitVecD d, P y = xor (Q y) (P (zeroVec d)) := by
        intro y; have h := hPQ_const y
        revert h; cases P y <;> cases Q y <;> cases P (zeroVec d) <;> decide
      -- Step 2: Set `u' = 0` in `hScale2` ⇒ `C12(v') ⊕ C12(setBit v' i) = Q(v') ⊕ Q(setBit v' i) ⊕ Q(e_i)`!
      have hC12_diff : ∀ (i : Fin d) (v' : BitVecD d), v' i = false →
          xor (C12 v') (C12 (setBit v' i)) = xor (xor (Q v') (Q (setBit v' i))) (Q (unitVec d i)) := by
        intro i v' hvi
        have hs := hScale2 i (zeroVec d) v' rfl hvi
        have hset0 : setBit (zeroVec d) i = unitVec d i := by
          funext j; unfold setBit zeroVec unitVec; by_cases hj : j = i <;> simp [hj]
        rw [xorVec_zero_left, hset0, hP_eq (zeroVec d), hP_eq (unitVec d i), hQ0] at hs
        revert hs
        cases P (zeroVec d) <;> cases Q (unitVec d i) <;> cases Q v' <;> cases Q (setBit v' i) <;>
        cases C12 v' <;> cases C12 (setBit v' i) <;> decide
      -- Step 3: Scale-3 line on `{i, j, d}` (`i ≠ j`) at base `(0, 0)` ⇒ `C12 (e_i ⊕ e_j) = false`!
      have hC12_pair : ∀ (i j : Fin d), i ≠ j → C12 (xorVec (unitVec d i) (unitVec d j)) = false := by
        intro i j hij
        have h := hle3 (scale3Root i j) (by rw [scale3Root_scale i j hij]; decide)
        let eij : BitVecD d := xorVec (unitVec d i) (unitVec d j)
        have hev : ∀ (a b : Bool),
            (scale3Root i j).eval (bitsToFin4 a b) =
            snocWord (wordOfBits (if a then eij else zeroVec d) (if b then eij else zeroVec d)) (bitsToFin4 a b) := by
          intro a b; funext k
          unfold HJ42.ZeroSatKappaSym17.Root4.eval scale3Root snocWord wordOfBits eij xorVec unitVec zeroVec
          by_cases hk : k.val < d
          · simp only [hk, ↓reduceDIte]
            by_cases h1 : (⟨k.val, hk⟩ : Fin d) = i
            · have hor : (⟨k.val, hk⟩ : Fin d) = i ∨ (⟨k.val, hk⟩ : Fin d) = j := Or.inl h1
              simp only [hor, ↓reduceIte]
              cases a <;> cases b <;> simp [h1, hij, bitsToFin4]
            · by_cases h2 : (⟨k.val, hk⟩ : Fin d) = j
              · have hor : (⟨k.val, hk⟩ : Fin d) = i ∨ (⟨k.val, hk⟩ : Fin d) = j := Or.inr h2
                simp only [hor, ↓reduceIte]
                cases a <;> cases b <;> simp [h2, Ne.symm hij, bitsToFin4]
              · have hnor : ¬ ((⟨k.val, hk⟩ : Fin d) = i ∨ (⟨k.val, hk⟩ : Fin d) = j) := by
                  intro hor; rcases hor with he | he; exact h1 he; exact h2 he
                simp only [hnor, ↓reduceIte]
                cases a <;> cases b <;> simp [h1, h2, bitsToFin4]
          · simp [hk]
        have he0 := hev false false
        have he1 := hev false true
        have he2 := hev true false
        have he3 := hev true true
        dsimp only [bitsToFin4] at he0 he1 he2 he3
        simp only [Bool.false_eq_true, ↓reduceIte] at he0 he1 he2 he3
        unfold lineXor4 HJ42.ZeroSatKappaSym17.Root4.toLine4 at h
        dsimp only at h
        rw [he0, he1, he2, he3, hz3, hz0, hz1, hz2, hz0, hz1, hz2] at h
        unfold cube3MatchColoring at h
        rw [uVec_wordOfBits, vVec_wordOfBits, uvVec_wordOfBits,
            uVec_wordOfBits, vVec_wordOfBits, uvVec_wordOfBits,
            uVec_wordOfBits, vVec_wordOfBits, uvVec_wordOfBits,
            uVec_wordOfBits, vVec_wordOfBits, uvVec_wordOfBits] at h
        simp only [xorVec_zero_left, xorVec_zero_right, xorVec_self] at h
        have hP0_eij : xor (A0 (zeroVec d)) (A1 (zeroVec d)) = P (zeroVec d) := rfl
        have hP1_eij : xor (A0 eij) (A1 eij) = xor (xor (B0 eij) (B2 eij)) (P (zeroVec d)) := hP_eq eij
        have hB0_0 : B0 (zeroVec d) = false := hN0.1
        have hB2_0 : B2 (zeroVec d) = false := hN2.1
        have hC0_0 : C0 (zeroVec d) = false := hN0.2.1
        have hC1_0 : C1 (zeroVec d) = false := hN1.2.1
        have hC2_0 : C2 (zeroVec d) = false := hN2.2.1
        rw [hB0_0, hB2_0, hC0_0, hC1_0, hC2_0] at h
        dsimp [C12]
        exact scale3_hC12_cancel
          (A0 (zeroVec d)) (A1 (zeroVec d)) (A0 eij) (A1 eij) (A2 eij)
          (B0 eij) (B1 eij) (B2 eij) (C1 eij) (C2 eij) h hP1_eij
      -- Step 4 & 5: For every `i : Fin d`, `Di y := Q(y) ⊕ Q(setBit y i) ⊕ Q(e_i)` is linear on `{y_i = 0}`
      -- and vanishes on `0` and every `e_j` (`j ≠ i`), so `Di y = false` for ALL `y_i = 0`!
      have hDi_zero : ∀ (i : Fin d) (y : BitVecD d), y i = false →
          xor (xor (Q y) (Q (setBit y i))) (Q (unitVec d i)) = false := by
        intro i
        let Di : BitVecD d → Bool := fun y => xor (xor (Q y) (Q (setBit y i))) (Q (unitVec d i))
        have hDi_0 : Di (zeroVec d) = false := by
          dsimp [Di]
          have hset0 : setBit (zeroVec d) i = unitVec d i := by
            funext k; unfold setBit zeroVec unitVec; by_cases hk : k = i <;> simp [hk]
          rw [hset0, hQ0]; cases Q (unitVec d i) <;> rfl
        have hDi_unit : ∀ j : Fin d, j ≠ i → Di (unitVec d j) = false := by
          intro j hji
          have hji_f : unitVec d j i = false := by unfold unitVec; simp [Ne.symm hji]
          have hc := hC12_diff i (unitVec d j) hji_f
          have hset_ej : setBit (unitVec d j) i = xorVec (unitVec d i) (unitVec d j) := by
            funext k; unfold setBit xorVec unitVec
            by_cases hk1 : k = i
            · subst hk1; simp [Ne.symm hji]
            · by_cases hk2 : k = j <;> simp [hk1, hk2, hji]
          rw [hset_ej, hC12_e j, hC12_pair i j (Ne.symm hji)] at hc
          dsimp [Di]; rw [hset_ej]; exact hc.symm
        have hDi_add : ∀ u' v' : BitVecD d, u' i = false → v' i = false →
            Di (xorVec u' v') = xor (Di u') (Di v') := by
          intro u' v' hui hvi
          have hs := hScale2 i u' v' hui hvi
          have hxvi : xorVec u' v' i = false := by unfold xorVec; rw [hui, hvi]; rfl
          rw [hC12_diff i (xorVec u' v') hxvi, hP_eq u', hP_eq (setBit u' i)] at hs
          dsimp [Di]
          revert hs
          cases P (zeroVec d) <;> cases Q (unitVec d i) <;>
          cases Q u' <;> cases Q (setBit u' i) <;>
          cases Q v' <;> cases Q (setBit v' i) <;>
          cases Q (xorVec u' v') <;> cases Q (setBit (xorVec u' v') i) <;> decide
        exact bitVec_peel_avoid i (fun y => Di y = false) hDi_0 (fun x j hji hxi hxj ih => by
          rw [setBit_eq_xorVec_unit x j hxj]
          have heji : unitVec d j i = false := by unfold unitVec; simp [Ne.symm hji]
          rw [hDi_add x (unitVec d j) hxi heji, ih, hDi_unit j hji]; rfl)
      -- Deduce `C12 = 0` (`C2 = C1`) and `Q = linFunc (fun i => Q (unitVec d i))`:
      have hC12_zero : ∀ y : BitVecD d, C12 y = false := by
        apply bitVec_peel_induction (fun y => C12 y = false) hC12_0
        intro y i hyi ih
        have hd := hC12_diff i y hyi
        rw [hDi_zero i y hyi, ih] at hd
        revert hd; cases C12 (setBit y i) <;> decide
      have hC2_eq : ∀ y : BitVecD d, C2 y = C1 y := by
        intro y; have h := hC12_zero y; dsimp [C12] at h
        revert h; cases C1 y <;> cases C2 y <;> decide
      let linL : BitVecD d → Bool := linFunc (fun i => Q (unitVec d i))
      have hQ_eq : ∀ y : BitVecD d, Q y = linL y := by
        apply bitVec_peel_induction (fun y => Q y = linL y)
        · dsimp [linL]; rw [hQ0, linFunc_zero]
        · intro y i hyi ih
          have hd := hDi_zero i y hyi
          dsimp [linL]
          rw [setBit_eq_xorVec_unit y i hyi, linFunc_xorVec, linFunc_unit]
          dsimp [linL] at ih; rw [← ih]
          rw [← setBit_eq_xorVec_unit y i hyi]
          revert hd
          cases Q y <;> cases Q (setBit y i) <;> cases Q (unitVec d i) <;> decide
      -- Assemble normalized `(F1, F2, F3)` on `BitVecD (d + 1)`:
      let F1 : BitVecD (d + 1) → Bool := fun y =>
        if lastBit y then xor (A2 (initVec y)) (linL (initVec y)) else A0 (initVec y)
      let F2 : BitVecD (d + 1) → Bool := fun y =>
        if lastBit y then xor (xor (B1 (initVec y)) (P (zeroVec d))) (linL (initVec y)) else B0 (initVec y)
      let F3 : BitVecD (d + 1) → Bool := fun y =>
        if lastBit y then xor (C1 (initVec y)) (linL (initVec y)) else C0 (initVec y)
      have hinit0 : initVec (zeroVec (d + 1)) = zeroVec d := rfl
      have hlast0 : lastBit (zeroVec (d + 1)) = false := rfl
      have hF_norm : IsNormalizedCube3Match F2 F3 := by
        refine ⟨?_, ?_, ?_⟩
        · dsimp [F2]; rw [hlast0, hinit0]; exact hN0.1
        · dsimp [F3]; rw [hlast0, hinit0]; exact hN0.2.1
        · intro k
          by_cases hkd : k.val < d
          · have hlk : lastBit (unitVec (d + 1) k) = false := by
              unfold lastBit unitVec
              have hne : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) ≠ k := by
                intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
              simp [hne]
            have hik : initVec (unitVec (d + 1) k) = unitVec d ⟨k.val, hkd⟩ := by
              funext j; unfold initVec unitVec
              by_cases hj : j.val = k.val
              · have e2 : j = ⟨k.val, hkd⟩ := Fin.ext hj
                rw [e2]; simp
              · have e1 : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (d + 1)) ≠ k :=
                  fun h => hj (congrArg Fin.val h)
                have e2 : j ≠ ⟨k.val, hkd⟩ := fun h => hj (congrArg Fin.val h)
                simp [e1, e2]
            dsimp [F3]; rw [hlk, hik]; exact hN0.2.2 ⟨k.val, hkd⟩
          · have hk : k = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (show k.val = d by omega)
            subst hk
            have hlk : lastBit (unitVec (d + 1) ⟨d, Nat.lt_succ_self d⟩) = true := by
              unfold lastBit unitVec; simp
            have hik : initVec (unitVec (d + 1) ⟨d, Nat.lt_succ_self d⟩) = zeroVec d := by
              funext j; unfold initVec unitVec zeroVec
              have hne : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (d + 1)) ≠ ⟨d, Nat.lt_succ_self d⟩ := by
                intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
              simp [hne]
            dsimp [F3, linL]; rw [hlk, hik, hN1.2.1, linFunc_zero]; rfl
      refine ⟨F1, F2, F3, hF_norm, ?_⟩
      intro w
      let w' : Word4 d := fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let c : Fin 4 := w ⟨d, Nat.lt_succ_self d⟩
      have hw_snoc : w = snocWord w' c := by
        funext i; unfold snocWord
        by_cases hi : i.val < d
        · simp [hi, w']
        · have he : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (show i.val = d by omega)
          subst he; simp [c]
      rw [hw_snoc]
      have huv_eq : uvVec w' = xorVec (uVec w') (vVec w') := rfl
      have hlin_uv : linL (uvVec w') = xor (linL (uVec w')) (linL (vVec w')) := by
        rw [huv_eq]; exact linFunc_xorVec _ _ _
      have hA1_eq : A1 (uVec w') = xor (xor (A0 (uVec w')) (linL (uVec w'))) (P (zeroVec d)) := by
        have h := hP_eq (uVec w'); rw [hQ_eq] at h; dsimp [P] at h ⊢
        revert h
        cases A0 (uVec w') <;> cases A1 (uVec w') <;> cases linL (uVec w') <;>
        cases A0 (zeroVec d) <;> cases A1 (zeroVec d) <;> decide
      have hB2_eq : B2 (vVec w') = xor (B0 (vVec w')) (linL (vVec w')) := by
        have h := hQ_eq (vVec w'); dsimp [Q] at h
        revert h; cases B0 (vVec w') <;> cases B2 (vVec w') <;> cases linL (vVec w') <;> decide
      have hC2_w : C2 (uvVec w') = C1 (uvVec w') := hC2_eq (uvVec w')
      have hcheck_c : ∀ x : Fin 4,
          z (snocWord w' x) = cube3MatchColoring F1 F2 F3 (snocWord w' x) := by
        intro x
        have hiu : initVec (uVec (snocWord w' x)) = uVec w' := by
          funext i; unfold initVec uVec snocWord; simp [i.isLt]
        have hiv : initVec (vVec (snocWord w' x)) = vVec w' := by
          funext i; unfold initVec vVec snocWord; simp [i.isLt]
        have hiuv : initVec (uvVec (snocWord w' x)) = uvVec w' := by
          funext i; unfold initVec uvVec snocWord; simp [i.isLt]
        have hlu : lastBit (uVec (snocWord w' x)) = uBit x := by
          unfold lastBit uVec snocWord; simp
        have hlv : lastBit (vVec (snocWord w' x)) = vBit x := by
          unfold lastBit vVec snocWord; simp
        have hluv : lastBit (uvVec (snocWord w' x)) = xor (uBit x) (vBit x) := by
          unfold lastBit uvVec snocWord; simp
        unfold cube3MatchColoring; dsimp [F1, F2, F3]
        rw [hlu, hlv, hluv, hiu, hiv, hiuv]
        clear hiu hiv hiuv hlu hlv hluv
        revert x; apply fin4_cases
        · rw [hz0]; unfold cube3MatchColoring; simp [uBit, vBit]
        · rw [hz1]; unfold cube3MatchColoring; rw [hlin_uv, hA1_eq]
          simp only [uBit, vBit]
          cases A0 (uVec w') <;> cases B1 (vVec w') <;> cases C1 (uvVec w') <;>
          cases linL (uVec w') <;> cases linL (vVec w') <;> cases P (zeroVec d) <;> rfl
        · rw [hz2]; unfold cube3MatchColoring; rw [hlin_uv, hB2_eq, hC2_w]
          simp only [uBit, vBit]
          cases A2 (uVec w') <;> cases B0 (vVec w') <;> cases C1 (uvVec w') <;>
          cases linL (uVec w') <;> cases linL (vVec w') <;> rfl
        · rw [hz3, hz0, hz1, hz2]; unfold cube3MatchColoring; rw [hA1_eq, hB2_eq, hC2_w]
          simp only [uBit, vBit]
          cases A0 (uVec w') <;> cases A2 (uVec w') <;> cases B0 (vVec w') <;> cases B1 (vVec w') <;>
          cases C0 (uvVec w') <;> cases C1 (uvVec w') <;> cases linL (uVec w') <;> cases linL (vVec w') <;>
          cases P (zeroVec d) <;> rfl
      exact hcheck_c c
  · rintro ⟨_, _, _, _, _, hall⟩ τ _
    exact hall τ

-- =============================================================================
-- SECTION 2: POINTWISE REALIZABILITY DUALITY, `T_2^(4)` COLLAPSE, & `T_6^(4)` / `[4]^6` ONSET
-- =============================================================================

/-- A Boolean coloring `z` is pointwise realizable on `E` if some line-free `±1` sign coloring
    `f` has `e_L(f) ≤ e_L^{F_2}(z)` simultaneously on every `L ∈ E`. -/
def PointwiseRealizableFor {V : Type} (E : List (Line4 V)) (z : V → Bool) : Prop :=
  ∃ f : V → Int, IsGlobalSignColoring f ∧ (∀ L ∈ E, LineFree4 f L) ∧
    (∀ L ∈ E, lineBal f L ≤ f2LineEven z L)

/-- Hypergraph `E` is pointwise realizable iff EVERY `F_2` assignment is pointwise dominated. -/
def PointwiseRealizable {V : Type} (E : List (Line4 V)) : Prop :=
  ∀ z : V → Bool, PointwiseRealizableFor E z

/-- Rule `R` uses only weighted and catalyst lines from `E`. -/
def RuleSupportedOn {V : Type} (E : List (Line4 V)) (R : ForcingRule V) : Prop :=
  (∀ p ∈ R.weightedLines, p.1 ∈ E) ∧ (∀ c ∈ R.catalystLines, c ∈ E)

private theorem evalWeighted_le_evalWeightedF2_of_pointwise {V : Type}
    (f : V → Int) (z : V → Bool) :
    ∀ (wl : List (Line4 V × Nat)),
      (∀ p ∈ wl, lineBal f p.1 ≤ f2LineEven z p.1) →
      evalWeighted f wl ≤ evalWeightedF2 z wl
  | [], _ => Nat.le_refl 0
  | (L, w) :: rest, hle => by
    simp only [evalWeighted, evalWeightedF2]
    have h1 : lineBal f L ≤ f2LineEven z L := hle (L, w) (List.Mem.head _)
    have h2 : evalWeighted f rest ≤ evalWeightedF2 z rest :=
      evalWeighted_le_evalWeightedF2_of_pointwise f z rest (fun p hp => hle p (List.Mem.tail _ hp))
    have hmul : w * lineBal f L ≤ w * f2LineEven z L := Nat.mul_le_mul_left w h1
    omega

/-- **Theorem 2.1 (`pointwise_realizable_collapses_layer3_to_layer2B`)**:
    Whenever every `F_2` parity pattern on `E` is pointwise realizable by a line-free sign coloring,
    Layer 3 collapses completely onto Layer 2B: every `Sound` forcing rule supported on `E` is
    automatically `F2Sound`, so NO `StrictlyNonParity` rule can exist on `E`! -/
theorem pointwise_realizable_collapses_layer3_to_layer2B {V : Type}
    (E : List (Line4 V)) (hpr : PointwiseRealizable E)
    (R : ForcingRule V) (hsup : RuleSupportedOn E R) :
    (R.Sound ↔ R.F2Sound) ∧ ¬ R.StrictlyNonParity := by
  have hiff : R.Sound ↔ R.F2Sound := by
    constructor
    · intro hsound z
      rcases hpr z with ⟨f, hf, hlfE, hdom⟩
      have hreq : ∀ L ∈ R.requiredLines, LineFree4 f L := by
        intro L hL
        unfold ForcingRule.requiredLines at hL
        rcases List.mem_append.mp hL with hw | hc
        · rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
          exact hlfE p.1 (hsup.1 p hp)
        · exact hlfE L (hsup.2 L hc)
      have hRge : R.eval f ≥ R.bound := hsound f hf hreq
      have hle : R.eval f ≤ R.evalF2 z :=
        evalWeighted_le_evalWeightedF2_of_pointwise f z R.weightedLines
          (fun p hp => hdom p.1 (hsup.1 p hp))
      exact Nat.le_trans hRge hle
    · exact ForcingRule.f2Sound_implies_sound R
  refine ⟨hiff, ?_⟩
  intro ⟨hs, hnf2⟩
  exact hnf2 (hiff.mp hs)

private theorem lineBal_le_one {V : Type} (f : V → Int) (L : Line4 V) : lineBal f L ≤ 1 := by
  unfold lineBal
  by_cases h : lineSum4 f L = 0 <;> simp [h]

private theorem evalWeighted_unit_zero_all {V : Type} (f : V → Int) :
    ∀ (ls : List (Line4 V)),
      evalWeighted f (ls.map (fun L => (L, 1))) = 0 →
      ∀ L ∈ ls, lineBal f L = 0
  | [], _, _, hm => nomatch hm
  | L0 :: rest, hz, L, hm => by
    simp only [List.map_cons, evalWeighted, Nat.one_mul] at hz
    rcases List.mem_cons.mp hm with rfl | hrest
    · omega
    · exact evalWeighted_unit_zero_all f rest (by omega) L hrest

private theorem evalWeightedF2_unit_zero_of_all {V : Type} (z : V → Bool) :
    ∀ (ls : List (Line4 V)),
      (∀ L ∈ ls, f2LineEven z L = 0) →
      evalWeightedF2 z (ls.map (fun L => (L, 1))) = 0
  | [], _ => rfl
  | L0 :: rest, hall => by
    simp only [List.map_cons, evalWeightedF2, Nat.one_mul,
      hall L0 (List.Mem.head _),
      evalWeightedF2_unit_zero_of_all z rest (fun L hL => hall L (List.Mem.tail _ hL))]

/-- **Theorem 2.2 (`unmatched_coset_induces_strictly_non_parity`)**:
    Converse to Pointwise Realizability Duality: any `F_2` assignment `z : V → Bool` that is NOT
    pointwise realizable on `E` canonically generates a `StrictlyNonParity` catalyst forcing rule
    supported on `E` (unit weight on `{L ∈ E | e_L^{F_2}(z) = 0}`, zero-weight catalysts on
    `{L ∈ E | e_L^{F_2}(z) = 1}`, threshold `bound = 1`). -/
theorem unmatched_coset_induces_strictly_non_parity {V : Type}
    (E : List (Line4 V)) (z : V → Bool) (hnot : ¬ PointwiseRealizableFor E z) :
    let R : ForcingRule V :=
      { weightedLines := (E.filter (fun L => decide (f2LineEven z L = 0))).map (fun L => (L, 1)),
        catalystLines := E.filter (fun L => decide (f2LineEven z L = 1)),
        bound := 1 }
    RuleSupportedOn E R ∧ R.StrictlyNonParity := by
  intro R
  have hsup : RuleSupportedOn E R := by
    constructor
    · intro p hp
      rcases List.mem_map.mp hp with ⟨L, hLf, rfl⟩
      exact (List.mem_filter.mp hLf).1
    · intro c hc
      exact (List.mem_filter.mp hc).1
  refine ⟨hsup, ?_, ?_⟩
  · -- Soundness:
    intro f hf hreq
    by_cases hlt : R.eval f < 1
    · exfalso
      have hev0 : evalWeighted f ((E.filter (fun L => decide (f2LineEven z L = 0))).map (fun L => (L, 1))) = 0 := by
        unfold ForcingRule.eval R at hlt; dsimp only at hlt; omega
      have hbal0 := evalWeighted_unit_zero_all f _ hev0
      apply hnot
      refine ⟨f, hf, ?_, ?_⟩
      · intro L hLE
        have h01 : f2LineEven z L = 0 ∨ f2LineEven z L = 1 := by
          rw [f2LineEven_eq_ite_lineXor4]; cases lineXor4 z L <;> simp
        rcases h01 with hz0 | hz1
        · apply hreq L
          unfold ForcingRule.requiredLines R; dsimp only
          apply List.mem_append_left
          exact List.mem_map.mpr ⟨(L, 1), List.mem_map.mpr ⟨L, List.mem_filter.mpr ⟨hLE, by simp [hz0]⟩, rfl⟩, rfl⟩
        · apply hreq L
          unfold ForcingRule.requiredLines R; dsimp only
          apply List.mem_append_right
          exact List.mem_filter.mpr ⟨hLE, by simp [hz1]⟩
      · intro L hLE
        have h01 : f2LineEven z L = 0 ∨ f2LineEven z L = 1 := by
          rw [f2LineEven_eq_ite_lineXor4]; cases lineXor4 z L <;> simp
        rcases h01 with hz0 | hz1
        · rw [hbal0 L (List.mem_filter.mpr ⟨hLE, by simp [hz0]⟩)]; omega
        · rw [hz1]; exact lineBal_le_one f L
    · change R.eval f ≥ 1; omega
  · -- ¬ F2Sound (witnessed directly by `z`!):
    intro hf2
    have hge := hf2 z
    have hz0 : R.evalF2 z = 0 := by
      unfold ForcingRule.evalF2 R; dsimp only
      apply evalWeightedF2_unit_zero_of_all
      intro L hLf
      have h := (List.mem_filter.mp hLf).2
      simpa using h
    rw [hz0] at hge
    change 0 ≥ 1 at hge
    omega

/-- Exact 16-coset line-free witness table for `T2FiveStarCycle` on `Fin 10`. -/
def t2FiveStarWitnesses : List (List Bool) := [
  [false, false, false, true, false, false, true, true, false, false],
  [false, false, true, true, false, false, true, false, true, false],
  [false, false, false, true, false, true, true, false, true, false],
  [false, false, false, true, false, false, true, true, false, false],
  [false, false, false, true, false, false, true, true, true, false],
  [false, false, false, true, false, false, true, true, false, false],
  [false, false, false, true, false, false, true, true, false, false],
  [false, false, false, true, false, false, true, true, true, false],
  [false, false, false, true, false, false, true, true, false, true],
  [false, false, false, true, false, false, true, true, false, false],
  [false, false, false, true, false, false, true, true, false, false],
  [false, false, false, true, false, false, true, true, false, true],
  [false, false, false, true, false, false, true, true, false, false],
  [false, false, false, true, false, false, true, true, false, true],
  [false, false, false, true, false, false, true, true, false, true],
  [false, false, false, true, false, false, true, true, false, false]
]

private def listBoolAt : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, n + 1 => listBoolAt bs n

private def t2WitnessSign (mask : Nat) (v : Fin 10) : Int :=
  boolToSign (listBoolAt (t2FiveStarWitnesses.getD mask []) v.val)

private def checkT2Line (f : Fin 10 → Int) (L : Line4 (Fin 10)) (ev : Nat) : Bool :=
  let s := lineSum4 f L
  decide (s ≠ 4) && decide (s ≠ -4) && decide (lineBal f L ≤ ev)

private def checkAll16T2Cosets : Bool :=
  (List.range 16).all (fun mask =>
    let e0 := (mask >>> 0) &&& 1
    let e1 := (mask >>> 1) &&& 1
    let e2 := (mask >>> 2) &&& 1
    let e3 := (mask >>> 3) &&& 1
    let e4 := 1 - ((e0 + e1 + e2 + e3) % 2)
    let f := t2WitnessSign mask
    checkT2Line f (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩) e0 &&
    checkT2Line f (⟨0, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩) e1 &&
    checkT2Line f (⟨4, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩) e2 &&
    checkT2Line f (⟨5, by decide⟩, ⟨7, by decide⟩, ⟨2, by decide⟩, ⟨9, by decide⟩) e3 &&
    checkT2Line f (⟨6, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨3, by decide⟩) e4)

private theorem checkAll16T2Cosets_ok : checkAll16T2Cosets = true := by decide

private theorem t2_five_star_parity_sum_odd (z : Fin 10 → Bool) :
    let L0 : Line4 (Fin 10) := (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩)
    let L1 : Line4 (Fin 10) := (⟨0, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩)
    let L2 : Line4 (Fin 10) := (⟨4, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩)
    let L3 : Line4 (Fin 10) := (⟨5, by decide⟩, ⟨7, by decide⟩, ⟨2, by decide⟩, ⟨9, by decide⟩)
    let L4 : Line4 (Fin 10) := (⟨6, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨3, by decide⟩)
    f2LineEven z L4 = 1 - ((f2LineEven z L0 + f2LineEven z L1 + f2LineEven z L2 + f2LineEven z L3) % 2) := by
  intro L0 L1 L2 L3 L4
  rw [f2LineEven_eq_ite_lineXor4, f2LineEven_eq_ite_lineXor4, f2LineEven_eq_ite_lineXor4,
      f2LineEven_eq_ite_lineXor4, f2LineEven_eq_ite_lineXor4]
  unfold lineXor4 L0 L1 L2 L3 L4
  dsimp only
  cases z ⟨0, by decide⟩ <;> cases z ⟨1, by decide⟩ <;> cases z ⟨2, by decide⟩ <;>
  cases z ⟨3, by decide⟩ <;> cases z ⟨4, by decide⟩ <;> cases z ⟨5, by decide⟩ <;>
  cases z ⟨6, by decide⟩ <;> cases z ⟨7, by decide⟩ <;> cases z ⟨8, by decide⟩ <;>
  cases z ⟨9, by decide⟩ <;> rfl

/-- **Theorem 2.3 (`T2_simplex_no_strictly_non_parity_rules`)**:
    Complete Layer-3 collapse on `T_2^(4)` (`T2FiveStarCycle`): all 16 `F_2`-parity cosets are
    pointwise dominated by explicit line-free sign colorings, hence NO `StrictlyNonParity`
    forcing rule exists on `T_2^(4)`. -/
theorem T2_simplex_no_strictly_non_parity_rules :
    PointwiseRealizable T2FiveStarCycle ∧
    ∀ R : ForcingRule (Fin 10), RuleSupportedOn T2FiveStarCycle R → ¬ R.StrictlyNonParity := by
  have hpr : PointwiseRealizable T2FiveStarCycle := by
    intro z
    let L0 : Line4 (Fin 10) := (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩)
    let L1 : Line4 (Fin 10) := (⟨0, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩)
    let L2 : Line4 (Fin 10) := (⟨4, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩)
    let L3 : Line4 (Fin 10) := (⟨5, by decide⟩, ⟨7, by decide⟩, ⟨2, by decide⟩, ⟨9, by decide⟩)
    let L4 : Line4 (Fin 10) := (⟨6, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨3, by decide⟩)
    let e0 := f2LineEven z L0
    let e1 := f2LineEven z L1
    let e2 := f2LineEven z L2
    let e3 := f2LineEven z L3
    have he0 : e0 = 0 ∨ e0 = 1 := by dsimp [e0]; rw [f2LineEven_eq_ite_lineXor4]; cases lineXor4 z L0 <;> simp
    have he1 : e1 = 0 ∨ e1 = 1 := by dsimp [e1]; rw [f2LineEven_eq_ite_lineXor4]; cases lineXor4 z L1 <;> simp
    have he2 : e2 = 0 ∨ e2 = 1 := by dsimp [e2]; rw [f2LineEven_eq_ite_lineXor4]; cases lineXor4 z L2 <;> simp
    have he3 : e3 = 0 ∨ e3 = 1 := by dsimp [e3]; rw [f2LineEven_eq_ite_lineXor4]; cases lineXor4 z L3 <;> simp
    have he4 : f2LineEven z L4 = 1 - ((e0 + e1 + e2 + e3) % 2) := t2_five_star_parity_sum_odd z
    let mask : Nat := e0 + 2 * e1 + 4 * e2 + 8 * e3
    have hmask_lt : mask < 16 := by omega
    have hbit0 : (mask >>> 0) &&& 1 = e0 := by rcases he0 with h0 | h0 <;> rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2 <;> rcases he3 with h3 | h3 <;> simp [mask, h0, h1, h2, h3]
    have hbit1 : (mask >>> 1) &&& 1 = e1 := by rcases he0 with h0 | h0 <;> rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2 <;> rcases he3 with h3 | h3 <;> simp [mask, h0, h1, h2, h3]
    have hbit2 : (mask >>> 2) &&& 1 = e2 := by rcases he0 with h0 | h0 <;> rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2 <;> rcases he3 with h3 | h3 <;> simp [mask, h0, h1, h2, h3]
    have hbit3 : (mask >>> 3) &&& 1 = e3 := by rcases he0 with h0 | h0 <;> rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2 <;> rcases he3 with h3 | h3 <;> simp [mask, h0, h1, h2, h3]
    have hall := List.all_eq_true.mp checkAll16T2Cosets_ok mask (List.mem_range.mpr hmask_lt)
    dsimp only at hall
    rw [hbit0, hbit1, hbit2, hbit3, ← he4] at hall
    simp only [Bool.and_eq_true] at hall
    rcases hall with ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩
    have unpack : ∀ L ev, checkT2Line (t2WitnessSign mask) L ev = true →
        LineFree4 (t2WitnessSign mask) L ∧ lineBal (t2WitnessSign mask) L ≤ ev := by
      intro L ev h
      unfold checkT2Line at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩
    refine ⟨t2WitnessSign mask, fun v => boolToSign_isSign _, ?_, ?_⟩
    · intro L hL
      unfold T2FiveStarCycle at hL
      rcases List.mem_cons.mp hL with rfl | hL
      · exact (unpack L0 e0 hc0).1
      · rcases List.mem_cons.mp hL with rfl | hL
        · exact (unpack L1 e1 hc1).1
        · rcases List.mem_cons.mp hL with rfl | hL
          · exact (unpack L2 e2 hc2).1
          · rcases List.mem_cons.mp hL with rfl | hL
            · exact (unpack L3 e3 hc3).1
            · rcases List.mem_cons.mp hL with rfl | hL
              · exact (unpack L4 (f2LineEven z L4) hc4).1
              · nomatch hL
    · intro L hL
      unfold T2FiveStarCycle at hL
      rcases List.mem_cons.mp hL with rfl | hL
      · exact (unpack L0 e0 hc0).2
      · rcases List.mem_cons.mp hL with rfl | hL
        · exact (unpack L1 e1 hc1).2
        · rcases List.mem_cons.mp hL with rfl | hL
          · exact (unpack L2 e2 hc2).2
          · rcases List.mem_cons.mp hL with rfl | hL
            · exact (unpack L3 e3 hc3).2
            · rcases List.mem_cons.mp hL with rfl | hL
              · exact (unpack L4 (f2LineEven z L4) hc4).2
              · nomatch hL
  exact ⟨hpr, fun R hsup => (pointwise_realizable_collapses_layer3_to_layer2B T2FiveStarCycle hpr R hsup).2⟩

-- -----------------------------------------------------------------------------
-- Subsection 2B: `T_6^(4)` Mod-5 Layer-3 Catalyst Onset (`78` odd, `27` cats, `550`-branch BDT)
-- -----------------------------------------------------------------------------

/-- Mod-5 non-realizable parity witness `z5(u) = 1[((2u_0 + 2u_1 + 2u_2) % 5) < 2]` on `T_6^(4)`. -/
def z5T6 (u : SimplexPt) : Bool :=
  decide (((2 * u.1 + 2 * u.2.1 + 2 * u.2.2.1) % 5) < 2)

/-- All corners of `T_N^(4)` at scale `k` as `(k, b)` pairs. -/
def simplexScaleSpecs (N k : Nat) : List (Nat × SimplexPt) :=
  let rem := N - k
  (List.range (rem + 1)).flatMap (fun a =>
    (List.range (rem - a + 1)).flatMap (fun b =>
      (List.range (rem - a - b + 1)).map (fun c =>
        (k, (a, b, c, rem - a - b - c)))))

private theorem mem_simplexScaleSpecs (N k : Nat) (b : SimplexPt) (hb : ptSum b + k = N) :
    (k, b) ∈ simplexScaleSpecs N k := by
  rcases b with ⟨a, b1, c, d⟩
  unfold ptSum at hb; dsimp only at hb
  unfold simplexScaleSpecs
  apply List.mem_flatMap.mpr
  refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b1, List.mem_range.mpr (by omega), ?_⟩
  apply List.mem_map.mpr
  refine ⟨c, List.mem_range.mpr (by omega), ?_⟩
  have hd : N - k - a - b1 - c = d := by omega
  rw [hd]

/-- All 126 corners of `T_6^(4)` ordered by `k = 1..6`. -/
def t6AllCornerSpecs : List (Nat × SimplexPt) :=
  (List.range 6).flatMap (fun i => simplexScaleSpecs 6 (i + 1))

/-- The exact 78 odd-`z5T6` corners of `T_6^(4)` (full GF(2) rank `66/66`). -/
def t6Mod5OddSpecs : List (Nat × SimplexPt) :=
  t6AllCornerSpecs.filter (fun p => cornerXor z5T6 p.1 p.2)

/-- The 7 even-endpoint-cancellation XOR derivations covering all remaining scale-1 and scale-3
    corners of `T_6^(4)` from `t6Mod5OddSpecs`. -/
def t6Derivations : List ((Nat × SimplexPt) × List Nat) := [
  ((1, (0, 0, 1, 4)), [1, 5, 19, 54]),
  ((1, (0, 1, 0, 4)), [5, 9, 23, 55]),
  ((1, (1, 0, 0, 4)), [0, 1, 9, 19, 23, 53, 54, 55]),
  ((3, (0, 0, 0, 3)), [2, 3, 7, 13, 14, 16, 21, 30, 43, 44, 46, 49, 53, 57, 61, 69]),
  ((3, (0, 0, 1, 2)), [1, 3, 5, 14, 19, 44, 54, 57, 59, 64]),
  ((3, (0, 1, 0, 2)), [5, 7, 9, 16, 23, 46, 55, 59, 61, 66]),
  ((3, (1, 0, 0, 2)), [0, 1, 9, 19, 21, 23, 30, 49, 53, 54, 55, 64, 66, 69])
]

/-- The 27 inclusion-minimal zero-weight catalyst corners of `T_6^(4)`. -/
def t6MinCatalysts27 : List (Nat × SimplexPt) := [
  (1, (0, 0, 1, 4)),
  (1, (0, 1, 0, 4)),
  (1, (1, 0, 0, 4)),
  (2, (0, 0, 2, 2)),
  (2, (0, 0, 3, 1)),
  (2, (0, 0, 4, 0)),
  (2, (0, 1, 1, 2)),
  (2, (0, 1, 2, 1)),
  (2, (0, 1, 3, 0)),
  (2, (0, 2, 0, 2)),
  (2, (0, 2, 1, 1)),
  (2, (0, 4, 0, 0)),
  (2, (1, 2, 1, 0)),
  (2, (2, 0, 0, 2)),
  (2, (2, 0, 1, 1)),
  (2, (2, 1, 1, 0)),
  (2, (4, 0, 0, 0)),
  (3, (0, 0, 1, 2)),
  (3, (0, 1, 0, 2)),
  (3, (1, 0, 0, 2)),
  (4, (0, 0, 2, 0)),
  (4, (0, 1, 1, 0)),
  (4, (0, 2, 0, 0)),
  (4, (1, 1, 0, 0)),
  (5, (0, 0, 1, 0)),
  (5, (0, 1, 0, 0)),
  (5, (1, 0, 0, 0))
]

/-- The Mod-5 Layer-3 catalyst forcing rule on `T_6^(4)`: 78 unit-weighted odd-`z5T6` corners,
    27 inclusion-minimal zero-weight catalyst corners, `bound = 1`. -/
def t6Mod5Rule : ForcingRule SimplexPt where
  weightedLines := t6Mod5OddSpecs.map (fun p => (simplexCorner p.1 p.2, 1))
  catalystLines := t6MinCatalysts27.map (fun p => simplexCorner p.1 p.2)
  bound := 1

/-- Binary Decision Tree over the 17 normalized `F_2`-kernel coordinates of `T_6^(4)`. -/
inductive BDT where
  | leaf (catIdx : Nat) : BDT
  | branch (bit : Nat) (lo hi : BDT) : BDT

def t6Mod5BDT : BDT := BDT.branch 0 (BDT.branch 15 (BDT.branch 14 (BDT.branch 1 (BDT.leaf 1) (BDT.branch 6 (BDT.leaf 0) (BDT.branch 16 (BDT.branch 3 (BDT.branch 8 (BDT.branch 12 (BDT.branch 10 (BDT.branch 5 (BDT.leaf 16) (BDT.leaf 22)) (BDT.leaf 20)) (BDT.leaf 3)) (BDT.branch 12 (BDT.branch 10 (BDT.branch 7 (BDT.leaf 18) (BDT.branch 4 (BDT.leaf 24) (BDT.branch 9 (BDT.branch 13 (BDT.branch 11 (BDT.branch 5 (BDT.leaf 25) (BDT.leaf 23)) (BDT.leaf 4)) (BDT.leaf 14)) (BDT.branch 2 (BDT.leaf 8) (BDT.leaf 15))))) (BDT.leaf 20)) (BDT.leaf 9))) (BDT.branch 8 (BDT.branch 12 (BDT.branch 10 (BDT.branch 5 (BDT.branch 9 (BDT.leaf 25) (BDT.branch 11 (BDT.leaf 26) (BDT.leaf 23))) (BDT.leaf 16)) (BDT.branch 7 (BDT.branch 2 (BDT.leaf 6) (BDT.branch 9 (BDT.branch 5 (BDT.leaf 25) (BDT.leaf 22)) (BDT.branch 5 (BDT.branch 11 (BDT.branch 13 (BDT.leaf 10) (BDT.leaf 4)) (BDT.leaf 23)) (BDT.leaf 22)))) (BDT.branch 5 (BDT.branch 9 (BDT.leaf 25) (BDT.branch 2 (BDT.leaf 8) (BDT.branch 11 (BDT.branch 13 (BDT.leaf 14) (BDT.leaf 7)) (BDT.leaf 23)))) (BDT.leaf 22)))) (BDT.leaf 3)) (BDT.leaf 13))) (BDT.leaf 2)))) (BDT.branch 6 (BDT.branch 1 (BDT.branch 16 (BDT.leaf 2) (BDT.branch 3 (BDT.branch 8 (BDT.leaf 13) (BDT.branch 12 (BDT.branch 5 (BDT.leaf 11) (BDT.leaf 22)) (BDT.leaf 9))) (BDT.branch 8 (BDT.branch 12 (BDT.branch 10 (BDT.leaf 5) (BDT.leaf 20)) (BDT.leaf 3)) (BDT.branch 5 (BDT.branch 10 (BDT.branch 9 (BDT.leaf 25) (BDT.branch 4 (BDT.leaf 24) (BDT.leaf 21))) (BDT.leaf 20)) (BDT.leaf 22))))) (BDT.branch 12 (BDT.branch 8 (BDT.branch 10 (BDT.branch 2 (BDT.leaf 17) (BDT.branch 7 (BDT.branch 9 (BDT.branch 3 (BDT.leaf 18) (BDT.branch 5 (BDT.leaf 25) (BDT.leaf 11))) (BDT.branch 4 (BDT.leaf 15) (BDT.leaf 21))) (BDT.leaf 6))) (BDT.branch 3 (BDT.branch 5 (BDT.leaf 11) (BDT.branch 9 (BDT.branch 7 (BDT.leaf 18) (BDT.branch 2 (BDT.leaf 17) (BDT.leaf 6))) (BDT.branch 7 (BDT.leaf 18) (BDT.branch 2 (BDT.leaf 8) (BDT.leaf 6))))) (BDT.leaf 20))) (BDT.leaf 3)) (BDT.branch 8 (BDT.branch 3 (BDT.branch 10 (BDT.branch 7 (BDT.branch 2 (BDT.leaf 6) (BDT.branch 9 (BDT.branch 4 (BDT.leaf 24) (BDT.leaf 15)) (BDT.leaf 8))) (BDT.branch 4 (BDT.leaf 24) (BDT.branch 9 (BDT.branch 13 (BDT.branch 11 (BDT.branch 2 (BDT.leaf 7) (BDT.leaf 8)) (BDT.leaf 4)) (BDT.leaf 14)) (BDT.leaf 21)))) (BDT.leaf 5)) (BDT.leaf 9)) (BDT.branch 3 (BDT.branch 10 (BDT.leaf 5) (BDT.branch 5 (BDT.leaf 22) (BDT.branch 9 (BDT.branch 7 (BDT.branch 2 (BDT.leaf 6) (BDT.leaf 17)) (BDT.branch 2 (BDT.branch 11 (BDT.leaf 23) (BDT.branch 13 (BDT.leaf 4) (BDT.leaf 14))) (BDT.leaf 8))) (BDT.branch 7 (BDT.branch 2 (BDT.leaf 6) (BDT.leaf 8)) (BDT.branch 2 (BDT.branch 4 (BDT.leaf 15) (BDT.leaf 21)) (BDT.leaf 17)))))) (BDT.leaf 9))))) (BDT.branch 1 (BDT.branch 12 (BDT.branch 8 (BDT.branch 3 (BDT.branch 10 (BDT.leaf 5) (BDT.branch 7 (BDT.leaf 18) (BDT.branch 2 (BDT.leaf 17) (BDT.leaf 6)))) (BDT.leaf 9)) (BDT.branch 3 (BDT.branch 10 (BDT.branch 5 (BDT.branch 9 (BDT.leaf 25) (BDT.branch 4 (BDT.leaf 24) (BDT.leaf 21))) (BDT.leaf 22)) (BDT.leaf 5)) (BDT.leaf 9))) (BDT.branch 8 (BDT.branch 10 (BDT.branch 3 (BDT.branch 5 (BDT.branch 9 (BDT.leaf 25) (BDT.branch 4 (BDT.leaf 24) (BDT.leaf 21))) (BDT.leaf 11)) (BDT.leaf 20)) (BDT.branch 3 (BDT.branch 5 (BDT.branch 9 (BDT.leaf 25) (BDT.branch 7 (BDT.branch 2 (BDT.leaf 6) (BDT.leaf 8)) (BDT.branch 13 (BDT.leaf 14) (BDT.branch 4 (BDT.branch 2 (BDT.leaf 15) (BDT.branch 11 (BDT.leaf 7) (BDT.leaf 4))) (BDT.leaf 21))))) (BDT.leaf 11)) (BDT.branch 5 (BDT.leaf 11) (BDT.branch 9 (BDT.branch 7 (BDT.branch 2 (BDT.leaf 6) (BDT.branch 16 (BDT.leaf 13) (BDT.branch 11 (BDT.leaf 26) (BDT.branch 13 (BDT.leaf 7) (BDT.leaf 4))))) (BDT.leaf 18)) (BDT.branch 7 (BDT.branch 2 (BDT.leaf 6) (BDT.leaf 8)) (BDT.leaf 18)))))) (BDT.leaf 3))) (BDT.branch 16 (BDT.branch 3 (BDT.branch 8 (BDT.leaf 13) (BDT.branch 12 (BDT.leaf 9) (BDT.branch 5 (BDT.leaf 22) (BDT.leaf 11)))) (BDT.branch 8 (BDT.branch 12 (BDT.leaf 3) (BDT.branch 10 (BDT.leaf 20) (BDT.leaf 5))) (BDT.branch 5 (BDT.leaf 22) (BDT.branch 10 (BDT.leaf 20) (BDT.branch 9 (BDT.branch 11 (BDT.leaf 23) (BDT.leaf 26)) (BDT.branch 13 (BDT.branch 7 (BDT.branch 11 (BDT.leaf 10) (BDT.leaf 4)) (BDT.leaf 14)) (BDT.leaf 19))))))) (BDT.leaf 2))))) (BDT.branch 14 (BDT.branch 6 (BDT.branch 1 (BDT.branch 16 (BDT.branch 3 (BDT.branch 8 (BDT.leaf 13) (BDT.branch 12 (BDT.leaf 9) (BDT.branch 10 (BDT.leaf 20) (BDT.branch 7 (BDT.leaf 18) (BDT.branch 5 (BDT.leaf 16) (BDT.branch 9 (BDT.branch 2 (BDT.branch 4 (BDT.leaf 21) (BDT.leaf 15)) (BDT.leaf 6)) (BDT.leaf 25))))))) (BDT.branch 8 (BDT.branch 12 (BDT.leaf 3) (BDT.branch 10 (BDT.branch 5 (BDT.leaf 22) (BDT.leaf 16)) (BDT.branch 7 (BDT.branch 5 (BDT.leaf 22) (BDT.branch 9 (BDT.branch 4 (BDT.leaf 21) (BDT.leaf 24)) (BDT.leaf 25))) (BDT.branch 2 (BDT.leaf 17) (BDT.leaf 6))))) (BDT.branch 10 (BDT.branch 13 (BDT.branch 11 (BDT.branch 7 (BDT.branch 9 (BDT.leaf 4) (BDT.leaf 14)) (BDT.branch 9 (BDT.leaf 14) (BDT.leaf 4))) (BDT.branch 7 (BDT.branch 9 (BDT.branch 2 (BDT.branch 12 (BDT.leaf 6) (BDT.branch 4 (BDT.leaf 21) (BDT.leaf 12))) (BDT.leaf 7)) (BDT.leaf 14)) (BDT.leaf 10))) (BDT.leaf 19)) (BDT.branch 12 (BDT.leaf 5) (BDT.branch 7 (BDT.branch 5 (BDT.branch 9 (BDT.branch 4 (BDT.leaf 21) (BDT.leaf 24)) (BDT.branch 13 (BDT.leaf 14) (BDT.leaf 19))) (BDT.leaf 16)) (BDT.branch 13 (BDT.branch 9 (BDT.leaf 14) (BDT.branch 11 (BDT.leaf 4) (BDT.leaf 10))) (BDT.leaf 19))))))) (BDT.leaf 2)) (BDT.branch 12 (BDT.branch 3 (BDT.branch 8 (BDT.branch 5 (BDT.leaf 11) (BDT.leaf 22)) (BDT.branch 10 (BDT.leaf 20) (BDT.branch 5 (BDT.leaf 11) (BDT.branch 9 (BDT.branch 4 (BDT.leaf 21) (BDT.leaf 24)) (BDT.leaf 25))))) (BDT.leaf 9)) (BDT.branch 8 (BDT.branch 10 (BDT.branch 3 (BDT.leaf 20) (BDT.branch 5 (BDT.branch 9 (BDT.branch 7 (BDT.branch 13 (BDT.branch 11 (BDT.leaf 10) (BDT.branch 16 (BDT.leaf 13) (BDT.leaf 26))) (BDT.leaf 14)) (BDT.branch 2 (BDT.leaf 17) (BDT.leaf 6))) (BDT.branch 7 (BDT.branch 2 (BDT.leaf 17) (BDT.leaf 8)) (BDT.branch 2 (BDT.leaf 17) (BDT.leaf 6)))) (BDT.leaf 22))) (BDT.leaf 5)) (BDT.leaf 3)))) (BDT.branch 1 (BDT.branch 12 (BDT.branch 8 (BDT.branch 10 (BDT.leaf 5) (BDT.branch 3 (BDT.leaf 20) (BDT.branch 5 (BDT.leaf 22) (BDT.branch 9 (BDT.branch 4 (BDT.leaf 21) (BDT.leaf 24)) (BDT.leaf 25))))) (BDT.leaf 3)) (BDT.branch 3 (BDT.branch 8 (BDT.branch 5 (BDT.leaf 22) (BDT.leaf 11)) (BDT.branch 10 (BDT.branch 5 (BDT.branch 9 (BDT.branch 7 (BDT.leaf 18) (BDT.branch 2 (BDT.branch 4 (BDT.leaf 21) (BDT.leaf 15)) (BDT.leaf 6))) (BDT.branch 7 (BDT.leaf 18) (BDT.branch 13 (BDT.branch 11 (BDT.leaf 4) (BDT.branch 16 (BDT.leaf 13) (BDT.leaf 26))) (BDT.leaf 14)))) (BDT.leaf 11)) (BDT.leaf 20))) (BDT.leaf 9))) (BDT.branch 16 (BDT.leaf 2) (BDT.branch 3 (BDT.branch 8 (BDT.leaf 13) (BDT.branch 12 (BDT.branch 10 (BDT.branch 7 (BDT.branch 2 (BDT.leaf 6) (BDT.leaf 17)) (BDT.branch 5 (BDT.branch 9 (BDT.branch 11 (BDT.branch 13 (BDT.leaf 14) (BDT.leaf 4)) (BDT.leaf 26)) (BDT.branch 2 (BDT.leaf 8) (BDT.leaf 17))) (BDT.leaf 16))) (BDT.leaf 20)) (BDT.leaf 9))) (BDT.branch 8 (BDT.branch 12 (BDT.branch 10 (BDT.branch 7 (BDT.branch 5 (BDT.branch 9 (BDT.branch 2 (BDT.leaf 6) (BDT.branch 4 (BDT.leaf 21) (BDT.leaf 15))) (BDT.branch 11 (BDT.leaf 23) (BDT.leaf 26))) (BDT.leaf 22)) (BDT.leaf 18)) (BDT.branch 5 (BDT.leaf 16) (BDT.leaf 22))) (BDT.leaf 3)) (BDT.branch 10 (BDT.branch 12 (BDT.branch 7 (BDT.branch 2 (BDT.leaf 6) (BDT.leaf 17)) (BDT.leaf 18)) (BDT.leaf 5)) (BDT.branch 13 (BDT.leaf 19) (BDT.branch 4 (BDT.branch 9 (BDT.leaf 21) (BDT.branch 7 (BDT.branch 11 (BDT.leaf 4) (BDT.leaf 10)) (BDT.leaf 14))) (BDT.leaf 24))))))))) (BDT.branch 1 (BDT.leaf 1) (BDT.branch 6 (BDT.leaf 0) (BDT.branch 16 (BDT.leaf 2) (BDT.branch 3 (BDT.branch 8 (BDT.branch 12 (BDT.leaf 3) (BDT.branch 10 (BDT.branch 5 (BDT.leaf 16) (BDT.leaf 11)) (BDT.leaf 5))) (BDT.branch 12 (BDT.leaf 9) (BDT.branch 5 (BDT.leaf 22) (BDT.leaf 11)))) (BDT.branch 8 (BDT.branch 12 (BDT.leaf 3) (BDT.branch 10 (BDT.leaf 20) (BDT.leaf 5))) (BDT.leaf 13)))))))) (BDT.branch 15 (BDT.branch 14 (BDT.branch 1 (BDT.branch 6 (BDT.branch 12 (BDT.branch 3 (BDT.leaf 9) (BDT.branch 8 (BDT.leaf 3) (BDT.branch 10 (BDT.branch 5 (BDT.branch 16 (BDT.branch 9 (BDT.branch 4 (BDT.leaf 24) (BDT.leaf 21)) (BDT.branch 7 (BDT.leaf 18) (BDT.branch 2 (BDT.branch 4 (BDT.leaf 15) (BDT.branch 11 (BDT.branch 13 (BDT.leaf 4) (BDT.leaf 7)) (BDT.branch 13 (BDT.leaf 7) (BDT.leaf 4)))) (BDT.leaf 8)))) (BDT.leaf 13)) (BDT.leaf 11)) (BDT.leaf 5)))) (BDT.branch 8 (BDT.branch 10 (BDT.branch 3 (BDT.leaf 20) (BDT.branch 5 (BDT.leaf 22) (BDT.branch 9 (BDT.leaf 25) (BDT.branch 7 (BDT.branch 16 (BDT.leaf 16) (BDT.branch 11 (BDT.branch 13 (BDT.branch 2 (BDT.leaf 8) (BDT.leaf 7)) (BDT.leaf 14)) (BDT.leaf 23))) (BDT.branch 11 (BDT.branch 13 (BDT.leaf 4) (BDT.leaf 10)) (BDT.leaf 23)))))) (BDT.branch 5 (BDT.leaf 22) (BDT.branch 9 (BDT.leaf 25) (BDT.branch 11 (BDT.branch 7 (BDT.branch 2 (BDT.leaf 8) (BDT.branch 13 (BDT.leaf 7) (BDT.branch 3 (BDT.branch 16 (BDT.leaf 13) (BDT.leaf 16)) (BDT.leaf 14)))) (BDT.branch 3 (BDT.leaf 18) (BDT.branch 13 (BDT.leaf 4) (BDT.leaf 10)))) (BDT.leaf 23))))) (BDT.branch 10 (BDT.branch 3 (BDT.leaf 20) (BDT.branch 7 (BDT.branch 2 (BDT.branch 9 (BDT.branch 4 (BDT.leaf 24) (BDT.leaf 21)) (BDT.leaf 8)) (BDT.leaf 17)) (BDT.branch 2 (BDT.leaf 6) (BDT.leaf 17)))) (BDT.branch 2 (BDT.branch 7 (BDT.branch 9 (BDT.branch 5 (BDT.branch 11 (BDT.leaf 23) (BDT.branch 13 (BDT.leaf 7) (BDT.leaf 4))) (BDT.leaf 25)) (BDT.leaf 8)) (BDT.leaf 6)) (BDT.leaf 17))))) (BDT.branch 16 (BDT.branch 3 (BDT.branch 8 (BDT.branch 5 (BDT.leaf 22) (BDT.branch 10 (BDT.branch 12 (BDT.leaf 5) (BDT.leaf 11)) (BDT.leaf 20))) (BDT.leaf 13)) (BDT.branch 8 (BDT.branch 12 (BDT.branch 10 (BDT.leaf 5) (BDT.branch 7 (BDT.leaf 18) (BDT.branch 13 (BDT.leaf 19) (BDT.branch 9 (BDT.leaf 14) (BDT.branch 11 (BDT.leaf 10) (BDT.leaf 4)))))) (BDT.leaf 9)) (BDT.branch 12 (BDT.leaf 3) (BDT.leaf 9)))) (BDT.leaf 2))) (BDT.leaf 1)) (BDT.branch 6 (BDT.branch 1 (BDT.branch 12 (BDT.branch 8 (BDT.branch 10 (BDT.leaf 5) (BDT.branch 3 (BDT.branch 5 (BDT.leaf 11) (BDT.branch 16 (BDT.leaf 16) (BDT.leaf 13))) (BDT.leaf 20))) (BDT.branch 5 (BDT.branch 3 (BDT.leaf 11) (BDT.branch 10 (BDT.branch 16 (BDT.leaf 13) (BDT.branch 9 (BDT.branch 7 (BDT.leaf 18) (BDT.branch 2 (BDT.leaf 6) (BDT.branch 4 (BDT.leaf 15) (BDT.branch 11 (BDT.leaf 23) (BDT.branch 13 (BDT.leaf 10) (BDT.leaf 14)))))) (BDT.branch 4 (BDT.leaf 21) (BDT.branch 7 (BDT.leaf 18) (BDT.branch 2 (BDT.leaf 6) (BDT.leaf 8)))))) (BDT.leaf 5))) (BDT.leaf 22))) (BDT.branch 8 (BDT.leaf 3) (BDT.branch 3 (BDT.leaf 9) (BDT.branch 10 (BDT.branch 5 (BDT.branch 16 (BDT.leaf 13) (BDT.branch 9 (BDT.branch 7 (BDT.branch 2 (BDT.branch 4 (BDT.leaf 15) (BDT.branch 11 (BDT.leaf 23) (BDT.branch 13 (BDT.leaf 7) (BDT.leaf 4)))) (BDT.leaf 6)) (BDT.branch 2 (BDT.leaf 8) (BDT.leaf 17))) (BDT.branch 4 (BDT.leaf 21) (BDT.branch 7 (BDT.branch 2 (BDT.leaf 8) (BDT.leaf 6)) (BDT.branch 2 (BDT.branch 11 (BDT.branch 13 (BDT.leaf 4) (BDT.leaf 7)) (BDT.branch 13 (BDT.leaf 7) (BDT.leaf 4))) (BDT.leaf 15)))))) (BDT.leaf 22)) (BDT.leaf 20))))) (BDT.branch 16 (BDT.leaf 2) (BDT.branch 3 (BDT.branch 8 (BDT.branch 10 (BDT.branch 5 (BDT.leaf 16) (BDT.branch 9 (BDT.leaf 25) (BDT.branch 4 (BDT.leaf 21) (BDT.branch 11 (BDT.branch 7 (BDT.branch 13 (BDT.branch 2 (BDT.branch 12 (BDT.leaf 15) (BDT.leaf 8)) (BDT.leaf 7)) (BDT.leaf 4)) (BDT.branch 12 (BDT.branch 2 (BDT.leaf 6) (BDT.leaf 8)) (BDT.leaf 18))) (BDT.leaf 26))))) (BDT.branch 12 (BDT.branch 7 (BDT.branch 5 (BDT.leaf 11) (BDT.branch 9 (BDT.leaf 25) (BDT.branch 2 (BDT.leaf 17) (BDT.branch 4 (BDT.leaf 15) (BDT.branch 13 (BDT.branch 11 (BDT.leaf 7) (BDT.leaf 4)) (BDT.leaf 14)))))) (BDT.branch 2 (BDT.leaf 6) (BDT.branch 9 (BDT.branch 5 (BDT.leaf 11) (BDT.leaf 25)) (BDT.leaf 8)))) (BDT.leaf 5))) (BDT.branch 12 (BDT.leaf 3) (BDT.branch 10 (BDT.leaf 5) (BDT.branch 5 (BDT.leaf 16) (BDT.branch 9 (BDT.leaf 25) (BDT.branch 7 (BDT.branch 2 (BDT.leaf 8) (BDT.leaf 6)) (BDT.leaf 18))))))) (BDT.branch 8 (BDT.leaf 13) (BDT.branch 12 (BDT.leaf 3) (BDT.leaf 9)))))) (BDT.leaf 0))) (BDT.branch 14 (BDT.branch 6 (BDT.branch 1 (BDT.branch 12 (BDT.branch 3 (BDT.leaf 9) (BDT.branch 8 (BDT.leaf 3) (BDT.branch 10 (BDT.branch 5 (BDT.branch 16 (BDT.branch 9 (BDT.branch 7 (BDT.branch 2 (BDT.branch 4 (BDT.leaf 15) (BDT.leaf 21)) (BDT.leaf 6)) (BDT.branch 11 (BDT.branch 13 (BDT.leaf 14) (BDT.leaf 10)) (BDT.leaf 23))) (BDT.leaf 25)) (BDT.leaf 13)) (BDT.leaf 11)) (BDT.leaf 5)))) (BDT.branch 8 (BDT.branch 10 (BDT.branch 3 (BDT.leaf 20) (BDT.branch 5 (BDT.leaf 22) (BDT.branch 9 (BDT.branch 7 (BDT.leaf 18) (BDT.branch 2 (BDT.leaf 6) (BDT.branch 4 (BDT.leaf 15) (BDT.leaf 21)))) (BDT.branch 7 (BDT.leaf 18) (BDT.branch 2 (BDT.leaf 6) (BDT.branch 11 (BDT.leaf 23) (BDT.branch 13 (BDT.leaf 10) (BDT.leaf 4)))))))) (BDT.branch 2 (BDT.leaf 17) (BDT.branch 7 (BDT.branch 9 (BDT.branch 4 (BDT.branch 3 (BDT.branch 13 (BDT.branch 11 (BDT.leaf 4) (BDT.branch 5 (BDT.leaf 22) (BDT.branch 16 (BDT.leaf 13) (BDT.leaf 16)))) (BDT.leaf 14)) (BDT.leaf 18)) (BDT.leaf 21)) (BDT.branch 5 (BDT.leaf 22) (BDT.branch 4 (BDT.leaf 15) (BDT.leaf 24)))) (BDT.branch 9 (BDT.branch 4 (BDT.leaf 15) (BDT.leaf 21)) (BDT.branch 5 (BDT.leaf 22) (BDT.branch 11 (BDT.leaf 23) (BDT.branch 13 (BDT.branch 3 (BDT.branch 16 (BDT.leaf 13) (BDT.leaf 16)) (BDT.leaf 10)) (BDT.leaf 4)))))))) (BDT.branch 10 (BDT.branch 3 (BDT.leaf 20) (BDT.branch 7 (BDT.leaf 18) (BDT.branch 2 (BDT.leaf 6) (BDT.branch 9 (BDT.branch 4 (BDT.leaf 15) (BDT.leaf 21)) (BDT.branch 5 (BDT.leaf 25) (BDT.branch 11 (BDT.leaf 23) (BDT.branch 13 (BDT.leaf 10) (BDT.leaf 4)))))))) (BDT.branch 4 (BDT.branch 9 (BDT.branch 7 (BDT.branch 3 (BDT.branch 13 (BDT.branch 11 (BDT.leaf 4) (BDT.branch 2 (BDT.leaf 7) (BDT.leaf 12))) (BDT.leaf 14)) (BDT.leaf 18)) (BDT.branch 2 (BDT.leaf 6) (BDT.leaf 15))) (BDT.branch 5 (BDT.leaf 25) (BDT.branch 11 (BDT.leaf 23) (BDT.branch 7 (BDT.branch 2 (BDT.leaf 8) (BDT.leaf 15)) (BDT.branch 13 (BDT.branch 2 (BDT.leaf 6) (BDT.leaf 12)) (BDT.leaf 4)))))) (BDT.leaf 24))))) (BDT.branch 16 (BDT.branch 3 (BDT.branch 8 (BDT.branch 5 (BDT.branch 10 (BDT.leaf 16) (BDT.branch 12 (BDT.leaf 11) (BDT.leaf 5))) (BDT.leaf 22)) (BDT.branch 12 (BDT.branch 10 (BDT.leaf 20) (BDT.branch 5 (BDT.leaf 11) (BDT.branch 9 (BDT.branch 4 (BDT.branch 7 (BDT.branch 2 (BDT.leaf 15) (BDT.leaf 6)) (BDT.leaf 18)) (BDT.leaf 21)) (BDT.branch 7 (BDT.branch 13 (BDT.leaf 14) (BDT.leaf 19)) (BDT.leaf 18))))) (BDT.leaf 3))) (BDT.branch 8 (BDT.leaf 13) (BDT.branch 12 (BDT.leaf 9) (BDT.leaf 3)))) (BDT.leaf 2))) (BDT.leaf 0)) (BDT.branch 1 (BDT.branch 6 (BDT.branch 12 (BDT.branch 8 (BDT.branch 10 (BDT.leaf 5) (BDT.branch 3 (BDT.branch 5 (BDT.leaf 11) (BDT.branch 16 (BDT.leaf 16) (BDT.leaf 13))) (BDT.leaf 20))) (BDT.branch 5 (BDT.branch 3 (BDT.leaf 11) (BDT.branch 10 (BDT.branch 16 (BDT.leaf 13) (BDT.branch 9 (BDT.branch 7 (BDT.branch 2 (BDT.branch 11 (BDT.branch 13 (BDT.leaf 4) (BDT.leaf 7)) (BDT.leaf 23)) (BDT.leaf 8)) (BDT.branch 2 (BDT.leaf 6) (BDT.leaf 17))) (BDT.leaf 25))) (BDT.leaf 5))) (BDT.leaf 22))) (BDT.branch 8 (BDT.leaf 3) (BDT.branch 3 (BDT.leaf 9) (BDT.branch 10 (BDT.branch 5 (BDT.branch 16 (BDT.leaf 13) (BDT.branch 9 (BDT.branch 7 (BDT.leaf 18) (BDT.branch 11 (BDT.branch 13 (BDT.leaf 14) (BDT.leaf 10)) (BDT.leaf 23))) (BDT.leaf 25))) (BDT.leaf 22)) (BDT.leaf 20))))) (BDT.branch 16 (BDT.leaf 2) (BDT.branch 3 (BDT.branch 8 (BDT.branch 10 (BDT.branch 12 (BDT.leaf 5) (BDT.branch 5 (BDT.leaf 16) (BDT.leaf 11))) (BDT.branch 4 (BDT.branch 9 (BDT.branch 12 (BDT.branch 7 (BDT.branch 13 (BDT.branch 11 (BDT.leaf 4) (BDT.branch 2 (BDT.leaf 7) (BDT.leaf 8))) (BDT.leaf 14)) (BDT.leaf 18)) (BDT.branch 7 (BDT.branch 2 (BDT.leaf 15) (BDT.leaf 6)) (BDT.branch 2 (BDT.leaf 8) (BDT.branch 5 (BDT.branch 11 (BDT.leaf 26) (BDT.leaf 23)) (BDT.leaf 11))))) (BDT.leaf 21)) (BDT.leaf 24))) (BDT.leaf 13)) (BDT.branch 8 (BDT.branch 12 (BDT.leaf 9) (BDT.branch 10 (BDT.leaf 20) (BDT.branch 7 (BDT.leaf 18) (BDT.branch 13 (BDT.branch 9 (BDT.leaf 14) (BDT.branch 11 (BDT.leaf 4) (BDT.leaf 10))) (BDT.leaf 19))))) (BDT.branch 12 (BDT.leaf 9) (BDT.leaf 3)))))) (BDT.leaf 1))))

private def xorListBool {V : Type} (z : V → Bool) : List V → Bool
  | [] => false
  | v :: vs => xor (z v) (xorListBool z vs)

private theorem xorListBool_append {V : Type} (z : V → Bool) (xs ys : List V) :
    xorListBool z (xs ++ ys) = xor (xorListBool z xs) (xorListBool z ys) := by
  induction xs with
  | nil => simp [xorListBool]
  | cons a rest ih =>
    simp only [List.cons_append, xorListBool, ih]
    cases z a <;> cases xorListBool z rest <;> cases xorListBool z ys <;> rfl

private theorem xorListBool_eq_xorList {V : Type} (z : V → Bool) (xs : List V) :
    xorListBool z xs = xorList z xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [xorListBool, xorList, ih]

private theorem xorList_allEndpoints_eq {V : Type} (z : V → Bool) :
    ∀ (ls : List (Line4 V)),
      (∀ L ∈ ls, lineXor4 z L = false) →
      xorList z (allEndpoints ls) = false
  | [], _ => rfl
  | L :: rest, hall => by
    have hL := hall L (List.Mem.head _)
    have hrest := xorList_allEndpoints_eq z rest (fun M hM => hall M (List.Mem.tail _ hM))
    simp only [allEndpoints, xorList]
    have hstep : xor (z L.1) (xor (z L.2.1) (xor (z L.2.2.1) (xor (z L.2.2.2) (xorList z (allEndpoints rest))))) =
        xor (lineXor4 z L) (xorList z (allEndpoints rest)) := by
      unfold lineXor4
      cases z L.1 <;> cases z L.2.1 <;> cases z L.2.2.1 <;> cases z L.2.2.2 <;>
      cases xorList z (allEndpoints rest) <;> rfl
    rw [hstep, hL, hrest]; rfl

private theorem cancelAll_derivation_sound {V : Type} [DecidableEq V]
    (z : V → Bool) (targ : Line4 V) (ls : List (Line4 V))
    (hcan : cancelAll (allEndpoints (targ :: ls)) = [])
    (hls : ∀ L ∈ ls, lineXor4 z L = false) :
    lineXor4 z targ = false := by
  have heven : ∀ v : V, countEq v (allEndpoints (targ :: ls)) % 2 = 0 :=
    (cancelAll_eq_nil_iff_even_multiplicity (allEndpoints (targ :: ls))).mp hcan
  have htot := even_multiplicity_xorList_eq_false (allEndpoints (targ :: ls)) heven z
  have hrest := xorList_allEndpoints_eq z ls hls
  simp only [allEndpoints, xorList] at htot
  have hstep : xor (z targ.1) (xor (z targ.2.1) (xor (z targ.2.2.1) (xor (z targ.2.2.2) (xorList z (allEndpoints ls))))) =
      xor (lineXor4 z targ) (xorList z (allEndpoints ls)) := by
    unfold lineXor4
    cases z targ.1 <;> cases z targ.2.1 <;> cases z targ.2.2.1 <;> cases z targ.2.2.2 <;>
    cases xorList z (allEndpoints ls) <;> rfl
  rw [hstep, hrest] at htot
  simpa using htot

private def t6SpecCornerAt (idx : Nat) : Line4 SimplexPt :=
  match t6Mod5OddSpecs[idx]? with
  | some p => simplexCorner p.1 p.2
  | none => simplexCorner 1 (0, 0, 0, 5)

private def checkOneT6Deriv (dv : (Nat × SimplexPt) × List Nat) : Bool :=
  dv.2.all (fun i => decide (i < t6Mod5OddSpecs.length)) &&
  decide (cancelAll (allEndpoints (simplexCorner dv.1.1 dv.1.2 :: dv.2.map t6SpecCornerAt)) = [])

private theorem checkAllT6Derivations_ok :
    t6Derivations.all checkOneT6Deriv = true := by decide

private def checkT6Scale13Covered : Bool :=
  (simplexScaleSpecs 6 1 ++ simplexScaleSpecs 6 3).all (fun p =>
    t6Mod5OddSpecs.contains p || (t6Derivations.map Prod.fst).contains p)

private theorem checkT6Scale13Covered_ok : checkT6Scale13Covered = true := by decide

-- 17-bit mask representation for `z5T6 ⊕ pairFoldColoring g1 g2 g3'` on `T_6^(4)`:
-- bits 0..5 = g1(1..6), bits 6..10 = g2(2..6), bits 11..16 = g3'(1..6).
private def termMask17 (u : SimplexPt) : Nat :=
  let m1 := if 1 ≤ u.1 + u.2.1 then 1 <<< (u.1 + u.2.1 - 1) else 0
  let m2 := if 2 ≤ u.1 + u.2.2.1 then 1 <<< (6 + (u.1 + u.2.2.1 - 2)) else 0
  let m3 := if 1 ≤ u.1 + u.2.2.2 then 1 <<< (11 + (u.1 + u.2.2.2 - 1)) else 0
  Nat.xor (Nat.xor m1 m2) m3

private def parity17 (m : Nat) : Bool :=
  (List.range 17).foldl (fun acc b => if ((m >>> b) &&& 1) == 1 then !acc else acc) false

private def catEqOfSpec (p : Nat × SimplexPt) : Nat × Bool × Nat × Bool :=
  let L := simplexCorner p.1 p.2
  (Nat.xor (termMask17 L.1) (termMask17 L.2.1),
   xor (z5T6 L.1) (z5T6 L.2.1),
   Nat.xor (termMask17 L.2.1) (termMask17 L.2.2.1),
   xor (z5T6 L.2.1) (z5T6 L.2.2.1))

private def t6CatEqs27 : List (Nat × Bool × Nat × Bool) :=
  t6MinCatalysts27.map catEqOfSpec

private def checkBDT (t : BDT) (km kv : Nat) : Bool :=
  match t with
  | BDT.leaf idx =>
    match t6CatEqs27[idx]? with
    | none => false
    | some (ma, ca, mb, cb) =>
      decide ((ma &&& km) = ma) && decide ((mb &&& km) = mb) &&
      (parity17 (ma &&& kv) == ca) && (parity17 (mb &&& kv) == cb)
  | BDT.branch b lo hi =>
    decide (b < 17) && decide (((km >>> b) &&& 1) = 0) &&
    checkBDT lo (km ||| (1 <<< b)) kv &&
    checkBDT hi (km ||| (1 <<< b)) (kv ||| (1 <<< b))

private theorem checkBDT_t6Mod5_ok : checkBDT t6Mod5BDT 0 0 = true := by decide

private theorem checkT6CatsEven_ok :
    t6MinCatalysts27.all (fun p => !cornerXor z5T6 p.1 p.2 && decide (ptSum p.2 + p.1 = 6)) = true := by
  decide

private def evalMask17 (v17 : Nat → Bool) (m : Nat) : Bool :=
  (List.range 17).foldl (fun acc b => if ((m >>> b) &&& 1) == 1 then xor acc (v17 b) else acc) false

private theorem evalMask17_eq_parity17 (v17 : Nat → Bool) (m km kv : Nat)
    (hsub : m &&& km = m)
    (hagree : ∀ b, b < 17 → ((km >>> b) &&& 1) = 1 → v17 b = (((kv >>> b) &&& 1) == 1)) :
    evalMask17 v17 m = parity17 (m &&& kv) := by
  unfold evalMask17 parity17
  have haux : ∀ (xs : List Nat) (acc : Bool),
      (∀ b ∈ xs, b < 17) →
      xs.foldl (fun a b => if ((m >>> b) &&& 1) == 1 then xor a (v17 b) else a) acc =
      xs.foldl (fun a b => if (((m &&& kv) >>> b) &&& 1) == 1 then !a else a) acc := by
    intro xs
    induction xs with
    | nil => intro acc _; rfl
    | cons b rest ih =>
      intro acc hlt
      simp only [List.foldl_cons]
      have hb17 : b < 17 := hlt b (List.Mem.head _)
      have hsub_b : ((m >>> b) &&& 1) &&& ((km >>> b) &&& 1) = ((m >>> b) &&& 1) := by
        have h1 : (((m &&& km) >>> b) &&& 1) = ((m >>> b) &&& 1) := by rw [hsub]
        have h2 : (((m &&& km) >>> b) &&& 1) = (((m >>> b) &&& 1) &&& ((km >>> b) &&& 1)) := by
          rw [Nat.shiftRight_and_distrib]
          have h3 : ∀ x y : Nat, (x &&& y) &&& 1 = (x &&& 1) &&& (y &&& 1) := by
            intro x y; apply Nat.eq_of_testBit_eq; intro k
            simp only [Nat.testBit_and]; cases x.testBit k <;> cases y.testBit k <;> cases (1 : Nat).testBit k <;> rfl
          exact h3 (m >>> b) (km >>> b)
        rw [← h2, h1]
      have hkv_b : (((m &&& kv) >>> b) &&& 1) = (((m >>> b) &&& 1) &&& ((kv >>> b) &&& 1)) := by
        rw [Nat.shiftRight_and_distrib]
        apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.testBit_and]; cases (m >>> b).testBit k <;> cases (kv >>> b).testBit k <;> cases (1 : Nat).testBit k <;> rfl
      have hstep :
          (if ((m >>> b) &&& 1) == 1 then xor acc (v17 b) else acc) =
          (if (((m &&& kv) >>> b) &&& 1) == 1 then !acc else acc) := by
        have hm01 : (m >>> b) &&& 1 = 0 ∨ (m >>> b) &&& 1 = 1 := by
          have : (m >>> b) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
          omega
        have hk01 : (km >>> b) &&& 1 = 0 ∨ (km >>> b) &&& 1 = 1 := by
          have : (km >>> b) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
          omega
        have hv01 : (kv >>> b) &&& 1 = 0 ∨ (kv >>> b) &&& 1 = 1 := by
          have : (kv >>> b) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
          omega
        rcases hm01 with hm0 | hm1
        · rw [hkv_b, hm0]; simp
        · rcases hk01 with hk0 | hk1
          · rw [hm1, hk0] at hsub_b; cases hsub_b
          · have hv := hagree b hb17 hk1
            rw [hkv_b, hm1, hv]
            rcases hv01 with hv0 | hv1
            · rw [hv0]; cases acc <;> rfl
            · rw [hv1]; cases acc <;> rfl
      rw [hstep]
      exact ih _ (fun x hx => hlt x (List.Mem.tail _ hx))
  exact haux (List.range 17) false (fun b hb => List.mem_range.mp hb)

private theorem testBit_or_shift (x b k : Nat) :
    (((x ||| (1 <<< b)) >>> k) &&& 1) =
    if k = b then 1 else ((x >>> k) &&& 1) := by
  have h1 : ∀ n : Nat, (n &&& 1) = if n.testBit 0 then 1 else 0 := by
    intro n; rw [Nat.testBit_zero, Nat.and_one_is_mod]
    have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hm with h0 | h1'
    · rw [h0]; rfl
    · rw [h1']; rfl
  have htb1 : ∀ n : Nat, Nat.testBit 1 n = decide (n = 0) := by
    intro n
    cases n with
    | zero => rfl
    | succ m =>
      have hpow : 1 < 2 ^ (m + 1) := by
        have hp : 1 ≤ 2 ^ m := Nat.two_pow_pos m
        have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
        omega
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow]; rfl
  rw [h1, h1, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  simp only [Nat.add_zero, htb1]
  by_cases hkb : k = b
  · subst hkb
    have hle : decide (k ≤ k) = true := decide_eq_true (Nat.le_refl k)
    have hsub : k - k = 0 := Nat.sub_self k
    rw [hle, hsub]
    simp only [decide_true, Bool.true_and, Bool.or_true, ↓reduceIte]
  · have hge : ¬ (b ≤ k ∧ k - b = 0) := by intro ⟨h1, h2⟩; exact hkb (by omega)
    have hbf : (decide (b ≤ k) && decide (k - b = 0)) = false := by
      cases hle : decide (b ≤ k) with
      | false => rfl
      | true =>
        cases hsub : decide (k - b = 0) with
        | false => rfl
        | true => exfalso; exact hge ⟨of_decide_eq_true hle, of_decide_eq_true hsub⟩
    rw [hbf]
    simp only [Bool.or_false, hkb, ↓reduceIte]

private theorem checkBDT_sound (v17 : Nat → Bool) :
    ∀ (t : BDT) (km kv : Nat),
      checkBDT t km kv = true →
      (∀ k, ((km >>> k) &&& 1) = 0 → ((kv >>> k) &&& 1) = 0) →
      (∀ b, b < 17 → ((km >>> b) &&& 1) = 1 → v17 b = (((kv >>> b) &&& 1) == 1)) →
      ∃ (idx : Nat), ∃ p ma ca mb cb,
        t6MinCatalysts27[idx]? = some p ∧
        catEqOfSpec p = (ma, ca, mb, cb) ∧
        evalMask17 v17 ma = ca ∧ evalMask17 v17 mb = cb
  | BDT.leaf idx, km, kv, hok, _, hagree => by
    unfold checkBDT at hok
    cases hget : t6CatEqs27[idx]? with
    | none => rw [hget] at hok; cases hok
    | some eq4 =>
      rcases eq4 with ⟨ma, ca, mb, cb⟩
      rw [hget] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      rcases hok with ⟨⟨⟨hsubA, hsubB⟩, hpA⟩, hpB⟩
      unfold t6CatEqs27 at hget
      rw [List.getElem?_map] at hget
      cases hp : t6MinCatalysts27[idx]? with
      | none => rw [hp] at hget; cases hget
      | some p =>
        rw [hp] at hget
        injection hget with heq
        refine ⟨idx, p, ma, ca, mb, cb, hp, heq, ?_, ?_⟩
        · rw [evalMask17_eq_parity17 v17 ma km kv hsubA hagree, hpA]
        · rw [evalMask17_eq_parity17 v17 mb km kv hsubB hagree, hpB]
  | BDT.branch b lo hi, km, kv, hok, hsub_kv, hagree => by
    unfold checkBDT at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨hb17, hkm0⟩, hlo⟩, hhi⟩
    cases hvb : v17 b with
    | false =>
      apply checkBDT_sound v17 lo (km ||| (1 <<< b)) kv hlo
      · intro k hk0
        rw [testBit_or_shift] at hk0
        by_cases hkb : k = b
        · simp only [hkb, ↓reduceIte] at hk0; cases hk0
        · simp only [hkb, ↓reduceIte] at hk0
          exact hsub_kv k hk0
      · intro k hk hbit
        rw [testBit_or_shift] at hbit
        by_cases hkb : k = b
        · subst hkb
          have hkv0 := hsub_kv k hkm0
          rw [hvb, hkv0]; rfl
        · simp only [hkb, ↓reduceIte] at hbit
          exact hagree k hk hbit
    | true =>
      apply checkBDT_sound v17 hi (km ||| (1 <<< b)) (kv ||| (1 <<< b)) hhi
      · intro k hk0
        rw [testBit_or_shift] at hk0 ⊢
        by_cases hkb : k = b
        · simp only [hkb, ↓reduceIte] at hk0; cases hk0
        · simp only [hkb, ↓reduceIte] at hk0 ⊢
          exact hsub_kv k hk0
      · intro k hk hbit
        rw [testBit_or_shift] at hbit ⊢
        by_cases hkb : k = b
        · subst hkb
          simp only [↓reduceIte, hvb]; rfl
        · simp only [hkb, ↓reduceIte] at hbit ⊢
          exact hagree k hk hbit

private theorem evalMask17_xor (v17 : Nat → Bool) (m1 m2 : Nat) :
    evalMask17 v17 (Nat.xor m1 m2) = xor (evalMask17 v17 m1) (evalMask17 v17 m2) := by
  unfold evalMask17
  have h : ∀ (xs : List Nat),
      xs.foldl (fun acc b => if (((Nat.xor m1 m2) >>> b) &&& 1) == 1 then xor acc (v17 b) else acc) false =
      xor (xs.foldl (fun acc b => if ((m1 >>> b) &&& 1) == 1 then xor acc (v17 b) else acc) false)
          (xs.foldl (fun acc b => if ((m2 >>> b) &&& 1) == 1 then xor acc (v17 b) else acc) false) := by
    intro xs
    have hstep_f : ∀ (m : Nat) (ys : List Nat) (init : Bool),
        ys.foldl (fun acc b => if ((m >>> b) &&& 1) == 1 then xor acc (v17 b) else acc) init =
        xor init (ys.foldl (fun acc b => if ((m >>> b) &&& 1) == 1 then xor acc (v17 b) else acc) false) := by
      intro m ys
      induction ys with
      | nil => intro init; simp
      | cons y rest ihy =>
        intro init; simp only [List.foldl_cons]
        rw [ihy, ihy (if ((m >>> y) &&& 1) == 1 then xor false (v17 y) else false)]
        cases ((m >>> y) &&& 1) == 1 <;> cases init <;> cases v17 y <;>
        cases rest.foldl (fun acc b => if ((m >>> b) &&& 1) == 1 then xor acc (v17 b) else acc) false <;> rfl
    induction xs with
    | nil => rfl
    | cons b rest ih =>
      simp only [List.foldl_cons]
      rw [hstep_f (Nat.xor m1 m2) rest, hstep_f m1 rest, hstep_f m2 rest, ih]
      have hxb : (((Nat.xor m1 m2) >>> b) &&& 1 == 1) =
          xor (((m1 >>> b) &&& 1) == 1) (((m2 >>> b) &&& 1) == 1) := by
        have h1 : ∀ n : Nat, (((n >>> b) &&& 1) == 1) = n.testBit b := by
          intro n
          rw [Nat.testBit, Nat.and_comm 1 (n >>> b), Nat.and_one_is_mod]
          have hm : (n >>> b) % 2 = 0 ∨ (n >>> b) % 2 = 1 := by omega
          rcases hm with h0 | h1'
          · rw [h0]; rfl
          · rw [h1']; rfl
        rw [h1, h1, h1]
        change (m1 ^^^ m2).testBit b = xor (m1.testBit b) (m2.testBit b)
        exact Nat.testBit_xor m1 m2 b
      rw [hxb]
      cases ((m1 >>> b) &&& 1) == 1 <;> cases ((m2 >>> b) &&& 1) == 1 <;> cases v17 b <;>
      cases rest.foldl (fun acc b => if ((m1 >>> b) &&& 1) == 1 then xor acc (v17 b) else acc) false <;>
      cases rest.foldl (fun acc b => if ((m2 >>> b) &&& 1) == 1 then xor acc (v17 b) else acc) false <;> rfl
  exact h (List.range 17)

private theorem evalMask17_zero (v17 : Nat → Bool) : evalMask17 v17 0 = false := rfl

private theorem evalMask17_shift (v17 : Nat → Bool) (k : Nat) (hk : k < 17) :
    evalMask17 v17 (1 <<< k) = v17 k := by
  unfold evalMask17
  have hbit : ∀ b : Nat, (((1 <<< k) >>> b) &&& 1 == 1) = decide (b = k) := by
    intro b
    have h1 : (((1 <<< k) >>> b) &&& 1 == 1) = (1 <<< k).testBit b := by
      rw [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
      have hm : ((1 <<< k) >>> b) % 2 = 0 ∨ ((1 <<< k) >>> b) % 2 = 1 := by omega
      rcases hm with h0 | h1'
      · rw [h0]; rfl
      · rw [h1']; rfl
    rw [h1, Nat.testBit_shiftLeft]
    have htb1 : ∀ n : Nat, Nat.testBit 1 n = decide (n = 0) := by
      intro n; cases n with
      | zero => rfl
      | succ m =>
        have hp : 1 < 2 ^ (m + 1) := by have := Nat.two_pow_pos m; have := Nat.pow_succ 2 m; omega
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hp]; rfl
    rw [htb1]
    by_cases hbk : b = k
    · subst hbk
      have hle : decide (b ≤ b) = true := decide_eq_true (Nat.le_refl b)
      have hsub : b - b = 0 := Nat.sub_self b
      have heq : decide (b = b) = true := decide_eq_true (Eq.refl b)
      rw [hle, hsub, heq]; rfl
    · have hge : ¬ (k ≤ b ∧ b - k = 0) := fun ⟨a, c⟩ => hbk (by omega)
      have hbf : decide (b = k) = false := decide_eq_false hbk
      rw [hbf]
      cases hle : decide (k ≤ b) with
      | false => rfl
      | true =>
        cases hsub : decide (b - k = 0) with
        | false => rfl
        | true => exfalso; exact hge ⟨of_decide_eq_true hle, of_decide_eq_true hsub⟩
  have hfold : ∀ (xs : List Nat) (acc : Bool),
      xs.foldl (fun a b => if ((1 <<< k >>> b) &&& 1 == 1) = true then xor a (v17 b) else a) acc =
      if xs.countP (fun b => decide (b = k)) % 2 = 1 then xor acc (v17 k) else acc := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons b rest ih =>
      intro acc
      simp only [List.foldl_cons, List.countP_cons, hbit b]
      rw [ih]
      by_cases hbk : b = k
      · subst hbk
        simp only [decide_true, ↓reduceIte]
        by_cases hp : rest.countP (fun x => decide (x = b)) % 2 = 1
        · have hp2 : (rest.countP (fun x => decide (x = b)) + 1) % 2 ≠ 1 := by omega
          simp only [hp, hp2, ↓reduceIte]; cases acc <;> cases v17 b <;> rfl
        · have hp2 : (rest.countP (fun x => decide (x = b)) + 1) % 2 = 1 := by omega
          simp only [hp, hp2, ↓reduceIte]
      · have hbf : decide (b = k) = false := decide_eq_false hbk
        rw [hbf]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [hfold (List.range 17) false]
  have hcnt : (List.range 17).countP (fun b => decide (b = k)) = 1 := by
    have hall : (List.range 17).all (fun j => decide ((List.range 17).countP (fun b => decide (b = j)) = 1)) = true := by
      decide
    exact of_decide_eq_true (List.all_eq_true.mp hall k (List.mem_range.mpr hk))
  rw [hcnt]; cases v17 k <;> rfl

private theorem evalMask17_termMask17 (g1 g2 g3' : Nat → Bool)
    (hg1 : g1 0 = false) (hg20 : g2 0 = false) (hg21 : g2 1 = false) (hg3 : g3' 0 = false)
    (u : SimplexPt) (hu : ptSum u = 6) :
    let v17 : Nat → Bool := fun b =>
      if b < 6 then g1 (b + 1)
      else if b < 11 then g2 (b - 4)
      else g3' (b - 10)
    evalMask17 v17 (termMask17 u) = pairFoldColoring g1 g2 g3' u := by
  intro v17
  unfold termMask17 pairFoldColoring
  rw [evalMask17_xor, evalMask17_xor]
  unfold ptSum at hu
  have h1 : evalMask17 v17 (if 1 ≤ u.1 + u.2.1 then 1 <<< (u.1 + u.2.1 - 1) else 0) = g1 (u.1 + u.2.1) := by
    by_cases h : 1 ≤ u.1 + u.2.1
    · simp only [h, ↓reduceIte]
      rw [evalMask17_shift v17 (u.1 + u.2.1 - 1) (by omega)]
      have hlt : u.1 + u.2.1 - 1 < 6 := by omega
      have heq : u.1 + u.2.1 - 1 + 1 = u.1 + u.2.1 := by omega
      dsimp [v17]; simp only [hlt, ↓reduceIte, heq]
    · have h0 : u.1 + u.2.1 = 0 := by omega
      simp only [h, ↓reduceIte]
      rw [h0, hg1, evalMask17_zero]
  have h2 : evalMask17 v17 (if 2 ≤ u.1 + u.2.2.1 then 1 <<< (6 + (u.1 + u.2.2.1 - 2)) else 0) = g2 (u.1 + u.2.2.1) := by
    by_cases h : 2 ≤ u.1 + u.2.2.1
    · simp only [h, ↓reduceIte]
      rw [evalMask17_shift v17 (6 + (u.1 + u.2.2.1 - 2)) (by omega)]
      have h1_ : ¬ (6 + (u.1 + u.2.2.1 - 2) < 6) := by omega
      have h2_ : 6 + (u.1 + u.2.2.1 - 2) < 11 := by omega
      have heq : 6 + (u.1 + u.2.2.1 - 2) - 4 = u.1 + u.2.2.1 := by omega
      dsimp [v17]; simp only [h1_, h2_, ↓reduceIte, heq]
    · simp only [h, ↓reduceIte, evalMask17_zero]
      have h01 : u.1 + u.2.2.1 = 0 ∨ u.1 + u.2.2.1 = 1 := by omega
      rcases h01 with h0 | h1'
      · rw [h0, hg20]
      · rw [h1', hg21]
  have h3 : evalMask17 v17 (if 1 ≤ u.1 + u.2.2.2 then 1 <<< (11 + (u.1 + u.2.2.2 - 1)) else 0) = g3' (u.1 + u.2.2.2) := by
    by_cases h : 1 ≤ u.1 + u.2.2.2
    · simp only [h, ↓reduceIte]
      rw [evalMask17_shift v17 (11 + (u.1 + u.2.2.2 - 1)) (by omega)]
      have h1_ : ¬ (11 + (u.1 + u.2.2.2 - 1) < 6) := by omega
      have h2_ : ¬ (11 + (u.1 + u.2.2.2 - 1) < 11) := by omega
      have heq : 11 + (u.1 + u.2.2.2 - 1) - 10 = u.1 + u.2.2.2 := by omega
      dsimp [v17]; simp only [h1_, h2_, ↓reduceIte, heq]
    · have h0 : u.1 + u.2.2.2 = 0 := by omega
      simp only [h, ↓reduceIte]
      rw [h0, hg3, evalMask17_zero]
  rw [h1, h2, h3]

private theorem t6Mod5Rule_evalF2_z5_zero : t6Mod5Rule.evalF2 z5T6 = 0 := by
  unfold ForcingRule.evalF2 t6Mod5Rule; dsimp only
  have hcomp : t6Mod5OddSpecs.map (fun p => (simplexCorner p.1 p.2, 1)) =
      (t6Mod5OddSpecs.map (fun p => simplexCorner p.1 p.2)).map (fun L => (L, 1)) := by
    rw [List.map_map]; rfl
  rw [hcomp]
  apply evalWeightedF2_unit_zero_of_all
  intro L hL
  rcases List.mem_map.mp hL with ⟨p, hp, rfl⟩
  have hfilt := (List.mem_filter.mp hp).2
  rw [f2LineEven_eq_ite_lineXor4, ← cornerXor_eq_lineXor4, hfilt]; rfl

/-- **Theorem 2.4 (`t6_mod5_catalyst_strictly_non_parity`, Constructive `T_6^(4)` Layer-3 Onset)**:
    The Mod-5 catalyst forcing rule `t6Mod5Rule` on `T_6^(4)` (78 unit-weighted odd-`z5T6` corners
    of full GF(2) rank `66/66` + 27 inclusion-minimal zero-weight catalyst corners, `bound = 1`)
    is `StrictlyNonParity` (`Sound ∧ ¬ F2Sound`), lowering constructive Layer-3 onset from `T_8^(4)`
    down to `T_6^(4)`! -/
theorem t6_mod5_catalyst_strictly_non_parity : t6Mod5Rule.StrictlyNonParity := by
  constructor
  · apply ForcingRule.catalyst_monochromatic_trap_sound
    intro f hf hwl hlt
    have hev0 : evalWeighted f (t6Mod5OddSpecs.map (fun p => (simplexCorner p.1 p.2, 1))) = 0 := by
      unfold ForcingRule.eval t6Mod5Rule at hlt; dsimp only at hlt; omega
    have hbal0 : ∀ p ∈ t6Mod5OddSpecs, lineBal f (simplexCorner p.1 p.2) = 0 := by
      intro p hp
      have hmap : evalWeighted f ((t6Mod5OddSpecs.map (fun q => simplexCorner q.1 q.2)).map (fun L => (L, 1))) = 0 := by
        rw [List.map_map]; exact hev0
      exact evalWeighted_unit_zero_all f _ hmap (simplexCorner p.1 p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    let zf : SimplexPt → Bool := fun u => signToBool (f u)
    have hzf_eq : ∀ u, boolToSign (zf u) = f u := fun u => boolToSign_signToBool (hf u)
    let z' : SimplexPt → Bool := fun u => xor (zf u) (z5T6 u)
    -- Step 1: `z'` annihilates all 78 odd-`z5T6` corners:
    have hz'_odd : ∀ p ∈ t6Mod5OddSpecs, cornerXor z' p.1 p.2 = false := by
      intro p hp
      have hlf : LineFree4 f (simplexCorner p.1 p.2) :=
        hwl (simplexCorner p.1 p.2, 1) (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hbal : lineBal f (simplexCorner p.1 p.2) = 0 := hbal0 p hp
      have hf2e : f2LineEven zf (simplexCorner p.1 p.2) = 0 := by
        have h1 := lineFree_lineBal_eq_f2LineEven f (simplexCorner p.1 p.2)
          (hf _) (hf _) (hf _) (hf _) hlf
        rw [← h1]; exact hbal
      have hzf_true : cornerXor zf p.1 p.2 = true := by
        rw [f2LineEven_eq_ite_lineXor4, ← cornerXor_eq_lineXor4] at hf2e
        cases hx : cornerXor zf p.1 p.2 with
        | true => rfl
        | false => rw [hx] at hf2e; cases hf2e
      have hz5_true : cornerXor z5T6 p.1 p.2 = true := (List.mem_filter.mp hp).2
      rw [cornerXor_eq_lineXor4]
      dsimp [z']
      rw [lineXor4_xor, ← cornerXor_eq_lineXor4, ← cornerXor_eq_lineXor4, hzf_true, hz5_true]; rfl
    -- Step 2: `z'` annihilates all 7 derived corners via even-multiplicity cancellation, hence ALL scale-1 & scale-3 corners:
    have hz'_scale13 : ∀ p ∈ simplexScaleSpecs 6 1 ++ simplexScaleSpecs 6 3,
        cornerXor z' p.1 p.2 = false := by
      intro p hp
      have hcov := List.all_eq_true.mp checkT6Scale13Covered_ok p hp
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hcov
      rcases hcov with hodd | hder
      · exact hz'_odd p hodd
      · rcases List.mem_map.mp hder with ⟨dv, hdv_mem, hdv_eq⟩
        have hok := List.all_eq_true.mp checkAllT6Derivations_ok dv hdv_mem
        unfold checkOneT6Deriv at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases hok with ⟨hidxs, hcan⟩
        rw [← hdv_eq, cornerXor_eq_lineXor4]
        apply cancelAll_derivation_sound z' (simplexCorner dv.1.1 dv.1.2) (dv.2.map t6SpecCornerAt) hcan
        intro L hL
        rcases List.mem_map.mp hL with ⟨i, hi, rfl⟩
        have hilt : i < t6Mod5OddSpecs.length :=
          of_decide_eq_true (List.all_eq_true.mp hidxs i hi)
        unfold t6SpecCornerAt
        cases hget : t6Mod5OddSpecs[i]? with
        | none =>
          have : i < t6Mod5OddSpecs.length → t6Mod5OddSpecs[i]? ≠ none := fun h => by
            simp [List.getElem?_eq_getElem h]
          exact absurd hget (this hilt)
        | some q =>
          rw [← cornerXor_eq_lineXor4]
          exact hz'_odd q (mem_of_getElem? t6Mod5OddSpecs i q hget)
    have hk1 : ∀ b : SimplexPt, ptSum b + 1 = 6 → cornerXor z' 1 b = false := fun b hb =>
      hz'_scale13 (1, b) (List.mem_append_left _ (mem_simplexScaleSpecs 6 1 b hb))
    have hk3 : ∀ b : SimplexPt, ptSum b + 3 = 6 → cornerXor z' 3 b = false := fun b hb =>
      hz'_scale13 (3, b) (List.mem_append_right _ (mem_simplexScaleSpecs 6 3 b hb))
    -- Step 3: Exact `3N` Newton–Koszul–Gröbner characterization gives normalized `(g1, g2, g3)`!
    rcases HJ42.GeneralAndAnalogues.simplex4_f2_kernel_characterization_all_N 6 (by decide) z' hk1 hk3 with
      ⟨g1, g2, g3, hg1, hg20, hg21, hz'_eq, _⟩
    let g3' : Nat → Bool := fun m => xor (g3 m) (g3 0)
    have hg3' : g3' 0 = false := by dsimp [g3']; cases g3 0 <;> rfl
    let v17 : Nat → Bool := fun b =>
      if b < 6 then g1 (b + 1)
      else if b < 11 then g2 (b - 4)
      else g3' (b - 10)
    -- Step 4: Evaluate the 550-branch 17-bit BDT to find a monochromatic catalyst!
    rcases checkBDT_sound v17 t6Mod5BDT 0 0 checkBDT_t6Mod5_ok (fun _ h => h) (fun _ _ h => by simp at h) with
      ⟨idx, p, ma, ca, mb, cb, hp_get, hcat_eq, hevA, hevB⟩
    have hp_mem : p ∈ t6MinCatalysts27 := mem_of_getElem? t6MinCatalysts27 idx p hp_get
    have hp_ev_sum := List.all_eq_true.mp checkT6CatsEven_ok p hp_mem
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp_ev_sum
    rcases hp_ev_sum with ⟨hz5_ev, hp_sum⟩
    let L := simplexCorner p.1 p.2
    have hs0 : ptSum L.1 = 6 := by unfold L simplexCorner ptSum; unfold ptSum at hp_sum; dsimp only at *; omega
    have hs1 : ptSum L.2.1 = 6 := by unfold L simplexCorner ptSum; unfold ptSum at hp_sum; dsimp only at *; omega
    have hs2 : ptSum L.2.2.1 = 6 := by unfold L simplexCorner ptSum; unfold ptSum at hp_sum; dsimp only at *; omega
    have hs3 : ptSum L.2.2.2 = 6 := by unfold L simplexCorner ptSum; unfold ptSum at hp_sum; dsimp only at *; omega
    let y : SimplexPt → Bool := fun u => xor (z5T6 u) (pairFoldColoring g1 g2 g3' u)
    have hy_zf : ∀ u, ptSum u = 6 → zf u = xor (g3 0) (y u) := by
      intro u hu
      have h := hz'_eq u hu
      dsimp [z', y, g3', pairFoldColoring] at h ⊢
      revert h
      cases zf u <;> cases z5T6 u <;> cases g1 (u.1 + u.2.1) <;>
      cases g2 (u.1 + u.2.2.1) <;> cases g3 (u.1 + u.2.2.2) <;> cases g3 0 <;> decide
    unfold catEqOfSpec at hcat_eq
    injection hcat_eq with hma hrest
    injection hrest with hca hrest2
    injection hrest2 with hmb hcb
    rw [← hma, ← hca] at hevA
    rw [← hmb, ← hcb] at hevB
    rw [evalMask17_xor, evalMask17_termMask17 g1 g2 g3' hg1 hg20 hg21 hg3' L.1 hs0,
        evalMask17_termMask17 g1 g2 g3' hg1 hg20 hg21 hg3' L.2.1 hs1] at hevA
    rw [evalMask17_xor, evalMask17_termMask17 g1 g2 g3' hg1 hg20 hg21 hg3' L.2.1 hs1,
        evalMask17_termMask17 g1 g2 g3' hg1 hg20 hg21 hg3' L.2.2.1 hs2] at hevB
    have hy01 : y L.1 = y L.2.1 := by
      dsimp [y]; revert hevA
      cases z5T6 L.1 <;> cases z5T6 L.2.1 <;>
      cases pairFoldColoring g1 g2 g3' L.1 <;> cases pairFoldColoring g1 g2 g3' L.2.1 <;> decide
    have hy12 : y L.2.1 = y L.2.2.1 := by
      dsimp [y]; revert hevB
      cases z5T6 L.2.1 <;> cases z5T6 L.2.2.1 <;>
      cases pairFoldColoring g1 g2 g3' L.2.1 <;> cases pairFoldColoring g1 g2 g3' L.2.2.1 <;> decide
    have hy_xor : lineXor4 y L = false := by
      dsimp [y]
      rw [lineXor4_xor, ← cornerXor_eq_lineXor4, ← cornerXor_eq_lineXor4,
          hz5_ev, HJ42.GeneralAndAnalogues.pairFoldColoring_annihilates_all_corners g1 g2 g3' p.1 p.2]; rfl
    have hy23 : y L.2.2.1 = y L.2.2.2 := by
      unfold lineXor4 at hy_xor
      rw [hy01, hy12] at hy_xor
      revert hy_xor; cases y L.2.2.1 <;> cases y L.2.2.2 <;> decide
    refine ⟨L, List.mem_map.mpr ⟨p, hp_mem, rfl⟩, ?_, ?_, ?_⟩
    · rw [← hzf_eq L.1, ← hzf_eq L.2.1, hy_zf L.1 hs0, hy_zf L.2.1 hs1, hy01]
    · rw [← hzf_eq L.2.1, ← hzf_eq L.2.2.1, hy_zf L.2.1 hs1, hy_zf L.2.2.1 hs2, hy12]
    · rw [← hzf_eq L.2.2.1, ← hzf_eq L.2.2.2, hy_zf L.2.2.1 hs2, hy_zf L.2.2.2 hs3, hy23]
  · intro hf2
    have hge := hf2 z5T6
    rw [t6Mod5Rule_evalF2_z5_zero] at hge
    dsimp [t6Mod5Rule] at hge
    omega

-- -----------------------------------------------------------------------------
-- Subsection 2C: Lifting `t6Mod5Rule` to `[4]^6` (Option A2: Symmetric Combinatorial Lines + Canonical Pushforward)
-- -----------------------------------------------------------------------------

/-- Symmetric `F_2` parity coloring `z5Cube6(w) := z5T6(letterCount4 w)` on `[4]^6`. -/
def z5Cube6 (w : Word4 6) : Bool := z5T6 (letterCount4 w)

/-- Canonical monotone word `0^{u_0} 1^{u_1} 2^{u_2} 3^{u_3}` in `[4]^6` representing simplex point `u`. -/
def canonicalWord6 (u : SimplexPt) : Word4 6 :=
  fun i =>
    if i.val < u.1 then fin4_0
    else if i.val < u.1 + u.2.1 then fin4_1
    else if i.val < u.1 + u.2.1 + u.2.2.1 then fin4_2
    else fin4_3

private theorem letterCount4_canonicalWord6 (u : SimplexPt) (hu : ptSum u = 6) :
    letterCount4 (canonicalWord6 u) = u := by
  rcases u with ⟨a, b, c, d⟩
  unfold ptSum at hu; dsimp only at hu
  -- Finite check over `a, b, c ≤ 6` with `a + b + c + d = 6`:
  have hfin : ∀ a b c : Nat, a ≤ 6 → b ≤ 6 - a → c ≤ 6 - a - b →
      letterCount4 (canonicalWord6 (a, b, c, 6 - a - b - c)) = (a, b, c, 6 - a - b - c) := by
    have hall : (List.range 7).all (fun a =>
        (List.range (7 - a)).all (fun b =>
          (List.range (7 - a - b)).all (fun c =>
            decide (letterCount4 (canonicalWord6 (a, b, c, 6 - a - b - c)) = (a, b, c, 6 - a - b - c))))) = true := by
      decide
    intro a b c ha hb hc
    have h1 := List.all_eq_true.mp hall a (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr (by omega))
    have h3 := List.all_eq_true.mp h2 c (List.mem_range.mpr (by omega))
    exact of_decide_eq_true h3
  have hd : d = 6 - a - b - c := by omega
  rw [hd]
  exact hfin a b c (by omega) (by omega) (by omega)

/-- Canonical 84-vertex simplex sub-hypergraph pushforward of `t6Mod5Rule` into `ForcingRule (Word4 6)`. -/
def canonicalSimplex6Mod5Rule : ForcingRule (Word4 6) :=
  t6Mod5Rule.map canonicalWord6

/-- Lift a valid `T_6^(4)` corner spec `(k, b)` to a genuine combinatorial line root `Root4 6` of `[4]^6`. -/
def specToRoot6 (p : Nat × SimplexPt) : Root4 6 :=
  if h : 1 ≤ p.1 ∧ ptSum p.2 + p.1 = 6 then
    cornerToRoot4 p.1 p.2 h.1 h.2
  else
    cornerToRoot4 1 (0, 0, 0, 5) (by decide) (by decide)

private theorem letterCount4_eval_root6 (p : Nat × SimplexPt)
    (hk : 1 ≤ p.1) (hsum : ptSum p.2 + p.1 = 6) :
    let τ := specToRoot6 p
    letterCount4 (τ.eval fin4_0) = (simplexCorner p.1 p.2).1 ∧
    letterCount4 (τ.eval fin4_1) = (simplexCorner p.1 p.2).2.1 ∧
    letterCount4 (τ.eval fin4_2) = (simplexCorner p.1 p.2).2.2.1 ∧
    letterCount4 (τ.eval fin4_3) = (simplexCorner p.1 p.2).2.2.2 := by
  have hall : (t6AllCornerSpecs).all (fun q =>
      let τ := specToRoot6 q
      decide (letterCount4 (τ.eval fin4_0) = (simplexCorner q.1 q.2).1) &&
      decide (letterCount4 (τ.eval fin4_1) = (simplexCorner q.1 q.2).2.1) &&
      decide (letterCount4 (τ.eval fin4_2) = (simplexCorner q.1 q.2).2.2.1) &&
      decide (letterCount4 (τ.eval fin4_3) = (simplexCorner q.1 q.2).2.2.2)) = true := by
    decide
  have hmem : p ∈ t6AllCornerSpecs := by
    unfold t6AllCornerSpecs
    apply List.mem_flatMap.mpr
    have hp1 : p.1 ≤ 6 := by unfold ptSum at hsum; omega
    refine ⟨p.1 - 1, List.mem_range.mpr (by omega), ?_⟩
    have heq : p.1 - 1 + 1 = p.1 := by omega
    rw [heq]
    rcases p with ⟨k, b⟩
    exact mem_simplexScaleSpecs 6 k b hsum
  have hp := List.all_eq_true.mp hall p hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨hp.1.1.1, hp.1.1.2, hp.1.2, hp.2⟩

/-- The 78 genuine weighted combinatorial line roots on `[4]^6` lifted from `t6Mod5OddSpecs`. -/
def t6Mod5OddRoots6 : List (Root4 6) := t6Mod5OddSpecs.map specToRoot6

/-- The 27 genuine catalyst combinatorial line roots on `[4]^6` lifted from `t6MinCatalysts27`. -/
def t6MinCatRoots6 : List (Root4 6) := t6MinCatalysts27.map specToRoot6

private theorem t6Mod5OddSpecs_valid :
    t6Mod5OddSpecs.all (fun p => decide (1 ≤ p.1) && decide (ptSum p.2 + p.1 = 6)) = true := by decide

private theorem t6MinCatalysts27_valid :
    t6MinCatalysts27.all (fun p => decide (1 ≤ p.1) && decide (ptSum p.2 + p.1 = 6)) = true := by decide

/-- **Theorem 2.5 (`symmetric_cube6_mod5_catalyst_strictly_non_parity`, `[4]^6` Layer-3 Lifting)**:
    1. *(Genuine combinatorial lines of `[4]^6` on `S_6`-symmetric colorings)*: Lifting the 78 weighted
       corners and 27 minimal catalysts of `t6Mod5Rule` to 105 genuine combinatorial line roots
       `t6Mod5OddRoots6` / `t6MinCatRoots6` of `[4]^6` via `cornerToRoot4`, EVERY `S_6`-symmetric
       (`c w = f (letterCount4 w)`) global sign coloring that is line-free on those 105 combinatorial
       lines has `≥ 1` balanced combinatorial line among the 78 weighted roots, whereas the symmetric
       `F_2` assignment `z5Cube6(w) = z5T6(letterCount4 w)` has `0` `F_2`-even lines across all 78 roots!
    2. *(Canonical 84-vertex simplex sub-hypergraph `ForcingRule (Word4 6)`)*: Pushing `t6Mod5Rule`
       forward along `canonicalWord6` yields `canonicalSimplex6Mod5Rule : ForcingRule (Word4 6)`,
       which is formally `StrictlyNonParity` (`Sound` via `ForcingRule.map_sound`, `¬ F2Sound` via `z5Cube6`). -/
theorem symmetric_cube6_mod5_catalyst_strictly_non_parity :
    ((∀ (c : Word4 6 → Int) (f : SimplexPt → Int),
        IsGlobalSignColoring f → (∀ w : Word4 6, c w = f (letterCount4 w)) →
        (∀ τ ∈ t6Mod5OddRoots6 ++ t6MinCatRoots6, LineFree4 c τ.toLine4) →
        evalWeighted c (t6Mod5OddRoots6.map (fun τ => (τ.toLine4, 1))) ≥ 1) ∧
     evalWeightedF2 z5Cube6 (t6Mod5OddRoots6.map (fun τ => (τ.toLine4, 1))) = 0) ∧
    canonicalSimplex6Mod5Rule.StrictlyNonParity := by
  have heq_line_bal : ∀ (c : Word4 6 → Int) (f : SimplexPt → Int),
      (∀ w : Word4 6, c w = f (letterCount4 w)) →
      ∀ (p : Nat × SimplexPt), 1 ≤ p.1 → ptSum p.2 + p.1 = 6 →
        lineBal c (specToRoot6 p).toLine4 = lineBal f (simplexCorner p.1 p.2) ∧
        (LineFree4 c (specToRoot6 p).toLine4 ↔ LineFree4 f (simplexCorner p.1 p.2)) := by
    intro c f hsym p hk hsum
    rcases letterCount4_eval_root6 p hk hsum with ⟨e0, e1, e2, e3⟩
    unfold lineBal LineFree4 lineSum4 HJ42.ZeroSatKappaSym17.Root4.toLine4
    dsimp only
    rw [hsym, hsym, hsym, hsym, e0, e1, e2, e3]
    exact ⟨rfl, Iff.rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- Clause 1a: `S_6`-symmetric cube combinatorial line soundness
    intro c f hf hsym hlf_cube
    have hreq : ∀ L ∈ t6Mod5Rule.requiredLines, LineFree4 f L := by
      intro L hL
      unfold ForcingRule.requiredLines t6Mod5Rule at hL; dsimp only at hL
      rcases List.mem_append.mp hL with hw | hc
      · rcases List.mem_map.mp hw with ⟨q, hq, rfl⟩
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
        have hv := List.all_eq_true.mp t6Mod5OddSpecs_valid p hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        have hτ : specToRoot6 p ∈ t6Mod5OddRoots6 ++ t6MinCatRoots6 :=
          List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        exact (heq_line_bal c f hsym p hv.1 hv.2).2.mp (hlf_cube _ hτ)
      · rcases List.mem_map.mp hc with ⟨p, hp, rfl⟩
        have hv := List.all_eq_true.mp t6MinCatalysts27_valid p hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        have hτ : specToRoot6 p ∈ t6Mod5OddRoots6 ++ t6MinCatRoots6 :=
          List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
        exact (heq_line_bal c f hsym p hv.1 hv.2).2.mp (hlf_cube _ hτ)
    have hge := t6_mod5_catalyst_strictly_non_parity.1 f hf hreq
    have hev_eq : ∀ (ps : List (Nat × SimplexPt)),
        (∀ p ∈ ps, 1 ≤ p.1 ∧ ptSum p.2 + p.1 = 6) →
        evalWeighted c ((ps.map specToRoot6).map (fun τ => (τ.toLine4, 1))) =
        evalWeighted f (ps.map (fun p => (simplexCorner p.1 p.2, 1))) := by
      intro ps
      induction ps with
      | nil => intro _; rfl
      | cons p rest ih =>
        intro hv
        have hpv := hv p (List.Mem.head _)
        simp only [List.map_cons, evalWeighted]
        rw [(heq_line_bal c f hsym p hpv.1 hpv.2).1, ih (fun q hq => hv q (List.Mem.tail _ hq))]
    have hall_v : ∀ p ∈ t6Mod5OddSpecs, 1 ≤ p.1 ∧ ptSum p.2 + p.1 = 6 := by
      intro p hp
      have hv := List.all_eq_true.mp t6Mod5OddSpecs_valid p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv
    unfold t6Mod5OddRoots6
    rw [hev_eq t6Mod5OddSpecs hall_v]
    exact hge
  · -- Clause 1b: `z5Cube6` evaluates to 0 across all 78 lifted combinatorial lines of `[4]^6`!
    have hcomp : t6Mod5OddRoots6.map (fun τ => (τ.toLine4, 1)) =
        (t6Mod5OddRoots6.map (fun τ => τ.toLine4)).map (fun L => (L, 1)) := by
      rw [List.map_map]; rfl
    rw [hcomp]
    apply evalWeightedF2_unit_zero_of_all
    intro L hL
    rcases List.mem_map.mp hL with ⟨τ, hτ, rfl⟩
    unfold t6Mod5OddRoots6 at hτ
    rcases List.mem_map.mp hτ with ⟨p, hp, rfl⟩
    have hv := List.all_eq_true.mp t6Mod5OddSpecs_valid p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases letterCount4_eval_root6 p hv.1 hv.2 with ⟨e0, e1, e2, e3⟩
    rw [f2LineEven_eq_ite_lineXor4]
    unfold lineXor4 z5Cube6 HJ42.ZeroSatKappaSym17.Root4.toLine4
    dsimp only
    rw [e0, e1, e2, e3]
    have hfilt : cornerXor z5T6 p.1 p.2 = true := (List.mem_filter.mp hp).2
    have hx : xor (xor (z5T6 (simplexCorner p.1 p.2).1) (z5T6 (simplexCorner p.1 p.2).2.1))
        (xor (z5T6 (simplexCorner p.1 p.2).2.2.1) (z5T6 (simplexCorner p.1 p.2).2.2.2)) = true := by
      change lineXor4 z5T6 (simplexCorner p.1 p.2) = true
      rw [← cornerXor_eq_lineXor4, hfilt]
    rw [hx]; rfl
  · -- Clause 2: `canonicalSimplex6Mod5Rule.StrictlyNonParity` via `ForcingRule.map_sound`!
    constructor
    · exact ForcingRule.map_sound canonicalWord6 t6Mod5Rule t6_mod5_catalyst_strictly_non_parity.1
    · intro hf2
      have hge := hf2 z5Cube6
      have hz0 : canonicalSimplex6Mod5Rule.evalF2 z5Cube6 = 0 := by
        unfold canonicalSimplex6Mod5Rule ForcingRule.map ForcingRule.evalF2 t6Mod5Rule
        dsimp only
        rw [List.map_map]
        have hcomp : ((fun x : Line4 SimplexPt × Nat => (Line4.map canonicalWord6 x.1, x.2)) ∘
            (fun p : Nat × SimplexPt => (simplexCorner p.1 p.2, 1))) =
            (fun L => (L, 1)) ∘ (fun p : Nat × SimplexPt => Line4.map canonicalWord6 (simplexCorner p.1 p.2)) := rfl
        rw [hcomp, ← List.map_map]
        apply evalWeightedF2_unit_zero_of_all
        intro L hL
        rcases List.mem_map.mp hL with ⟨p, hp, rfl⟩
        have hv := List.all_eq_true.mp t6Mod5OddSpecs_valid p hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        have hs0 : ptSum (simplexCorner p.1 p.2).1 = 6 := by unfold simplexCorner ptSum; unfold ptSum at hv; dsimp only at *; omega
        have hs1 : ptSum (simplexCorner p.1 p.2).2.1 = 6 := by unfold simplexCorner ptSum; unfold ptSum at hv; dsimp only at *; omega
        have hs2 : ptSum (simplexCorner p.1 p.2).2.2.1 = 6 := by unfold simplexCorner ptSum; unfold ptSum at hv; dsimp only at *; omega
        have hs3 : ptSum (simplexCorner p.1 p.2).2.2.2 = 6 := by unfold simplexCorner ptSum; unfold ptSum at hv; dsimp only at *; omega
        rw [f2LineEven_eq_ite_lineXor4]
        unfold lineXor4 Line4.map z5Cube6
        dsimp only
        rw [letterCount4_canonicalWord6 _ hs0, letterCount4_canonicalWord6 _ hs1,
            letterCount4_canonicalWord6 _ hs2, letterCount4_canonicalWord6 _ hs3]
        have hfilt : cornerXor z5T6 p.1 p.2 = true := (List.mem_filter.mp hp).2
        have hx : xor (xor (z5T6 (simplexCorner p.1 p.2).1) (z5T6 (simplexCorner p.1 p.2).2.1))
            (xor (z5T6 (simplexCorner p.1 p.2).2.2.1) (z5T6 (simplexCorner p.1 p.2).2.2.2)) = true := by
          change lineXor4 z5T6 (simplexCorner p.1 p.2) = true
          rw [← cornerXor_eq_lineXor4, hfilt]
        rw [hx]; rfl
      rw [hz0] at hge
      dsimp [canonicalSimplex6Mod5Rule, ForcingRule.map, t6Mod5Rule] at hge
      omega

-- =============================================================================
-- SECTION 3: EXACT `N = 9 → N = 10` `ALL-T2-STAR-AMO` PHASE TRANSITION
-- =============================================================================

/-- Packed 10-row bitmasks (≤ 51 bits each) for the 220-bit line-free `ALL-T2-STAR-AMO` witness on `T_9^(4)`. -/
def t9RowMask : Nat → Nat
  | 0 => 1226051260198452
  | 1 => 25790534538506
  | 2 => 43618342904
  | 3 => 245170788
  | 4 => 812237
  | 5 => 3878
  | 6 => 913
  | 7 => 7
  | 8 => 5
  | 9 => 1
  | _ => 0

def t9LocalIdx (a b c : Nat) : Nat :=
  let rem := 9 - a
  b * (rem + 1) - (b * (b - 1)) / 2 + c

def t9ColorBool (u : SimplexPt) : Bool :=
  (((t9RowMask u.1) >>> (t9LocalIdx u.1 u.2.1 u.2.2.1)) &&& 1) == 1

def t9ColorSign (u : SimplexPt) : Int :=
  boolToSign (t9ColorBool u)

/-- The 5 corners of the dilated `T_2`-star `(w, d)` on `T_N^(4)` (`ptSum w + 2 * d = N`). -/
def t2StarRuleAt (w : SimplexPt) (d : Nat) : ForcingRule SimplexPt where
  weightedLines :=
    [ (simplexCorner (2 * d) w, 1),
      (simplexCorner d (w.1 + d, w.2.1, w.2.2.1, w.2.2.2), 1),
      (simplexCorner d (w.1, w.2.1 + d, w.2.2.1, w.2.2.2), 1),
      (simplexCorner d (w.1, w.2.1, w.2.2.1 + d, w.2.2.2), 1),
      (simplexCorner d (w.1, w.2.1, w.2.2.1, w.2.2.2 + d), 1) ]
  catalystLines := []
  bound := 1

private def checkT9AllCornersLineFree : Bool :=
  (List.range 9).all (fun i =>
    let k := i + 1
    (simplexScaleSpecs 9 k).all (fun p =>
      let s := lineSum4 t9ColorSign (simplexCorner p.1 p.2)
      decide (s ≠ 4) && decide (s ≠ -4)))

private theorem checkT9AllCornersLineFree_ok : checkT9AllCornersLineFree = true := by decide

private def t9AllStarSpecs : List (Nat × SimplexPt) :=
  (List.range 4).flatMap (fun i =>
    let d := i + 1
    let rem := 9 - 2 * d
    (List.range (rem + 1)).flatMap (fun a =>
      (List.range (rem - a + 1)).flatMap (fun b =>
        (List.range (rem - a - b + 1)).map (fun c =>
          (d, (a, b, c, rem - a - b - c))))))

private def checkT9All200StarsEqOne : Bool :=
  t9AllStarSpecs.all (fun p => decide ((t2StarRuleAt p.2 p.1).eval t9ColorSign = 1))

private theorem checkT9All200StarsEqOne_ok :
    t9AllStarSpecs.all (fun p => decide ((t2StarRuleAt p.2 p.1).eval t9ColorSign = 1)) = true := by
  decide

/-- **Theorem 3.1 (`t9_simplex_lineFree_all_t2_amo_witness`, Exact `N = 9 → N = 10` Phase Transition)**:
    `t9ColorSign` is an explicit global `±1` coloring on `T_9^(4)` that is `LineFree4` on ALL 495
    simplex corners AND satisfies `(t2StarRuleAt w d).eval t9ColorSign = 1` on ALL 200 `T_2`-five-stars
    (`d ≥ 1, ptSum w + 2*d = 9`), sharply delimiting the `N = 10` Layer-3 `ALL-T2-STAR-AMO` transition! -/
theorem t9_simplex_lineFree_all_t2_amo_witness :
    IsGlobalSignColoring t9ColorSign ∧
    (∀ (k : Nat) (b : SimplexPt), 1 ≤ k → ptSum b + k = 9 → LineFree4 t9ColorSign (simplexCorner k b)) ∧
    (∀ (d : Nat) (w : SimplexPt), 1 ≤ d → ptSum w + 2 * d = 9 → (t2StarRuleAt w d).eval t9ColorSign = 1) := by
  refine ⟨fun u => boolToSign_isSign _, ?_, ?_⟩
  · intro k b hk hsum
    have hk9 : k ≤ 9 := by unfold ptSum at hsum; omega
    have h1 := List.all_eq_true.mp checkT9AllCornersLineFree_ok (k - 1) (List.mem_range.mpr (by omega))
    have hkeq : k - 1 + 1 = k := by omega
    dsimp only at h1; rw [hkeq] at h1
    have h2 := List.all_eq_true.mp h1 (k, b) (mem_simplexScaleSpecs 9 k b hsum)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact h2
  · intro d w hd hsum
    rcases w with ⟨a, b, c, e⟩
    unfold ptSum at hsum; dsimp only at hsum
    have hmem : (d, (a, b, c, e)) ∈ t9AllStarSpecs := by
      unfold t9AllStarSpecs
      apply List.mem_flatMap.mpr
      refine ⟨d - 1, List.mem_range.mpr (by omega), ?_⟩
      have hdeq : d - 1 + 1 = d := by omega
      dsimp only; rw [hdeq]
      apply List.mem_flatMap.mpr
      refine ⟨a, List.mem_range.mpr (by omega), ?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨b, List.mem_range.mpr (by omega), ?_⟩
      apply List.mem_map.mpr
      refine ⟨c, List.mem_range.mpr (by omega), ?_⟩
      have he : 9 - 2 * d - a - b - c = e := by omega
      rw [he]
    exact of_decide_eq_true (List.all_eq_true.mp checkT9All200StarsEqOne_ok (d, (a, b, c, e)) hmem)

-- =============================================================================
-- SECTION 4: `k = 6` (`15`-MATCHING) KERNEL & PARAMETRIC `FC_{6, s}` ODD CYCLES (`∀ s ≥ 4`)
-- =============================================================================

/-- 6-alphabet simplex point `u = (u_0, u_1, u_2, u_3, u_4, u_5)` on `T_N^(6)`. -/
abbrev SimplexPt6 := Nat × Nat × Nat × Nat × Nat × Nat

def ptSum6 (u : SimplexPt6) : Nat :=
  u.1 + u.2.1 + u.2.2.1 + u.2.2.2.1 + u.2.2.2.2.1 + u.2.2.2.2.2

/-- Ordered 6-point hyperedge (for `k = 6` Hales–Jewett corners on `T_N^(6)`). -/
abbrev Line6 (V : Type) := V × V × V × V × V × V

def Line6.map {V₁ V₂ : Type} (φ : V₁ → V₂) (L : Line6 V₁) : Line6 V₂ :=
  (φ L.1, φ L.2.1, φ L.2.2.1, φ L.2.2.2.1, φ L.2.2.2.2.1, φ L.2.2.2.2.2)

def Line6.endpoints {V : Type} (L : Line6 V) : List V :=
  [L.1, L.2.1, L.2.2.1, L.2.2.2.1, L.2.2.2.2.1, L.2.2.2.2.2]

def allEndpoints6 {V : Type} (C : List (Line6 V)) : List V :=
  C.flatMap Line6.endpoints

def lineXor6 {V : Type} (z : V → Bool) (L : Line6 V) : Bool :=
  xor (xor (xor (z L.1) (z L.2.1)) (xor (z L.2.2.1) (z L.2.2.2.1)))
      (xor (z L.2.2.2.2.1) (z L.2.2.2.2.2))

def f2Line6Even {V : Type} (z : V → Bool) (L : Line6 V) : Nat :=
  if lineXor6 z L = false then 1 else 0

def evalF2Line6List {V : Type} (z : V → Bool) : List (Line6 V) → Nat
  | [] => 0
  | L :: rest => f2Line6Even z L + evalF2Line6List z rest

def simplex6Corner (k : Nat) (b : SimplexPt6) : Line6 SimplexPt6 :=
  ( (b.1 + k, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2),
    (b.1, b.2.1 + k, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2),
    (b.1, b.2.1, b.2.2.1 + k, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2),
    (b.1, b.2.1, b.2.2.1, b.2.2.2.1 + k, b.2.2.2.2.1, b.2.2.2.2.2),
    (b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1 + k, b.2.2.2.2.2),
    (b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2 + k) )

/-- Pair-folding coloring over all `C(6, 2) = 15` coordinate pairs on `T_N^(6)`. -/
def pairFold6 (g : Fin 6 → Fin 6 → Nat → Bool) (u : SimplexPt6) : Bool :=
  let c0 := u.1; let c1 := u.2.1; let c2 := u.2.2.1
  let c3 := u.2.2.2.1; let c4 := u.2.2.2.2.1; let c5 := u.2.2.2.2.2
  let f0 : Fin 6 := ⟨0, by decide⟩; let f1 : Fin 6 := ⟨1, by decide⟩; let f2 : Fin 6 := ⟨2, by decide⟩
  let f3 : Fin 6 := ⟨3, by decide⟩; let f4 : Fin 6 := ⟨4, by decide⟩; let f5 : Fin 6 := ⟨5, by decide⟩
  xor (xor (xor (xor (g f0 f1 (c0 + c1)) (g f0 f2 (c0 + c2)))
                (xor (g f0 f3 (c0 + c3)) (g f0 f4 (c0 + c4))))
           (xor (xor (g f0 f5 (c0 + c5)) (g f1 f2 (c1 + c2)))
                (xor (g f1 f3 (c1 + c3)) (g f1 f4 (c1 + c4)))))
      (xor (xor (xor (g f1 f5 (c1 + c5)) (g f2 f3 (c2 + c3)))
                (xor (g f2 f4 (c2 + c4)) (g f2 f5 (c2 + c5))))
           (xor (xor (g f3 f4 (c3 + c4)) (g f3 f5 (c3 + c5)))
                (g f4 f5 (c4 + c5))))

private theorem lineXor6_xor {V : Type} (z₁ z₂ : V → Bool) (L : Line6 V) :
    lineXor6 (fun v => xor (z₁ v) (z₂ v)) L = xor (lineXor6 z₁ L) (lineXor6 z₂ L) := by
  unfold lineXor6; dsimp only
  cases z₁ L.1 <;> cases z₂ L.1 <;> cases z₁ L.2.1 <;> cases z₂ L.2.1 <;>
  cases z₁ L.2.2.1 <;> cases z₂ L.2.2.1 <;> cases z₁ L.2.2.2.1 <;> cases z₂ L.2.2.2.1 <;>
  cases z₁ L.2.2.2.2.1 <;> cases z₂ L.2.2.2.2.1 <;> cases z₁ L.2.2.2.2.2 <;> cases z₂ L.2.2.2.2.2 <;> rfl

private theorem xor6_two_four (A B : Bool) :
    xor (xor (xor A A) (xor B B)) (xor B B) = false ∧
    xor (xor (xor A B) (xor A B)) (xor B B) = false ∧
    xor (xor (xor A B) (xor B A)) (xor B B) = false ∧
    xor (xor (xor A B) (xor B B)) (xor A B) = false ∧
    xor (xor (xor A B) (xor B B)) (xor B A) = false ∧
    xor (xor (xor B A) (xor A B)) (xor B B) = false ∧
    xor (xor (xor B A) (xor B A)) (xor B B) = false ∧
    xor (xor (xor B A) (xor B B)) (xor A B) = false ∧
    xor (xor (xor B A) (xor B B)) (xor B A) = false ∧
    xor (xor (xor B B) (xor A A)) (xor B B) = false ∧
    xor (xor (xor B B) (xor A B)) (xor A B) = false ∧
    xor (xor (xor B B) (xor A B)) (xor B A) = false ∧
    xor (xor (xor B B) (xor B A)) (xor A B) = false ∧
    xor (xor (xor B B) (xor B A)) (xor B A) = false ∧
    xor (xor (xor B B) (xor B B)) (xor A A) = false := by
  cases A <;> cases B <;> decide

/-- **Theorem 4.1 (`six_alphabet_pairFold_annihilates_all_corners`)**:
    For EVERY family of 15 pair-sum functions `g_{ij}(u_i + u_j)` on `T_N^(6)`, EVERY scale `k`,
    and EVERY base `b : SimplexPt6`, `pairFold6 g` has even XOR (`f2Line6Even = 1`) along
    `simplex6Corner k b`! -/
theorem six_alphabet_pairFold_annihilates_all_corners
    (g : Fin 6 → Fin 6 → Nat → Bool) (k : Nat) (b : SimplexPt6) :
    lineXor6 (pairFold6 g) (simplex6Corner k b) = false ∧
    f2Line6Even (pairFold6 g) (simplex6Corner k b) = 1 := by
  rcases b with ⟨b0, b1, b2, b3, b4, b5⟩
  have h1 : ∀ (a c : Nat), a + (c + k) = a + c + k := fun a c => by omega
  have h2 : ∀ (a c : Nat), a + k + c = a + c + k := fun a c => by omega
  have hpair : ∀ (fn : SimplexPt6 → Bool),
      lineXor6 fn (simplex6Corner k (b0, b1, b2, b3, b4, b5)) = false →
      lineXor6 fn (simplex6Corner k (b0, b1, b2, b3, b4, b5)) = false := fun _ h => h
  have h01 : lineXor6 (fun u => g ⟨0, by decide⟩ ⟨1, by decide⟩ (u.1 + u.2.1)) (simplex6Corner k (b0, b1, b2, b3, b4, b5)) = false := by
    unfold lineXor6 simplex6Corner; dsimp only; rw [h2, h1]; exact (xor6_two_four _ _).1
  have h02 : lineXor6 (fun u => g ⟨0, by decide⟩ ⟨2, by decide⟩ (u.1 + u.2.2.1)) (simplex6Corner k (b0, b1, b2, b3, b4, b5)) = false := by
    unfold lineXor6 simplex6Corner; dsimp only; rw [h2, h1]; exact (xor6_two_four _ _).2.1
  have h03 : lineXor6 (fun u => g ⟨0, by decide⟩ ⟨3, by decide⟩ (u.1 + u.2.2.2.1)) (simplex6Corner k (b0, b1, b2, b3, b4, b5)) = false := by
    unfold lineXor6 simplex6Corner; dsimp only; rw [h2, h1]; exact (xor6_two_four _ _).2.2.1
  have h04 : lineXor6 (fun u => g ⟨0, by decide⟩ ⟨4, by decide⟩ (u.1 + u.2.2.2.2.1)) (simplex6Corner k (b0, b1, b2, b3, b4, b5)) = false := by
    unfold lineXor6 simplex6Corner; dsimp only; rw [h2, h1]; exact (xor6_two_four _ _).2.2.2.1
  have h05 : lineXor6 (fun u => g ⟨0, by decide⟩ ⟨5, by decide⟩ (u.1 + u.2.2.2.2.2)) (simplex6Corner k (b0, b1, b2, b3, b4, b5)) = false := by
    unfold lineXor6 simplex6Corner; dsimp only; rw [h2, h1]; exact (xor6_two_four _ _).2.2.2.2.1
  have h12 : lineXor6 (fun u => g ⟨1, by decide⟩ ⟨2, by decide⟩ (u.2.1 + u.2.2.1)) (simplex6Corner k (b0, b1, b2, b3, b4, b5)) = false := by
    unfold lineXor6 simplex6Corner; dsimp only; rw [h2, h1]; exact (xor6_two_four _ _).2.2.2.2.2.1
  have h13 : lineXor6 (fun u => g ⟨1, by decide⟩ ⟨3, by decide⟩ (u.2.1 + u.2.2.2.1)) (simplex6Corner k (b0, b1, b2, b3, b4, b5)) = false := by
    unfold lineXor6 simplex6Corner; dsimp only; rw [h2, h1]; exact (xor6_two_four _ _).2.2.2.2.2.2.1
  have h14 : lineXor6 (fun u => g ⟨1, by decide⟩ ⟨4, by decide⟩ (u.2.1 + u.2.2.2.2.1)) (simplex6Corner k (b0, b1, b2, b3, b4, b5)) = false := by
    unfold lineXor6 simplex6Corner; dsimp only; rw [h2, h1]; exact (xor6_two_four _ _).2.2.2.2.2.2.2.1
  have h15 : lineXor6 (fun u => g ⟨1, by decide⟩ ⟨5, by decide⟩ (u.2.1 + u.2.2.2.2.2)) (simplex6Corner k (b0, b1, b2, b3, b4, b5)) = false := by
    unfold lineXor6 simplex6Corner; dsimp only; rw [h2, h1]; exact (xor6_two_four _ _).2.2.2.2.2.2.2.2.1
  have h23 : lineXor6 (fun u => g ⟨2, by decide⟩ ⟨3, by decide⟩ (u.2.2.1 + u.2.2.2.1)) (simplex6Corner k (b0, b1, b2, b3, b4, b5)) = false := by
    unfold lineXor6 simplex6Corner; dsimp only; rw [h2, h1]; exact (xor6_two_four _ _).2.2.2.2.2.2.2.2.2.1
  have h24 : lineXor6 (fun u => g ⟨2, by decide⟩ ⟨4, by decide⟩ (u.2.2.1 + u.2.2.2.2.1)) (simplex6Corner k (b0, b1, b2, b3, b4, b5)) = false := by
    unfold lineXor6 simplex6Corner; dsimp only; rw [h2, h1]; exact (xor6_two_four _ _).2.2.2.2.2.2.2.2.2.2.1
  have h25 : lineXor6 (fun u => g ⟨2, by decide⟩ ⟨5, by decide⟩ (u.2.2.1 + u.2.2.2.2.2)) (simplex6Corner k (b0, b1, b2, b3, b4, b5)) = false := by
    unfold lineXor6 simplex6Corner; dsimp only; rw [h2, h1]; exact (xor6_two_four _ _).2.2.2.2.2.2.2.2.2.2.2.1
  have h34 : lineXor6 (fun u => g ⟨3, by decide⟩ ⟨4, by decide⟩ (u.2.2.2.1 + u.2.2.2.2.1)) (simplex6Corner k (b0, b1, b2, b3, b4, b5)) = false := by
    unfold lineXor6 simplex6Corner; dsimp only; rw [h2, h1]; exact (xor6_two_four _ _).2.2.2.2.2.2.2.2.2.2.2.2.1
  have h35 : lineXor6 (fun u => g ⟨3, by decide⟩ ⟨5, by decide⟩ (u.2.2.2.1 + u.2.2.2.2.2)) (simplex6Corner k (b0, b1, b2, b3, b4, b5)) = false := by
    unfold lineXor6 simplex6Corner; dsimp only; rw [h2, h1]; exact (xor6_two_four _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h45 : lineXor6 (fun u => g ⟨4, by decide⟩ ⟨5, by decide⟩ (u.2.2.2.2.1 + u.2.2.2.2.2)) (simplex6Corner k (b0, b1, b2, b3, b4, b5)) = false := by
    unfold lineXor6 simplex6Corner; dsimp only; rw [h2, h1]; exact (xor6_two_four _ _).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have htot : lineXor6 (pairFold6 g) (simplex6Corner k (b0, b1, b2, b3, b4, b5)) = false := by
    unfold pairFold6
    rw [lineXor6_xor, lineXor6_xor, lineXor6_xor, lineXor6_xor, lineXor6_xor,
        lineXor6_xor, lineXor6_xor, lineXor6_xor, lineXor6_xor, lineXor6_xor,
        lineXor6_xor, lineXor6_xor, lineXor6_xor, lineXor6_xor]
    rw [h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
    rfl
  exact ⟨htot, by unfold f2Line6Even; rw [htot]; rfl⟩

-- -----------------------------------------------------------------------------
-- Subsection 4B: Parametric 69-Edge, 207-Vertex 2-Regular Cycle `FC_{6, s}` (`∀ s ≥ 4`)
-- -----------------------------------------------------------------------------

def fc6VtxSpec : List (Nat × Nat × Nat) := [
  (0, 0, 0),
  (1, 0, 1),
  (1, 0, 2),
  (1, 0, 3),
  (1, 0, 4),
  (1, 0, 5),
  (0, 1, 0),
  (1, 1, 2),
  (1, 1, 3),
  (1, 1, 4),
  (1, 1, 5),
  (0, 2, 0),
  (1, 2, 3),
  (1, 2, 4),
  (1, 2, 5),
  (0, 3, 0),
  (1, 3, 4),
  (1, 3, 5),
  (0, 4, 0),
  (1, 4, 5),
  (0, 5, 0),
  (2, 1, 1),
  (2, 2, 1),
  (2, 3, 1),
  (2, 4, 1),
  (2, 5, 1),
  (2, 0, 2),
  (2, 2, 2),
  (2, 3, 2),
  (2, 4, 2),
  (2, 5, 2),
  (2, 2, 3),
  (2, 3, 3),
  (2, 4, 3),
  (2, 5, 3),
  (2, 0, 4),
  (2, 1, 4),
  (2, 3, 4),
  (2, 4, 4),
  (2, 5, 4),
  (2, 1, 5),
  (2, 3, 5),
  (2, 4, 5),
  (2, 5, 5),
  (2, 0, 6),
  (2, 3, 6),
  (2, 4, 6),
  (2, 5, 6),
  (2, 3, 7),
  (2, 4, 7),
  (2, 5, 7),
  (2, 0, 8),
  (2, 1, 8),
  (2, 2, 8),
  (2, 4, 8),
  (2, 5, 8),
  (2, 1, 9),
  (2, 2, 9),
  (2, 4, 9),
  (2, 5, 9),
  (2, 0, 10),
  (2, 2, 10),
  (2, 4, 10),
  (2, 5, 10),
  (2, 2, 11),
  (2, 4, 11),
  (2, 5, 11),
  (2, 0, 12),
  (2, 1, 12),
  (2, 4, 12),
  (2, 5, 12),
  (2, 1, 13),
  (2, 4, 13),
  (2, 5, 13),
  (2, 0, 14),
  (2, 4, 14),
  (2, 5, 14),
  (2, 4, 15),
  (2, 5, 15),
  (2, 0, 16),
  (2, 1, 16),
  (2, 2, 16),
  (2, 3, 16),
  (2, 5, 16),
  (2, 1, 17),
  (2, 2, 17),
  (2, 3, 17),
  (2, 5, 17),
  (2, 0, 18),
  (2, 2, 18),
  (2, 3, 18),
  (2, 5, 18),
  (2, 2, 19),
  (2, 3, 19),
  (2, 5, 19),
  (2, 0, 20),
  (2, 1, 20),
  (2, 3, 20),
  (2, 5, 20),
  (2, 1, 21),
  (2, 3, 21),
  (2, 5, 21),
  (2, 0, 22),
  (2, 3, 22),
  (2, 5, 22),
  (2, 3, 23),
  (2, 5, 23),
  (2, 0, 24),
  (2, 1, 24),
  (2, 2, 24),
  (2, 5, 24),
  (2, 1, 25),
  (2, 2, 25),
  (2, 5, 25),
  (2, 0, 26),
  (2, 2, 26),
  (2, 5, 26),
  (2, 2, 27),
  (2, 5, 27),
  (2, 0, 28),
  (2, 1, 28),
  (2, 5, 28),
  (2, 1, 29),
  (2, 5, 29),
  (2, 0, 30),
  (2, 5, 30),
  (2, 5, 31),
  (2, 0, 32),
  (2, 1, 32),
  (2, 2, 32),
  (2, 3, 32),
  (2, 4, 32),
  (2, 1, 33),
  (2, 2, 33),
  (2, 3, 33),
  (2, 4, 33),
  (2, 0, 34),
  (2, 2, 34),
  (2, 3, 34),
  (2, 4, 34),
  (2, 2, 35),
  (2, 3, 35),
  (2, 4, 35),
  (2, 0, 36),
  (2, 1, 36),
  (2, 3, 36),
  (2, 4, 36),
  (2, 1, 37),
  (2, 3, 37),
  (2, 4, 37),
  (2, 0, 38),
  (2, 3, 38),
  (2, 4, 38),
  (2, 3, 39),
  (2, 4, 39),
  (2, 0, 40),
  (2, 1, 40),
  (2, 2, 40),
  (2, 4, 40),
  (2, 1, 41),
  (2, 2, 41),
  (2, 4, 41),
  (2, 0, 42),
  (2, 2, 42),
  (2, 4, 42),
  (2, 2, 43),
  (2, 4, 43),
  (2, 0, 44),
  (2, 1, 44),
  (2, 4, 44),
  (2, 1, 45),
  (2, 4, 45),
  (2, 0, 46),
  (2, 4, 46),
  (2, 4, 47),
  (2, 0, 48),
  (2, 1, 48),
  (2, 2, 48),
  (2, 3, 48),
  (2, 1, 49),
  (2, 2, 49),
  (2, 3, 49),
  (2, 0, 50),
  (2, 2, 50),
  (2, 3, 50),
  (2, 2, 51),
  (2, 3, 51),
  (2, 0, 52),
  (2, 1, 52),
  (2, 3, 52),
  (2, 1, 53),
  (2, 3, 53),
  (2, 0, 54),
  (2, 3, 54),
  (2, 3, 55),
  (2, 0, 56),
  (2, 1, 56),
  (2, 2, 56),
  (2, 1, 57),
  (2, 2, 57),
  (2, 0, 58),
  (2, 2, 58),
  (2, 2, 59),
  (2, 0, 60),
  (2, 1, 60),
  (2, 1, 61),
  (2, 0, 62)
]

def fc6AbsEdgesSpec : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
  (0, 1, 2, 3, 4, 5),
  (1, 6, 7, 8, 9, 10),
  (2, 7, 11, 12, 13, 14),
  (3, 8, 12, 15, 16, 17),
  (4, 9, 13, 16, 18, 19),
  (5, 10, 14, 17, 19, 20),
  (0, 21, 22, 23, 24, 25),
  (26, 6, 27, 28, 29, 30),
  (26, 21, 31, 32, 33, 34),
  (35, 36, 11, 37, 38, 39),
  (35, 40, 22, 41, 42, 43),
  (44, 36, 27, 45, 46, 47),
  (44, 40, 31, 48, 49, 50),
  (51, 52, 53, 15, 54, 55),
  (51, 56, 57, 23, 58, 59),
  (60, 52, 61, 28, 62, 63),
  (60, 56, 64, 32, 65, 66),
  (67, 68, 53, 37, 69, 70),
  (67, 71, 57, 41, 72, 73),
  (74, 68, 61, 45, 75, 76),
  (74, 71, 64, 48, 77, 78),
  (79, 80, 81, 82, 18, 83),
  (79, 84, 85, 86, 24, 87),
  (88, 80, 89, 90, 29, 91),
  (88, 84, 92, 93, 33, 94),
  (95, 96, 81, 97, 38, 98),
  (95, 99, 85, 100, 42, 101),
  (102, 96, 89, 103, 46, 104),
  (102, 99, 92, 105, 49, 106),
  (107, 108, 109, 82, 54, 110),
  (107, 111, 112, 86, 58, 113),
  (114, 108, 115, 90, 62, 116),
  (114, 111, 117, 93, 65, 118),
  (119, 120, 109, 97, 69, 121),
  (119, 122, 112, 100, 72, 123),
  (124, 120, 115, 103, 75, 125),
  (124, 122, 117, 105, 77, 126),
  (127, 128, 129, 130, 131, 20),
  (127, 132, 133, 134, 135, 25),
  (136, 128, 137, 138, 139, 30),
  (136, 132, 140, 141, 142, 34),
  (143, 144, 129, 145, 146, 39),
  (143, 147, 133, 148, 149, 43),
  (150, 144, 137, 151, 152, 47),
  (150, 147, 140, 153, 154, 50),
  (155, 156, 157, 130, 158, 55),
  (155, 159, 160, 134, 161, 59),
  (162, 156, 163, 138, 164, 63),
  (162, 159, 165, 141, 166, 66),
  (167, 168, 157, 145, 169, 70),
  (167, 170, 160, 148, 171, 73),
  (172, 168, 163, 151, 173, 76),
  (172, 170, 165, 153, 174, 78),
  (175, 176, 177, 178, 131, 83),
  (175, 179, 180, 181, 135, 87),
  (182, 176, 183, 184, 139, 91),
  (182, 179, 185, 186, 142, 94),
  (187, 188, 177, 189, 146, 98),
  (187, 190, 180, 191, 149, 101),
  (192, 188, 183, 193, 152, 104),
  (192, 190, 185, 194, 154, 106),
  (195, 196, 197, 178, 158, 110),
  (195, 198, 199, 181, 161, 113),
  (200, 196, 201, 184, 164, 116),
  (200, 198, 202, 186, 166, 118),
  (203, 204, 197, 189, 169, 121),
  (203, 205, 199, 191, 171, 123),
  (206, 204, 201, 193, 173, 125),
  (206, 205, 202, 194, 174, 126)
]

private def pop6 (mask : Nat) : Nat :=
  ((mask >>> 0) &&& 1) + ((mask >>> 1) &&& 1) + ((mask >>> 2) &&& 1) +
  ((mask >>> 3) &&& 1) + ((mask >>> 4) &&& 1) + ((mask >>> 5) &&& 1)

/-- Affine linear coordinate `(a, b)` representing `a * t + b` where `s = t + 4` (`t : Nat`). -/
abbrev AffCoord := Nat × Nat
abbrev AffPt6 := AffCoord × AffCoord × AffCoord × AffCoord × AffCoord × AffCoord

private def evalAffCoord (t : Nat) (c : AffCoord) : Nat := c.1 * t + c.2

private def evalAffPt6 (t : Nat) (p : AffPt6) : SimplexPt6 :=
  (evalAffCoord t p.1, evalAffCoord t p.2.1, evalAffCoord t p.2.2.1,
   evalAffCoord t p.2.2.2.1, evalAffCoord t p.2.2.2.2.1, evalAffCoord t p.2.2.2.2.2)

private def addAff (x y : AffCoord) : AffCoord := (x.1 + y.1, x.2 + y.2)

private theorem evalAffCoord_add (t : Nat) (x y : AffCoord) :
    evalAffCoord t (addAff x y) = evalAffCoord t x + evalAffCoord t y := by
  unfold evalAffCoord addAff; dsimp only; rw [Nat.add_mul]; omega

private def fc6VtxAffCoord (spec : Nat × Nat × Nat) (j : Nat) : AffCoord :=
  match spec with
  | (0, a, _) => if j == a then (2, 8) else (0, 0)
  | (1, a, b) => if j == a || j == b then (1, 4) else (0, 0)
  | (_, a, mask) =>
    let r := pop6 mask
    if j == a then (2, 8 - r) else if ((mask >>> j) &&& 1) == 1 then (0, 1) else (0, 0)

private def fc6VtxAff (idx : Nat) : AffPt6 :=
  let sp := fc6VtxSpec.getD idx (0, 0, 0)
  (fc6VtxAffCoord sp 0, fc6VtxAffCoord sp 1, fc6VtxAffCoord sp 2,
   fc6VtxAffCoord sp 3, fc6VtxAffCoord sp 4, fc6VtxAffCoord sp 5)

/-- Parametric vertex embedding `Fin 207 / Nat → SimplexPt6` for `FC_{6, s}` (`s ≥ 4`, `t = s - 4`). -/
def embedFC6 (s : Nat) (v : Nat) : SimplexPt6 :=
  evalAffPt6 (s - 4) (fc6VtxAff v)

/-- The 69 6-uniform simplex corners of `FC_{6, s}` on `T_{2s}^(6),[2s-1]`. -/
def fc6SimplexCorners (s : Nat) : List (Line6 SimplexPt6) :=
  fc6AbsEdgesSpec.map (Line6.map (embedFC6 s))

/-- Symbolic `(k_aff, b_aff)` specifications for the 69 corners of `FC_{6, t+4}` (`6` scale-`s` + `63` scale-`2s-r`). -/
private def fc6CornerAffSpecs : List (AffCoord × AffPt6) :=
  let scS := (List.range 6).map (fun i =>
    let mk := fun j => if j == i then (1, 4) else (0, 0)
    ((1, 4), (mk 0, mk 1, mk 2, mk 3, mk 4, mk 5)))
  let scR := (List.range 63).map (fun m0 =>
    let mask := m0 + 1
    let r := pop6 mask
    let mk := fun j => if ((mask >>> j) &&& 1) == 1 then (0, 1) else (0, 0)
    ((2, 8 - r), (mk 0, mk 1, mk 2, mk 3, mk 4, mk 5)))
  scS ++ scR

private def checkOneFC6AffEdge (ab : Line6 Nat) (spec : AffCoord × AffPt6) : Bool :=
  let k := spec.1
  let b := spec.2
  let sumA := b.1.1 + b.2.1.1 + b.2.2.1.1 + b.2.2.2.1.1 + b.2.2.2.2.1.1 + b.2.2.2.2.2.1 + k.1
  let sumB := b.1.2 + b.2.1.2 + b.2.2.1.2 + b.2.2.2.1.2 + b.2.2.2.2.1.2 + b.2.2.2.2.2.2 + k.2
  let c0 : AffPt6 := (addAff b.1 k, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2)
  let c1 : AffPt6 := (b.1, addAff b.2.1 k, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2)
  let c2 : AffPt6 := (b.1, b.2.1, addAff b.2.2.1 k, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2)
  let c3 : AffPt6 := (b.1, b.2.1, b.2.2.1, addAff b.2.2.2.1 k, b.2.2.2.2.1, b.2.2.2.2.2)
  let c4 : AffPt6 := (b.1, b.2.1, b.2.2.1, b.2.2.2.1, addAff b.2.2.2.2.1 k, b.2.2.2.2.2)
  let c5 : AffPt6 := (b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, addAff b.2.2.2.2.2 k)
  decide (sumA = 2) && decide (sumB = 8) &&
  decide (1 ≤ k.2) && decide (k.2 ≤ 7) && decide (k.1 ≤ 2) &&
  decide (fc6VtxAff ab.1 = c0) && decide (fc6VtxAff ab.2.1 = c1) &&
  decide (fc6VtxAff ab.2.2.1 = c2) && decide (fc6VtxAff ab.2.2.2.1 = c3) &&
  decide (fc6VtxAff ab.2.2.2.2.1 = c4) && decide (fc6VtxAff ab.2.2.2.2.2 = c5)

private theorem checkFC6AffZip_ok :
    decide (fc6AbsEdgesSpec.length = fc6CornerAffSpecs.length) &&
    (List.zip fc6AbsEdgesSpec fc6CornerAffSpecs).all (fun p => checkOneFC6AffEdge p.1 p.2) = true := by
  decide

set_option maxRecDepth 20000 in
private theorem checkFC6Cycle2Reg_ok :
    decide (fc6AbsEdgesSpec.length % 2 = 1) &&
    decide (cancelAll (allEndpoints6 fc6AbsEdgesSpec) = []) = true := by
  decide

private theorem odd_f2_cycle6_f2Sound {V : Type} [DecidableEq V]
    (C : List (Line6 V)) (hodd : C.length % 2 = 1)
    (hcan : cancelAll (allEndpoints6 C) = []) :
    ∀ z : V → Bool, evalF2Line6List z C ≥ 1 := by
  intro z
  have heven : ∀ v : V, countEq v (allEndpoints6 C) % 2 = 0 :=
    (cancelAll_eq_nil_iff_even_multiplicity (allEndpoints6 C)).mp hcan
  have htot := even_multiplicity_xorList_eq_false (allEndpoints6 C) heven z
  have hzero_odd : ∀ (ls : List (Line6 V)),
      evalF2Line6List z ls = 0 →
      xorList z (allEndpoints6 ls) = decide (ls.length % 2 = 1) := by
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons L rest ih =>
      intro hz0
      simp only [evalF2Line6List] at hz0
      have hL0 : f2Line6Even z L = 0 := by omega
      have hR0 : evalF2Line6List z rest = 0 := by omega
      have hL_true : lineXor6 z L = true := by
        unfold f2Line6Even at hL0
        cases hx : lineXor6 z L with
        | true => rfl
        | false => rw [hx] at hL0; cases hL0
      unfold allEndpoints6
      rw [List.flatMap_cons, ← xorListBool_eq_xorList, xorListBool_append,
          xorListBool_eq_xorList, xorListBool_eq_xorList]
      change xor (xorList z (Line6.endpoints L)) (xorList z (allEndpoints6 rest)) = _
      rw [ih hR0]
      have hhead : xorList z (Line6.endpoints L) = lineXor6 z L := by
        simp only [Line6.endpoints, xorList]; unfold lineXor6
        cases z L.1 <;> cases z L.2.1 <;> cases z L.2.2.1 <;>
        cases z L.2.2.2.1 <;> cases z L.2.2.2.2.1 <;> cases z L.2.2.2.2.2 <;> rfl
      rw [hhead, hL_true]
      simp only [List.length_cons]
      have hmod : (rest.length + 1) % 2 = 1 - rest.length % 2 := by omega
      have hm01 : rest.length % 2 = 0 ∨ rest.length % 2 = 1 := by omega
      rcases hm01 with h0 | h1
      · simp [hmod, h0]
      · simp [hmod, h1]
  cases hval : evalF2Line6List z C with
  | zero =>
    have h1 := hzero_odd C hval
    rw [htot, hodd] at h1
    cases h1
  | succ n => omega

private theorem evalF2Line6List_map {V₁ V₂ : Type} (φ : V₁ → V₂) (z : V₂ → Bool) :
    ∀ (C : List (Line6 V₁)),
      evalF2Line6List z (C.map (Line6.map φ)) = evalF2Line6List (fun v => z (φ v)) C
  | [] => rfl
  | _ :: rest => by simp only [List.map_cons, evalF2Line6List, evalF2Line6List_map φ z rest]; rfl

private theorem mem_zip_fst {α β : Type} :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      ∀ x ∈ xs, ∃ y, (x, y) ∈ List.zip xs ys
  | [], [], _, _, hx => nomatch hx
  | a :: xs, b :: ys, hlen, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact ⟨b, List.Mem.head _⟩
    · rcases mem_zip_fst xs ys (by simp at hlen; exact hlen) x hrest with ⟨y, hy⟩
      exact ⟨y, List.Mem.tail _ hy⟩

/-- **Theorem 4.2 (`frobenius_cayley_hamilton_6_all_s_f2Sound`, Parametric `FC_{6, s}` Odd Cycle Family)**:
    For EVERY `s ≥ 4`, the 69-edge, 207-vertex 2-regular 6-uniform odd `F_2`-cohomology cycle
    `fc6SimplexCorners s` (realizing `p_s^2 + ∑_{r=1}^6 σ_r p_{2s-r} = 0` over `F_2`):
    1. Consists exclusively of genuine 6-uniform simplex corners `simplex6Corner k b` on `T_{2s}^(6)`
       with `1 ≤ k ≤ 2*s - 1` and `ptSum6 b + k = 2*s`, and
    2. Forces `evalF2Line6List z (fc6SimplexCorners s) ≥ 1` for EVERY Boolean coloring `z : SimplexPt6 → Bool`! -/
theorem frobenius_cayley_hamilton_6_all_s_f2Sound (s : Nat) (hs : 4 ≤ s) :
    (∀ e ∈ fc6SimplexCorners s,
      ∃ k b, 1 ≤ k ∧ k ≤ 2 * s - 1 ∧ ptSum6 b + k = 2 * s ∧ e = simplex6Corner k b) ∧
    (∀ z : SimplexPt6 → Bool, evalF2Line6List z (fc6SimplexCorners s) ≥ 1) := by
  have hcyc := checkFC6Cycle2Reg_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcyc
  have hzip := checkFC6AffZip_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hzip
  constructor
  · intro e he
    rcases List.mem_map.mp he with ⟨ab, hab, rfl⟩
    rcases mem_zip_fst fc6AbsEdgesSpec fc6CornerAffSpecs hzip.1 ab hab with ⟨spec, hpair⟩
    have hok := List.all_eq_true.mp hzip.2 (ab, spec) hpair
    unfold checkOneFC6AffEdge at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsumA, hsumB⟩, hk2⟩, hk2_le7⟩, hk1_le2⟩, he0⟩, he1⟩, he2⟩, he3⟩, he4⟩, he5⟩
    let t := s - 4
    let k := evalAffCoord t spec.1
    let b := evalAffPt6 t spec.2
    refine ⟨k, b, ?_, ?_, ?_, ?_⟩
    · dsimp [k, evalAffCoord]; omega
    · dsimp [k, evalAffCoord, t]
      have h2 : spec.1.1 * (s - 4) ≤ 2 * (s - 4) := Nat.mul_le_mul_right (s - 4) hk1_le2
      omega
    · unfold ptSum6; dsimp [b, k, evalAffPt6, evalAffCoord, t]
      have hmul : spec.2.1.1 * (s - 4) + spec.2.2.1.1 * (s - 4) + spec.2.2.2.1.1 * (s - 4) +
          spec.2.2.2.2.1.1 * (s - 4) + spec.2.2.2.2.2.1.1 * (s - 4) + spec.2.2.2.2.2.2.1 * (s - 4) +
          spec.1.1 * (s - 4) =
          (spec.2.1.1 + spec.2.2.1.1 + spec.2.2.2.1.1 + spec.2.2.2.2.1.1 +
           spec.2.2.2.2.2.1.1 + spec.2.2.2.2.2.2.1 + spec.1.1) * (s - 4) := by
        simp only [Nat.add_mul]
      rw [show spec.2.1.1 * (s - 4) + spec.2.1.2 +
              (spec.2.2.1.1 * (s - 4) + spec.2.2.1.2) +
              (spec.2.2.2.1.1 * (s - 4) + spec.2.2.2.1.2) +
              (spec.2.2.2.2.1.1 * (s - 4) + spec.2.2.2.2.1.2) +
              (spec.2.2.2.2.2.1.1 * (s - 4) + spec.2.2.2.2.2.1.2) +
              (spec.2.2.2.2.2.2.1 * (s - 4) + spec.2.2.2.2.2.2.2) +
              (spec.1.1 * (s - 4) + spec.1.2) =
              (spec.2.1.1 * (s - 4) + spec.2.2.1.1 * (s - 4) + spec.2.2.2.1.1 * (s - 4) +
               spec.2.2.2.2.1.1 * (s - 4) + spec.2.2.2.2.2.1.1 * (s - 4) +
               spec.2.2.2.2.2.2.1 * (s - 4) + spec.1.1 * (s - 4)) +
              (spec.2.1.2 + spec.2.2.1.2 + spec.2.2.2.1.2 + spec.2.2.2.2.1.2 +
               spec.2.2.2.2.2.1.2 + spec.2.2.2.2.2.2.2 + spec.1.2) by omega]
      rw [hmul, hsumA, hsumB]; omega
    · unfold Line6.map embedFC6 simplex6Corner
      dsimp only [b, k, t]
      rw [he0, he1, he2, he3, he4, he5]
      unfold evalAffPt6
      simp only [evalAffCoord_add]
  · intro z
    unfold fc6SimplexCorners
    rw [evalF2Line6List_map]
    exact odd_f2_cycle6_f2Sound fc6AbsEdgesSpec hcyc.1 hcyc.2 (fun v => z (embedFC6 s v))

-- =============================================================================
-- SECTION 5: MULTI-COLOR `HJ(3, 3)` MOD-3 POTTS FEJÉR–RIESZ WINDOW SOS & MOD-5 SATURATION
-- =============================================================================

private theorem int_sq_nonneg' (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hn : 0 ≤ -x := by omega
    have h := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at h; exact h

private theorem int_sq_ge_one_of_ne_zero (x : Int) (hx : x ≠ 0) : 1 ≤ x * x := by
  by_cases hp : 1 ≤ x
  · exact Int.mul_le_mul hp hp (by omega) (by omega)
  · have hn : 1 ≤ -x := by omega
    have h := Int.mul_le_mul hn hn (by omega) (by omega)
    rw [Int.neg_mul_neg] at h; exact h

/-- **Theorem 5.1 (`potts3_mod3_window_norm_ge_two`, Integer Mod-3 Potts Window Barrier)**:
    For ALL integers `a, b, d : Int`, if `(a + b + d) % 3 ≠ 0`, then
      `(a - b)^2 + (a - d)^2 + (b - d)^2 ≥ 2`!
    (6-line pure integer proof via `x = a - b, y = a - d`: if `x = y = 0` then `a + b + d = 3*a`,
    otherwise at least two of `x, y, y - x` are nonzero and have squares `≥ 1`!) -/
theorem potts3_mod3_window_norm_ge_two (a b d : Int) (hmod : (a + b + d) % 3 ≠ 0) :
    2 ≤ (a - b) * (a - b) + (a - d) * (a - d) + (b - d) * (b - d) := by
  have h1 := int_sq_nonneg' (a - b)
  have h2 := int_sq_nonneg' (a - d)
  have h3 := int_sq_nonneg' (b - d)
  by_cases hab : a - b = 0
  · by_cases had : a - d = 0
    · exfalso
      have hsum : a + b + d = 3 * a := by omega
      rw [hsum] at hmod; omega
    · have hbd : b - d ≠ 0 := by omega
      have g2 := int_sq_ge_one_of_ne_zero (a - d) had
      have g3 := int_sq_ge_one_of_ne_zero (b - d) hbd
      omega
  · have g1 := int_sq_ge_one_of_ne_zero (a - b) hab
    by_cases had : a - d = 0
    · have hbd : b - d ≠ 0 := by omega
      have g3 := int_sq_ge_one_of_ne_zero (b - d) hbd
      omega
    · have g2 := int_sq_ge_one_of_ne_zero (a - d) had
      omega

private abbrev fin3_0 : Fin 3 := ⟨0, by decide⟩
private abbrev fin3_1 : Fin 3 := ⟨1, by decide⟩
private abbrev fin3_2 : Fin 3 := ⟨2, by decide⟩

private def ind3 (c x : Fin 3) : Int := if x = c then 1 else 0

private def padInd3 (c : Fin 3) (L m : Nat) (g : Nat → Fin 3) (u : Nat) : Int :=
  HJ42.ZeroSatKappaSym17.padSpin L m (fun i => ind3 c (g i)) u

private theorem potts_ind3_alg (a b d : Int) :
    (a - b) * (a - b) + (a - d) * (a - d) + (b - d) * (b - d) =
    3 * (a * a + b * b + d * d) - (a + b + d) * (a + b + d) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  have h1 : b * a = a * b := Int.mul_comm b a
  have h2 : d * a = a * d := Int.mul_comm d a
  have h3 : d * b = b * d := Int.mul_comm d b
  rw [h1, h2, h3]; omega

private theorem potts_ind3_sum_one (x : Fin 3) :
    ind3 fin3_0 x + ind3 fin3_1 x + ind3 fin3_2 x = 1 := by
  rcases x with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 => rfl
  | _ + 3 => omega

private theorem potts_ind3_dot (x y : Fin 3) :
    3 * (ind3 fin3_0 x * ind3 fin3_0 y + ind3 fin3_1 x * ind3 fin3_1 y + ind3 fin3_2 x * ind3 fin3_2 y) - 1 =
    pottsPair3 x y := by
  rcases x with ⟨vx, hvx⟩; rcases y with ⟨vy, hvy⟩
  match vx, vy with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl
  | _ + 3, _ => omega
  | _, _ + 3 => omega

private theorem sq_isum_decomp' (M : Nat) (a : Nat → Int) :
    isum M a * isum M a =
    isum M (fun j => a j * a j) +
    2 * isum M (fun k => if k = 0 then 0 else isum (M - k) (fun j => a j * a (j + k))) := by
  induction M with
  | zero => rfl
  | succ n ih =>
    have h_step : isum (n + 1) (fun k => if k = 0 then 0 else isum (n + 1 - k) (fun j => a j * a (j + k))) =
        isum n (fun k => if k = 0 then 0 else isum (n - k) (fun j => a j * a (j + k))) +
        isum n (fun j => a j * a n) := by
      have h_split : ∀ s ≤ n,
          isum (s + 1) (fun k => if k = 0 then 0 else isum (n + 1 - k) (fun j => a j * a (j + k))) =
          isum (s + 1) (fun k => if k = 0 then 0 else isum (n - k) (fun j => a j * a (j + k))) +
          isum s (fun t => a (n - 1 - t) * a n) := by
        intro s hs
        induction s with
        | zero => simp [isum]
        | succ r ihr =>
          have h1 := ihr (by omega)
          simp only [isum] at h1 ⊢
          have hsub : n + 1 - (r + 1) = (n - (r + 1)) + 1 := by omega
          have hidx : n - (r + 1) + (r + 1) = n := by omega
          have hidx2 : n - 1 - r = n - (r + 1) := by omega
          have hne0 : r + 1 ≠ 0 := by omega
          simp only [hne0, ↓reduceIte, hsub, isum, hidx, hidx2]; omega
      have hm := h_split n (Nat.le_refl n)
      rw [HJ42.ZeroSatKappaSym17.isum_rev n (fun j => a j * a n)] at hm
      simp only [isum] at hm
      have hz : (if n = 0 then (0 : Int) else isum (n - n) (fun j => a j * a (j + n))) = 0 := by
        by_cases hn : n = 0 <;> simp [hn, isum]
      rw [hz, Int.add_zero] at hm; exact hm
    rw [h_step, HJ42.ZeroSatKappaSym17.isum_mul_right n (a n) a]
    simp only [isum]
    have hexp : (isum n a + a n) * (isum n a + a n) =
        isum n a * isum n a + a n * a n + 2 * (isum n a * a n) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (a n) (isum n a)]; omega
    rw [hexp, ih]; omega

private theorem padSpin_window_corr' (L m j k : Nat) (x : Nat → Int) (hjk : j + k ≤ L) :
    isum (m + L + 1) (fun r =>
        HJ42.ZeroSatKappaSym17.padSpin L m x (r + j) *
        HJ42.ZeroSatKappaSym17.padSpin L m x (r + j + k)) =
    if k ≤ m then isum (m + 1 - k) (fun i => x i * x (i + k)) else 0 := by
  by_cases hkm : k ≤ m
  · simp only [hkm, ↓reduceIte]
    have hN : m + L + 1 = (L - j) + ((m + 1 - k) + (j + k)) := by omega
    rw [hN, HJ42.ZeroSatKappaSym17.isum_split, HJ42.ZeroSatKappaSym17.isum_split]
    have h1 : isum (L - j) (fun r =>
        HJ42.ZeroSatKappaSym17.padSpin L m x (r + j) *
        HJ42.ZeroSatKappaSym17.padSpin L m x (r + j + k)) = 0 := by
      apply HJ42.ZeroSatKappaSym17.isum_eq_zero; intro r hr
      unfold HJ42.ZeroSatKappaSym17.padSpin
      have hn : ¬ (L ≤ r + j) := by omega
      simp [hn]
    have h3 : isum (j + k) (fun t =>
        HJ42.ZeroSatKappaSym17.padSpin L m x ((L - j) + ((m + 1 - k) + t) + j) *
        HJ42.ZeroSatKappaSym17.padSpin L m x ((L - j) + ((m + 1 - k) + t) + j + k)) = 0 := by
      apply HJ42.ZeroSatKappaSym17.isum_eq_zero; intro t ht
      unfold HJ42.ZeroSatKappaSym17.padSpin
      have hlo : L ≤ (L - j) + ((m + 1 - k) + t) + j + k := by omega
      have hhi : ¬ ((L - j) + ((m + 1 - k) + t) + j + k ≤ L + m) := by omega
      simp [hlo, hhi]
    have h2 : isum (m + 1 - k) (fun i =>
        HJ42.ZeroSatKappaSym17.padSpin L m x (L - j + i + j) *
        HJ42.ZeroSatKappaSym17.padSpin L m x (L - j + i + j + k)) =
        isum (m + 1 - k) (fun i => x i * x (i + k)) := by
      apply HJ42.ZeroSatKappaSym17.isum_congr; intro i hi
      unfold HJ42.ZeroSatKappaSym17.padSpin
      have ha1 : L ≤ L - j + i + j := by omega
      have ha2 : L - j + i + j ≤ L + m := by omega
      have hb1 : L ≤ L - j + i + j + k := by omega
      have hb2 : L - j + i + j + k ≤ L + m := by omega
      have hc : L - j + i + j - L = i := by omega
      have hd : L - j + i + j + k - L = i + k := by omega
      simp [ha1, ha2, hb1, hb2, hc, hd]
    rw [h1, h2, h3]; omega
  · simp only [hkm, ↓reduceIte]
    apply HJ42.ZeroSatKappaSym17.isum_eq_zero; intro r hr
    unfold HJ42.ZeroSatKappaSym17.padSpin
    by_cases h1 : L ≤ r + j
    · by_cases h2 : r + j ≤ L + m
      · have h3 : L ≤ r + j + k := by omega
        have h4 : ¬ (r + j + k ≤ L + m) := by omega
        simp [h1, h2, h3, h4]
      · simp [h1, h2]
    · simp [h1]

private theorem window_sq_sum_1d (K L m : Nat) (q : List Int) (x : Nat → Int) (hLK : L ≤ K) :
    let S : Nat → Int := fun r => isum (L + 1) (fun j => qAt q j * HJ42.ZeroSatKappaSym17.padSpin L m x (r + j))
    isum (m + L + 1) (fun r => S r * S r) =
    qSq q L * isum (m + 1) (fun i => x i * x i) +
    2 * isum K (fun ki =>
      let k := ki + 1
      qAutoCorr q L k * (if k ≤ m then isum (m + 1 - k) (fun i => x i * x (i + k)) else 0)) := by
  intro S
  have hexp : isum (m + L + 1) (fun r => S r * S r) =
      isum (m + L + 1) (fun r =>
        isum (L + 1) (fun j => (qAt q j * HJ42.ZeroSatKappaSym17.padSpin L m x (r + j)) *
                               (qAt q j * HJ42.ZeroSatKappaSym17.padSpin L m x (r + j))) +
        2 * isum (L + 1) (fun k => if k = 0 then 0 else
          isum (L + 1 - k) (fun j =>
            (qAt q j * HJ42.ZeroSatKappaSym17.padSpin L m x (r + j)) *
            (qAt q (j + k) * HJ42.ZeroSatKappaSym17.padSpin L m x (r + (j + k)))))) := by
    apply HJ42.ZeroSatKappaSym17.isum_congr; intro r _
    exact sq_isum_decomp' (L + 1) (fun j => qAt q j * HJ42.ZeroSatKappaSym17.padSpin L m x (r + j))
  rw [hexp, HJ42.ZeroSatKappaSym17.isum_add, HJ42.ZeroSatKappaSym17.isum_mul_left]
  -- Diag term:
  have hdiag : isum (m + L + 1) (fun r =>
      isum (L + 1) (fun j => (qAt q j * HJ42.ZeroSatKappaSym17.padSpin L m x (r + j)) *
                             (qAt q j * HJ42.ZeroSatKappaSym17.padSpin L m x (r + j)))) =
      qSq q L * isum (m + 1) (fun i => x i * x i) := by
    rw [HJ42.ZeroSatKappaSym17.isum_comm]
    unfold qSq
    rw [← HJ42.ZeroSatKappaSym17.isum_mul_right]
    apply HJ42.ZeroSatKappaSym17.isum_congr; intro j hj
    have hrew : isum (m + L + 1) (fun r =>
        (qAt q j * HJ42.ZeroSatKappaSym17.padSpin L m x (r + j)) *
        (qAt q j * HJ42.ZeroSatKappaSym17.padSpin L m x (r + j))) =
        (qAt q j * qAt q j) * isum (m + L + 1) (fun r =>
          HJ42.ZeroSatKappaSym17.padSpin L m x (r + j) *
          HJ42.ZeroSatKappaSym17.padSpin L m x (r + j + 0)) := by
      rw [← HJ42.ZeroSatKappaSym17.isum_mul_left]
      apply HJ42.ZeroSatKappaSym17.isum_congr; intro r _
      simp only [Nat.add_zero]
      have hcomm : (qAt q j * HJ42.ZeroSatKappaSym17.padSpin L m x (r + j)) *
          (qAt q j * HJ42.ZeroSatKappaSym17.padSpin L m x (r + j)) =
          (qAt q j * qAt q j) * (HJ42.ZeroSatKappaSym17.padSpin L m x (r + j) *
          HJ42.ZeroSatKappaSym17.padSpin L m x (r + j)) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (HJ42.ZeroSatKappaSym17.padSpin L m x (r + j)),
            Int.mul_comm (HJ42.ZeroSatKappaSym17.padSpin L m x (r + j)) (qAt q j),
            Int.mul_assoc (qAt q j), ← Int.mul_assoc]
      exact hcomm
    rw [hrew, padSpin_window_corr' L m j 0 x (by omega)]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
  -- Off-diagonal term:
  have hoff : isum (m + L + 1) (fun r =>
      isum (L + 1) (fun k => if k = 0 then 0 else
        isum (L + 1 - k) (fun j =>
          (qAt q j * HJ42.ZeroSatKappaSym17.padSpin L m x (r + j)) *
          (qAt q (j + k) * HJ42.ZeroSatKappaSym17.padSpin L m x (r + (j + k)))))) =
      isum K (fun ki =>
        let k := ki + 1
        qAutoCorr q L k * (if k ≤ m then isum (m + 1 - k) (fun i => x i * x (i + k)) else 0)) := by
    rw [HJ42.ZeroSatKappaSym17.isum_comm, HJ42.ZeroSatKappaSym17.isum_peel_zero]
    have hz0 : isum (m + L + 1) (fun r => (if (0 : Nat) = 0 then (0 : Int) else
        isum (L + 1 - 0) (fun j =>
          (qAt q j * padSpin L m x (r + j)) *
          (qAt q (j + 0) * padSpin L m x (r + (j + 0)))))) = 0 := by
      simp [isum_zero]
    rw [hz0, Int.zero_add]
    have hKsplit : K = L + (K - L) := by omega
    rw [hKsplit, HJ42.ZeroSatKappaSym17.isum_split L (K - L)]
    have htail0 : isum (K - L) (fun t =>
        let k := L + t + 1
        qAutoCorr q L k * (if k ≤ m then isum (m + 1 - k) (fun i => x i * x (i + k)) else 0)) = 0 := by
      apply HJ42.ZeroSatKappaSym17.isum_eq_zero; intro t _
      unfold qAutoCorr
      have hgt : ¬ (L + t + 1 ≤ L) := by omega
      simp [hgt]
    rw [htail0, Int.add_zero]
    apply HJ42.ZeroSatKappaSym17.isum_congr; intro ki hki
    have hne : ki + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    rw [HJ42.ZeroSatKappaSym17.isum_comm]
    unfold qAutoCorr
    have hleL : ki + 1 ≤ L := by omega
    simp only [hleL, ↓reduceIte]
    rw [← HJ42.ZeroSatKappaSym17.isum_mul_right]
    apply HJ42.ZeroSatKappaSym17.isum_congr; intro j hj
    have hrew : isum (m + L + 1) (fun r =>
        (qAt q j * HJ42.ZeroSatKappaSym17.padSpin L m x (r + j)) *
        (qAt q (j + (ki + 1)) * HJ42.ZeroSatKappaSym17.padSpin L m x (r + (j + (ki + 1))))) =
        (qAt q j * qAt q (j + (ki + 1))) *
        isum (m + L + 1) (fun r =>
          HJ42.ZeroSatKappaSym17.padSpin L m x (r + j) *
          HJ42.ZeroSatKappaSym17.padSpin L m x (r + j + (ki + 1))) := by
      rw [← HJ42.ZeroSatKappaSym17.isum_mul_left]
      apply HJ42.ZeroSatKappaSym17.isum_congr; intro r _
      have hadd : r + (j + (ki + 1)) = r + j + (ki + 1) := by omega
      rw [hadd]
      rw [Int.mul_assoc, ← Int.mul_assoc (HJ42.ZeroSatKappaSym17.padSpin L m x (r + j)),
          Int.mul_comm (HJ42.ZeroSatKappaSym17.padSpin L m x (r + j)) (qAt q (j + (ki + 1))),
          Int.mul_assoc (qAt q (j + (ki + 1))), ← Int.mul_assoc]
    rw [hrew, padSpin_window_corr' L m j (ki + 1) x (by omega)]
  rw [hdiag, hoff]

/-- **Theorem 5.2 (`potts3_fejer_riesz_1d`, 1D Mod-3 Potts Fejér–Riesz Window Inequality)**:
    For ANY integer window `q : List Int` of degree `L ≤ K` with `(∑_{j=0}^L q_j) % 3 ≠ 0` and
    ANY 1D 3-coloring `g : Nat → Fin 3` on `{0..m}`:
      `(if L ≤ m then m + 1 - L else 0) ≤ qSq(q, L) * (m + 1) + ∑_{k=1}^K qAutoCorr(q, L, k) * ∑_{i=0}^{m-k} pottsPair3(g i, g(i+k))`! -/
theorem potts3_fejer_riesz_1d (K L m : Nat) (q : List Int) (g : Nat → Fin 3)
    (hLK : L ≤ K) (hmod : isum (L + 1) (qAt q) % 3 ≠ 0) :
    (if L ≤ m then ((m + 1 - L : Nat) : Int) else 0) ≤
    qSq q L * ((m + 1 : Nat) : Int) +
    isum K (fun ki =>
      let k := ki + 1
      qAutoCorr q L k * (if k ≤ m then isum (m + 1 - k) (fun i => pottsPair3 (g i) (g (i + k))) else 0)) := by
  let A0 : Nat → Int := fun r => isum (L + 1) (fun j => qAt q j * padInd3 fin3_0 L m g (r + j))
  let A1 : Nat → Int := fun r => isum (L + 1) (fun j => qAt q j * padInd3 fin3_1 L m g (r + j))
  let A2 : Nat → Int := fun r => isum (L + 1) (fun j => qAt q j * padInd3 fin3_2 L m g (r + j))
  let AT : Nat → Int := fun r => isum (L + 1) (fun j => qAt q j * HJ42.ZeroSatKappaSym17.padSpin L m (fun _ => 1) (r + j))
  let W : Nat → Int := fun r => (A0 r - A1 r) * (A0 r - A1 r) + (A0 r - A2 r) * (A0 r - A2 r) + (A1 r - A2 r) * (A1 r - A2 r)
  have hAT_eq : ∀ r, AT r = A0 r + A1 r + A2 r := by
    intro r
    dsimp [AT, A0, A1, A2, padInd3]
    rw [← HJ42.ZeroSatKappaSym17.isum_add, ← HJ42.ZeroSatKappaSym17.isum_add]
    apply HJ42.ZeroSatKappaSym17.isum_congr; intro j _
    unfold HJ42.ZeroSatKappaSym17.padSpin
    by_cases h1 : L ≤ r + j
    · by_cases h2 : r + j ≤ L + m
      · simp only [h1, h2, ↓reduceIte]
        rw [← Int.mul_add, ← Int.mul_add]
        have hs1 : ind3 fin3_0 (g (r + j - L)) + ind3 fin3_1 (g (r + j - L)) + ind3 fin3_2 (g (r + j - L)) = 1 :=
          potts_ind3_sum_one (g (r + j - L))
        change qAt q j * 1 = qAt q j * (ind3 fin3_0 (g (r + j - L)) + ind3 fin3_1 (g (r + j - L)) + ind3 fin3_2 (g (r + j - L)))
        rw [hs1]
      · simp only [h1, h2, ↓reduceIte]; omega
    · simp only [h1, ↓reduceIte]; omega
  have hW_nonneg : ∀ r, 0 ≤ W r := fun r => by
    dsimp [W]; have a := int_sq_nonneg' (A0 r - A1 r); have b := int_sq_nonneg' (A0 r - A2 r); have c := int_sq_nonneg' (A1 r - A2 r); omega
  -- Lower bound `∑ W r ≥ 2 * (if L ≤ m then m + 1 - L else 0)`:
  have hlow : 2 * (if L ≤ m then ((m + 1 - L : Nat) : Int) else 0) ≤ isum (m + L + 1) W := by
    by_cases hLm : L ≤ m
    · simp only [hLm, ↓reduceIte]
      have hdecomp : m + L + 1 = L + ((m + 1 - L) + L) := by omega
      rw [hdecomp, HJ42.ZeroSatKappaSym17.isum_split L, HJ42.ZeroSatKappaSym17.isum_split (m + 1 - L)]
      have h1 : 0 ≤ isum L W := HJ42.ZeroSatKappaSym17.isum_nonneg _ _ (fun r _ => hW_nonneg r)
      have h3 : 0 ≤ isum L (fun i => W (L + (m + 1 - L + i))) :=
        HJ42.ZeroSatKappaSym17.isum_nonneg _ _ (fun i _ => hW_nonneg _)
      have h2 : 2 * ((m + 1 - L : Nat) : Int) ≤ isum (m + 1 - L) (fun i => W (L + i)) := by
        have hc : 2 * ((m + 1 - L : Nat) : Int) = isum (m + 1 - L) (fun _ => 2) := by
          rw [HJ42.ZeroSatKappaSym17.isum_const, Int.mul_comm]
        rw [hc]
        apply HJ42.ZeroSatKappaSym17.isum_le; intro i hi
        have hsum_q : A0 (L + i) + A1 (L + i) + A2 (L + i) = isum (L + 1) (qAt q) := by
          rw [← hAT_eq (L + i)]
          dsimp [AT]
          apply HJ42.ZeroSatKappaSym17.isum_congr; intro j hj
          unfold HJ42.ZeroSatKappaSym17.padSpin
          have hb1 : L ≤ L + i + j := by omega
          have hb2 : L + i + j ≤ L + m := by omega
          simp [hb1, hb2]
        apply potts3_mod3_window_norm_ge_two
        rw [hsum_q]; exact hmod
      omega
    · simp only [hLm, ↓reduceIte, Int.mul_zero]
      exact HJ42.ZeroSatKappaSym17.isum_nonneg _ _ (fun r _ => hW_nonneg r)
  -- Exact identity `∑ W r = 2 * qSq * (m + 1) + 2 * ∑ Q_k ∑ pottsPair3`:
  have hW_eq : isum (m + L + 1) W =
      3 * (isum (m + L + 1) (fun r => A0 r * A0 r) +
           isum (m + L + 1) (fun r => A1 r * A1 r) +
           isum (m + L + 1) (fun r => A2 r * A2 r)) -
      isum (m + L + 1) (fun r => AT r * AT r) := by
    rw [← HJ42.ZeroSatKappaSym17.isum_add, ← HJ42.ZeroSatKappaSym17.isum_add,
        ← HJ42.ZeroSatKappaSym17.isum_mul_left, ← HJ42.ZeroSatKappaSym17.isum_sub]
    apply HJ42.ZeroSatKappaSym17.isum_congr; intro r _
    rw [hAT_eq r]; exact potts_ind3_alg (A0 r) (A1 r) (A2 r)
  have h0 := window_sq_sum_1d K L m q (fun i => ind3 fin3_0 (g i)) hLK
  have h1 := window_sq_sum_1d K L m q (fun i => ind3 fin3_1 (g i)) hLK
  have h2 := window_sq_sum_1d K L m q (fun i => ind3 fin3_2 (g i)) hLK
  have hT := window_sq_sum_1d K L m q (fun _ => 1) hLK
  dsimp only at h0 h1 h2 hT
  have hW_eval : isum (m + L + 1) W =
      2 * (qSq q L * ((m + 1 : Nat) : Int) +
        isum K (fun ki =>
          let k := ki + 1
          qAutoCorr q L k * (if k ≤ m then isum (m + 1 - k) (fun i => pottsPair3 (g i) (g (i + k))) else 0))) := by
    rw [hW_eq]
    dsimp only [A0, A1, A2, AT, padInd3]
    rw [h0, h1, h2, hT]
    have hdiag_comb :
        3 * (isum (m + 1) (fun i => ind3 fin3_0 (g i) * ind3 fin3_0 (g i)) +
             isum (m + 1) (fun i => ind3 fin3_1 (g i) * ind3 fin3_1 (g i)) +
             isum (m + 1) (fun i => ind3 fin3_2 (g i) * ind3 fin3_2 (g i))) -
        isum (m + 1) (fun _ => (1 : Int) * 1) = 2 * ((m + 1 : Nat) : Int) := by
      rw [← HJ42.ZeroSatKappaSym17.isum_add, ← HJ42.ZeroSatKappaSym17.isum_add,
          ← HJ42.ZeroSatKappaSym17.isum_mul_left, ← HJ42.ZeroSatKappaSym17.isum_sub]
      have hc : isum (m + 1) (fun i =>
          3 * (ind3 fin3_0 (g i) * ind3 fin3_0 (g i) +
               ind3 fin3_1 (g i) * ind3 fin3_1 (g i) +
               ind3 fin3_2 (g i) * ind3 fin3_2 (g i)) - 1 * 1) =
          isum (m + 1) (fun _ => 2) := by
        apply HJ42.ZeroSatKappaSym17.isum_congr; intro i _
        have hd := potts_ind3_dot (g i) (g i)
        have hp : pottsPair3 (g i) (g i) = 2 := by unfold pottsPair3; simp
        rw [hp] at hd; omega
      rw [hc, HJ42.ZeroSatKappaSym17.isum_const, Int.mul_comm]
    have hoff_comb :
        3 * (isum K (fun ki => qAutoCorr q L (ki + 1) * (if ki + 1 ≤ m then isum (m + 1 - (ki + 1)) (fun i => ind3 fin3_0 (g i) * ind3 fin3_0 (g (i + (ki + 1)))) else 0)) +
             isum K (fun ki => qAutoCorr q L (ki + 1) * (if ki + 1 ≤ m then isum (m + 1 - (ki + 1)) (fun i => ind3 fin3_1 (g i) * ind3 fin3_1 (g (i + (ki + 1)))) else 0)) +
             isum K (fun ki => qAutoCorr q L (ki + 1) * (if ki + 1 ≤ m then isum (m + 1 - (ki + 1)) (fun i => ind3 fin3_2 (g i) * ind3 fin3_2 (g (i + (ki + 1)))) else 0))) -
        isum K (fun ki => qAutoCorr q L (ki + 1) * (if ki + 1 ≤ m then isum (m + 1 - (ki + 1)) (fun _ => (1 : Int) * 1) else 0)) =
        isum K (fun ki => qAutoCorr q L (ki + 1) * (if ki + 1 ≤ m then isum (m + 1 - (ki + 1)) (fun i => pottsPair3 (g i) (g (i + (ki + 1)))) else 0)) := by
      rw [← HJ42.ZeroSatKappaSym17.isum_add, ← HJ42.ZeroSatKappaSym17.isum_add,
          ← HJ42.ZeroSatKappaSym17.isum_mul_left, ← HJ42.ZeroSatKappaSym17.isum_sub]
      apply HJ42.ZeroSatKappaSym17.isum_congr; intro ki _
      by_cases hkm : ki + 1 ≤ m
      · simp only [hkm, ↓reduceIte]
        have halg : ∀ (Q a b c d : Int),
            3 * (Q * a + Q * b + Q * c) - Q * d = Q * (3 * (a + b + c) - d) := by
          intro Q a b c d
          simp only [Int.mul_add, Int.mul_sub]
          have h1 : 3 * (Q * a) = Q * (3 * a) := by rw [← Int.mul_assoc, Int.mul_comm 3 Q, Int.mul_assoc]
          have h2 : 3 * (Q * b) = Q * (3 * b) := by rw [← Int.mul_assoc, Int.mul_comm 3 Q, Int.mul_assoc]
          have h3 : 3 * (Q * c) = Q * (3 * c) := by rw [← Int.mul_assoc, Int.mul_comm 3 Q, Int.mul_assoc]
          rw [h1, h2, h3]
        rw [halg]
        congr 1
        rw [← HJ42.ZeroSatKappaSym17.isum_add, ← HJ42.ZeroSatKappaSym17.isum_add,
            ← HJ42.ZeroSatKappaSym17.isum_mul_left, ← HJ42.ZeroSatKappaSym17.isum_sub]
        apply HJ42.ZeroSatKappaSym17.isum_congr; intro i _
        have hd := potts_ind3_dot (g i) (g (i + (ki + 1)))
        omega
      · simp [hkm]
    have hrearr : ∀ (Q d0 d1 d2 dT o0 o1 o2 oT : Int),
        3 * ((Q * d0 + 2 * o0) + (Q * d1 + 2 * o1) + (Q * d2 + 2 * o2)) - (Q * dT + 2 * oT) =
        Q * (3 * (d0 + d1 + d2) - dT) + 2 * (3 * (o0 + o1 + o2) - oT) := by
      intro Q d0 d1 d2 dT o0 o1 o2 oT
      simp only [Int.mul_add, Int.mul_sub]
      have h1 : 3 * (Q * d0) = Q * (3 * d0) := by rw [← Int.mul_assoc, Int.mul_comm 3 Q, Int.mul_assoc]
      have h2 : 3 * (Q * d1) = Q * (3 * d1) := by rw [← Int.mul_assoc, Int.mul_comm 3 Q, Int.mul_assoc]
      have h3 : 3 * (Q * d2) = Q * (3 * d2) := by rw [← Int.mul_assoc, Int.mul_comm 3 Q, Int.mul_assoc]
      rw [h1, h2, h3]; omega
    rw [hrearr, hdiag_comb, hoff_comb]
    have hpull : qSq q L * (2 * ((m + 1 : Nat) : Int)) = 2 * (qSq q L * ((m + 1 : Nat) : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (qSq q L) 2, Int.mul_assoc]
    rw [hpull, ← Int.mul_add]
  omega

-- 2D Simplex `T_N^(3)` Potts Rainbow Upper Bound:
abbrev SimplexPt3 := Nat × Nat × Nat

def ptSum3 (u : SimplexPt3) : Nat := u.1 + u.2.1 + u.2.2

def simplex3Corner (k : Nat) (b : SimplexPt3) : Line3 SimplexPt3 :=
  ((b.1 + k, b.2.1, b.2.2), (b.1, b.2.1 + k, b.2.2), (b.1, b.2.1, b.2.2 + k))

def Simplex3BracketCornerFree (K N : Nat) (c : SimplexPt3 → Fin 3) : Prop :=
  ∀ (k : Nat) (b : SimplexPt3), 1 ≤ k → k ≤ K → ptSum3 b + k = N →
    LineFree3 c (simplex3Corner k b)

/-- Twice the 2D triangular number: `tri2(n) = (n + 1) * (n + 2) = 2 * C(n + 2, 2)`. -/
def tri2 (n : Int) : Int := (n + 1) * (n + 2)

private theorem two_mul_isum_succ (N : Nat) :
    2 * isum (N + 1) (fun m => ((m + 1 : Nat) : Int)) = tri2 (N : Int) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    unfold tri2 at ih ⊢
    change 2 * (isum (k + 1) (fun m => ((m + 1 : Nat) : Int)) + ((k + 2 : Nat) : Int)) = _
    rw [Int.mul_add, ih]
    have hc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    have hc2 : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by omega
    rw [hc, hc2]
    simp only [Int.add_mul, Int.mul_add]; omega

def sumSimplex3 (M : Nat) (g : SimplexPt3 → Int) : Int :=
  isum (M + 1) (fun a => isum (M - a + 1) (fun b => g (a, b, M - a - b)))

private theorem sumSimplex3_congr (M : Nat) (g₁ g₂ : SimplexPt3 → Int)
    (h : ∀ u, ptSum3 u = M → g₁ u = g₂ u) :
    sumSimplex3 M g₁ = sumSimplex3 M g₂ := by
  unfold sumSimplex3
  apply HJ42.ZeroSatKappaSym17.isum_congr; intro a ha
  apply HJ42.ZeroSatKappaSym17.isum_congr; intro b hb
  exact h (a, b, M - a - b) (by unfold ptSum3; dsimp only; omega)

private theorem sumSimplex3_add (M : Nat) (g₁ g₂ : SimplexPt3 → Int) :
    sumSimplex3 M (fun u => g₁ u + g₂ u) = sumSimplex3 M g₁ + sumSimplex3 M g₂ := by
  unfold sumSimplex3
  rw [← HJ42.ZeroSatKappaSym17.isum_add]
  apply HJ42.ZeroSatKappaSym17.isum_congr; intro a _
  rw [HJ42.ZeroSatKappaSym17.isum_add]

private theorem sumSimplex3_mul_left (M : Nat) (c : Int) (g : SimplexPt3 → Int) :
    sumSimplex3 M (fun u => c * g u) = c * sumSimplex3 M g := by
  unfold sumSimplex3
  rw [← HJ42.ZeroSatKappaSym17.isum_mul_left]
  apply HJ42.ZeroSatKappaSym17.isum_congr; intro a _
  rw [HJ42.ZeroSatKappaSym17.isum_mul_left]

private def swap3_01 (u : SimplexPt3) : SimplexPt3 := (u.2.1, u.1, u.2.2)
private def swap3_12 (u : SimplexPt3) : SimplexPt3 := (u.1, u.2.2, u.2.1)

private theorem sumSimplex3_swap12 (M : Nat) (g : SimplexPt3 → Int) :
    sumSimplex3 M (fun u => g (swap3_12 u)) = sumSimplex3 M g := by
  unfold sumSimplex3 swap3_12
  apply HJ42.ZeroSatKappaSym17.isum_congr; intro a ha
  rw [← HJ42.ZeroSatKappaSym17.isum_rev (M - a + 1) (fun b => g (a, b, M - a - b))]
  apply HJ42.ZeroSatKappaSym17.isum_congr; intro b hb
  have e1 : M - a + 1 - 1 - b = M - a - b := by omega
  have e2 : M - a - (M - a - b) = b := by omega
  rw [e1, e2]

private theorem sumSimplex3_swap01 (M : Nat) (g : SimplexPt3 → Int) :
    sumSimplex3 M (fun u => g (swap3_01 u)) = sumSimplex3 M g := by
  unfold sumSimplex3 swap3_01
  have h1 := HJ42.ZeroSatKappaSym17.isum_diag_to_triangle M (fun r a b => g (b, a, M - r))
  have h2 := HJ42.ZeroSatKappaSym17.isum_diag_to_triangle M (fun r a b => g (a, b, M - r))
  have hdiag : isum (M + 1) (fun r => isum (r + 1) (fun t => g (t, r - t, M - r))) =
      isum (M + 1) (fun r => isum (r + 1) (fun t => g (r - t, t, M - r))) := by
    apply HJ42.ZeroSatKappaSym17.isum_congr; intro r _
    rw [← HJ42.ZeroSatKappaSym17.isum_rev (r + 1) (fun t => g (r - t, t, M - r))]
    apply HJ42.ZeroSatKappaSym17.isum_congr; intro t ht
    have e1 : r + 1 - 1 - t = r - t := by omega
    have e2 : r - (r - t) = t := by omega
    rw [e1, e2]
  rw [hdiag] at h1
  have hl : isum (M + 1) (fun a => isum (M - a + 1) (fun b => g (b, a, M - a - b))) =
      isum (M + 1) (fun a => isum (M - a + 1) (fun b => g (b, a, M - (a + b)))) := by
    apply HJ42.ZeroSatKappaSym17.isum_congr; intro a _
    apply HJ42.ZeroSatKappaSym17.isum_congr; intro b _
    have e : M - a - b = M - (a + b) := by omega
    rw [e]
  have hr : isum (M + 1) (fun a => isum (M - a + 1) (fun b => g (a, b, M - a - b))) =
      isum (M + 1) (fun a => isum (M - a + 1) (fun b => g (a, b, M - (a + b)))) := by
    apply HJ42.ZeroSatKappaSym17.isum_congr; intro a _
    apply HJ42.ZeroSatKappaSym17.isum_congr; intro b _
    have e : M - a - b = M - (a + b) := by omega
    rw [e]
  rw [hl, hr, ← h1, h2]

/-- Total count of rainbow `(1, 1, 1)` scale-`k` corners on `T_N^(3)`. -/
def rainbowCount3 (c : SimplexPt3 → Fin 3) (N k : Nat) : Int :=
  sumSimplex3 (N - k) (fun b => (rainbowInd3 c (simplex3Corner k b) : Int))

private def chainPt3 (dir : Fin 3) (N m t : Nat) : SimplexPt3 :=
  match dir.val with
  | 0 => (m - t, t, N - m)
  | 1 => (m - t, N - m, t)
  | _ => (N - m, m - t, t)

private def dir3PottsCorr (dir : Fin 3) (c : SimplexPt3 → Fin 3) (N k : Nat) : Int :=
  isum (N + 1) (fun m =>
    if k ≤ m then isum (m + 1 - k) (fun t => pottsPair3 (c (chainPt3 dir N m t)) (c (chainPt3 dir N m (t + k))))
    else 0)

private theorem dir01_potts_eq (c : SimplexPt3 → Fin 3) (N k : Nat) (hkN : k ≤ N) :
    dir3PottsCorr fin3_0 c N k =
    sumSimplex3 (N - k) (fun b => pottsPair3 (c (b.1 + k, b.2.1, b.2.2)) (c (b.1, b.2.1 + k, b.2.2))) := by
  unfold dir3PottsCorr
  have hN : N + 1 = k + (N - k + 1) := by omega
  rw [hN, HJ42.ZeroSatKappaSym17.isum_split k (N - k + 1)]
  have hhead : isum k (fun m => if k ≤ m then
      isum (m + 1 - k) (fun t => pottsPair3 (c (chainPt3 fin3_0 N m t)) (c (chainPt3 fin3_0 N m (t + k))))
      else 0) = 0 := by
    apply HJ42.ZeroSatKappaSym17.isum_eq_zero; intro m hm
    have hn : ¬ (k ≤ m) := by omega
    simp [hn]
  rw [hhead, Int.zero_add]
  let M := N - k
  have htail : isum (M + 1) (fun r =>
      if k ≤ k + r then isum (k + r + 1 - k) (fun t =>
        pottsPair3 (c (chainPt3 fin3_0 N (k + r) t)) (c (chainPt3 fin3_0 N (k + r) (t + k))))
      else 0) =
      isum (M + 1) (fun r => isum (r + 1) (fun t =>
        pottsPair3 (c ((r - t) + k, t, M - r)) (c (r - t, t + k, M - r)))) := by
    apply HJ42.ZeroSatKappaSym17.isum_congr; intro r hr
    have hkr : k ≤ k + r := by omega
    have hsub : k + r + 1 - k = r + 1 := by omega
    simp only [hkr, ↓reduceIte, hsub]
    apply HJ42.ZeroSatKappaSym17.isum_congr; intro t ht
    unfold chainPt3; dsimp only
    have e1 : k + r - t = (r - t) + k := by omega
    have e2 : k + r - (t + k) = r - t := by omega
    have e3 : N - (k + r) = M - r := by omega
    rw [e1, e2, e3]; rfl
  rw [htail, HJ42.ZeroSatKappaSym17.isum_diag_to_triangle M
      (fun r a b => pottsPair3 (c (a + k, b, M - r)) (c (a, b + k, M - r)))]
  unfold sumSimplex3
  apply HJ42.ZeroSatKappaSym17.isum_congr; intro a _
  apply HJ42.ZeroSatKappaSym17.isum_congr; intro b _
  have e : M - (a + b) = M - a - b := by omega
  rw [e]

private theorem total3Dir_potts_eq_neg_three_rainbow (K N k : Nat) (c : SimplexPt3 → Fin 3)
    (hcf : Simplex3BracketCornerFree K N c) (hk1 : 1 ≤ k) (hkK : k ≤ K) (hkN : k ≤ N) :
    dir3PottsCorr fin3_0 c N k + dir3PottsCorr fin3_1 c N k + dir3PottsCorr fin3_2 c N k =
    -3 * rainbowCount3 c N k := by
  have d0 := dir01_potts_eq c N k hkN
  have d1 : dir3PottsCorr fin3_1 c N k =
      sumSimplex3 (N - k) (fun b => pottsPair3 (c (b.1 + k, b.2.1, b.2.2)) (c (b.1, b.2.1, b.2.2 + k))) := by
    have h := dir01_potts_eq (fun u => c (swap3_12 u)) N k hkN
    have hl : dir3PottsCorr fin3_0 (fun u => c (swap3_12 u)) N k = dir3PottsCorr fin3_1 c N k := rfl
    rw [hl] at h; rw [h, ← sumSimplex3_swap12 (N - k)]; rfl
  have d2 : dir3PottsCorr fin3_2 c N k =
      sumSimplex3 (N - k) (fun b => pottsPair3 (c (b.1, b.2.1 + k, b.2.2)) (c (b.1, b.2.1, b.2.2 + k))) := by
    have h := dir01_potts_eq (fun u => c (swap3_01 (swap3_12 u))) N k hkN
    have hl : dir3PottsCorr fin3_0 (fun u => c (swap3_01 (swap3_12 u))) N k = dir3PottsCorr fin3_2 c N k := rfl
    rw [hl] at h; rw [h, ← sumSimplex3_swap12 (N - k), ← sumSimplex3_swap01 (N - k)]; rfl
  rw [d0, d1, d2, ← sumSimplex3_add, ← sumSimplex3_add]
  unfold rainbowCount3
  rw [← sumSimplex3_mul_left]
  apply sumSimplex3_congr; intro b hb
  have hlf : LineFree3 c (simplex3Corner k b) := hcf k b hk1 hkK (by omega)
  exact (HJ42.GeneralAndAnalogues.hj33_potts_rainbow_duality_and_f3_obstruction c (simplex3Corner k b)).1 hlf

/-- **Theorem 5.3 (`potts3_simplex_rainbow_upper_bound`, Master 2D `T_N^(3)` Potts Fejér–Riesz SOS Bound)**:
    For EVERY `L ≤ K`, `L ≤ N`, EVERY integer window `q : List Int` with `(∑_{j=0}^L q_j) % 3 ≠ 0`,
    and EVERY `[1..K]`-corner-free 3-coloring `c : SimplexPt3 → Fin 3` on `T_N^(3)`:
      `tri2(N - L) + 2 * ∑_{k=1}^K qAutoCorr(q, L, k) * rainbowCount3(c, N, k) ≤ qSq(q, L) * tri2(N)`
    (equivalently `C(N - L + 2, 2) + ∑_{k=1}^K Q_k R_k(c) ≤ Q_0 * C(N + 2, 2)` with ZERO slack!). -/
theorem potts3_simplex_rainbow_upper_bound (K L N : Nat) (q : List Int) (c : SimplexPt3 → Fin 3)
    (hLK : L ≤ K) (hLN : L ≤ N) (hmod : isum (L + 1) (qAt q) % 3 ≠ 0)
    (hcf : Simplex3BracketCornerFree K N c) :
    tri2 ((N - L : Nat) : Int) +
    2 * isum K (fun ki => qAutoCorr q L (ki + 1) * rainbowCount3 c N (ki + 1)) ≤
    qSq q L * tri2 (N : Int) := by
  have hdir : ∀ dir : Fin 3,
      isum (N + 1) (fun m => if L ≤ m then ((m + 1 - L : Nat) : Int) else 0) ≤
      qSq q L * isum (N + 1) (fun m => ((m + 1 : Nat) : Int)) +
      isum K (fun ki => qAutoCorr q L (ki + 1) * dir3PottsCorr dir c N (ki + 1)) := by
    intro dir
    have hsum : isum (N + 1) (fun m => if L ≤ m then ((m + 1 - L : Nat) : Int) else 0) ≤
        isum (N + 1) (fun m =>
          qSq q L * ((m + 1 : Nat) : Int) +
          isum K (fun ki => qAutoCorr q L (ki + 1) *
            (if ki + 1 ≤ m then isum (m + 1 - (ki + 1)) (fun i =>
              pottsPair3 (c (chainPt3 dir N m i)) (c (chainPt3 dir N m (i + (ki + 1))))) else 0))) :=
      HJ42.ZeroSatKappaSym17.isum_le (N + 1) _ _ (fun m _ =>
        potts3_fejer_riesz_1d K L m q (fun i => c (chainPt3 dir N m i)) hLK hmod)
    rw [HJ42.ZeroSatKappaSym17.isum_add, HJ42.ZeroSatKappaSym17.isum_mul_left,
        HJ42.ZeroSatKappaSym17.isum_comm] at hsum
    have hpull : isum K (fun ki => isum (N + 1) (fun m => qAutoCorr q L (ki + 1) *
        (if ki + 1 ≤ m then isum (m + 1 - (ki + 1)) (fun i =>
          pottsPair3 (c (chainPt3 dir N m i)) (c (chainPt3 dir N m (i + (ki + 1))))) else 0))) =
        isum K (fun ki => qAutoCorr q L (ki + 1) * dir3PottsCorr dir c N (ki + 1)) := by
      apply HJ42.ZeroSatKappaSym17.isum_congr; intro ki _
      rw [HJ42.ZeroSatKappaSym17.isum_mul_left]; rfl
    rw [hpull] at hsum; exact hsum
  have h0 := hdir fin3_0
  have h1 := hdir fin3_1
  have h2 := hdir fin3_2
  -- Combine all 3 directions:
  have hlhs_sum : 2 * isum (N + 1) (fun m => if L ≤ m then ((m + 1 - L : Nat) : Int) else 0) =
      tri2 ((N - L : Nat) : Int) := by
    have hN : N + 1 = L + (N - L + 1) := by omega
    rw [hN, HJ42.ZeroSatKappaSym17.isum_split L (N - L + 1)]
    have hz : isum L (fun m => if L ≤ m then ((m + 1 - L : Nat) : Int) else 0) = 0 := by
      apply HJ42.ZeroSatKappaSym17.isum_eq_zero; intro m hm
      have hn : ¬ (L ≤ m) := by omega
      simp [hn]
    rw [hz, Int.zero_add]
    have ht : isum (N - L + 1) (fun r => if L ≤ L + r then ((L + r + 1 - L : Nat) : Int) else 0) =
        isum (N - L + 1) (fun r => ((r + 1 : Nat) : Int)) := by
      apply HJ42.ZeroSatKappaSym17.isum_congr; intro r _
      have h1 : L ≤ L + r := by omega
      have h2 : L + r + 1 - L = r + 1 := by omega
      simp [h1, h2]
    rw [ht, two_mul_isum_succ (N - L)]
  have hcorr_comb :
      isum K (fun ki => qAutoCorr q L (ki + 1) * dir3PottsCorr fin3_0 c N (ki + 1)) +
      isum K (fun ki => qAutoCorr q L (ki + 1) * dir3PottsCorr fin3_1 c N (ki + 1)) +
      isum K (fun ki => qAutoCorr q L (ki + 1) * dir3PottsCorr fin3_2 c N (ki + 1)) =
      -3 * isum K (fun ki => qAutoCorr q L (ki + 1) * rainbowCount3 c N (ki + 1)) := by
    rw [← HJ42.ZeroSatKappaSym17.isum_add, ← HJ42.ZeroSatKappaSym17.isum_add,
        ← HJ42.ZeroSatKappaSym17.isum_mul_left]
    apply HJ42.ZeroSatKappaSym17.isum_congr; intro ki hki
    rw [← Int.mul_add, ← Int.mul_add]
    by_cases hkL : ki + 1 ≤ L
    · rw [total3Dir_potts_eq_neg_three_rainbow K N (ki + 1) c hcf (by omega) (by omega) (by omega)]
      rw [← Int.mul_assoc, Int.mul_comm (qAutoCorr q L (ki + 1)) (-3), Int.mul_assoc]
    · unfold qAutoCorr; simp [hkL]
  have hsum3 : 3 * isum (N + 1) (fun m => if L ≤ m then ((m + 1 - L : Nat) : Int) else 0) ≤
      3 * (qSq q L * isum (N + 1) (fun m => ((m + 1 : Nat) : Int))) +
      (-3 * isum K (fun ki => qAutoCorr q L (ki + 1) * rainbowCount3 c N (ki + 1))) := by
    rw [← hcorr_comb]; omega
  have hdiv3 : isum (N + 1) (fun m => if L ≤ m then ((m + 1 - L : Nat) : Int) else 0) +
      isum K (fun ki => qAutoCorr q L (ki + 1) * rainbowCount3 c N (ki + 1)) ≤
      qSq q L * isum (N + 1) (fun m => ((m + 1 : Nat) : Int)) := by omega
  have hmul2 : 2 * isum (N + 1) (fun m => if L ≤ m then ((m + 1 - L : Nat) : Int) else 0) +
      2 * isum K (fun ki => qAutoCorr q L (ki + 1) * rainbowCount3 c N (ki + 1)) ≤
      qSq q L * (2 * isum (N + 1) (fun m => ((m + 1 : Nat) : Int))) := by
    have hp : qSq q L * (2 * isum (N + 1) (fun m => ((m + 1 : Nat) : Int))) =
        2 * (qSq q L * isum (N + 1) (fun m => ((m + 1 : Nat) : Int))) := by
      rw [← Int.mul_assoc, Int.mul_comm (qSq q L) 2, Int.mul_assoc]
    rw [hp]; omega
  rw [hlhs_sum, two_mul_isum_succ N] at hmul2
  exact hmul2

/-- Periodic Mod-5 3-coloring `(0, 0, 1, 1, 2)` on `T_N^(3)` (`r = (u_0 + 2 * u_1) % 5`). -/
def cMod5_1d (r : Nat) : Fin 3 :=
  match r % 5 with
  | 0 | 1 => fin3_0
  | 2 | 3 => fin3_1
  | _ => fin3_2

def cMod5 (u : SimplexPt3) : Fin 3 := cMod5_1d (u.1 + 2 * u.2.1)

def pottsWindow5At (d x : Nat) : Int :=
  let a0 := isum 5 (fun j => ind3 fin3_0 (cMod5_1d (x + j * d)))
  let a1 := isum 5 (fun j => ind3 fin3_1 (cMod5_1d (x + j * d)))
  let a2 := isum 5 (fun j => ind3 fin3_2 (cMod5_1d (x + j * d)))
  (a0 - a1) * (a0 - a1) + (a0 - a2) * (a0 - a2) + (a1 - a2) * (a1 - a2)

private theorem cMod5_1d_mod5 (n : Nat) : cMod5_1d (n % 5) = cMod5_1d n := by
  unfold cMod5_1d; simp

private theorem checkMod5LineFree :
    (List.range 5).all (fun r =>
      (List.range 4).all (fun i =>
        let k := i + 1
        let x0 := cMod5_1d (r + k)
        let x1 := cMod5_1d (r + 2 * k)
        let x2 := cMod5_1d r
        decide (¬ (x0 = x1 ∧ x1 = x2)))) = true := by decide

private theorem checkMod5Window2 :
    (List.range 5).all (fun r =>
      (List.range 4).all (fun i =>
        decide (pottsWindow5At (i + 1) r = 2))) = true := by decide

/-- **Theorem 5.4 (`mod5_potts3_saturates_window_zero_slack`, Zero-Slack Mod-5 Saturation)**:
    The Mod-5 linear 3-coloring `cMod5(u) = (0, 0, 1, 1, 2)[(u_0 + 2*u_1) % 5]` on `T_N^(3)`:
    1. Is `[1..4]`-corner-free on `T_N^(3)` for ALL `N : Nat`;
    2. Achieves exact zero interior SOS slack `pottsWindow5At d x = 2` on every 5-step window of
       every nonzero mod-5 stride `d ∈ 1..4` and every start `x : Nat`;
    3. Has periodic rainbow corner counts `[1, 3, 3, 1]` across `k = 1, 2, 3, 4` per 5-period,
       satisfying the exact saturation identity `5 + (4 * 1 + 3 * 3 + 2 * 3 + 1 * 1) = 5 * 5`! -/
theorem mod5_potts3_saturates_window_zero_slack :
    (∀ N : Nat, Simplex3BracketCornerFree 4 N cMod5) ∧
    (∀ (d x : Nat), 1 ≤ d → d ≤ 4 → pottsWindow5At d x = 2) ∧
    (isum 5 (fun r => (rainbowInd3 cMod5_1d (r + 1, r + 2, r) : Int)) = 1 ∧
     isum 5 (fun r => (rainbowInd3 cMod5_1d (r + 2, r + 4, r) : Int)) = 3 ∧
     isum 5 (fun r => (rainbowInd3 cMod5_1d (r + 3, r + 6, r) : Int)) = 3 ∧
     isum 5 (fun r => (rainbowInd3 cMod5_1d (r + 4, r + 8, r) : Int)) = 1 ∧
     (5 : Int) + (4 * 1 + 3 * 3 + 2 * 3 + 1 * 1) = 5 * 5) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N k b hk1 hk4 _
    let r := (b.1 + 2 * b.2.1) % 5
    have hr : r < 5 := Nat.mod_lt _ (by decide)
    have h1 := List.all_eq_true.mp checkMod5LineFree r (List.mem_range.mpr hr)
    have h2 := List.all_eq_true.mp h1 (k - 1) (List.mem_range.mpr (by omega))
    have hkeq : k - 1 + 1 = k := by omega
    dsimp only at h2; rw [hkeq] at h2
    have hlf := of_decide_eq_true h2
    have e0 : cMod5 (simplex3Corner k b).1 = cMod5_1d (r + k) := by
      unfold cMod5 simplex3Corner cMod5_1d; dsimp only [r]
      have hm : (b.1 + k + 2 * b.2.1) % 5 = ((b.1 + 2 * b.2.1) % 5 + k) % 5 := by omega
      rw [hm]
    have e1 : cMod5 (simplex3Corner k b).2.1 = cMod5_1d (r + 2 * k) := by
      unfold cMod5 simplex3Corner cMod5_1d; dsimp only [r]
      have hm : (b.1 + 2 * (b.2.1 + k)) % 5 = ((b.1 + 2 * b.2.1) % 5 + 2 * k) % 5 := by omega
      rw [hm]
    have e2 : cMod5 (simplex3Corner k b).2.2 = cMod5_1d r := by
      unfold cMod5 simplex3Corner; dsimp only [r]; exact (cMod5_1d_mod5 _).symm
    unfold HJ42.GeneralAndAnalogues.LineFree3
    rw [e0, e1, e2]; exact hlf
  · intro d x hd1 hd4
    have hper : pottsWindow5At d x = pottsWindow5At d (x % 5) := by
      unfold pottsWindow5At
      have hc : ∀ c : Fin 3,
          isum 5 (fun j => ind3 c (cMod5_1d (x + j * d))) =
          isum 5 (fun j => ind3 c (cMod5_1d (x % 5 + j * d))) := by
        intro c
        apply HJ42.ZeroSatKappaSym17.isum_congr; intro j _
        unfold cMod5_1d
        have hm : (x + j * d) % 5 = (x % 5 + j * d) % 5 := by omega
        rw [hm]
      rw [hc fin3_0, hc fin3_1, hc fin3_2]
    rw [hper]
    have hx5 : x % 5 < 5 := Nat.mod_lt _ (by decide)
    have h1 := List.all_eq_true.mp checkMod5Window2 (x % 5) (List.mem_range.mpr hx5)
    have h2 := List.all_eq_true.mp h1 (d - 1) (List.mem_range.mpr (by omega))
    have hdeq : d - 1 + 1 = d := by omega
    rw [hdeq] at h2
    exact of_decide_eq_true h2
  · exact ⟨by decide, by decide, by decide, by decide, by decide⟩

end HJ42.DeepForcingFronts
