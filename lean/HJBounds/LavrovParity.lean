import HJBounds.Basic

/-!
# HJBounds.LavrovParity

Complete kernel-checked formal proof of Lavrov's 15-line Parity Lemma on `[4]^4`
for ALL 24 alphabet permutations `π ∈ S_4`:
  1. Every point `p ∈ [4]^4` lies on an EVEN number of the 15 anchored lines `ℓ^{π, S}`
     (specifically degree 4 at the anchor `π`, degree 2 at all other 28 covered points, 0 outside).
  2. For EVERY `π ∈ S_4` and EVERY 2-colouring `c : [4]^4 → Bool`, not all 15 lines can be odd
     (at most 14 of 15 are odd).
-/

namespace HJBounds

/-- A point in `[4]^4`, represented as a 4-tuple of `Fin 4`. -/
abbrev Pt4 := Fin 4 × Fin 4 × Fin 4 × Fin 4

/-- An anchor `π = (p0, p1, p2, p3)` is a permutation of `{0, 1, 2, 3}` (all 4 letters distinct). -/
def isPerm4 (π : Pt4) : Bool :=
  let (a, b, c, d) := π
  a != b && a != c && a != d && b != c && b != d && c != d

/-- Canonical identity anchor `π₀ = (0, 1, 2, 3)`. -/
def idPerm4 : Pt4 := (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩)

/-- Apply a letter permutation `σ : Fin 4 → Fin 4` coordinatewise to a point of `[4]^4`. -/
def mapPt4 (σ : Fin 4 → Fin 4) (p : Pt4) : Pt4 :=
  (σ p.1, σ p.2.1, σ p.2.2.1, σ p.2.2.2)

/-- Forward letter map `0 ↦ a, 1 ↦ b, 2 ↦ c, 3 ↦ d` for anchor `π = (a, b, c, d)`. -/
def permFn (π : Pt4) : Fin 4 → Fin 4
  | ⟨0, _⟩ => π.1
  | ⟨1, _⟩ => π.2.1
  | ⟨2, _⟩ => π.2.2.1
  | ⟨3, _⟩ => π.2.2.2

/-- Inverse letter map for `π = (a, b, c, d) ∈ S_4`. -/
def permInv (π : Pt4) (x : Fin 4) : Fin 4 :=
  if x == π.1 then ⟨0, by decide⟩
  else if x == π.2.1 then ⟨1, by decide⟩
  else if x == π.2.2.1 then ⟨2, by decide⟩
  else ⟨3, by decide⟩

/-- Universal quantifier over `Fin 4` (zero list allocation, depth 4). -/
def allFin4 (f : Fin 4 → Bool) : Bool :=
  f ⟨0, by decide⟩ && f ⟨1, by decide⟩ && f ⟨2, by decide⟩ && f ⟨3, by decide⟩

theorem allFin4_spec (f : Fin 4 → Bool) (h : allFin4 f = true) (x : Fin 4) : f x = true := by
  unfold allFin4 at h
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => simp_all
  | 1, _ => simp_all
  | 2, _ => simp_all
  | 3, _ => simp_all

/-- Universal quantifier over all 256 points of `[4]^4` (depth 4, instant in kernel). -/
def allPt4B (f : Pt4 → Bool) : Bool :=
  allFin4 fun a => allFin4 fun b => allFin4 fun c => allFin4 fun d => f (a, b, c, d)

theorem allPt4B_spec (f : Pt4 → Bool) (h : allPt4B f = true) (p : Pt4) : f p = true := by
  rcases p with ⟨a, b, c, d⟩
  exact allFin4_spec _ (allFin4_spec _ (allFin4_spec _ (allFin4_spec _ h a) b) c) d

/-- Sum over `Fin 4`. -/
def sumFin4 (f : Fin 4 → Nat) : Nat :=
  f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩

/-- Sum over all 256 points of `[4]^4` (depth 4, zero `List` unfolding). -/
def sumPt4 (f : Pt4 → Nat) : Nat :=
  sumFin4 fun a => sumFin4 fun b => sumFin4 fun c => sumFin4 fun d => f (a, b, c, d)

/-- All 15 non-empty masks `S ∈ {1, ..., 15}` representing subsets of `{0, 1, 2, 3}`. -/
def allMasks15 : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

/-- Evaluate the `S`-th Lavrov line anchored at `π` at parameter `x : Fin 4`. -/
def lavrovLinePt (π : Pt4) (mask : Nat) (x : Fin 4) : Pt4 :=
  let (a, b, c, d) := π
  ( if (mask &&& 1) != 0 then x else a,
    if (mask &&& 2) != 0 then x else b,
    if (mask &&& 4) != 0 then x else c,
    if (mask &&& 8) != 0 then x else d )

/-- Incidence indicator: `1` if `p` lies on the line `(π, mask)` (at some `x ∈ Fin 4`), else `0`. -/
def onLavrovLine (π : Pt4) (mask : Nat) (p : Pt4) : Nat :=
  sumFin4 fun x => if lavrovLinePt π mask x == p then 1 else 0

/-- Degree of point `p ∈ [4]^4` across all 15 lines anchored at `π`. -/
def lavrovDegree (π p : Pt4) : Nat :=
  (allMasks15.map (fun mask => onLavrovLine π mask p)).sum

/-- Exact cardinality of `S_4`: 24 permutations. -/
theorem card_perm4 : sumPt4 (fun π => if isPerm4 π then 1 else 0) = 24 := by decide

/-! ### `S_4` Equivariance of the 15-Line Incidence Structure -/

private theorem permFn_left_inv_bool :
    allPt4B (fun π => !isPerm4 π || allFin4 (fun x => permInv π (permFn π x) == x)) = true := by
  decide

private theorem permFn_right_inv_bool :
    allPt4B (fun π => !isPerm4 π || allFin4 (fun x => permFn π (permInv π x) == x)) = true := by
  decide

private theorem permFn_left_inv (π : Pt4) (hπ : isPerm4 π = true) (x : Fin 4) :
    permInv π (permFn π x) = x := by
  have h1 := allPt4B_spec _ permFn_left_inv_bool π
  simp only [hπ, Bool.not_true, Bool.false_or] at h1
  simpa using allFin4_spec _ h1 x

private theorem permFn_right_inv (π : Pt4) (hπ : isPerm4 π = true) (x : Fin 4) :
    permFn π (permInv π x) = x := by
  have h1 := allPt4B_spec _ permFn_right_inv_bool π
  simp only [hπ, Bool.not_true, Bool.false_or] at h1
  simpa using allFin4_spec _ h1 x

private theorem permFn_inj (π : Pt4) (hπ : isPerm4 π = true) {x y : Fin 4}
    (h : permFn π x = permFn π y) : x = y := by
  have := congrArg (permInv π) h
  rwa [permFn_left_inv π hπ, permFn_left_inv π hπ] at this

private theorem mapPt4_permFn_inj (π : Pt4) (hπ : isPerm4 π = true) {p q : Pt4}
    (h : mapPt4 (permFn π) p = mapPt4 (permFn π) q) : p = q := by
  rcases p with ⟨a1, b1, c1, d1⟩
  rcases q with ⟨a2, b2, c2, d2⟩
  simp only [mapPt4, Prod.mk.injEq] at h
  exact Prod.ext (permFn_inj π hπ h.1)
    (Prod.ext (permFn_inj π hπ h.2.1)
      (Prod.ext (permFn_inj π hπ h.2.2.1) (permFn_inj π hπ h.2.2.2)))

private theorem mapPt4_right_inv (π : Pt4) (hπ : isPerm4 π = true) (p : Pt4) :
    mapPt4 (permFn π) (mapPt4 (permInv π) p) = p := by
  rcases p with ⟨a, b, c, d⟩
  simp only [mapPt4, permFn_right_inv π hπ]

private theorem lavrovLinePt_equiv (π : Pt4) (mask : Nat) (y : Fin 4) :
    lavrovLinePt π mask (permFn π y) = mapPt4 (permFn π) (lavrovLinePt idPerm4 mask y) := by
  rcases π with ⟨a, b, c, d⟩
  unfold lavrovLinePt mapPt4 idPerm4
  cases (mask &&& 1 != 0) <;> cases (mask &&& 2 != 0) <;>
    cases (mask &&& 4 != 0) <;> cases (mask &&& 8 != 0) <;> rfl

private theorem sumFin4_perm_eq (π : Pt4) (hπ : isPerm4 π = true) (f : Fin 4 → Nat) :
    sumFin4 (fun y => f (permFn π y)) = sumFin4 f := by
  unfold sumFin4
  rcases π with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;>
  rcases hb' with rfl | rfl | rfl | rfl <;>
  rcases hc' with rfl | rfl | rfl | rfl <;>
  rcases hd' with rfl | rfl | rfl | rfl
  all_goals first | (simp [isPerm4] at hπ; done) | (dsimp only [permFn] <;> omega)

private theorem onLavrovLine_equiv (π : Pt4) (hπ : isPerm4 π = true) (mask : Nat) (p : Pt4) :
    onLavrovLine π mask p = onLavrovLine idPerm4 mask (mapPt4 (permInv π) p) := by
  unfold onLavrovLine
  rw [← sumFin4_perm_eq π hπ (fun x => if lavrovLinePt π mask x == p then 1 else 0)]
  congr 1
  funext y
  rw [lavrovLinePt_equiv π mask y]
  have hiff : (mapPt4 (permFn π) (lavrovLinePt idPerm4 mask y) == p) =
      (lavrovLinePt idPerm4 mask y == mapPt4 (permInv π) p) := by
    by_cases h : lavrovLinePt idPerm4 mask y = mapPt4 (permInv π) p
    · rw [h, mapPt4_right_inv π hπ p]; simp
    · have hne : mapPt4 (permFn π) (lavrovLinePt idPerm4 mask y) ≠ p := fun heq => by
        apply h
        apply mapPt4_permFn_inj π hπ
        rwa [mapPt4_right_inv π hπ p]
      rw [beq_false_of_ne h, beq_false_of_ne hne]
  simp only [hiff]

private theorem lavrovDegree_equiv (π : Pt4) (hπ : isPerm4 π = true) (p : Pt4) :
    lavrovDegree π p = lavrovDegree idPerm4 (mapPt4 (permInv π) p) := by
  unfold lavrovDegree
  apply congrArg List.sum
  exact List.map_congr_left (fun mask _ => onLavrovLine_equiv π hπ mask p)

/-! ### Base Verification at `π₀ = (0, 1, 2, 3)` (256 points, instant in kernel) -/

/-- Every line `(π₀, mask)` is injective on `x ∈ Fin 4`, so `onLavrovLine π₀ mask p ≤ 1`. -/
theorem lavrovLine_id_injective :
    allMasks15.all (fun mask =>
      allPt4B (fun p => decide (onLavrovLine idPerm4 mask p ≤ 1))) = true := by
  decide

/-- Core parity structure at `π₀ = (0, 1, 2, 3)`: degree is 4 at `π₀`, and 0 or 2 everywhere else. -/
theorem lavrov_id_degrees_even_bool :
    allPt4B (fun p =>
      let deg := lavrovDegree idPerm4 p
      if p == idPerm4 then deg == 4 else (deg == 0 || deg == 2)) = true := by
  decide

/-- Exact count of covered points for `π₀`: 29 distinct points (1 of deg 4 + 28 of deg 2). -/
theorem lavrov_id_covered_points_29 :
    sumPt4 (fun p => if 0 < lavrovDegree idPerm4 p then 1 else 0) = 29 := by
  decide

/-- Pointwise consequence for ALL 24 permutations `π ∈ S_4` and ALL `p ∈ [4]^4`:
    `lavrovDegree π p` is ALWAYS EVEN! -/
theorem lavrovDegree_even (π : Pt4) (hπ : isPerm4 π = true) (p : Pt4) :
    lavrovDegree π p % 2 = 0 := by
  rw [lavrovDegree_equiv π hπ p]
  generalize mapPt4 (permInv π) p = q
  have h2 := allPt4B_spec _ lavrov_id_degrees_even_bool q
  by_cases heq : q = idPerm4
  · subst heq
    simp at h2
    omega
  · have hbeq : (q == idPerm4) = false := beq_false_of_ne heq
    simp only [hbeq, Bool.false_eq_true, ite_false, Bool.or_eq_true, beq_iff_eq] at h2
    rcases h2 with h0 | h2' <;> omega

/-! ### Double Counting and the 14/15 Odd-Line Ceiling for ALL `π ∈ S_4` -/

/-- Number of `true`-coloured points along line `(π, mask)` under colouring `c : Pt4 → Bool`. -/
def lineTrueCount (c : Pt4 → Bool) (π : Pt4) (mask : Nat) : Nat :=
  sumFin4 fun x => if c (lavrovLinePt π mask x) then 1 else 0

private theorem sumFin4_add (f g : Fin 4 → Nat) :
    sumFin4 (fun x => f x + g x) = sumFin4 f + sumFin4 g := by
  unfold sumFin4; dsimp only; omega

private theorem sumPt4_add (f g : Pt4 → Nat) :
    sumPt4 (fun p => f p + g p) = sumPt4 f + sumPt4 g := by
  unfold sumPt4
  simp only [sumFin4_add]

private theorem sumFin4_ite_const (b : Bool) (g : Fin 4 → Nat) :
    sumFin4 (fun x => if b then g x else 0) = if b then sumFin4 g else 0 := by
  cases b <;> simp [sumFin4]

private theorem sumFin4_delta (a : Fin 4) (f : Fin 4 → Nat) :
    sumFin4 (fun x => if a == x then f x else 0) = f a := by
  unfold sumFin4
  rcases a with ⟨v, hv⟩
  match v, hv with
  | 0, _ => simp
  | 1, _ => simp
  | 2, _ => simp
  | 3, _ => simp

private theorem sumPt4_delta (q : Pt4) (f : Pt4 → Nat) :
    sumPt4 (fun p => if q == p then f p else 0) = f q := by
  rcases q with ⟨qa, qb, qc, qd⟩
  unfold sumPt4
  have hsplit : ∀ (a b c d : Fin 4),
      (if ((qa, qb, qc, qd) : Pt4) == (a, b, c, d) then f (a, b, c, d) else 0) =
      (if qa == a then (if qb == b then (if qc == c then (if qd == d then f (a, b, c, d) else 0) else 0) else 0) else 0) := by
    intro a b c d
    by_cases h1 : qa = a <;> by_cases h2 : qb = b <;> by_cases h3 : qc = c <;> by_cases h4 : qd = d
    all_goals simp_all
  simp only [hsplit, sumFin4_ite_const, sumFin4_delta]

private theorem lineTrueCount_eq_sumPt4 (c : Pt4 → Bool) (π : Pt4) (mask : Nat) :
    lineTrueCount c π mask =
      sumPt4 (fun p => onLavrovLine π mask p * (if c p then 1 else 0)) := by
  unfold lineTrueCount onLavrovLine
  have hmul : ∀ p : Pt4,
      (sumFin4 fun x => if lavrovLinePt π mask x == p then 1 else 0) * (if c p then 1 else 0) =
      sumFin4 fun x => if lavrovLinePt π mask x == p then (if c p then 1 else 0) else 0 := by
    intro p
    unfold sumFin4
    cases c p <;> simp <;> omega
  simp only [hmul]
  have hswap : ∀ (g : Fin 4 → Pt4 → Nat),
      sumPt4 (fun p => sumFin4 (fun x => g x p)) = sumFin4 (fun x => sumPt4 (fun p => g x p)) := by
    intro g
    unfold sumFin4
    simp only [sumPt4_add]
  rw [hswap]
  congr 1
  funext x
  exact (sumPt4_delta (lavrovLinePt π mask x) (fun p => if c p then 1 else 0)).symm

private theorem sumList_sumPt4 (ms : List Nat) (g : Nat → Pt4 → Nat) :
    (ms.map (fun m => sumPt4 (g m))).sum = sumPt4 (fun p => (ms.map (fun m => g m p)).sum) := by
  induction ms with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    unfold sumPt4 sumFin4
    simp
  | cons m mt ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (sumPt4_add (g m) (fun p => (mt.map (fun x => g x p)).sum)).symm

private theorem sum_map_mul_right {α : Type} (ms : List α) (f : α → Nat) (k : Nat) :
    (ms.map (fun m => f m * k)).sum = (ms.map f).sum * k := by
  induction ms with
  | nil => simp
  | cons m mt ih => simp [Nat.add_mul, ih]

private theorem sumFin4_even (f : Fin 4 → Nat) (h : ∀ x, f x % 2 = 0) :
    sumFin4 f % 2 = 0 := by
  unfold sumFin4
  have h0 := h ⟨0, by decide⟩
  have h1 := h ⟨1, by decide⟩
  have h2 := h ⟨2, by decide⟩
  have h3 := h ⟨3, by decide⟩
  omega

private theorem sumPt4_even (f : Pt4 → Nat) (h : ∀ p, f p % 2 = 0) :
    sumPt4 f % 2 = 0 := by
  unfold sumPt4
  apply sumFin4_even; intro a
  apply sumFin4_even; intro b
  apply sumFin4_even; intro c
  apply sumFin4_even; intro d
  exact h (a, b, c, d)

/-- Exact double-counting identity: total `true`-incidences over the 15 lines equals
    `∑_{p ∈ [4]^4} lavrovDegree π p * 1_{c(p) = true}`, which is EVEN! -/
theorem lavrov_total_true_even (c : Pt4 → Bool) (π : Pt4) (hπ : isPerm4 π = true) :
    (allMasks15.map (lineTrueCount c π)).sum % 2 = 0 := by
  have h1 : (allMasks15.map (lineTrueCount c π)).sum =
      (allMasks15.map (fun mask =>
        sumPt4 (fun p => onLavrovLine π mask p * (if c p then 1 else 0)))).sum := by
    apply congrArg List.sum
    exact List.map_congr_left (fun mask _ => lineTrueCount_eq_sumPt4 c π mask)
  rw [h1, sumList_sumPt4]
  have h3 : (fun p => (allMasks15.map (fun mask => onLavrovLine π mask p * (if c p then 1 else 0))).sum) =
      (fun p => lavrovDegree π p * (if c p then 1 else 0)) := by
    funext p
    exact sum_map_mul_right allMasks15 (fun mask => onLavrovLine π mask p) _
  rw [h3]
  apply sumPt4_even
  intro p
  have hdeg := lavrovDegree_even π hπ p
  cases c p <;> simp <;> omega

/-- **Lavrov's 15-Line Parity Theorem (for ALL 24 permutations `π ∈ S_4`):**
    No 2-colouring `c : [4]^4 → Bool` can make all 15 lines `ℓ^{π, S}` odd! -/
theorem lavrov_not_all_15_odd (c : Pt4 → Bool) (π : Pt4) (hπ : isPerm4 π = true) :
    ¬ (∀ mask ∈ allMasks15, lineTrueCount c π mask % 2 = 1) := by
  intro hall
  have heven := lavrov_total_true_even c π hπ
  have hodd : (allMasks15.map (lineTrueCount c π)).sum % 2 = 1 := by
    have hsum_mod : ∀ (ms : List Nat),
        (∀ m ∈ ms, lineTrueCount c π m % 2 = 1) →
        (ms.map (lineTrueCount c π)).sum % 2 = ms.length % 2 := by
      intro ms hms
      induction ms with
      | nil => simp
      | cons m mt ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hm := hms m (by simp)
        have hmt := ih (fun x hx => hms x (by simp [hx]))
        omega
    rw [hsum_mod allMasks15 hall]
    decide
  omega

/-- **Corollary (14/15 Odd-Line Ceiling):**
    For EVERY `π ∈ S_4` and EVERY 2-colouring `c : [4]^4 → Bool`, at most 14 of the 15 lines are odd. -/
theorem lavrov_at_most_14_odd (c : Pt4 → Bool) (π : Pt4) (hπ : isPerm4 π = true) :
    allMasks15.countP (fun mask => decide (lineTrueCount c π mask % 2 = 1)) ≤ 14 := by
  have hlen : allMasks15.length = 15 := by decide
  have hle : allMasks15.countP (fun mask => decide (lineTrueCount c π mask % 2 = 1)) ≤ 15 := by
    rw [← hlen]
    exact List.countP_le_length
  exact Classical.byContradiction fun hgt => by
    have heq : allMasks15.countP (fun mask => decide (lineTrueCount c π mask % 2 = 1)) = 15 := by omega
    rw [← hlen, List.countP_eq_length] at heq
    apply lavrov_not_all_15_odd c π hπ
    intro mask hmem
    have h := heq mask hmem
    simpa using h

end HJBounds
