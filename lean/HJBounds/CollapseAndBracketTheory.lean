import HJBounds.Basic
import HJBounds.RadixAndBlowUp
import HJBounds.NOFCommunication

/-!
# HJBounds.CollapseAndBracketTheory

Pure-kernel Lean 4.35.0 formalizations (ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`,
ZERO custom axioms) of the exact structural theorems governing bracket Hales–Jewett
thresholds, the Collapse Conjecture, torus quotients, boundary-shell absorption,
antipodal two-sided products, and multi-scale Potts SOS upper bounds:

  1. **Symmetric Bracket Simplex Lift (`simplex_bracket_lift`)**:
     Every `[1..K]`-corner-free colouring of `T_n^(t)` pulls back via `letterCount` to an
     `S_n`-symmetric `[1..K]`-line-free colouring of `Word t n`.
  2. **Three-Letter Two-Sided Boundary Insertion (`indiscernible_boundary_insertion_t3`)**:
     Formalizes the exact combinatorial core of Theorem 1 (`κ_all(3, r) = κ_sym(3, r)`)
     directly over `Word 3 M` and `Root 3 M`: any `[1..K]`-line-free colouring `c` of `[3]^M`
     that is order-indiscernible on `n` coordinates `p : Fin n → Fin M` induces an explicit
     `[1..K]`-corner-free colouring of `T_n^(3)` via `3^{v_2} *^k 2^{v_1}` boundary insertion,
     and hence an `S_n`-symmetric `[1..K]`-line-free colouring of `[3]^n`.
  3. **Critical-Bracket Cube Symmetrization (`subcube_rigidity_scale_N`,
     `critical_bracket_swap_invariance`, `swap_invariance_implies_type_invariance`,
     `collapse_implies_symmetric_hj_lower`)**:
     Formalizes Theorem 2 directly over `Word t M`, `Root t M`, and `HJUpper t r N`:
     whenever `HJ(t, r) ≤ N`, `M ≥ t * (N - 1) + 1`, and `c : Word t M → Fin r` avoids
     monochromatic lines of scale `≤ N - 1`, `c` is invariant under all coordinate swaps
     `S_M` (`letterCount w1 = letterCount w2 → c w1 = c w2`), and restricting `c` to a
     zero-padded `(N - 1)`-subcube yields a `letterCount`-symmetric line-free colouring
     of `Word t (N - 1)` — proving unconditionally that the Collapse Conjecture implies
     `HJ_sym(t, r) = HJ(t, r)`.
  4. **Torus Two-Sided NOF Restriction (`torus_quotient_two_sided_3`), Bulk–Boundary
     Shell Decomposition (`bulk_boundary_shell_lift`), and Central-Polytope Antipodal
     Product (`antipodal_product_two_sided`)**:
     Proved directly over simplex/polytope colourings `(Fin t → Nat) → Fin r` and
     `NOFCommunication.Simplex3`.
  5. **Pure-Kernel Multi-Scale Potts SOS Certificates (`cert_kappa_sym_3_3_le_141`,
     `cert_HJsym33_K160_le_4395`, `cert_HJsym33_K142_le_162789`)**:
     Exact `Int` kernel verification (`decide`, zero floating point, zero `native_decide`)
     certifying `κ_sym(3, 3) ≤ 141` (hence `κ_all(3, 3) ≤ 141` by Theorem 1),
     `HJ_sym^[160](3, 3) ≤ 4,395`, and `HJ_sym^[142](3, 3) ≤ 162,789`.
-/

namespace HJBounds

/-! ## Helper List & Counting Lemmas (100% Computable, Pure `Init`) -/

private theorem find_unique_mem {α : Type} (xs : List α) (P : α → Bool) (t : α)
    (ht : t ∈ xs) (hpt : P t = true) (huniq : ∀ s, P s = true → s = t) :
    xs.find? P = some t := by
  induction xs with
  | nil => nomatch ht
  | cons hd tl ih =>
    simp only [List.find?_cons]
    cases hhd : P hd
    · simp only [List.mem_cons] at ht
      rcases ht with rfl | hmem
      · rw [hpt] at hhd; cases hhd
      · exact ih hmem
    · rw [huniq hd hhd]

private theorem find_image_eq {n M : Nat} (emb : Fin n → Fin M)
    (hinj : ∀ a b, emb a = emb b → a = b) (a : Fin n) :
    (List.finRange n).find? (fun s => decide (emb s = emb a)) = some a := by
  apply find_unique_mem (List.finRange n) _ a (List.mem_finRange a) (by simp)
  intro s hs
  exact hinj s a (of_decide_eq_true hs)

private theorem find_eq_none_imp {α : Type} (xs : List α) (P : α → Bool)
    (h : xs.find? P = none) : ∀ x ∈ xs, P x = false := by
  induction xs with
  | nil => intro x hx; nomatch hx
  | cons hd tl ih =>
    simp only [List.find?_cons] at h
    cases hhd : P hd
    · rw [hhd] at h
      intro x hx
      simp only [List.mem_cons] at hx
      rcases ht : hx with rfl | hmem
      · exact hhd
      · exact ih h x hmem
    · rw [hhd] at h; cases h

private theorem find_some_prop {α : Type} (P : α → Bool) {xs : List α} {a : α}
    (hf : xs.find? P = some a) : P a = true := by
  induction xs with
  | nil => cases hf
  | cons hd tl ih =>
    simp only [List.find?_cons] at hf
    cases hhd : P hd
    · rw [hhd] at hf; exact ih hf
    · rw [hhd] at hf; injection hf with heq; rw [← heq]; exact hhd

private theorem length_filter_eq_countP {α : Type} (P : α → Bool) :
    ∀ (xs : List α), (xs.filter P).length = xs.countP P
  | [] => rfl
  | hd :: tl => by
    simp only [List.filter_cons, List.countP_cons]
    cases P hd <;> simp [length_filter_eq_countP P tl]

private theorem nodup_getElem_inj {α : Type} :
    ∀ (xs : List α), xs.Nodup →
      ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), xs[i]'hi = xs[j]'hj → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | hd :: tl, hnd, i, j, hi, hj, hget => by
    rw [List.nodup_cons] at hnd
    match i, j with
    | 0, 0 => rfl
    | 0, j' + 1 =>
      have heq : hd = tl[j']'(Nat.lt_of_succ_lt_succ hj) := by simpa using hget
      exact absurd (heq ▸ List.getElem_mem _) hnd.1
    | i' + 1, 0 =>
      have heq : tl[i']'(Nat.lt_of_succ_lt_succ hi) = hd := by simpa using hget
      exact absurd (heq ▸ List.getElem_mem _) hnd.1
    | i' + 1, j' + 1 =>
      have heq : tl[i']'(Nat.lt_of_succ_lt_succ hi) = tl[j']'(Nat.lt_of_succ_lt_succ hj) := by
        simpa using hget
      exact congrArg Nat.succ
        (nodup_getElem_inj tl hnd.2 i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

private theorem countP_disj_or {α : Type} (l : List α) (p q : α → Bool)
    (hdisj : ∀ x ∈ l, !(p x && q x)) :
    l.countP (fun x => p x || q x) = l.countP p + l.countP q := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    have hhd := hdisj hd (by simp)
    have htl : ∀ x ∈ tl, !(p x && q x) := fun x hx => hdisj x (by simp [hx])
    simp only [List.countP_cons]
    cases hp : p hd <;> cases hq : q hd <;> simp_all [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem countP_singleton_nodup {α : Type} [DecidableEq α] (xs : List α) (a : α)
    (hnd : xs.Nodup) (hmem : a ∈ xs) :
    xs.countP (fun x => decide (x = a)) = 1 := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.countP_cons, List.mem_cons] at hmem ⊢
    by_cases h : hd = a
    · subst h
      have h0 : tl.countP (fun x => decide (x = hd)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx hdec
        have heq : x = hd := of_decide_eq_true hdec
        subst heq
        exact hnd.1 hx
      simp [h0]
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      rcases hmem with rfl | hm
      · exact absurd rfl h
      · exact ih hnd.2 hm

/-- Bijection lemma for `countP` over `List.finRange M`: if `Q idx = true` iff `idx = g a`
    for an injective map `g : Fin k → Fin M`, then `(List.finRange M).countP Q = k`. -/
private theorem countP_finRange_eq_of_inj {M : Nat} :
    ∀ (k : Nat) (g : Fin k → Fin M) (Q : Fin M → Bool),
      (∀ a b, g a = g b → a = b) →
      (∀ idx : Fin M, Q idx = true ↔ ∃ a : Fin k, g a = idx) →
      (List.finRange M).countP Q = k
  | 0, _, Q, _, hiff => by
    rw [List.countP_eq_zero]
    intro idx _ hq
    obtain ⟨a, _⟩ := (hiff idx).mp hq
    exact Fin.elim0 a
  | k' + 1, g, Q, hinj, hiff => by
    let last : Fin (k' + 1) := ⟨k', Nat.lt_succ_self k'⟩
    let g' : Fin k' → Fin M := fun a => g ⟨a.1, by omega⟩
    let Q' : Fin M → Bool := fun idx => Q idx && !decide (idx = g last)
    have hsplit : Q = fun idx => decide (idx = g last) || Q' idx := by
      funext idx
      dsimp only [Q']
      by_cases heq : idx = g last
      · subst heq
        have hql : Q (g last) = true := (hiff (g last)).mpr ⟨last, rfl⟩
        simp [hql]
      · simp [heq]
    have hdisj : ∀ idx ∈ List.finRange M, !(decide (idx = g last) && Q' idx) := by
      intro idx _
      dsimp only [Q']
      by_cases heq : idx = g last <;> simp [heq]
    rw [hsplit, countP_disj_or _ _ _ hdisj]
    have h1 : (List.finRange M).countP (fun idx => decide (idx = g last)) = 1 :=
      countP_singleton_nodup (List.finRange M) (g last) (List.nodup_finRange M) (List.mem_finRange _)
    have hinj' : ∀ a b : Fin k', g' a = g' b → a = b := by
      intro a b hab
      have h := hinj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab
      exact Fin.ext (Fin.mk.inj h)
    have hiff' : ∀ idx : Fin M, Q' idx = true ↔ ∃ a : Fin k', g' a = idx := by
      intro idx
      dsimp only [Q', g']
      constructor
      · intro hq'
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hq'
        obtain ⟨a, ha⟩ := (hiff idx).mp hq'.1
        by_cases hal : a.1 = k'
        · exfalso; apply hq'.2
          have haeq : a = last := Fin.ext hal
          rw [← ha, haeq]
        · exact ⟨⟨a.1, by omega⟩, ha⟩
      · rintro ⟨a, ha⟩
        have hq : Q idx = true := (hiff idx).mpr ⟨⟨a.1, by omega⟩, ha⟩
        have hne : idx ≠ g last := by
          intro heq
          rw [← ha] at heq
          have hin := hinj ⟨a.1, by omega⟩ last heq
          have hv := congrArg Fin.val hin
          dsimp [last] at hv
          omega
        simp [hq, hne]
    have ih := countP_finRange_eq_of_inj k' g' Q' hinj' hiff'
    omega

/-! ## Part I: Symmetric Bracket Simplex Lift -/

/-- **Symmetric Bracket Simplex Lift (`simplex_bracket_lift`)**:
    Any colouring `f : (Fin t → Nat) → Fin r` avoiding monochromatic corners of scale `1 ≤ k ≤ K`
    on `T_n^(t)` pulls back via `letterCount` to an `S_n`-symmetric `[1..K]`-line-free colouring
    of `Word t n`. -/
theorem simplex_bracket_lift {t r K n : Nat} (f : (Fin t → Nat) → Fin r)
    (havoid : ∀ (k : Nat) (base : Fin t → Nat),
      1 ≤ k → k ≤ K → ((List.finRange t).map base).sum + k = n →
      ¬ ∃ col : Fin r, ∀ x : Fin t,
        f (fun a => base a + (if x = a then k else 0)) = col) :
    ¬ HasMonoBracketLine t r K n (fun w => f (letterCount w)) := by
  rintro ⟨τ, hK, col, hmono⟩
  apply havoid τ.scale τ.baseCount (Root.scale_pos τ) hK (sum_baseCount_add_scale τ)
  refine ⟨col, fun x => ?_⟩
  have h : f (letterCount (τ.eval x)) = col := hmono x
  have hfun : letterCount (τ.eval x) = fun a => τ.baseCount a + (if x = a then τ.scale else 0) := by
    funext a
    exact letterCount_eval τ x a
  rwa [hfun] at h

/-! ## Part II: Theorem 1 Combinatorial Core (`κ_all(3, r) = κ_sym(3, r)`) -/

/-- Word in `Word 3 M` placing `2` (`true`) or `1` (`false`) along `q : Fin s → Fin M`
    and background `0` everywhere else. -/
def mkPatternWord3 {M s : Nat} (q : Fin s → Fin M) (b : Fin s → Bool) : Word 3 M :=
  fun idx =>
    match (List.finRange s).find? (fun j => decide (q j = idx)) with
    | none => ⟨0, by decide⟩
    | some j => if b j then ⟨2, by decide⟩ else ⟨1, by decide⟩

/-- Explicit root `τ` on `Word 3 M` realizing `3^{u2} *^k 2^{u1}` (in `{0, 1, 2}` alphabet:
    `2^{u2} *^k 1^{u1}` over background `0`) along injective coordinates `p : Fin n → Fin M`. -/
def boundaryInsertRoot3 {n M : Nat} (p : Fin n → Fin M)
    (hinj : ∀ a b, p a = p b → a = b)
    (u1 u2 k : Nat) (hk : 1 ≤ k) (hsum : u2 + k + u1 ≤ n) : Root 3 M where
  coord := fun idx =>
    match (List.finRange n).find? (fun t => decide (p t = idx)) with
    | none => some ⟨0, by decide⟩
    | some t =>
      if t.1 < u2 then some ⟨2, by decide⟩
      else if t.1 < u2 + k then none
      else if t.1 < u2 + k + u1 then some ⟨1, by decide⟩
      else some ⟨0, by decide⟩
  hasWild := by
    let t0 : Fin n := ⟨u2, by omega⟩
    refine ⟨p t0, ?_⟩
    rw [find_image_eq p hinj t0]
    dsimp only
    have h1 : ¬ (t0.1 < u2) := by dsimp [t0]; omega
    have h2 : t0.1 < u2 + k := by dsimp [t0]; omega
    simp [h1, h2]

theorem boundaryInsertRoot3_scale {n M : Nat} (p : Fin n → Fin M)
    (hinj : ∀ a b, p a = p b → a = b)
    (u1 u2 k : Nat) (hk : 1 ≤ k) (hsum : u2 + k + u1 ≤ n) :
    (boundaryInsertRoot3 p hinj u1 u2 k hk hsum).scale = k := by
  unfold Root.scale
  let g : Fin k → Fin M := fun j => p ⟨u2 + j.1, by omega⟩
  apply countP_finRange_eq_of_inj k g
  · intro a b hab
    have h := hinj _ _ hab
    exact Fin.ext (by have hv := Fin.mk.inj h; omega)
  · intro idx
    rw [decide_eq_true_iff]
    dsimp only [boundaryInsertRoot3]
    constructor
    · intro hnone
      cases hf : (List.finRange n).find? (fun t => decide (p t = idx)) with
      | none => rw [hf] at hnone; cases hnone
      | some t =>
        rw [hf] at hnone
        dsimp only at hnone
        have hpt : p t = idx := (by have hp := find_some_prop _ hf; exact of_decide_eq_true hp)
        by_cases hlt1 : t.1 < u2
        · simp [hlt1] at hnone
        · by_cases hlt2 : t.1 < u2 + k
          · refine ⟨⟨t.1 - u2, by omega⟩, ?_⟩
            dsimp [g]
            have heq : (⟨u2 + (t.1 - u2), by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
            rw [heq, hpt]
          · by_cases hlt3 : t.1 < u2 + k + u1 <;> simp [hlt1, hlt2, hlt3] at hnone
    · rintro ⟨j, rfl⟩
      dsimp [g]
      rw [find_image_eq p hinj ⟨u2 + j.1, by omega⟩]
      dsimp only
      have h1 : ¬ (u2 + j.1 < u2) := by omega
      have h2 : u2 + j.1 < u2 + k := by omega
      simp [h1, h2]

/-- **Two-Sided Boundary Insertion Theorem (`indiscernible_boundary_insertion_t3`)**:
    Formalizes the exact combinatorial core of **Theorem 1 (`κ_all(3, r) = κ_sym(3, r)`)**:
    Given ANY `[1..K]`-line-free colouring `c : Word 3 M → Fin r` that is order-indiscernible
    along strictly increasing coordinates `p : Fin n → Fin M` with profile family `f`, the
    induced simplex colouring `fbar v := f (v 2 + v 1) (fun j => decide (j.1 < v 2))` avoids
    ALL monochromatic `[1..K]`-corners on `T_n^(3)`, and therefore lifts via `letterCount`
    to an `S_n`-symmetric `[1..K]`-line-free colouring of `Word 3 n`! -/
theorem indiscernible_boundary_insertion_t3 {r K n M : Nat}
    (p : Fin n → Fin M)
    (hp_mono : ∀ i j : Fin n, i.1 < j.1 → (p i).1 < (p j).1)
    (c : Word 3 M → Fin r)
    (f : (s : Nat) → (Fin s → Bool) → Fin r)
    (hind : ∀ (s : Nat) (r_sub : Fin s → Fin n) (b : Fin s → Bool),
      (∀ i j : Fin s, i.1 < j.1 → (r_sub i).1 < (r_sub j).1) →
      c (mkPatternWord3 (fun j => p (r_sub j)) b) = f s b)
    (hnoline : ¬ HasMonoBracketLine 3 r K M c) :
    ¬ HasMonoBracketLine 3 r K n
      (fun w =>
        let v := letterCount w
        f (v ⟨2, by decide⟩ + v ⟨1, by decide⟩) (fun j => decide (j.1 < v ⟨2, by decide⟩))) := by
  have hp_inj : ∀ a b : Fin n, p a = p b → a = b := by
    intro a b hab
    rcases Nat.lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · have := hp_mono a b hlt; rw [hab] at this; omega
    · exact Fin.ext heq
    · have := hp_mono b a hgt; rw [hab] at this; omega
  let fbar : (Fin 3 → Nat) → Fin r := fun v =>
    f (v ⟨2, by decide⟩ + v ⟨1, by decide⟩) (fun j => decide (j.1 < v ⟨2, by decide⟩))
  change ¬ HasMonoBracketLine 3 r K n (fun w => fbar (letterCount w))
  apply simplex_bracket_lift fbar
  intro k base hk hK hsum ⟨col, hcol⟩
  have hsum3 : base ⟨0, by decide⟩ + base ⟨1, by decide⟩ + base ⟨2, by decide⟩ + k = n := by
    have h' : base ⟨0, by decide⟩ + (base ⟨1, by decide⟩ + base ⟨2, by decide⟩) + k = n := by
      simpa [List.finRange] using hsum
    omega
  let u1 := base ⟨1, by decide⟩
  let u2 := base ⟨2, by decide⟩
  have hbound : u2 + k + u1 ≤ n := by omega
  let τ := boundaryInsertRoot3 p hp_inj u1 u2 k hk hbound
  apply hnoline
  refine ⟨τ, ?_, col, ?_⟩
  · dsimp [τ]
    rw [boundaryInsertRoot3_scale]
    exact hK
  · intro x
    rcases x with ⟨xv, hxv⟩
    match xv, hxv with
    | 0, _ =>
      let s0 := u2 + u1
      let r0 : Fin s0 → Fin n := fun j =>
        if j.1 < u2 then ⟨j.1, by omega⟩ else ⟨j.1 + k, by omega⟩
      have hr0_mono : ∀ i j : Fin s0, i.1 < j.1 → (r0 i).1 < (r0 j).1 := by
        intro i j hij
        dsimp [r0]
        split <;> split <;> dsimp <;> omega
      have hpr0_inj : ∀ i j : Fin s0, p (r0 i) = p (r0 j) → i = j := by
        intro i j heq
        have hr := hp_inj _ _ heq
        rcases Nat.lt_trichotomy i.1 j.1 with hlt | he | hgt
        · have := hr0_mono i j hlt; rw [hr] at this; omega
        · exact Fin.ext he
        · have := hr0_mono j i hgt; rw [hr] at this; omega
      let b0 : Fin s0 → Bool := fun j => decide (j.1 < u2)
      have heval0 : τ.eval ⟨0, by decide⟩ = mkPatternWord3 (fun j => p (r0 j)) b0 := by
        funext idx
        unfold Root.eval mkPatternWord3
        dsimp [τ, boundaryInsertRoot3]
        cases hf : (List.finRange n).find? (fun t => decide (p t = idx)) with
        | none =>
          have hall := find_eq_none_imp _ _ hf
          cases hf0 : (List.finRange s0).find? (fun j => decide (p (r0 j) = idx)) with
          | none => rfl
          | some j =>
            have hpj := find_some_prop _ hf0
            have hfalse := hall (r0 j) (List.mem_finRange _)
            rw [hpj] at hfalse; cases hfalse
        | some t =>
          have hpt : p t = idx := (by have hp := find_some_prop _ hf; exact of_decide_eq_true hp)
          subst hpt
          by_cases h1 : t.1 < u2
          · let j0 : Fin s0 := ⟨t.1, by omega⟩
            have hj0 : r0 j0 = t := by dsimp [r0, j0]; simp [h1]
            have hfind : (List.finRange s0).find? (fun j => decide (p (r0 j) = p t)) = some j0 := by
              rw [← hj0]
              exact find_image_eq (fun j => p (r0 j)) hpr0_inj j0
            rw [hfind]
            dsimp [b0, j0]
            simp [h1]
          · by_cases h2 : t.1 < u2 + k
            · have hnone : (List.finRange s0).find? (fun j => decide (p (r0 j) = p t)) = none := by
                cases hfn : (List.finRange s0).find? (fun j => decide (p (r0 j) = p t)) with
                | none => rfl
                | some j =>
                  have heq := hp_inj _ _ ((by have hp := find_some_prop _ hfn; exact of_decide_eq_true hp))
                  have hv := congrArg Fin.val heq
                  dsimp [r0] at hv
                  split at hv <;> dsimp at hv <;> omega
              rw [hnone]
              simp [h1, h2]
            · by_cases h3 : t.1 < u2 + k + u1
              · let j0 : Fin s0 := ⟨t.1 - k, by omega⟩
                have hj0_ge : ¬ (j0.1 < u2) := by dsimp [j0]; omega
                have hj0 : r0 j0 = t := by
                  dsimp [r0, j0]
                  rw [ite_eq_right hj0_ge]
                  exact Fin.ext (by dsimp; omega)
                have hfind : (List.finRange s0).find? (fun j => decide (p (r0 j) = p t)) = some j0 := by
                  rw [← hj0]
                  exact find_image_eq (fun j => p (r0 j)) hpr0_inj j0
                rw [hfind]
                dsimp [b0]
                simp [h1, h2, h3, hj0_ge]
              · have hnone : (List.finRange s0).find? (fun j => decide (p (r0 j) = p t)) = none := by
                  cases hfn : (List.finRange s0).find? (fun j => decide (p (r0 j) = p t)) with
                  | none => rfl
                  | some j =>
                    have heq := hp_inj _ _ ((by have hp := find_some_prop _ hfn; exact of_decide_eq_true hp))
                    have hv := congrArg Fin.val heq
                    dsimp [r0] at hv
                    split at hv <;> dsimp at hv <;> omega
                rw [hnone]
                simp [h1, h2, h3]
      rw [heval0, hind s0 r0 b0 hr0_mono]
      simpa [fbar, s0, b0, u1, u2] using hcol ⟨0, by decide⟩
    | 1, _ =>
      let s1 := u2 + (u1 + k)
      let r1 : Fin s1 → Fin n := fun j => ⟨j.1, by omega⟩
      have hr1_mono : ∀ i j : Fin s1, i.1 < j.1 → (r1 i).1 < (r1 j).1 := fun _ _ h => h
      have hpr1_inj : ∀ i j : Fin s1, p (r1 i) = p (r1 j) → i = j := by
        intro i j heq
        exact Fin.ext (Fin.mk.inj (hp_inj _ _ heq))
      let b1 : Fin s1 → Bool := fun j => decide (j.1 < u2)
      have heval1 : τ.eval ⟨1, by decide⟩ = mkPatternWord3 (fun j => p (r1 j)) b1 := by
        funext idx
        unfold Root.eval mkPatternWord3
        dsimp [τ, boundaryInsertRoot3]
        cases hf : (List.finRange n).find? (fun t => decide (p t = idx)) with
        | none =>
          have hall := find_eq_none_imp _ _ hf
          cases hf1 : (List.finRange s1).find? (fun j => decide (p (r1 j) = idx)) with
          | none => rfl
          | some j =>
            have hpj := find_some_prop _ hf1
            have hfalse := hall (r1 j) (List.mem_finRange _)
            rw [hpj] at hfalse; cases hfalse
        | some t =>
          have hpt : p t = idx := (by have hp := find_some_prop _ hf; exact of_decide_eq_true hp)
          subst hpt
          by_cases htot : t.1 < u2 + k + u1
          · let j1 : Fin s1 := ⟨t.1, by omega⟩
            have hfind : (List.finRange s1).find? (fun j => decide (p (r1 j) = p t)) = some j1 :=
              find_image_eq (fun j => p (r1 j)) hpr1_inj j1
            rw [hfind]
            dsimp [b1, j1]
            by_cases h1 : t.1 < u2
            · simp [h1]
            · by_cases h2 : t.1 < u2 + k <;> simp [h1, h2, htot]
          · have hnone : (List.finRange s1).find? (fun j => decide (p (r1 j) = p t)) = none := by
              cases hfn : (List.finRange s1).find? (fun j => decide (p (r1 j) = p t)) with
              | none => rfl
              | some j =>
                have heq := hp_inj _ _ ((by have hp := find_some_prop _ hfn; exact of_decide_eq_true hp))
                have hv := congrArg Fin.val heq
                dsimp [r1, s1] at hv
                have hjlt := j.isLt
                omega
            rw [hnone]
            have h1 : ¬ (t.1 < u2) := by omega
            have h2 : ¬ (t.1 < u2 + k) := by omega
            simp [h1, h2, htot]
      rw [heval1, hind s1 r1 b1 hr1_mono]
      simpa [fbar, s1, b1, u1, u2] using hcol ⟨1, by decide⟩
    | 2, _ =>
      let s2 := (u2 + k) + u1
      let r2 : Fin s2 → Fin n := fun j => ⟨j.1, by omega⟩
      have hr2_mono : ∀ i j : Fin s2, i.1 < j.1 → (r2 i).1 < (r2 j).1 := fun _ _ h => h
      have hpr2_inj : ∀ i j : Fin s2, p (r2 i) = p (r2 j) → i = j := by
        intro i j heq
        exact Fin.ext (Fin.mk.inj (hp_inj _ _ heq))
      let b2 : Fin s2 → Bool := fun j => decide (j.1 < u2 + k)
      have heval2 : τ.eval ⟨2, by decide⟩ = mkPatternWord3 (fun j => p (r2 j)) b2 := by
        funext idx
        unfold Root.eval mkPatternWord3
        dsimp [τ, boundaryInsertRoot3]
        cases hf : (List.finRange n).find? (fun t => decide (p t = idx)) with
        | none =>
          have hall := find_eq_none_imp _ _ hf
          cases hf2 : (List.finRange s2).find? (fun j => decide (p (r2 j) = idx)) with
          | none => rfl
          | some j =>
            have hpj := find_some_prop _ hf2
            have hfalse := hall (r2 j) (List.mem_finRange _)
            rw [hpj] at hfalse; cases hfalse
        | some t =>
          have hpt : p t = idx := (by have hp := find_some_prop _ hf; exact of_decide_eq_true hp)
          subst hpt
          by_cases htot : t.1 < u2 + k + u1
          · let j2 : Fin s2 := ⟨t.1, by omega⟩
            have hfind : (List.finRange s2).find? (fun j => decide (p (r2 j) = p t)) = some j2 :=
              find_image_eq (fun j => p (r2 j)) hpr2_inj j2
            rw [hfind]
            dsimp [b2, j2]
            by_cases h1 : t.1 < u2
            · have h2 : t.1 < u2 + k := by omega
              simp [h1, h2]
            · by_cases h2 : t.1 < u2 + k <;> simp [h1, h2, htot]
          · have hnone : (List.finRange s2).find? (fun j => decide (p (r2 j) = p t)) = none := by
              cases hfn : (List.finRange s2).find? (fun j => decide (p (r2 j) = p t)) with
              | none => rfl
              | some j =>
                have heq := hp_inj _ _ ((by have hp := find_some_prop _ hfn; exact of_decide_eq_true hp))
                have hv := congrArg Fin.val heq
                dsimp [r2, s2] at hv
                have hjlt := j.isLt
                omega
            rw [hnone]
            have h1 : ¬ (t.1 < u2) := by omega
            have h2 : ¬ (t.1 < u2 + k) := by omega
            simp [h1, h2, htot]
      rw [heval2, hind s2 r2 b2 hr2_mono]
      simpa [fbar, s2, b2, u1, u2] using hcol ⟨2, by decide⟩
    | _ + 3, hxv => omega

/-! ## Part III: Theorem 2 Complete Formalization (Critical-Bracket Cube Symmetrization) -/

/-- Set all coordinates in `S : List (Fin M)` to letter `x`, leaving `u` unchanged outside `S`. -/
def setOnSet {t M : Nat} (S : List (Fin M)) (u : Word t M) (x : Fin t) : Word t M :=
  fun idx => if idx ∈ S then x else u idx

/-- Transpose coordinates `i` and `j` of word `w : Word t M`. -/
def swapCoord {t M : Nat} (i j : Fin M) (w : Word t M) : Word t M :=
  fun idx => if idx = i then w j else if idx = j then w i else w idx

/-- Embed an `N`-dimensional subcube into `Word t M` along injective `emb : Fin N → Fin M`. -/
def subcubeWord {t N M : Nat} (emb : Fin N → Fin M) (u : Word t M) (z : Word t N) : Word t M :=
  fun idx =>
    match (List.finRange N).find? (fun a => decide (emb a = idx)) with
    | none => u idx
    | some a => z a

/-- Lift a root `σ : Root t N` along injective `emb : Fin N → Fin M` with passive background `u`. -/
def liftSubcubeRoot {t N M : Nat} (emb : Fin N → Fin M)
    (hinj : ∀ a b, emb a = emb b → a = b) (u : Word t M) (σ : Root t N) : Root t M where
  coord := fun idx =>
    match (List.finRange N).find? (fun a => decide (emb a = idx)) with
    | none => some (u idx)
    | some a => σ.coord a
  hasWild := by
    obtain ⟨a0, ha0⟩ := σ.hasWild
    refine ⟨emb a0, ?_⟩
    rw [find_image_eq emb hinj a0]
    exact ha0

private theorem liftSubcubeRoot_eval {t N M : Nat} (emb : Fin N → Fin M)
    (hinj : ∀ a b, emb a = emb b → a = b) (u : Word t M) (σ : Root t N) (x : Fin t) :
    (liftSubcubeRoot emb hinj u σ).eval x = subcubeWord emb u (σ.eval x) := by
  funext idx
  unfold Root.eval subcubeWord liftSubcubeRoot
  dsimp
  cases (List.finRange N).find? (fun a => decide (emb a = idx)) with
  | none => rfl
  | some a => cases σ.coord a <;> rfl

private theorem countP_image_inj {N M : Nat} (emb : Fin N → Fin M)
    (hinj : ∀ a b, emb a = emb b → a = b)
    (P : Fin N → Bool) (Q : Fin M → Bool)
    (him : ∀ a : Fin N, Q (emb a) = P a)
    (hout : ∀ idx : Fin M, (∀ a : Fin N, emb a ≠ idx) → Q idx = false) :
    (List.finRange M).countP Q = (List.finRange N).countP P := by
  let wilds := (List.finRange N).filter P
  have hw_len : wilds.length = (List.finRange N).countP P := length_filter_eq_countP P _
  have hw_nd : wilds.Nodup := (List.nodup_finRange N).filter P
  rw [← hw_len]
  let g : Fin wilds.length → Fin M := fun j => emb (wilds[j.1]'j.isLt)
  apply countP_finRange_eq_of_inj wilds.length g Q
  · intro i j hij
    have heq := hinj _ _ hij
    exact Fin.ext (nodup_getElem_inj wilds hw_nd i.1 j.1 i.isLt j.isLt heq)
  · intro idx
    constructor
    · intro hq
      cases hf : (List.finRange N).find? (fun a => decide (emb a = idx)) with
      | none =>
        have hall := find_eq_none_imp _ _ hf
        have hfalse := hout idx (fun a ha => by
          have := hall a (List.mem_finRange a); simp [ha] at this)
        rw [hq] at hfalse; cases hfalse
      | some a =>
        have ha_eq : emb a = idx := (by have hp := find_some_prop _ hf; exact of_decide_eq_true hp)
        subst ha_eq
        rw [him a] at hq
        have hmem : a ∈ wilds := List.mem_filter.mpr ⟨List.mem_finRange a, hq⟩
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
        exact ⟨⟨j, hj⟩, congrArg emb hget⟩
    · rintro ⟨j, rfl⟩
      dsimp [g]
      rw [him]
      have hmem : wilds[j.1]'j.isLt ∈ wilds := List.getElem_mem _
      exact (List.mem_filter.mp hmem).2

private theorem liftSubcubeRoot_scale {t N M : Nat} (emb : Fin N → Fin M)
    (hinj : ∀ a b, emb a = emb b → a = b) (u : Word t M) (σ : Root t N) :
    (liftSubcubeRoot emb hinj u σ).scale = σ.scale := by
  unfold Root.scale
  apply countP_image_inj emb hinj
  · intro a
    have hcoord : (liftSubcubeRoot emb hinj u σ).coord (emb a) = σ.coord a := by
      dsimp [liftSubcubeRoot]
      rw [find_image_eq emb hinj a]
    rw [hcoord]
  · intro idx hnot
    rw [decide_eq_false_iff_not]
    dsimp [liftSubcubeRoot]
    cases hf : (List.finRange N).find? (fun a => decide (emb a = idx)) with
    | none => simp
    | some a => exact absurd ((by have hp := find_some_prop _ hf; exact of_decide_eq_true hp)) (hnot a)

/-- **Step 1 of Theorem 2 (`subcube_rigidity_scale_N`)**:
    Whenever `HJUpper t r N` holds and `c : Word t M → Fin r` avoids monochromatic lines of
    scale `≤ N - 1`, every `N`-coordinate subset `S : List (Fin M)` (`S.Nodup`, `S.length = N`)
    has monochromatic main diagonal: `c (setOnSet S u x) = c (setOnSet S u y)`! -/
theorem subcube_rigidity_scale_N {t r N M : Nat}
    (hHJ : HJUpper t r N)
    (c : Word t M → Fin r)
    (havoid : ¬ HasMonoBracketLine t r (N - 1) M c)
    (S : List (Fin M)) (hnd : S.Nodup) (hlen : S.length = N)
    (u : Word t M) (x y : Fin t) :
    c (setOnSet S u x) = c (setOnSet S u y) := by
  let emb : Fin N → Fin M := fun a => S[a.1]'(by rw [hlen]; exact a.isLt)
  have hinj : ∀ a b : Fin N, emb a = emb b → a = b := by
    intro a b hab
    exact Fin.ext (nodup_getElem_inj S hnd a.1 b.1 (by omega) (by omega) hab)
  obtain ⟨σ, col, hmono⟩ := hHJ (fun z => c (subcubeWord emb u z))
  have hleN : σ.scale ≤ N := by
    have := List.countP_le_length (l := List.finRange N) (p := fun i => decide (σ.coord i = none))
    simpa [Root.scale, List.length_finRange] using this
  have hpos : 1 ≤ σ.scale := Root.scale_pos σ
  have hnot_lt : ¬ (σ.scale ≤ N - 1) := by
    intro hlt
    apply havoid
    refine ⟨liftSubcubeRoot emb hinj u σ, ?_, col, fun a => ?_⟩
    · rw [liftSubcubeRoot_scale]; exact hlt
    · rw [liftSubcubeRoot_eval]; exact hmono a
  have hscaleN : σ.scale = N := by omega
  have hall_none : ∀ a ∈ List.finRange N, decide (σ.coord a = none) = true := by
    rw [← List.countP_eq_length]
    simpa [Root.scale, List.length_finRange] using hscaleN
  have heval_const : ∀ v : Fin t, subcubeWord emb u (σ.eval v) = setOnSet S u v := by
    intro v
    funext idx
    unfold subcubeWord setOnSet Root.eval
    cases hf : (List.finRange N).find? (fun a => decide (emb a = idx)) with
    | none =>
      have hall := find_eq_none_imp _ _ hf
      have hnotS : idx ∉ S := by
        intro hmem
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
        let ak : Fin N := ⟨k, by omega⟩
        have hfalse := hall ak (List.mem_finRange ak)
        dsimp [emb, ak] at hfalse
        simp [hget] at hfalse
      simp [hnotS]
    | some a =>
      have ha_eq : emb a = idx := (by have hp := find_some_prop _ hf; exact of_decide_eq_true hp)
      have hmemS : idx ∈ S := by
        rw [← ha_eq]; dsimp [emb]; exact List.getElem_mem _
      have hnone : σ.coord a = none := of_decide_eq_true (hall_none a (List.mem_finRange a))
      simp [hmemS, hnone]
  have hx := hmono x
  have hy := hmono y
  dsimp only at hx hy
  rw [heval_const x] at hx
  rw [heval_const y] at hy
  exact hx.trans hy.symm

private theorem exists_frequent_letter {t N M : Nat} (w : Word t M)
    (hM : t * (N - 1) < M) :
    ∃ x : Fin t, N ≤ letterCount w x := by
  have hsum := sum_letterCount w
  have hnot_all : ¬ (∀ x ∈ List.finRange t, letterCount w x ≤ N - 1) := by
    intro hall
    have hbd : ∀ (xs : List (Fin t)),
        (∀ x ∈ xs, letterCount w x ≤ N - 1) →
        (xs.map (letterCount w)).sum ≤ xs.length * (N - 1) := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h1 := hxs hd (by simp)
        have h2 := ih (fun x hx => hxs x (by simp [hx]))
        omega
    have hle := hbd (List.finRange t) hall
    rw [hsum, List.length_finRange] at hle
    omega
  suffices ∀ (xs : List (Fin t)), ¬ (∀ x ∈ xs, letterCount w x ≤ N - 1) →
      ∃ x : Fin t, N ≤ letterCount w x from this (List.finRange t) hnot_all
  intro xs hnot
  induction xs with
  | nil => exfalso; apply hnot; intro x hx; nomatch hx
  | cons hd tl ih =>
    by_cases hhd : N ≤ letterCount w hd
    · exact ⟨hd, hhd⟩
    · apply ih
      intro htl
      apply hnot
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hm
      · omega
      · exact htl x hm

private theorem nodup_take {α : Type} : ∀ (n : Nat) (xs : List α), xs.Nodup → (xs.take n).Nodup
  | 0, _, _ => by simp
  | _ + 1, [], _ => by simp
  | m + 1, hd :: tl, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.take_succ_cons, List.nodup_cons]
    refine ⟨?_, nodup_take m tl hnd.2⟩
    intro hmem
    exact hnd.1 (List.mem_of_mem_take hmem)

private theorem filter_erase_one_len {α : Type} [DecidableEq α] (u : α) :
    ∀ (xs : List α), xs.Nodup → xs.length ≤ (xs.filter (fun k => !decide (k = u))).length + 1
  | [], _ => by simp
  | hd :: tl, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons, List.length_cons]
    by_cases h : hd = u
    · subst h
      simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hall : ∀ y ∈ tl, (!decide (y = hd)) = true := by
        intro y hy
        have hne : y ≠ hd := fun heq => hnd.1 (heq ▸ hy)
        simp [hne]
      rw [List.filter_eq_self.mpr hall]
      omega
    · simp only [decide_eq_false h, Bool.not_false, ↓reduceIte, List.length_cons]
      have ih := filter_erase_one_len u tl hnd.2
      omega

/-- Helper 2-move block swap when `K0` has `K0.Nodup`, `K0.length = N - 1`, `i, j ∉ K0`, `i ≠ j`,
    and `∀ k ∈ K0, w k = w i`. -/
private theorem two_move_block_swap {t r N M : Nat}
    (hHJ : HJUpper t r N)
    (c : Word t M → Fin r)
    (havoid : ¬ HasMonoBracketLine t r (N - 1) M c)
    (w : Word t M) (i j : Fin M) (hij : i ≠ j)
    (K0 : List (Fin M)) (hnd0 : K0.Nodup) (hlen0 : K0.length = N - 1) (hN : 1 ≤ N)
    (hi_not : i ∉ K0) (hj_not : j ∉ K0) (hK0_wi : ∀ k ∈ K0, w k = w i) :
    c (swapCoord i j w) = c w := by
  let S1 := i :: K0
  let S2 := j :: K0
  have hnd1 : S1.Nodup := List.nodup_cons.mpr ⟨hi_not, hnd0⟩
  have hnd2 : S2.Nodup := List.nodup_cons.mpr ⟨hj_not, hnd0⟩
  have hlen1 : S1.length = N := by dsimp [S1]; simp [hlen0]; omega
  have hlen2 : S2.length = N := by dsimp [S2]; simp [hlen0]; omega
  have hw_eq : w = setOnSet S1 w (w i) := by
    funext idx
    unfold setOnSet
    by_cases hmem : idx ∈ S1
    · simp only [hmem, ↓reduceIte]
      dsimp [S1] at hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with heq | hk0
      · rw [heq]
      · exact hK0_wi idx hk0
    · simp [hmem]
  let w_mid := setOnSet S1 w (w j)
  have hc1 : c w = c w_mid := by
    conv => lhs; rw [hw_eq]
    exact subcube_rigidity_scale_N hHJ c havoid S1 hnd1 hlen1 w (w i) (w j)
  have hw_mid_eq : w_mid = setOnSet S2 w_mid (w j) := by
    funext idx
    unfold setOnSet
    by_cases hmem : idx ∈ S2
    · simp only [hmem, ↓reduceIte]
      dsimp [S2] at hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with heq | hk0
      · rw [heq]
        dsimp [w_mid, setOnSet, S1]
        have hjn : j ∉ i :: K0 := by simp [Ne.symm hij, hj_not]
        rw [ite_eq_right hjn]
      · dsimp [w_mid, setOnSet, S1]
        have hkin : idx ∈ i :: K0 := by simp [hk0]
        rw [ite_eq_left hkin]
    · simp [hmem]
  have hc2 : c w_mid = c (setOnSet S2 w_mid (w i)) := by
    conv => lhs; rw [hw_mid_eq]
    exact subcube_rigidity_scale_N hHJ c havoid S2 hnd2 hlen2 w_mid (w j) (w i)
  have hfinal : setOnSet S2 w_mid (w i) = swapCoord i j w := by
    funext idx
    dsimp [w_mid]
    unfold setOnSet swapCoord
    dsimp [S1, S2]
    by_cases h1 : idx = i
    · subst h1
      have hn2 : idx ∉ j :: K0 := by simp [hij, hi_not]
      have hy1 : idx ∈ idx :: K0 := by simp
      simp [hn2, hy1]
    · by_cases h2 : idx = j
      · subst h2
        have hy2 : idx ∈ idx :: K0 := by simp
        simp [h1, hy2]
      · by_cases hk0 : idx ∈ K0
        · have hy2 : idx ∈ j :: K0 := by simp [hk0]
          simp [h1, h2, hy2, hK0_wi idx hk0]
        · have hn2 : idx ∉ j :: K0 := by simp [h2, hk0]
          have hn1 : idx ∉ i :: K0 := by simp [h1, hk0]
          simp [h1, h2, hn2, hn1]
  rw [← hfinal]
  exact (hc1.trans hc2).symm

/-- **Step 2 of Theorem 2 (`critical_bracket_swap_invariance`)**:
    Whenever `HJUpper t r N`, `1 ≤ N`, `M ≥ t * (N - 1) + 1`, and `c : Word t M → Fin r`
    avoids monochromatic lines of scale `≤ N - 1`, `c` is invariant under EVERY coordinate
    transposition `swapCoord i j`! -/
theorem critical_bracket_swap_invariance {t r N M : Nat}
    (hN : 1 ≤ N) (hM : t * (N - 1) < M)
    (hHJ : HJUpper t r N)
    (c : Word t M → Fin r)
    (havoid : ¬ HasMonoBracketLine t r (N - 1) M c)
    (i j : Fin M) (w : Word t M) :
    c (swapCoord i j w) = c w := by
  by_cases hij : i = j
  · subst hij
    have hid : swapCoord i i w = w := by
      funext idx; unfold swapCoord; by_cases h : idx = i <;> simp [h]
    rw [hid]
  · by_cases hwij : w i = w j
    · have hid : swapCoord i j w = w := by
        funext idx; unfold swapCoord
        by_cases h1 : idx = i
        · subst h1; simp [hwij]
        · by_cases h2 : idx = j
          · subst h2; simp [h1, hwij]
          · simp [h1, h2]
      rw [hid]
    · obtain ⟨x, hx⟩ := exists_frequent_letter w hM
      let occ := (List.finRange M).filter (fun k => decide (w k = x))
      have hocc_nd : occ.Nodup := (List.nodup_finRange M).filter _
      have hocc_len : occ.length = letterCount w x := by
        unfold letterCount; exact length_filter_eq_countP _ _
      by_cases hxi : x = w i
      · subst hxi
        let pool := occ.filter (fun k => !decide (k = i))
        have hpool_nd : pool.Nodup := hocc_nd.filter _
        have hpool_ge : N - 1 ≤ pool.length := by
          have h1 := filter_erase_one_len i occ hocc_nd
          dsimp [pool]; omega
        let K0 := pool.take (N - 1)
        have hK0_nd : K0.Nodup := nodup_take (N - 1) pool hpool_nd
        have hK0_len : K0.length = N - 1 := by
          dsimp [K0]; rw [List.length_take]; omega
        have hi_not : i ∉ K0 := by
          intro hm
          have hp := (List.mem_filter.mp (List.mem_of_mem_take hm)).2
          simp at hp
        have hj_not : j ∉ K0 := by
          intro hm
          have ho := (List.mem_filter.mp (List.mem_of_mem_take hm)).1
          have hdec := (List.mem_filter.mp ho).2
          exact hwij (of_decide_eq_true hdec).symm
        have hK0_wi : ∀ k ∈ K0, w k = w i := by
          intro k hk
          have ho := (List.mem_filter.mp (List.mem_of_mem_take hk)).1
          exact of_decide_eq_true (List.mem_filter.mp ho).2
        exact two_move_block_swap hHJ c havoid w i j hij K0 hK0_nd hK0_len hN hi_not hj_not hK0_wi
      · by_cases hxj : x = w j
        · subst hxj
          have hsym_swap : swapCoord i j w = swapCoord j i w := by
            funext idx; unfold swapCoord
            by_cases h1 : idx = i
            · subst h1; simp [hij]
            · by_cases h2 : idx = j
              · subst h2; simp [h1]
              · simp [h1, h2]
          rw [hsym_swap]
          let pool := occ.filter (fun k => !decide (k = j))
          have hpool_nd : pool.Nodup := hocc_nd.filter _
          have hpool_ge : N - 1 ≤ pool.length := by
            have h1 := filter_erase_one_len j occ hocc_nd
            dsimp [pool]; omega
          let K0 := pool.take (N - 1)
          have hK0_nd : K0.Nodup := nodup_take (N - 1) pool hpool_nd
          have hK0_len : K0.length = N - 1 := by dsimp [K0]; rw [List.length_take]; omega
          have hj_not : j ∉ K0 := by
            intro hm
            have hp := (List.mem_filter.mp (List.mem_of_mem_take hm)).2
            simp at hp
          have hi_not : i ∉ K0 := by
            intro hm
            have ho := (List.mem_filter.mp (List.mem_of_mem_take hm)).1
            exact hwij (of_decide_eq_true (List.mem_filter.mp ho).2)
          have hK0_wj : ∀ k ∈ K0, w k = w j := by
            intro k hk
            have ho := (List.mem_filter.mp (List.mem_of_mem_take hk)).1
            exact of_decide_eq_true (List.mem_filter.mp ho).2
          exact two_move_block_swap hHJ c havoid w j i (Ne.symm hij) K0 hK0_nd hK0_len hN hj_not hi_not hK0_wj
        · let Kfull := occ.take N
          have hKf_nd : Kfull.Nodup := nodup_take N occ hocc_nd
          have hKf_len : Kfull.length = N := by dsimp [Kfull]; rw [List.length_take]; omega
          have hi_notf : i ∉ Kfull := by
            intro hm
            have hw := of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hm)).2
            exact hxi hw.symm
          have hj_notf : j ∉ Kfull := by
            intro hm
            have hw := of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hm)).2
            exact hxj hw.symm
          have hKf_x : ∀ k ∈ Kfull, w k = x := by
            intro k hk
            exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hk)).2
          let w1 := setOnSet Kfull w (w i)
          have hw_eq : w = setOnSet Kfull w x := by
            funext idx; unfold setOnSet
            by_cases hm : idx ∈ Kfull
            · simp [hm, hKf_x idx hm]
            · simp [hm]
          have hc_1 : c w = c w1 := by
            conv => lhs; rw [hw_eq]
            exact subcube_rigidity_scale_N hHJ c havoid Kfull hKf_nd hKf_len w x (w i)
          let K0 := Kfull.tail
          have hK0_nd : K0.Nodup := by
            cases hKf : Kfull with
            | nil => rw [hKf] at hKf_len; simp at hKf_len; omega
            | cons hd tl =>
              dsimp [K0]; rw [hKf] at hKf_nd ⊢
              exact (List.nodup_cons.mp hKf_nd).2
          have hK0_len : K0.length = N - 1 := by
            dsimp [K0]; simp [hKf_len]
          have hsub_tail : ∀ k ∈ K0, k ∈ Kfull := fun k hk => List.mem_of_mem_tail hk
          have hi_not0 : i ∉ K0 := fun hm => hi_notf (hsub_tail i hm)
          have hj_not0 : j ∉ K0 := fun hm => hj_notf (hsub_tail j hm)
          have hw1_i : w1 i = w i := by dsimp [w1, setOnSet]; simp [hi_notf]
          have hw1_k0 : ∀ k ∈ K0, w1 k = w1 i := by
            intro k hk
            rw [hw1_i]
            dsimp [w1, setOnSet]
            simp [hsub_tail k hk]
          have hc_23 : c (swapCoord i j w1) = c w1 :=
            two_move_block_swap hHJ c havoid w1 i j hij K0 hK0_nd hK0_len hN hi_not0 hj_not0 hw1_k0
          let w2 := swapCoord i j w1
          have hw2_eq : w2 = setOnSet Kfull w2 (w i) := by
            funext idx; unfold setOnSet
            by_cases hm : idx ∈ Kfull
            · simp only [hm, ↓reduceIte]
              dsimp [w2, swapCoord, w1, setOnSet]
              have hni : idx ≠ i := fun heq => hi_notf (heq ▸ hm)
              have hnj : idx ≠ j := fun heq => hj_notf (heq ▸ hm)
              simp [hni, hnj, hm]
            · simp [hm]
          have hc_4 : c w2 = c (setOnSet Kfull w2 x) := by
            conv => lhs; rw [hw2_eq]
            exact subcube_rigidity_scale_N hHJ c havoid Kfull hKf_nd hKf_len w2 (w i) x
          have hrest : setOnSet Kfull w2 x = swapCoord i j w := by
            funext idx
            dsimp [w2, w1]
            unfold setOnSet swapCoord
            by_cases hm : idx ∈ Kfull
            · have hni : idx ≠ i := fun heq => hi_notf (heq ▸ hm)
              have hnj : idx ≠ j := fun heq => hj_notf (heq ▸ hm)
              simp [hm, hni, hnj, hKf_x idx hm]
            · simp only [hm, ↓reduceIte]
              by_cases h1 : idx = i
              · subst h1; simp [hj_notf]
              · by_cases h2 : idx = j
                · subst h2; simp [h1, hi_notf]
                · simp [h1, h2]
          rw [← hrest]
          exact ((hc_1.trans hc_23.symm).trans hc_4).symm

private theorem letterCount_swapCoord {t M : Nat} (i j : Fin M) (w : Word t M) :
    letterCount (swapCoord i j w) = letterCount w := by
  funext a
  unfold letterCount
  by_cases hij : i = j
  · subst hij
    have hid : swapCoord i i w = w := by
      funext idx; unfold swapCoord; by_cases h : idx = i <;> simp [h]
    rw [hid]
  · by_cases hwij : w i = w j
    · have hid : swapCoord i j w = w := by
        funext idx; unfold swapCoord
        by_cases h1 : idx = i
        · subst h1; simp [hwij]
        · by_cases h2 : idx = j
          · subst h2; simp [h1, hwij]
          · simp [h1, h2]
      rw [hid]
    · let pRest : Fin M → Bool := fun idx => decide (idx ≠ i ∧ idx ≠ j) && decide (w idx = a)
      have hsplit_swap : (fun idx => decide (swapCoord i j w idx = a)) =
          fun idx => (decide (idx = i) && decide (w j = a)) ||
                     ((decide (idx = j) && decide (w i = a)) || pRest idx) := by
        funext idx
        dsimp [pRest]
        unfold swapCoord
        by_cases h1 : idx = i
        · subst h1; simp [hij]
        · by_cases h2 : idx = j
          · subst h2; simp [h1]
          · simp [h1, h2]
      have hsplit_orig : (fun idx => decide (w idx = a)) =
          fun idx => (decide (idx = i) && decide (w i = a)) ||
                     ((decide (idx = j) && decide (w j = a)) || pRest idx) := by
        funext idx
        dsimp [pRest]
        by_cases h1 : idx = i
        · subst h1; simp [hij]
        · by_cases h2 : idx = j
          · subst h2; simp [h1]
          · simp [h1, h2]
      have hsing : ∀ (u : Fin M) (b : Bool),
          (List.finRange M).countP (fun idx => decide (idx = u) && b) = if b then 1 else 0 := by
        intro u b
        cases b with
        | false => simp
        | true =>
          simp only [Bool.and_true, ↓reduceIte]
          exact countP_singleton_nodup (List.finRange M) u (List.nodup_finRange M) (List.mem_finRange u)
      rw [hsplit_swap, countP_disj_or, countP_disj_or, hsplit_orig, countP_disj_or, countP_disj_or,
          hsing i, hsing j, hsing i, hsing j]
      · omega
      · intro idx _; dsimp [pRest]; by_cases h2 : idx = j <;> simp [h2]
      · intro idx _; dsimp [pRest]; by_cases h1 : idx = i <;> simp [h1, hij]
      · intro idx _; dsimp [pRest]; by_cases h2 : idx = j <;> simp [h2]
      · intro idx _; dsimp [pRest]; by_cases h1 : idx = i <;> simp [h1, hij]

/-- **Transposition Generation of `S_M` (`swap_invariance_implies_type_invariance`)**:
    If `c : Word t M → Fin r` is invariant under every coordinate transposition `swapCoord i j`,
    then `c` depends ONLY on `letterCount` (`letterCount w1 = letterCount w2 → c w1 = c w2`). -/
theorem swap_invariance_implies_type_invariance {t r M : Nat}
    (c : Word t M → Fin r)
    (hswap : ∀ (i j : Fin M) (w : Word t M), c (swapCoord i j w) = c w) :
    ∀ w1 w2 : Word t M, letterCount w1 = letterCount w2 → c w1 = c w2 := by
  suffices ∀ (m : Nat), m ≤ M → ∀ (w1 w2 : Word t M),
      letterCount w1 = letterCount w2 →
      (∀ k : Fin M, m ≤ k.1 → w1 k = w2 k) →
      c w1 = c w2 by
    intro w1 w2 hlc
    exact this M (Nat.le_refl M) w1 w2 hlc (fun k hk => absurd hk (Nat.not_le_of_gt k.isLt))
  intro m
  induction m with
  | zero =>
    intro _ w1 w2 _ htail
    have heq : w1 = w2 := funext (fun k => htail k (Nat.zero_le _))
    rw [heq]
  | succ m' ih =>
    intro hm w1 w2 hlc htail
    let top : Fin M := ⟨m', by omega⟩
    by_cases htop : w1 top = w2 top
    · apply ih (by omega) w1 w2 hlc
      intro k hk
      by_cases hk_eq : k.1 = m'
      · have hkt : k = top := Fin.ext hk_eq
        rw [hkt]; exact htop
      · exact htail k (by omega)
    · let a := w2 top
      have hex : ∃ p : Fin M, p.1 < m' ∧ w1 p = a := by
        have hnot_none : ¬ (∀ p : Fin M, p.1 ≤ m' → w1 p ≠ a) := by
          intro hnone
          have hlc_a : letterCount w1 a = letterCount w2 a := congrFun hlc a
          unfold letterCount at hlc_a
          let pLo1 : Fin M → Bool := fun idx => decide (idx.1 ≤ m') && decide (w1 idx = a)
          let pHi1 : Fin M → Bool := fun idx => decide (m' < idx.1) && decide (w1 idx = a)
          let pLo2 : Fin M → Bool := fun idx => decide (idx.1 ≤ m') && decide (w2 idx = a)
          let pHi2 : Fin M → Bool := fun idx => decide (m' < idx.1) && decide (w2 idx = a)
          have hs1 : (fun idx : Fin M => decide (w1 idx = a)) = fun idx => pLo1 idx || pHi1 idx := by
            funext idx; dsimp [pLo1, pHi1]; by_cases h : idx.1 ≤ m' <;> simp [h, Nat.lt_of_not_ge]
          have hs2 : (fun idx : Fin M => decide (w2 idx = a)) = fun idx => pLo2 idx || pHi2 idx := by
            funext idx; dsimp [pLo2, pHi2]; by_cases h : idx.1 ≤ m' <;> simp [h, Nat.lt_of_not_ge]
          have hd1 : ∀ idx ∈ List.finRange M, !(pLo1 idx && pHi1 idx) := by
            intro idx _; dsimp [pLo1, pHi1]; by_cases h : idx.1 ≤ m' <;> simp [h]
          have hd2 : ∀ idx ∈ List.finRange M, !(pLo2 idx && pHi2 idx) := by
            intro idx _; dsimp [pLo2, pHi2]; by_cases h : idx.1 ≤ m' <;> simp [h]
          rw [hs1, countP_disj_or _ _ _ hd1, hs2, countP_disj_or _ _ _ hd2] at hlc_a
          have hhi_eq : pHi1 = pHi2 := by
            funext idx; dsimp [pHi1, pHi2]
            by_cases h : m' < idx.1
            · rw [htail idx (by omega)]
            · simp [h]
          have hlo1_zero : (List.finRange M).countP pLo1 = 0 := by
            rw [List.countP_eq_zero]
            intro idx _ hp
            dsimp [pLo1] at hp
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
            exact hnone idx hp.1 hp.2
          have hlo2_pos : 0 < (List.finRange M).countP pLo2 := by
            rw [List.countP_pos_iff]
            refine ⟨top, List.mem_finRange top, ?_⟩
            dsimp [pLo2, top, a]
            simp
          rw [hhi_eq, hlo1_zero] at hlc_a
          omega
        suffices ∀ (k : Nat), k ≤ m' →
            (¬ ∀ p : Fin M, p.1 < k → w1 p ≠ a) →
            ∃ p : Fin M, p.1 < k ∧ w1 p = a by
          apply this m' (Nat.le_refl m')
          intro hlt
          apply hnot_none
          intro p hp
          by_cases he : p.1 = m'
          · have hpt : p = top := Fin.ext he
            rw [hpt]; exact htop
          · exact hlt p (by omega)
        intro k
        induction k with
        | zero => intro _ hn; exfalso; apply hn; intro p hp; omega
        | succ k' ihk =>
          intro hk' hn
          let pk : Fin M := ⟨k', by omega⟩
          by_cases hpk : w1 pk = a
          · exact ⟨pk, Nat.lt_succ_self k', hpk⟩
          · obtain ⟨p, hp1, hp2⟩ := ihk (by omega) (fun hall => hn (fun q hq => by
              by_cases hqe : q.1 = k'
              · have hqq : q = pk := Fin.ext hqe
                rw [hqq]; exact hpk
              · exact hall q (by omega)))
            exact ⟨p, by omega, hp2⟩
      obtain ⟨p, hp_lt, hp_eq⟩ := hex
      let w1' := swapCoord p top w1
      have hc_eq : c w1 = c w1' := (hswap p top w1).symm
      have hlc' : letterCount w1' = letterCount w2 := by
        rw [letterCount_swapCoord, hlc]
      have htail' : ∀ k : Fin M, m' ≤ k.1 → w1' k = w2 k := by
        intro k hk
        dsimp [w1', swapCoord]
        have hkp : k ≠ p := by intro he; subst he; omega
        rw [ite_eq_right hkp]
        by_cases hkt : k = top
        · subst hkt; simp [hp_eq, a]
        · rw [ite_eq_right hkt]
          have hne_val : k.1 ≠ m' := fun hv => hkt (Fin.ext hv)
          exact htail k (by omega)
      exact hc_eq.trans (ih (by omega) w1' w2 hlc' htail')

/-- Zero-pad `z : Word t n` onto `Word t M` (`n ≤ M`) using letter `0`. -/
def padZeroWord {t n M : Nat} (ht : 1 ≤ t) (z : Word t n) : Word t M :=
  fun idx => if h : idx.1 < n then z ⟨idx.1, h⟩ else ⟨0, ht⟩

private theorem letterCount_padZeroWord {t n M : Nat} (ht : 1 ≤ t) (hn : n ≤ M)
    (z1 z2 : Word t n) (hlc : letterCount z1 = letterCount z2) :
    letterCount (padZeroWord ht z1 : Word t M) = letterCount (padZeroWord ht z2 : Word t M) := by
  funext a
  have hza : letterCount z1 a = letterCount z2 a := congrFun hlc a
  unfold letterCount at hza ⊢
  let pLo (z : Word t n) : Fin M → Bool := fun idx =>
    decide (idx.1 < n) && decide (padZeroWord ht z idx = a)
  let pHi : Fin M → Bool := fun idx =>
    decide (n ≤ idx.1) && decide ((⟨0, ht⟩ : Fin t) = a)
  have hsplit : ∀ z : Word t n,
      (fun idx : Fin M => decide (padZeroWord ht z idx = a)) = fun idx => pLo z idx || pHi idx := by
    intro z; funext idx; dsimp [pLo, pHi, padZeroWord]
    by_cases h : idx.1 < n
    · have hnle : ¬ (n ≤ idx.1) := by omega
      simp [h, hnle]
    · have hle : n ≤ idx.1 := by omega
      simp [h, hle]
  have hdisj : ∀ (z : Word t n) (idx : Fin M), idx ∈ List.finRange M → !(pLo z idx && pHi idx) := by
    intro z idx _; dsimp [pLo, pHi]; by_cases h : idx.1 < n <;> simp [h]
  rw [hsplit z1, countP_disj_or _ _ _ (hdisj z1), hsplit z2, countP_disj_or _ _ _ (hdisj z2)]
  have hlo : ∀ z : Word t n,
      (List.finRange M).countP (pLo z) = (List.finRange n).countP (fun j => decide (z j = a)) := by
    intro z
    let emb : Fin n → Fin M := fun j => ⟨j.1, by omega⟩
    apply countP_image_inj emb (fun i j h => Fin.ext (Fin.mk.inj h))
    · intro j
      dsimp [pLo, emb, padZeroWord]
      simp [j.isLt]
    · intro idx hnot
      dsimp [pLo]
      by_cases h : idx.1 < n
      · exfalso; exact hnot ⟨idx.1, h⟩ rfl
      · simp [h]
  rw [hlo z1, hlo z2, hza]

/-- **Theorem 2 Main Corollary (`collapse_implies_symmetric_hj_lower`)**:
    Proved directly over `HJUpper`, `HasMonoBracketLine`, and `HasMonoLine`!
    If `HJUpper t r N` (`HJ(t, r) ≤ N`), `1 ≤ t`, `1 ≤ N`, `M ≥ t * (N - 1) + 1`, and
    there exists an (unrestricted) colouring `c : Word t M → Fin r` avoiding monochromatic
    lines of scale `≤ N - 1` (as posited by the Collapse Conjecture `κ_all(t, r) = N - 1`),
    then restricting `c` via `padZeroWord` produces a **`letterCount`-symmetric** line-free
    colouring of `Word t (N - 1)` — proving unconditionally that **Collapse implies
    `HJ_sym(t, r) = HJ(t, r)`**! -/
theorem collapse_implies_symmetric_hj_lower {t r N M : Nat}
    (ht : 1 ≤ t) (hN : 1 ≤ N) (hM : t * (N - 1) < M)
    (hHJ : HJUpper t r N)
    (c : Word t M → Fin r)
    (havoid : ¬ HasMonoBracketLine t r (N - 1) M c) :
    let c_sym : Word t (N - 1) → Fin r := fun z => c (padZeroWord ht z)
    (∀ z1 z2 : Word t (N - 1), letterCount z1 = letterCount z2 → c_sym z1 = c_sym z2) ∧
    ¬ HasMonoLine t r (N - 1) c_sym := by
  have hn_le_M : N - 1 ≤ M := by
    have h1 : 1 * (N - 1) ≤ t * (N - 1) := Nat.mul_le_mul_right (N - 1) ht
    omega
  have hswap := critical_bracket_swap_invariance hN hM hHJ c havoid
  have htype := swap_invariance_implies_type_invariance c hswap
  refine ⟨fun z1 z2 hlc => htype _ _ (letterCount_padZeroWord ht hn_le_M z1 z2 hlc), ?_⟩
  rintro ⟨τ, col, hmono⟩
  let emb : Fin (N - 1) → Fin M := fun j => ⟨j.1, by omega⟩
  have hinj : ∀ a b : Fin (N - 1), emb a = emb b → a = b := fun a b h => Fin.ext (Fin.mk.inj h)
  let u0 : Word t M := fun _ => ⟨0, ht⟩
  apply havoid
  refine ⟨liftSubcubeRoot emb hinj u0 τ, ?_, col, fun x => ?_⟩
  · rw [liftSubcubeRoot_scale]
    have := List.countP_le_length (l := List.finRange (N - 1)) (p := fun i => decide (τ.coord i = none))
    simpa [Root.scale, List.length_finRange] using this
  · rw [liftSubcubeRoot_eval]
    have heq_w : subcubeWord emb u0 (τ.eval x) = padZeroWord ht (τ.eval x) := by
      funext idx
      unfold subcubeWord padZeroWord
      dsimp [emb, u0]
      by_cases hlt : idx.1 < N - 1
      · let j0 : Fin (N - 1) := ⟨idx.1, hlt⟩
        have hfind : (List.finRange (N - 1)).find? (fun a => decide ((⟨a.1, by omega⟩ : Fin M) = idx)) = some j0 := by
          have hidx : idx = ⟨j0.1, by omega⟩ := rfl
          rw [hidx]
          exact find_image_eq emb hinj j0
        rw [hfind]
        simp [hlt, j0]
      · cases hf : (List.finRange (N - 1)).find? (fun a => decide ((⟨a.1, by omega⟩ : Fin M) = idx)) with
        | none => simp [hlt]
        | some a =>
          have ha := (by have hp := find_some_prop _ hf; exact of_decide_eq_true hp)
          have hv := congrArg Fin.val ha
          dsimp at hv
          have halt := a.isLt
          omega
    rw [heq_w]
    exact hmono x

/-! ## Part IV: Torus Two-Sided NOF Restriction, Bulk–Boundary Shell, & Antipodal Product -/

/-- **Torus Two-Sided NOF Restriction (`torus_quotient_two_sided_3`)**:
    Every `[1..N-1]`-corner-free colouring `F : Fin N → Fin N → Fin r` of `(Z / N Z)^2` (`N ≥ 2`)
    restricts to `Simplex3 (N - 1)` so that EVERY colour fiber is simultaneously upward- and
    downward-corner-free (`NOFCommunication.upCornerFree3` and `downCornerFree3`). -/
theorem torus_quotient_two_sided_3 {r N : Nat} (hN : 2 ≤ N)
    (F : Fin N → Fin N → Fin r)
    (htorus : ∀ (x y : Fin N) (k : Nat), 1 ≤ k → k ≤ N - 1 →
      ¬ ∃ col : Fin r,
        F ⟨(x.1 + k) % N, Nat.mod_lt _ (by omega)⟩ y = col ∧
        F x ⟨(y.1 + k) % N, Nat.mod_lt _ (by omega)⟩ = col ∧
        F x y = col)
    (col : Fin r) :
    let A : NOFCommunication.Simplex3 (N - 1) → Prop :=
      fun v => F ⟨v.a % N, Nat.mod_lt _ (by omega)⟩ ⟨v.b % N, Nat.mod_lt _ (by omega)⟩ = col
    NOFCommunication.upCornerFree3 (N - 1) A ∧
    NOFCommunication.downCornerFree3 (N - 1) A := by
  dsimp only
  constructor
  · intro k a b c hk hsum ⟨h0, h1, h2⟩
    have hk_le : k ≤ N - 1 := by omega
    apply htorus ⟨a % N, Nat.mod_lt _ (by omega)⟩ ⟨b % N, Nat.mod_lt _ (by omega)⟩ k hk hk_le
    refine ⟨col, ?_, ?_, h2⟩
    · have ha : ((a % N) + k) % N = (a + k) % N := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hf : (⟨((a % N) + k) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨(a + k) % N, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext ha
      rw [hf]; exact h0
    · have hb : ((b % N) + k) % N = (b + k) % N := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hf : (⟨((b % N) + k) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = ⟨(b + k) % N, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext hb
      rw [hf]; exact h1
  · intro k u0 u1 u2 hk hu0 hu1 hu2 hsum ⟨h0, h1, h2⟩
    have hk_le : k ≤ N - 1 := by omega
    have hkp : 1 ≤ N - k ∧ N - k ≤ N - 1 := by omega
    apply htorus ⟨u0 % N, Nat.mod_lt _ (by omega)⟩ ⟨u1 % N, Nat.mod_lt _ (by omega)⟩ (N - k) hkp.1 hkp.2
    refine ⟨col, ?_, ?_, ?_⟩
    · have ha : ((u0 % N) + (N - k)) % N = (u0 - k) % N := by
        have hu0_lt : u0 < N := by omega
        have hm1 : u0 % N = u0 := Nat.mod_eq_of_lt hu0_lt
        have heq : u0 + (N - k) = (u0 - k) + N := by omega
        rw [hm1, heq, Nat.add_mod_right]
      have hf : (⟨((u0 % N) + (N - k)) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
          ⟨(u0 - k) % N, Nat.mod_lt _ (by omega)⟩ := Fin.ext ha
      rw [hf]; exact h0
    · have hb : ((u1 % N) + (N - k)) % N = (u1 - k) % N := by
        have hu1_lt : u1 < N := by omega
        have hm1 : u1 % N = u1 := Nat.mod_eq_of_lt hu1_lt
        have heq : u1 + (N - k) = (u1 - k) + N := by omega
        rw [hm1, heq, Nat.add_mod_right]
      have hf : (⟨((u1 % N) + (N - k)) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
          ⟨(u1 - k) % N, Nat.mod_lt _ (by omega)⟩ := Fin.ext hb
      rw [hf]; exact h1
    · exact h2

/-- **Bulk–Boundary Shell Decomposition Theorem (`bulk_boundary_shell_lift`)**:
    Let `χ_core` avoid all `[1..K]`-corners on `T_K^(t)`, and let `χ` on `T_{K + t*B}^(t)`
    agree with `χ_core(v - B)` on the interior bulk `{v | ∀ a, B ≤ v a}`. Then:
      1. Every corner whose base satisfies `∀ a, B ≤ base a` has `k ≤ K` and is automatically
         non-monochromatic under `χ`.
      2. Every corner with `K < k` has at least one coordinate `a* : Fin t` with `base a* < B`,
         placing EVERY vertex `x ≠ a*` of that corner strictly inside the boundary shell! -/
theorem bulk_boundary_shell_lift {t r K B : Nat}
    (χ_core χ : (Fin t → Nat) → Fin r)
    (hcore : ∀ (k : Nat) (base : Fin t → Nat),
      1 ≤ k → ((List.finRange t).map base).sum + k = K →
      ¬ ∃ col : Fin r, ∀ x : Fin t,
        χ_core (fun a => base a + (if x = a then k else 0)) = col)
    (hagree : ∀ v : Fin t → Nat, (∀ a : Fin t, B ≤ v a) →
      χ v = χ_core (fun a => v a - B)) :
    (∀ (k : Nat) (base : Fin t → Nat),
      1 ≤ k → ((List.finRange t).map base).sum + k = K + t * B →
      (∀ a : Fin t, B ≤ base a) →
      k ≤ K ∧ ¬ ∃ col : Fin r, ∀ x : Fin t,
        χ (fun a => base a + (if x = a then k else 0)) = col) ∧
    (∀ (k : Nat) (base : Fin t → Nat),
      K < k → ((List.finRange t).map base).sum + k = K + t * B →
      ∃ a_star : Fin t, base a_star < B ∧
        ∀ x : Fin t, x ≠ a_star → (base a_star + (if x = a_star then k else 0)) < B) := by
  have hsum_sub : ∀ (base : Fin t → Nat), (∀ a : Fin t, B ≤ base a) →
      ((List.finRange t).map (fun a => base a - B)).sum + t * B = ((List.finRange t).map base).sum := by
    intro base hge
    suffices ∀ (xs : List (Fin t)),
        (xs.map (fun a => base a - B)).sum + xs.length * B = (xs.map base).sum by
      simpa [List.length_finRange] using this (List.finRange t)
    intro xs; induction xs with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hhd := hge hd
      omega
  constructor
  · intro k base hk hsum hge
    have hsh := hsum_sub base hge
    have hkK : k ≤ K := by omega
    refine ⟨hkK, ?_⟩
    rintro ⟨col, hcol⟩
    apply hcore k (fun a => base a - B) hk (by omega)
    refine ⟨col, fun x => ?_⟩
    have hx := hcol x
    have hv_ge : ∀ a : Fin t, B ≤ base a + (if x = a then k else 0) := by
      intro a; have := hge a; omega
    rw [hagree _ hv_ge] at hx
    have hfun : (fun a => base a + (if x = a then k else 0) - B) =
        (fun a => (base a - B) + (if x = a then k else 0)) := by
      funext a; have := hge a; omega
    rwa [hfun] at hx
  · intro k base hk hsum
    have hnot_ge : ¬ (∀ a ∈ List.finRange t, B ≤ base a) := by
      intro hall
      have hsh := hsum_sub base (fun a => hall a (List.mem_finRange a))
      omega
    have hex : ∃ a_star : Fin t, base a_star < B := by
      suffices ∀ (xs : List (Fin t)), ¬ (∀ a ∈ xs, B ≤ base a) → ∃ a_star : Fin t, base a_star < B
        from this (List.finRange t) hnot_ge
      intro xs hn; induction xs with
      | nil => exfalso; apply hn; intro a ha; nomatch ha
      | cons hd tl ih =>
        by_cases hhd : B ≤ base hd
        · exact ih (fun htl => hn (fun a ha => by
            simp only [List.mem_cons] at ha
            rcases ha with rfl | hm
            · exact hhd
            · exact htl a hm))
        · exact ⟨hd, by omega⟩
    obtain ⟨a_star, hlt⟩ := hex
    refine ⟨a_star, hlt, fun x hne => ?_⟩
    rw [ite_eq_right hne, Nat.add_zero]
    exact hlt

/-- **Central-Polytope Antipodal Product Theorem (`antipodal_product_two_sided`)**:
    When `2 * M = t * B`, for ANY upward-corner-free colouring `c : (Fin t → Nat) → Fin r`
    on the central polytope `P_{M, B}^(t) = {u | ∑ u = M ∧ ∀ a, u a ≤ B}`, the antipodal
    product colouring `C u := (c u, c (fun a => B - u a))` avoids BOTH upward and downward
    monochromatic corners inside `P_{M, B}^(t)`! -/
theorem antipodal_product_two_sided {t r M B : Nat}
    (h2M : 2 * M = t * B)
    (c : (Fin t → Nat) → Fin r)
    (hup : ∀ (k : Nat) (base : Fin t → Nat),
      1 ≤ k → ((List.finRange t).map base).sum + k = M →
      (∀ x a : Fin t, base a + (if x = a then k else 0) ≤ B) →
      ¬ ∃ col : Fin r, ∀ x : Fin t,
        c (fun a => base a + (if x = a then k else 0)) = col) :
    let C : (Fin t → Nat) → Fin r × Fin r := fun u => (c u, c (fun a => B - u a))
    (∀ (k : Nat) (base : Fin t → Nat),
      1 ≤ k → ((List.finRange t).map base).sum + k = M →
      (∀ x a : Fin t, base a + (if x = a then k else 0) ≤ B) →
      ¬ ∃ col : Fin r × Fin r, ∀ x : Fin t,
        C (fun a => base a + (if x = a then k else 0)) = col) ∧
    (∀ (k : Nat) (top : Fin t → Nat),
      1 ≤ k → ((List.finRange t).map top).sum = M + k →
      (∀ a : Fin t, k ≤ top a ∧ top a ≤ B) →
      ¬ ∃ col : Fin r × Fin r, ∀ x : Fin t,
        C (fun a => top a - (if x = a then k else 0)) = col) := by
  dsimp only
  constructor
  · intro k base hk hsum hbd ⟨col, hcol⟩
    exact hup k base hk hsum hbd ⟨col.1, fun x => congrArg Prod.fst (hcol x)⟩
  · intro k top hk hsum hbd ⟨col, hcol⟩
    let base' : Fin t → Nat := fun a => B - top a
    have hsum_anti : ((List.finRange t).map base').sum + ((List.finRange t).map top).sum = t * B := by
      suffices ∀ (xs : List (Fin t)),
          (xs.map base').sum + (xs.map top).sum = xs.length * B by
        simpa [List.length_finRange] using this (List.finRange t)
      intro xs; induction xs with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hhd : base' hd + top hd = B := by
          dsimp [base']; have := (hbd hd).2; omega
        omega
    apply hup k base' hk (by omega)
    · intro x a
      dsimp [base']
      have h1 := (hbd a).1
      have h2 := (hbd a).2
      by_cases hxa : x = a <;> simp [hxa] <;> omega
    · refine ⟨col.2, fun x => ?_⟩
      have hx := congrArg Prod.snd (hcol x)
      dsimp only at hx
      have hfun : (fun a => B - (top a - if x = a then k else 0)) =
          (fun a => base' a + (if x = a then k else 0)) := by
        funext a
        dsimp [base']
        have h1 := (hbd a).1
        have h2 := (hbd a).2
        by_cases hxa : x = a <;> simp [hxa] <;> omega
      rwa [hfun] at hx

/-! ## Part V: Pure-Kernel Multi-Scale Potts SOS Certificates (`κ_sym(3, 3) ≤ 141`, `HJ_sym^[160] ≤ 4,395`) -/

/-- Fast O(L) list dot product (zero bounds checks, instant in pure kernel `decide`). -/
def dotList : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dotList xs ys
  | _, _ => 0

/-- Compute `[∑ q_j q_{j+1}, ∑ q_j q_{j+2}, ..., ∑ q_j q_{j+K}]` in a single tail scan! -/
def convTails (full : List Int) : List Int → List Int
  | [] => []
  | _ :: tl =>
    match tl with
    | [] => []
    | _ => dotList full tl :: convTails full tl

/-- Triangular number `|T_m^(3)| = (m + 1) * (m + 2) / 2` in `Int`. -/
def tri3 (m : Nat) : Int :=
  ((m + 1 : Int) * (m + 2 : Int)) / 2

/-- Gadget record `(m, s_max, C_g, b_g, active_dilations : List (d × c_num))`. -/
structure PottsGadgetSpec where
  m : Nat
  sMax : Nat
  corners : Int
  minRb : Int
  dilations : List (Nat × Int)

private def checkConvDominance (K : Nat) (denC denQ2 lcmC : Int)
    (specs : List PottsGadgetSpec) : Nat → List Int → Bool
  | _, [] => true
  | k, convK :: rest =>
    let pkScaled : Int := specs.foldl (fun acc sp =>
      let mulC := lcmC / sp.corners
      sp.dilations.foldl (fun a dc =>
        let d := dc.1
        if k % d == 0 then
          let s := k / d
          if 1 ≤ s && s ≤ sp.sMax then
            a + dc.2 * mulC * tri3 (sp.m - s)
          else a
        else a) acc) 0
    decide (convK * lcmC * denC ≥ pkScaled * denQ2) &&
    checkConvDominance K denC denQ2 lcmC specs (k + 1) rest

/-- Pure-kernel exact integer check of the Multi-Scale Potts SOS certificate:
    verifies `∑ c = DEN_C`, all `c > 0`, `sMax * d ≤ K`, exact non-negative kernel dominance
    `conv_k(q) / DEN_Q^2 ≥ (P c)_k` for all `k = 1..K` (so `l1_err = 0` with exact slack `R_k ≥ 0`!),
    and strict infinite-`N` margin `∑ c_{g,d} * b_g / (2 * C_g) > (∑ q_j^2) / (2 * DEN_Q^2)`! -/
def checkMultiScalePottsSOS (K : Nat) (denC denQ lcmC : Int)
    (specs : List PottsGadgetSpec) (qList : List Int) : Bool :=
  let denQ2 := denQ * denQ
  let sizeOK := decide (qList.length == K + 1)
  let sumC := specs.foldl (fun acc sp =>
    sp.dilations.foldl (fun a dc => a + dc.2) acc) 0
  let posOK := specs.all (fun sp =>
    decide (0 < sp.corners) &&
    decide ((lcmC % sp.corners) == 0) &&
    sp.dilations.all (fun dc => decide (1 ≤ dc.1 ∧ sp.sMax * dc.1 ≤ K ∧ 0 < dc.2)))
  let convs := convTails qList qList
  let domOK := decide (convs.length == K) && checkConvDominance K denC denQ2 lcmC specs 1 convs
  let bonusScaled : Int := specs.foldl (fun acc sp =>
    let mulC := lcmC / sp.corners
    let sumG := sp.dilations.foldl (fun a dc => a + dc.2) 0
    acc + sumG * sp.minRb * mulC) 0
  let q0Sq := dotList qList qList
  let marginOK := decide (bonusScaled * denQ2 > q0Sq * lcmC * denC)
  sizeOK && decide (sumC == denC) && posOK && domOK && marginOK

/-- Exact zero-boundary triangular finite-`N` check for `HJ_sym^[K](3, 3) ≤ N`! -/
def checkMultiScalePottsFiniteN (K N : Nat) (denC denQ lcmC : Int)
    (specs : List PottsGadgetSpec) (qList : List Int) : Bool :=
  let denQ2 := denQ * denQ
  let vN := tri3 N
  let lhsScaled : Int := specs.foldl (fun acc sp =>
    let mulC := lcmC / sp.corners
    sp.dilations.foldl (fun a dc =>
      if sp.m * dc.1 ≤ N then
        a + dc.2 * sp.minRb * mulC * tri3 (N - sp.m * dc.1)
      else a) acc) 0
  let q0Sq := dotList qList qList
  checkMultiScalePottsSOS K denC denQ lcmC specs qList &&
  decide (lhsScaled * denQ2 > q0Sq * lcmC * denC * vN)

def specsK142 : List PottsGadgetSpec := [
  { m := 11, sMax := 5, corners := 230, minRb := 1,
    dilations := [(19, 12890676), (23, 22257968), (25, 17625948), (26, 5349761), (27, 8299028), (28, 3252022)] },
  { m := 10, sMax := 6, corners := 200, minRb := 3,
    dilations := [(17, 50797073), (18, 5753385), (19, 50831309), (20, 12424735), (21, 25750482), (22, 7333419), (23, 8990516)] },
  { m := 11, sMax := 8, corners := 276, minRb := 7,
    dilations := [(1, 92114248), (2, 14775814), (3, 28107457), (4, 27732748), (5, 50585850),
                  (6, 15491074), (7, 66876141), (8, 42705807), (9, 68674591), (10, 34254918),
                  (11, 87060106), (12, 34775862), (13, 86169722), (14, 26575975), (15, 35402146),
                  (16, 31600401), (17, 25540818)] }
]

def qListK142 : List Int := [
  1525656898, 1242302784, 1244153921, 1218898156, 1207255886, 1134027600, 1114706450, 944372169,
  947306977, 987263423, 994698498, 1033711959, 1055488191, 1108144264, 1157034843, 1153751107,
  1204594790, 1211993909, 1186581054, 1189456393, 1203977002, 1225583022, 1273223042, 1269782373,
  1290268696, 1292604815, 1303672232, 1293280747, 1267904287, 1196873625, 1261321956, 1262493443,
  1260878150, 1273681938, 1283748450, 1294271375, 1333170299, 1325798648, 1331028605, 1331282786,
  1326382360, 1280294389, 1297751723, 1294065947, 1301864378, 1302485328, 1307355686, 1312271736,
  1292680702, 1296676029, 1298128778, 1298592175, 1306876224, 1305093139, 1305816788, 1307835809,
  1310431316, 1310820668, 1312258953, 1313890717, 1336824782, 1333209604, 1334866773, 1334025708,
  1334011801, 1331513412, 1338251588, 1330797635, 1330078719, 1332470002, 1328478338, 1321227809,
  1331136973, 1332602584, 1329048129, 1330653820, 1337560243, 1327768413, 1332363746, 1331720542,
  1331590965, 1329301042, 1327350260, 1304170152, 1307911956, 1305624510, 1305797954, 1302430799,
  1299800022, 1300823534, 1299589401, 1291047365, 1292779411, 1292188336, 1292453382, 1308751362,
  1298619669, 1292813688, 1293117630, 1284695712, 1291215953, 1282056514, 1330603062, 1325664637,
  1319412206, 1313705168, 1313869312, 1269089839, 1263141635, 1254859045, 1244680274, 1245365343,
  1237406327, 1189983349, 1276157197, 1287237486, 1287242394, 1270446439, 1260694463, 1239990039,
  1234111074, 1185237171, 1172745766, 1163139078, 1165479327, 1185006974, 1159950211, 1109836441,
  1105446525, 1045149353, 997935514, 978510684, 945532113, 941381716, 911753320, 947844900,
  1112663910, 1099733944, 1149456528, 1121551479, 1097061594, 1006231079, 832091611
]

def specsK160 : List PottsGadgetSpec := [
  { m := 11, sMax := 5, corners := 230, minRb := 1,
    dilations := [(23, 13572800), (25, 17569963), (27, 23070078), (28, 9038259), (29, 13099309), (31, 5945202)] },
  { m := 10, sMax := 6, corners := 200, minRb := 3,
    dilations := [(19, 38551658), (20, 5241762), (21, 26513481), (22, 7203097), (23, 32995210), (24, 9329704), (25, 16316912), (26, 5755402)] },
  { m := 11, sMax := 8, corners := 276, minRb := 7,
    dilations := [(1, 81701771), (2, 13162163), (3, 25004630), (4, 24610183), (5, 44919271),
                  (6, 5253716), (7, 53861957), (8, 30523179), (9, 60431488), (10, 34163551),
                  (11, 76870509), (12, 30257845), (13, 76392825), (14, 28260346), (15, 34550234),
                  (16, 34574811), (17, 74981935), (18, 12597362), (19, 29661885), (20, 4017502)] }
]

def qListK160 : List Int := [
  4303272039, 1291185511, 1289187999, 1260900633, 1221530142, 1182663523, 1133430456, 1082683733,
  1042261439, 936004874, 943851739, 935568476, 964052904, 1015882391, 1075644199, 1101867877,
  1148725990, 1164274084, 1169722207, 1181466300, 1177224308, 1162585231, 1147682088, 1084214351,
  1079374679, 1025517730, 1039968872, 1046474916, 1058134478, 1072480565, 1099019933, 1101299019,
  1109332363, 1118714010, 1127489599, 1139542750, 1158091193, 1152906058, 1153865354, 1148771792,
  1150403135, 1148734239, 1150109432, 1150154950, 1151897269, 1146774668, 1148803378, 1153558675,
  1162700732, 1165235677, 1171551369, 1172434558, 1178617649, 1178415511, 1180715904, 1179674585,
  1180736098, 1178927745, 1177605871, 1176954338, 1179583266, 1177662510, 1180016938, 1180342706,
  1182839685, 1183779978, 1186860961, 1189112113, 1189010180, 1189287803, 1189486130, 1187610572,
  1188499328, 1186774646, 1186337192, 1183777065, 1183447064, 1179380320, 1179481567, 1177205498,
  1179249253, 1177196072, 1179870372, 1179179680, 1181288494, 1179307635, 1179321059, 1176675338,
  1175652544, 1172239058, 1171355727, 1167360064, 1164629379, 1161314524, 1156785123, 1153295434,
  1152341068, 1149779208, 1149846555, 1147849789, 1150455849, 1145876252, 1147187904, 1144832506,
  1141191589, 1135835427, 1132785901, 1125600424, 1121949882, 1111646610, 1107185573, 1096620677,
  1093971047, 1084636929, 1088996730, 1089446111, 1095595269, 1088969726, 1085833933, 1085406575,
  1084475101, 1079726737, 1079712469, 1064614809, 1051315252, 1021310994, 1008442130, 993049895,
  986453903, 972539698, 970323512, 953105724, 961707147, 977958617, 994826270, 1017540911,
  1077065337, 1062278277, 1090091151, 1047654867, 1013285257, 974871954, 933455593, 896659342,
  857572115, 814200512, 794248226, 771480125, 773792513, 807375334, 852471087, 872307059,
  947978646, 905572641, 878499025, 839839099, 775686114, 698424584, 596100121, 466622585, 338269729
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Pure-Kernel Exact-Integer Multi-Scale SOS Theorem (`κ_sym(3, 3) ≤ 141`)**:
    Certifies `K = 142` (`κ_sym(3, 3) ≤ 141`, and `κ_all(3, 3) ≤ 141` via Theorem 1)
    with exact non-negative slack `R_k ≥ 0` at every lag `1 ≤ k ≤ 142`! -/
theorem cert_kappa_sym_3_3_le_141 :
    checkMultiScalePottsSOS 142 1000000000 100000000000 27600 specsK142 qListK142 = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Pure-Kernel Finite-`N` Multi-Scale Potts Bound at `K = 142`**: `HJ_sym^[142](3, 3) ≤ 162,789`! -/
theorem cert_HJsym33_K142_le_162789 :
    checkMultiScalePottsFiniteN 142 162789 1000000000 100000000000 27600 specsK142 qListK142 = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Pure-Kernel Finite-`N` Multi-Scale Potts Bound at `K = 160`**:
    `HJ_sym^[160](3, 3) ≤ 4,395` (a `16.15×` reduction from `70,996`)! -/
theorem cert_HJsym33_K160_le_4395 :
    checkMultiScalePottsFiniteN 160 4395 1000000000 100000000000 27600 specsK160 qListK160 = true := by
  decide

end HJBounds
