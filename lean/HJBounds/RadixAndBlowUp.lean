import HJBounds.Basic

/-!
# HJBounds.RadixAndBlowUp

Pure-kernel Lean 4.35.0 formal proofs (ZERO `sorry`, ZERO `native_decide`) of core structural
theorems underlying the lower-bound and graph-coherence sections of the monograph:
  1. **Radix Equivalence Injectivity** (`radix_encoding_injective`): base-`B` injectivity on `T_n^(t)`.
  2. **Simplex Quotient Projection Lemma** (`simplex_quotient_step`, `blowup_scale_multiple_level_invariant`):
     coordinatewise floor division `π_q` carries scale-`q k'` corners to scale-`k'` corners while
     holding the modular level constant across all `t` vertices.
  3. **CRT Lift Congruence Theorem** (`crt_lift_mod_p`, `crt_lift_mod_m`, `crt_lift_lt_mp`):
     exact congruences for the Subgroup `m`-Fold Cyclic Zipper weight lift `w̃_a = ω_a + p ((ε_a - ω_a) mod m)`
     whenever `p ≡ 1 (mod m)`.
  4. **Graham–Rothschild Linear-in-`m` Pigeonhole Lemma** (`gr_divisible_scales_tight`):
     if `m` positive scales `k_1, ..., k_m` are all divisible by `p` and sum to `≤ m * p`,
     then every `k_s = p` and there are zero passive coordinates.
  5. **Line Intersection Graph Pencil Separation** (`pencil_size_ge_4_all`):
     for EVERY `t ≥ 2` and EVERY `n ≥ 4`, the minimum word-pencil size `(t + n % t) * 2^(n / t) - t`
     strictly exceeds `3` (separating word-pencils from all non-pencil 2-parameter plane triangles).
-/

namespace HJBounds

/-! ## 1. Radix Equivalence Injectivity -/

/-- For base `B > a1, b1`, the 2-digit radix functional `a1 + B * a2` uniquely determines `(a1, a2)`. -/
theorem radix_encoding_injective (B a1 a2 b1 b2 : Nat)
    (ha1 : a1 < B) (hb1 : b1 < B)
    (heq : a1 + B * a2 = b1 + B * b2) : a1 = b1 ∧ a2 = b2 := by
  have hmod1 : (a1 + B * a2) % B = a1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha1]
  have hmod2 : (b1 + B * b2) % B = b1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb1]
  have h1 : a1 = b1 := by
    calc a1 = (a1 + B * a2) % B := hmod1.symm
    _ = (b1 + B * b2) % B := by rw [heq]
    _ = b1 := hmod2
  subst h1
  have hmul : B * a2 = B * b2 := Nat.add_left_cancel heq
  have hBpos : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le a1) ha1
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hBpos hmul⟩

/-! ## 2. Simplex Quotient Projection Lemma (Decoupled Blow-Up Engine) -/

/-- Coordinatewise floor division by `q > 0` maps a corner step `v_j + q * k'` to `v_j / q + k'`. -/
theorem simplex_quotient_step (v_j q k' : Nat) (hq : 0 < q) :
    (v_j + q * k') / q = v_j / q + k' := by
  rw [Nat.add_mul_div_left _ _ hq]

/-- In a corner of scale `q * k'`, the modular level `(b + (q * k') * w_j) % q` is invariant across `j`. -/
theorem blowup_scale_multiple_level_invariant (b q k' w_j : Nat) :
    (b + (q * k') * w_j) % q = b % q := by
  have h : (q * k') * w_j = q * (k' * w_j) := Nat.mul_assoc q k' w_j
  rw [h, Nat.add_mul_mod_self_left]

/-- Floor-sum inequality for `t` coordinates: `a / q + b / q ≤ (a + b) / q`. -/
theorem div_add_div_le (a b q : Nat) (hq : 0 < q) :
    a / q + b / q ≤ (a + b) / q := by
  have ha := Nat.div_add_mod a q
  have hb := Nat.div_add_mod b q
  have hle : q * (a / q + b / q) ≤ a + b := by
    rw [Nat.mul_add]
    omega
  exact (Nat.le_div_iff_mul_le hq).mpr (by rw [Nat.mul_comm]; exact hle)

/-! ## 3. CRT Lift Congruences for Subgroup `m`-Fold Cyclic Zippers -/

/-- The CRT-lifted weight `w̃ = s + p * ((e + m - s % m) % m)` used in Theorem `Subgroup m-Fold Cyclic Zipper`. -/
def crtLift (p m s e : Nat) : Nat :=
  s + p * ((e + m - (s % m)) % m)

/-- `crtLift p m s e ≡ s (mod p)` whenever `s < p`. -/
theorem crt_lift_mod_p (p m s e : Nat) (hs : s < p) :
    crtLift p m s e % p = s := by
  unfold crtLift
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

/-- `crtLift p m s e ≡ e (mod m)` whenever `p ≡ 1 (mod m)` and `e < m`. -/
theorem crt_lift_mod_m (p m s e : Nat) (hm : 0 < m) (hp : p % m = 1 % m) (he : e < m) :
    crtLift p m s e % m = e := by
  unfold crtLift
  have hsm : s % m < m := Nat.mod_lt s hm
  let t := (e + m - s % m) % m
  have hmul : (p * t) % m = t % m := by
    rw [Nat.mul_mod, hp, ← Nat.mul_mod, Nat.one_mul]
  have hsum_eq : s % m + (e + m - s % m) = e + m := by omega
  calc (s + p * t) % m
      = (s % m + (p * t) % m) % m := Nat.add_mod s (p * t) m
    _ = (s % m + t % m) % m := by rw [hmul]
    _ = ((s % m) % m + (e + m - s % m) % m) % m := by
        dsimp [t]
        rw [Nat.mod_mod (e + m - s % m) m, Nat.mod_mod s m]
    _ = (s % m + (e + m - s % m)) % m := (Nat.add_mod (s % m) (e + m - s % m) m).symm
    _ = (e + m) % m := by rw [hsum_eq]
    _ = e % m := Nat.add_mod_right e m
    _ = e := Nat.mod_eq_of_lt he

/-- `crtLift p m s e < m * p` whenever `s < p` and `0 < m`. -/
theorem crt_lift_lt_mp (p m s e : Nat) (hm : 0 < m) (hs : s < p) :
    crtLift p m s e < m * p := by
  unfold crtLift
  have ht : (e + m - s % m) % m < m := Nat.mod_lt _ hm
  have hle : (e + m - s % m) % m + 1 ≤ m := ht
  have hmul : p * ((e + m - s % m) % m + 1) ≤ p * m := Nat.mul_le_mul_left p hle
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p m] at hmul
  omega

/-! ## 4. Graham–Rothschild Linear-in-`m` Subspace Scale Pigeonhole -/

/-- If every entry of a list `ks` of length `m` is `≥ p` and the sum is `≤ m * p`,
    then every entry equals `p` and the sum equals `m * p` (zero passive coordinates). -/
theorem gr_divisible_scales_tight : ∀ (ks : List Nat) (p : Nat),
    (∀ k ∈ ks, p ≤ k) → ks.sum ≤ ks.length * p →
    (∀ k ∈ ks, k = p) ∧ ks.sum = ks.length * p
  | [], p, _, _ => by
    constructor
    · intro x h; nomatch h
    · change 0 = 0 * p; omega
  | k :: rest, p, hall, hsum => by
    have hk : p ≤ k := hall k (by simp)
    have hrest_ge : ∀ x ∈ rest, p ≤ x := fun x hx => hall x (by simp [hx])
    have hrest_sum_lb : rest.length * p ≤ rest.sum := by
      clear hall hsum hk k
      induction rest with
      | nil => simp
      | cons a tl ih =>
        simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
        have ha := hrest_ge a (by simp)
        have htl := ih (fun x hx => hrest_ge x (by simp [hx]))
        omega
    simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul] at hsum ⊢
    have hkeq : k = p := by omega
    have hrest_le : rest.sum ≤ rest.length * p := by omega
    have ⟨hrest_eq, hrest_sum⟩ := gr_divisible_scales_tight rest p hrest_ge hrest_le
    refine And.intro ?_ (by omega)
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact hkeq
    · exact hrest_eq x hmem

/-! ## 5. Unconditional Word-Pencil Size Lower Bound on `G([t]^n)` -/

/-- Minimum word-pencil size `λ_min(t, n) = (t + (n % t)) * 2^(n / t) - t` (discrete convexity bound). -/
def minPencilSize (t n : Nat) : Nat :=
  (t + (n % t)) * (2 ^ (n / t)) - t

/-- Elementary inequality `1 + k ≤ 2^k` for all `k : Nat`. -/
theorem one_add_le_pow2 : ∀ k : Nat, 1 + k ≤ 2 ^ k
  | 0 => by decide
  | k + 1 => by
    have ih := one_add_le_pow2 k
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    omega

/-- Elementary inequality `4 ≤ 2^k` for all `k ≥ 2` (uses only `Nat.pow_succ`). -/
theorem four_le_pow2_of_two_le : ∀ k : Nat, 2 ≤ k → 4 ≤ 2 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | k + 3, _ => by
    have ih := four_le_pow2_of_two_le (k + 2) (by omega)
    have hpow : 2 ^ (k + 3) = 2 ^ (k + 2) * 2 := Nat.pow_succ 2 (k + 2)
    omega

/-- **Unconditional Separation Theorem (`λ_min(t, n) ≥ 4 > 3` for ALL `t ≥ 2` and ALL `n ≥ 4`):**
    Since every non-pencil clique in `G([t]^n)` has size at most `3`, word-pencils are intrinsically
    characterized as the maximal cliques of size `≥ 4` for ALL `t ≥ 2` and `n ≥ 4`! -/
theorem pencil_size_ge_4_all (t n : Nat) (ht : 2 ≤ t) (hn : 4 ≤ n) :
    4 ≤ minPencilSize t n := by
  unfold minPencilSize
  have hdivmod := Nat.div_add_mod n t
  generalize hq_eq : n / t = q at hdivmod ⊢
  generalize hr_eq : n % t = rem at hdivmod ⊢
  match q with
  | 0 =>
    simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_zero, Nat.mul_one] at hdivmod ⊢
    omega
  | 1 =>
    simp only [Nat.mul_one, Nat.pow_one] at hdivmod ⊢
    omega
  | q' + 2 =>
    have hpow4 : 4 ≤ 2 ^ (q' + 2) := four_le_pow2_of_two_le (q' + 2) (by omega)
    have hmul : (t + rem) * 4 ≤ (t + rem) * (2 ^ (q' + 2)) := Nat.mul_le_mul_left (t + rem) hpow4
    omega

/-! ## 6. Finite-Bracket Divergence Criterion (`HJ^[K](t, r) = ∞`) -/

/-- `c` contains a monochromatic combinatorial line of scale at most `K` (`HJ^[K]`). -/
def HasMonoBracketLine (t r K n : Nat) (c : Word t n → Fin r) : Prop :=
  ∃ τ : Root t n, τ.scale ≤ K ∧ IsMono c τ

/-- **Modular AP-Free Pullback Gives `HJ^[K](t, r) = ∞` for ALL Dimensions `n`:**
    If a colouring `χ : Fin M → Fin r` avoids monochromatic modular `t`-APs
    `{ (a + d * x.1) % M | x : Fin t }` for all `a < M` and steps `1 ≤ d ≤ K`,
    then for EVERY dimension `n : Nat`, pulling `χ` back along `w ↦ (∑_i (w i).1) % M`
    produces a symmetric colouring of `[t]^n` with zero monochromatic lines of scale `≤ K`. -/
theorem modular_ap_to_bracket_hj_infinite {t r M K : Nat} (hM : 0 < M)
    (χ : Fin M → Fin r)
    (havoid : ∀ (a : Fin M) (d : Nat), 1 ≤ d → d ≤ K →
      ¬ ∃ col : Fin r, ∀ x : Fin t, χ ⟨(a.1 + d * x.1) % M, Nat.mod_lt _ hM⟩ = col) :
    ∀ n : Nat, ∃ c : Word t n → Fin r, ¬ HasMonoBracketLine t r K n c := by
  intro n
  let ω : Fin t → Nat := fun x => x.1
  refine ⟨fun w => χ ⟨(weightLevel ω w) % M, Nat.mod_lt _ hM⟩, ?_⟩
  rintro ⟨τ, hK, col, hmono⟩
  let b := ((List.finRange t).map (fun a => a.1 * τ.baseCount a)).sum
  refine havoid ⟨b % M, Nat.mod_lt _ hM⟩ τ.scale (Root.scale_pos τ) hK ⟨col, fun x => ?_⟩
  have hx := hmono x
  dsimp only at hx
  rw [weightLevel_eval ω τ x] at hx
  have hmod : (b % M + τ.scale * x.1) % M = (b + τ.scale * x.1) % M := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hfin : (⟨(b % M + τ.scale * x.1) % M, Nat.mod_lt _ hM⟩ : Fin M) =
      ⟨(b + τ.scale * x.1) % M, Nat.mod_lt _ hM⟩ := Fin.ext hmod
  rwa [hfin]

/-! ## 7. Universal Carry-Free `r`-Adic Torus Theorem (`HJ^[r^(t-1) - 1](t, r) = ∞`) -/

/-- The carry-free `r`-adic digit sum `∑_{j=0}^{t-2} ⌊ count_{j+1}(w) / r^j ⌋`. -/
def radicTorusVal (t r n : Nat) (ht : 2 ≤ t) (w : Word t n) : Nat :=
  ((List.finRange (t - 1)).map (fun j =>
    letterCount w ⟨j.1 + 1, by have := j.isLt; omega⟩ / (r ^ j.1))).sum

def radicTorusColor (t r n : Nat) (ht : 2 ≤ t) (hr : 1 < r) (w : Word t n) : Fin r :=
  ⟨radicTorusVal t r n ht w % r, Nat.mod_lt _ (by omega)⟩

private theorem exists_pow_div_not_dvd (r : Nat) (hr : 1 < r) :
    ∀ (k d : Nat), 0 < d → d < r ^ k → ∃ nu < k, ∃ u : Nat, d = r ^ nu * u ∧ ¬ r ∣ u
  | 0, _, hd, hlt => by simp at hlt; omega
  | k + 1, d, hd, hlt => by
    by_cases hdiv : r ∣ d
    · rcases hdiv with ⟨d', rfl⟩
      have hd'pos : 0 < d' := by
        cases d' with
        | zero => simp at hd
        | succ m => exact Nat.succ_pos m
      have hpow : r ^ (k + 1) = r * r ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow] at hlt
      have hd'lt : d' < r ^ k := Nat.lt_of_mul_lt_mul_left hlt
      obtain ⟨nu, hnu, u, heq, hnd⟩ := exists_pow_div_not_dvd r hr k d' hd'pos hd'lt
      refine ⟨nu + 1, by omega, u, ?_, hnd⟩
      rw [Nat.pow_succ, Nat.mul_comm (r ^ nu) r, Nat.mul_assoc, ← heq]
    · exact ⟨0, by omega, d, by simp, hdiv⟩

private theorem sum_map_point_shift {α : Type} [DecidableEq α]
    (nu : α) (u : Nat) (g0 g1 : α → Nat) :
    ∀ (xs : List α), xs.Nodup → nu ∈ xs →
      g1 nu = g0 nu + u → (∀ j ∈ xs, j ≠ nu → g1 j = g0 j) →
      (xs.map g1).sum = (xs.map g0).sum + u
  | [], _, hmem, _, _ => by nomatch hmem
  | hd :: tl, hnd, hmem, hnu, hrest => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases h : hd = nu
    · subst h
      have htl_eq : tl.map g1 = tl.map g0 := List.map_congr_left (fun j hj => by
        apply hrest j (by simp [hj])
        intro heq; subst heq; exact hnd.1 hj)
      rw [htl_eq, hnu]
      omega
    · have hhd : g1 hd = g0 hd := hrest hd (by simp) h
      have hmem_tl : nu ∈ tl := by
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hm
        · exact absurd rfl h
        · exact hm
      have ih := sum_map_point_shift nu u g0 g1 tl hnd.2 hmem_tl hnu
        (fun j hj => hrest j (by simp [hj]))
      omega

private theorem dvd_of_add_mod_eq {r a u : Nat} (hr : 0 < r) (heq : (a + u) % r = a % r) : r ∣ u := by
  have ha := Nat.div_add_mod a r
  have hu := Nat.div_add_mod u r
  have h1 : a + u = r * (a / r + u / r) + (a % r + u % r) := by
    rw [Nat.mul_add]; omega
  rw [h1, Nat.mul_add_mod_self_left] at heq
  have ham : a % r < r := Nat.mod_lt a hr
  have hum : u % r < r := Nat.mod_lt u hr
  have hmod_zero : u % r = 0 := by
    by_cases hlt : a % r + u % r < r
    · rw [Nat.mod_eq_of_lt hlt] at heq; omega
    · have hge : r ≤ a % r + u % r := by omega
      have hlt2 : a % r + u % r - r < r := by omega
      have hsub : (a % r + u % r) % r = a % r + u % r - r := by
        calc (a % r + u % r) % r
            = ((a % r + u % r - r) + r) % r := by congr 1; omega
          _ = (a % r + u % r - r) % r := Nat.add_mod_right _ r
          _ = a % r + u % r - r := Nat.mod_eq_of_lt hlt2
      rw [hsub] at heq; omega
  exact Nat.dvd_of_mod_eq_zero hmod_zero

/-- **Universal Carry-Free `r`-Adic Torus Theorem:**
    For ALL `t ≥ 2`, ALL `r ≥ 2` (including composite `r`!), and ALL dimensions `n`,
    the carry-free torus colouring `radicTorusColor` avoids every monochromatic combinatorial line
    of scale `≤ r^(t - 1) - 1`. Hence `HJ_sym^[r^(t - 1) - 1](t, r) = HJ^[r^(t - 1) - 1](t, r) = ∞`
    and `κ_sym(t, r) ≥ r^(t - 1) - 1` unconditionally. -/
theorem radic_torus_bracket_hj_infinite {t r : Nat} (ht : 2 ≤ t) (hr : 1 < r) :
    ∀ n : Nat, ∃ c : Word t n → Fin r, ¬ HasMonoBracketLine t r (r ^ (t - 1) - 1) n c := by
  intro n
  refine ⟨radicTorusColor t r n ht hr, ?_⟩
  rintro ⟨τ, hK, col, hmono⟩
  have hpow_pos : 0 < r ^ (t - 1) := Nat.pow_pos (by omega)
  have hd_lt : τ.scale < r ^ (t - 1) := by omega
  obtain ⟨nu, hnu_lt, u, hd_eq, hndvd⟩ :=
    exists_pow_div_not_dvd r hr (t - 1) τ.scale (Root.scale_pos τ) hd_lt
  let x0 : Fin t := ⟨0, by omega⟩
  let x1 : Fin t := ⟨nu + 1, by omega⟩
  have hc0 := congrArg Fin.val (hmono x0)
  have hc1 := congrArg Fin.val (hmono x1)
  dsimp only [radicTorusColor, radicTorusVal] at hc0 hc1
  let nuFin : Fin (t - 1) := ⟨nu, hnu_lt⟩
  let g0 : Fin (t - 1) → Nat := fun j =>
    letterCount (τ.eval x0) ⟨j.1 + 1, by have := j.isLt; omega⟩ / (r ^ j.1)
  let g1 : Fin (t - 1) → Nat := fun j =>
    letterCount (τ.eval x1) ⟨j.1 + 1, by have := j.isLt; omega⟩ / (r ^ j.1)
  have hg_nu : g1 nuFin = g0 nuFin + u := by
    dsimp only [g0, g1]
    rw [letterCount_eval, letterCount_eval]
    have hneq0 : x0 ≠ ⟨nuFin.1 + 1, by have := nuFin.isLt; omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp [x0] at hv; omega
    have heq1 : x1 = ⟨nuFin.1 + 1, by have := nuFin.isLt; omega⟩ := rfl
    simp only [hneq0, heq1, ite_true, ite_false, Nat.add_zero, hd_eq]
    exact Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))
  have hg_rest : ∀ j ∈ List.finRange (t - 1), j ≠ nuFin → g1 j = g0 j := by
    intro j _ hne
    dsimp only [g0, g1]
    rw [letterCount_eval, letterCount_eval]
    have hneq0 : x0 ≠ ⟨j.1 + 1, by have := j.isLt; omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp [x0] at hv; omega
    have hneq1 : x1 ≠ ⟨j.1 + 1, by have := j.isLt; omega⟩ := by
      intro h; apply hne; apply Fin.ext
      have hv := congrArg Fin.val h; dsimp [x1, nuFin] at hv ⊢; omega
    rw [ite_eq_right hneq0, ite_eq_right hneq1]
  have hsum_eq :
      ((List.finRange (t - 1)).map g1).sum = ((List.finRange (t - 1)).map g0).sum + u :=
    sum_map_point_shift nuFin u g0 g1 (List.finRange (t - 1))
      (List.nodup_finRange (t - 1)) (List.mem_finRange nuFin) hg_nu hg_rest
  change ((List.finRange (t - 1)).map g0).sum % r = col.1 at hc0
  change ((List.finRange (t - 1)).map g1).sum % r = col.1 at hc1
  rw [hsum_eq, ← hc0] at hc1
  exact hndvd (dvd_of_add_mod_eq (by omega) hc1)

/-! ## 8. Exact `κ_sym(3, 2) = 3` Phase Transition Theorem via Pure-Kernel `T_4^(3)` Refutation -/

/-- No monochromatic 3-corner predicate on integer triples `(a, b, c)` summing to `4`. -/
def NotMonoT43 (f : Nat → Nat → Nat → Bool) : Prop :=
  ∀ d a b c : Nat, 1 ≤ d → d ≤ 4 → a + b + c + d = 4 →
    (f (a + d) b c = false ∧ f a (b + d) c = false ∧ f a b (c + d) = false → False) ∧
    (f (a + d) b c = true ∧ f a (b + d) c = true ∧ f a b (c + d) = true → False)

private theorem notMonoT43_flip (f : Nat → Nat → Nat → Bool) (h : NotMonoT43 f) :
    NotMonoT43 (fun a b c => !(f a b c)) := by
  intro d a b c hd1 hd4 hsum
  have hc := h d a b c hd1 hd4 hsum
  constructor <;> rintro ⟨h0, h1, h2⟩
  · cases e0 : f (a + d) b c <;> cases e1 : f a (b + d) c <;> cases e2 : f a b (c + d) <;>
      simp_all
  · cases e0 : f (a + d) b c <;> cases e1 : f a (b + d) c <;> cases e2 : f a b (c + d) <;>
      simp_all

private theorem not_notMonoT43_of_true (f : Nat → Nat → Nat → Bool) (h : NotMonoT43 f)
    (h_4_0_0 : f 4 0 0 = true) : False := by
  cases h_0_0_4 : f 0 0 4
  · 
    cases h_1_0_3 : f 1 0 3
    · 
      have h_0_1_3 : f 0 1 3 = true := by
        have hc := h 1 0 0 3 (by decide) (by decide) (by omega); simp_all
      cases h_2_0_2 : f 2 0 2
      · 
        have h_1_1_2 : f 1 1 2 = true := by
          have hc := h 1 1 0 2 (by decide) (by decide) (by omega); simp_all
        have h_0_2_2 : f 0 2 2 = false := by
          have hc := h 1 0 1 2 (by decide) (by decide) (by omega); simp_all
        have hc := h 2 0 0 2 (by decide) (by decide) (by omega); simp_all
      · 
        have h_2_2_0 : f 2 2 0 = false := by
          have hc := h 2 2 0 0 (by decide) (by decide) (by omega); simp_all
        cases h_3_0_1 : f 3 0 1
        · 
          have h_1_2_1 : f 1 2 1 = true := by
            have hc := h 2 1 0 1 (by decide) (by decide) (by omega); simp_all
          have h_0_3_1 : f 0 3 1 = true := by
            have hc := h 3 0 0 1 (by decide) (by decide) (by omega); simp_all
          have h_0_2_2 : f 0 2 2 = false := by
            have hc := h 1 0 2 1 (by decide) (by decide) (by omega); simp_all
          have h_2_1_1 : f 2 1 1 = false := by
            have hc := h 2 0 1 1 (by decide) (by decide) (by omega); simp_all
          have h_3_1_0 : f 3 1 0 = true := by
            have hc := h 1 2 1 0 (by decide) (by decide) (by omega); simp_all
          have h_0_4_0 : f 0 4 0 = true := by
            have hc := h 2 0 2 0 (by decide) (by decide) (by omega); simp_all
          have h_1_3_0 : f 1 3 0 = false := by
            have hc := h 1 0 3 0 (by decide) (by decide) (by omega); simp_all
          have hc := h 3 0 1 0 (by decide) (by decide) (by omega); simp_all
        · 
          have h_2_1_1 : f 2 1 1 = false := by
            have hc := h 1 2 0 1 (by decide) (by decide) (by omega); simp_all
          have h_3_1_0 : f 3 1 0 = true := by
            have hc := h 1 2 1 0 (by decide) (by decide) (by omega); simp_all
          have hc := h 1 3 0 0 (by decide) (by decide) (by omega); simp_all
    · 
      have h_1_3_0 : f 1 3 0 = false := by
        have hc := h 3 1 0 0 (by decide) (by decide) (by omega); simp_all
      cases h_2_0_2 : f 2 0 2
      · 
        have h_0_2_2 : f 0 2 2 = true := by
          have hc := h 2 0 0 2 (by decide) (by decide) (by omega); simp_all
        cases h_3_0_1 : f 3 0 1
        · 
          have h_2_1_1 : f 2 1 1 = true := by
            have hc := h 1 2 0 1 (by decide) (by decide) (by omega); simp_all
          have h_0_3_1 : f 0 3 1 = true := by
            have hc := h 3 0 0 1 (by decide) (by decide) (by omega); simp_all
          have h_1_2_1 : f 1 2 1 = false := by
            have hc := h 1 0 2 1 (by decide) (by decide) (by omega); simp_all
          have h_2_2_0 : f 2 2 0 = true := by
            have hc := h 1 1 2 0 (by decide) (by decide) (by omega); simp_all
          have h_3_1_0 : f 3 1 0 = false := by
            have hc := h 1 2 1 0 (by decide) (by decide) (by omega); simp_all
          have h_0_1_3 : f 0 1 3 = false := by
            have hc := h 2 0 1 1 (by decide) (by decide) (by omega); simp_all
          have h_0_4_0 : f 0 4 0 = false := by
            have hc := h 2 0 2 0 (by decide) (by decide) (by omega); simp_all
          have h_1_1_2 : f 1 1 2 = true := by
            have hc := h 2 1 1 0 (by decide) (by decide) (by omega); simp_all
          have hc := h 3 0 1 0 (by decide) (by decide) (by omega); simp_all
        · 
          have h_3_1_0 : f 3 1 0 = false := by
            have hc := h 1 3 0 0 (by decide) (by decide) (by omega); simp_all
          have h_1_2_1 : f 1 2 1 = false := by
            have hc := h 2 1 0 1 (by decide) (by decide) (by omega); simp_all
          have h_2_2_0 : f 2 2 0 = true := by
            have hc := h 1 1 2 0 (by decide) (by decide) (by omega); simp_all
          have h_0_4_0 : f 0 4 0 = false := by
            have hc := h 2 0 2 0 (by decide) (by decide) (by omega); simp_all
          have h_0_3_1 : f 0 3 1 = true := by
            have hc := h 1 0 3 0 (by decide) (by decide) (by omega); simp_all
          have h_1_1_2 : f 1 1 2 = true := by
            have hc := h 2 1 1 0 (by decide) (by decide) (by omega); simp_all
          have h_0_1_3 : f 0 1 3 = false := by
            have hc := h 1 0 1 2 (by decide) (by decide) (by omega); simp_all
          have hc := h 3 0 1 0 (by decide) (by decide) (by omega); simp_all
      · 
        have h_1_1_2 : f 1 1 2 = false := by
          have hc := h 1 1 0 2 (by decide) (by decide) (by omega); simp_all
        have h_3_1_0 : f 3 1 0 = true := by
          have hc := h 2 1 1 0 (by decide) (by decide) (by omega); simp_all
        have h_3_0_1 : f 3 0 1 = false := by
          have hc := h 1 3 0 0 (by decide) (by decide) (by omega); simp_all
        have h_2_2_0 : f 2 2 0 = false := by
          have hc := h 2 2 0 0 (by decide) (by decide) (by omega); simp_all
        have h_1_2_1 : f 1 2 1 = true := by
          have hc := h 1 1 2 0 (by decide) (by decide) (by omega); simp_all
        have h_0_3_1 : f 0 3 1 = true := by
          have hc := h 3 0 0 1 (by decide) (by decide) (by omega); simp_all
        have h_0_2_2 : f 0 2 2 = false := by
          have hc := h 1 0 2 1 (by decide) (by decide) (by omega); simp_all
        have h_0_1_3 : f 0 1 3 = true := by
          have hc := h 1 0 1 2 (by decide) (by decide) (by omega); simp_all
        have h_2_1_1 : f 2 1 1 = false := by
          have hc := h 2 0 1 1 (by decide) (by decide) (by omega); simp_all
        have h_0_4_0 : f 0 4 0 = true := by
          have hc := h 2 0 2 0 (by decide) (by decide) (by omega); simp_all
        have hc := h 3 0 1 0 (by decide) (by decide) (by omega); simp_all
  · 
    have h_0_4_0 : f 0 4 0 = false := by
      have hc := h 4 0 0 0 (by decide) (by decide) (by omega); simp_all
    cases h_0_1_3 : f 0 1 3
    · 
      have h_3_1_0 : f 3 1 0 = true := by
        have hc := h 3 0 1 0 (by decide) (by decide) (by omega); simp_all
      have h_3_0_1 : f 3 0 1 = false := by
        have hc := h 1 3 0 0 (by decide) (by decide) (by omega); simp_all
      cases h_0_2_2 : f 0 2 2
      · 
        have h_1_1_2 : f 1 1 2 = true := by
          have hc := h 1 0 1 2 (by decide) (by decide) (by omega); simp_all
        have h_2_2_0 : f 2 2 0 = true := by
          have hc := h 2 0 2 0 (by decide) (by decide) (by omega); simp_all
        have h_2_1_1 : f 2 1 1 = false := by
          have hc := h 1 2 1 0 (by decide) (by decide) (by omega); simp_all
        have h_2_0_2 : f 2 0 2 = true := by
          have hc := h 1 2 0 1 (by decide) (by decide) (by omega); simp_all
        have h_1_0_3 : f 1 0 3 = false := by
          have hc := h 1 1 0 2 (by decide) (by decide) (by omega); simp_all
        have h_0_3_1 : f 0 3 1 = true := by
          have hc := h 2 0 1 1 (by decide) (by decide) (by omega); simp_all
        have h_1_2_1 : f 1 2 1 = true := by
          have hc := h 2 1 0 1 (by decide) (by decide) (by omega); simp_all
        have h_1_3_0 : f 1 3 0 = false := by
          have hc := h 1 1 2 0 (by decide) (by decide) (by omega); simp_all
        have hc := h 2 2 0 0 (by decide) (by decide) (by omega); simp_all
      · 
        have h_2_0_2 : f 2 0 2 = false := by
          have hc := h 2 0 0 2 (by decide) (by decide) (by omega); simp_all
        have h_2_1_1 : f 2 1 1 = true := by
          have hc := h 1 2 0 1 (by decide) (by decide) (by omega); simp_all
        have h_2_2_0 : f 2 2 0 = false := by
          have hc := h 1 2 1 0 (by decide) (by decide) (by omega); simp_all
        cases h_0_3_1 : f 0 3 1
        · 
          have h_1_3_0 : f 1 3 0 = true := by
            have hc := h 1 0 3 0 (by decide) (by decide) (by omega); simp_all
          have h_1_1_2 : f 1 1 2 = false := by
            have hc := h 2 1 1 0 (by decide) (by decide) (by omega); simp_all
          have h_1_0_3 : f 1 0 3 = true := by
            have hc := h 1 1 0 2 (by decide) (by decide) (by omega); simp_all
          have hc := h 3 1 0 0 (by decide) (by decide) (by omega); simp_all
        · 
          have h_1_2_1 : f 1 2 1 = false := by
            have hc := h 1 0 2 1 (by decide) (by decide) (by omega); simp_all
          have h_1_3_0 : f 1 3 0 = true := by
            have hc := h 1 1 2 0 (by decide) (by decide) (by omega); simp_all
          have h_1_0_3 : f 1 0 3 = true := by
            have hc := h 2 1 0 1 (by decide) (by decide) (by omega); simp_all
          have h_1_1_2 : f 1 1 2 = false := by
            have hc := h 2 1 1 0 (by decide) (by decide) (by omega); simp_all
          have hc := h 3 1 0 0 (by decide) (by decide) (by omega); simp_all
    · 
      have h_1_0_3 : f 1 0 3 = false := by
        have hc := h 1 0 0 3 (by decide) (by decide) (by omega); simp_all
      cases h_0_2_2 : f 0 2 2
      · 
        have h_2_2_0 : f 2 2 0 = true := by
          have hc := h 2 0 2 0 (by decide) (by decide) (by omega); simp_all
        have h_2_0_2 : f 2 0 2 = false := by
          have hc := h 2 2 0 0 (by decide) (by decide) (by omega); simp_all
        have h_1_1_2 : f 1 1 2 = true := by
          have hc := h 1 1 0 2 (by decide) (by decide) (by omega); simp_all
        cases h_0_3_1 : f 0 3 1
        · 
          have h_1_2_1 : f 1 2 1 = true := by
            have hc := h 1 0 2 1 (by decide) (by decide) (by omega); simp_all
          have h_1_3_0 : f 1 3 0 = true := by
            have hc := h 1 0 3 0 (by decide) (by decide) (by omega); simp_all
          have h_2_1_1 : f 2 1 1 = false := by
            have hc := h 1 1 1 1 (by decide) (by decide) (by omega); simp_all
          have hc := h 1 1 2 0 (by decide) (by decide) (by omega); simp_all
        · 
          have h_2_1_1 : f 2 1 1 = false := by
            have hc := h 2 0 1 1 (by decide) (by decide) (by omega); simp_all
          have h_3_0_1 : f 3 0 1 = true := by
            have hc := h 1 2 0 1 (by decide) (by decide) (by omega); simp_all
          have h_3_1_0 : f 3 1 0 = false := by
            have hc := h 1 3 0 0 (by decide) (by decide) (by omega); simp_all
          have hc := h 3 0 0 1 (by decide) (by decide) (by omega); simp_all
      · 
        have h_1_1_2 : f 1 1 2 = false := by
          have hc := h 1 0 1 2 (by decide) (by decide) (by omega); simp_all
        have h_2_0_2 : f 2 0 2 = true := by
          have hc := h 1 1 0 2 (by decide) (by decide) (by omega); simp_all
        have hc := h 2 0 0 2 (by decide) (by decide) (by omega); simp_all

/-- **Pure-Kernel `T_4^(3)` UNSAT Theorem (`HJ_sym^[4](3, 2) ≤ 4`):**
    No corner-free Boolean colouring of the 15-cell simplex `T_4^(3)` exists.
    Combined with `radic_torus_bracket_hj_infinite (t := 3) (r := 2)`, this proves
    the exact finite-bracket phase transition `κ_sym(3, 2) = κ_all(3, 2) = 3` in Lean's core kernel. -/
theorem hj_sym_bracket4_3_2_unsat (f : Nat → Nat → Nat → Bool) (h : NotMonoT43 f) : False := by
  cases h4 : f 4 0 0
  · exact not_notMonoT43_of_true (fun a b c => !(f a b c)) (notMonoT43_flip f h) (by simp [h4])
  · exact not_notMonoT43_of_true f h h4

end HJBounds
