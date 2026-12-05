# Results and Certificate Tables

Every bound in these tables is tied directly to an archived certificate or formal proof in the repository, together with its verification level (`Lean kernel`, `Exact`, `Numerical`, or `SAT solver`).

---

## 1. Upper Bounds

### 1A. Progression of `HJ(4, 2)` Upper Bounds

| Bound | Method | Verification | Certificate | Auditor |
| :--- | :--- | :--- | :--- | :--- |
| `HJ(4, 2) < 10¹¹` | Equal-block Lavrov (2016) | Literature ([arXiv:1504.02753](https://arxiv.org/abs/1504.02753)) | `—` | `—` |
| `HJ(4, 2) ≤ 20,500` | Multinomial Exact LP | Archived (superseded by `n = 6,931`) | [`CERT_HJ42_EXACTLP_n20500_M80_K320.json`](../certificates/hj42_upper/CERT_HJ42_EXACTLP_n20500_M80_K320.json) | `—` |
| `HJ(4, 2) ≤ 10,688` | Exact Rational Fejér (`K = 90`, `90` tuples, zero slack) on Uniform `Tₙ⁽⁴⁾` | Lean kernel (`cert_fejer_K90_n10688`) + Exact `Fraction` | [`EXACT_FEJER_K90_n10688.json`](../certificates/hj42_upper/EXACT_FEJER_K90_n10688.json) | [`code/verify_all.py`](../code/verify_all.py), [`ExactFejerKappaAll.lean`](../lean/HJBounds/ExactFejerKappaAll.lean) |
| `HJ(4, 2) ≤ 10,000` | Multinomial Gena-Beta | Archived (superseded by `n = 6,931`) | [`CERT_HJ42_GENA_BETA_n10000_K110.json`](../certificates/hj42_upper/CERT_HJ42_GENA_BETA_n10000_K110.json) | `—` |
| `HJ(4, 2) ≤ 7,885` | Multinomial Halo | Archived (superseded by `n = 6,931`) | [`CERT_HJ42_HALO_BEST_n7885.json`](../certificates/hj42_upper/CERT_HJ42_HALO_BEST_n7885.json) | `—` |
| `HJ(4, 2) ≤ 7,300` | Multinomial Halo10 (`K_R=145`) | Archived (superseded by `n = 6,931`) | [`CERT_HJ42_SUB7K_n7300_KR145.json`](../certificates/hj42_upper/CERT_HJ42_SUB7K_n7300_KR145.json) | `—` |
| `HJ(4, 2) ≤ 7,100` | Multinomial Halo10 (`K_R=138`) | Archived (superseded by `n = 6,931`) | [`CERT_HJ42_SUB7K_n7100_KR138.json`](../certificates/hj42_upper/CERT_HJ42_SUB7K_n7100_KR138.json) | `—` |
| `HJ(4, 2) ≤ 7,000` | Multinomial Halo10b (`K_R=135, 140`) | Archived (superseded by `n = 6,931`) | [`CERT_HJ42_7000_KR135_cd8.json`](../certificates/hj42_upper/CERT_HJ42_7000_KR135_cd8.json), [`KR140`](../certificates/hj42_upper/CERT_HJ42_7000_KR140_cd12.json) | `—` |
| `HJ(4, 2) ≤ 6,931` | Multinomial Halo10b + SOS `Q₀, Q₁` | Numerical (`110`-digit `Decimal` + dense Cholesky) | [`CERT_HJ42_FINAL_BEST_n6931.json`](../certificates/hj42_upper/CERT_HJ42_FINAL_BEST_n6931.json) | [`code/independent_audit_hj42.py`](../code/independent_audit_hj42.py) |
| `HJ(4, 2) ≤ 420` | Simplex-Reweighted Gaussian (`K_R=130`) | Numerical (margin `+1.273 × 10⁻⁴`; superseded by `n = 340, 276`) | [`CERT_HJ42_SIMPLEX_n420.json`](../certificates/hj42_upper/CERT_HJ42_SIMPLEX_n420.json) | [`code/review/audit_hj42_independent.py`](../code/review/audit_hj42_independent.py) |
| `HJ(4, 2) ≤ 380` | Simplex-Reweighted Deconvolved (`K_R=145`) | Archived (superseded by `n = 340, 276`) | [`CERT_HJ42_DECONV_n380.json`](../certificates/hj42_upper/CERT_HJ42_DECONV_n380.json) | `—` |
| `HJ(4, 2) ≤ 340` | Simplex-Reweighted Chev10 (`17.6 KB` pure JSON) | Numerical (margin `+2.687895 × 10⁻⁴`; `+3.757 × 10⁻⁴` with review auditor's own diagonal certificates) | [`CERT_HJ42_CHEV10_n340.json`](../certificates/hj42_upper/CERT_HJ42_CHEV10_n340.json) | [`code/independent_audit_simplex_hj42.py`](../code/independent_audit_simplex_hj42.py), [`code/review/audit_hj42_independent.py`](../code/review/audit_hj42_independent.py) |
| `HJ(4, 2) ≤ 276` | Simplex-Reweighted Nonparametric `S₄`-orbit | Numerical (margin `+7.921458 × 10⁻⁶`; `+2.986 × 10⁻⁴` with review auditor's own diagonal certificates) | [`CERT_HJ42_NONPARAM_n276.json`](../certificates/hj42_upper/CERT_HJ42_NONPARAM_n276.json) + [`.npz`](../certificates/hj42_upper/CERT_HJ42_NONPARAM_n276_g.npz) | [`code/independent_audit_simplex_hj42.py`](../code/independent_audit_simplex_hj42.py), [`code/review/audit_hj42_independent.py`](../code/review/audit_hj42_independent.py) |
| `HJ(4, 2) ≤ HJ^[85](4, 2) ≤ 150` *(classic bracket)* & `HJ(4, 2) ≤ HJ^[126](4, 2) ≤ 150` | Dirichlet `((u+0.5)/150.5)^{0.90}` (`K_R = 126`, `1,423` tuples) + Classic Bracket `K_R = 85` SDP | Exact (`Fraction` / int margins `+4.524960 × 10⁻⁴` [`K=85`] & `+8.5597 × 10⁻⁵`) + Numerical (`+8.9235 × 10⁻⁵`) | [`CLASSIC_BRACKET_K85_n150.json`](../certificates/hj42_upper/CERT_HJ42_CLASSIC_BRACKET_K85_n150.json), [`CERT_HJ42_CLASSIC_SDP_n150.json`](../certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n150.json) + [`.npz`](../certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n150_g.npz) | [`code/independent_audit_hj42_zero_float.py`](../code/independent_audit_hj42_zero_float.py), [`code/independent_audit_classic_hj42_sdp.py`](../code/independent_audit_classic_hj42_sdp.py), [`code/review/audit_hj42_independent.py`](../code/review/audit_hj42_independent.py) |
| `HJ(4, 2) ≤ HJ^[114](4, 2) ≤ 136` *(archived `144`, `HJ^[104] ≤ 138`)* | Shifted-Dirichlet `((u+22)/158)^{2.28}` Product Target (`max_sa=78`, `max_single=24`, `1,418` tuples, `K_R=120`, `K_eff=114`) + Deep C99 RL/TVMD + Exact Per-Slice Diagonal SDP | Exact (`Fraction` / int margin `+6.508723 × 10⁻⁵`) + Numerical (`+6.738730 × 10⁻⁵`; `+1.274 × 10⁻⁴` with review auditor's own diagonal certificates) | [`CERT_HJ42_CLASSIC_SDP_n136.json`](../certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n136.json) + [`.npz`](../certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n136_g.npz) | [`code/independent_audit_hj42_zero_float.py`](../code/independent_audit_hj42_zero_float.py), [`code/independent_audit_classic_hj42_sdp.py`](../code/independent_audit_classic_hj42_sdp.py), [`code/review/audit_hj42_independent.py`](../code/review/audit_hj42_independent.py) |
| `HJ(4, 2) ≤ HJ^[118](4, 2) ≤ 134` *(archived milestone)* | Wall-Law Shifted-Dirichlet `((u+20)/154)^{2.07}` Product Target (`max_sa=78`, `max_single=24`, `1,419` tuples, `K_R=127`, `K_eff=118`) + Deep C99 RL/TVMD + Exact Per-Slice Diagonal SDP | Exact (`Fraction` / int margin `+8.807450 × 10⁻⁵`; `E_TV ≤ 0.0033407989`, `LHS ≥ 0.4895337631 > RHS ≤ 0.4894456887`) + Numerical (`+9.162772 × 10⁻⁵`; `+1.768 × 10⁻⁴` with review auditor's own diagonal certificates) | [`CERT_HJ42_CLASSIC_SDP_n134.json`](../certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n134.json) + [`.npz`](../certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n134_g.npz) | [`code/independent_audit_hj42_zero_float.py`](../code/independent_audit_hj42_zero_float.py), [`code/independent_audit_classic_hj42_sdp.py`](../code/independent_audit_classic_hj42_sdp.py), [`code/review/audit_hj42_independent.py`](../code/review/audit_hj42_independent.py) |
| `HJ(4, 2) ≤ HJ^[125](4, 2) ≤ 132` *(sharpest product-SDP milestone; plus **`HJ^[85](4, 2) ≤ 150`** & `HJ^[100] ≤ 140`)* | Shifted-Dirichlet DSIR (`dsir_wl_d20_a2.02_Kt78_ms24`, `max_sa=78`, `1,417` tuples, `K_R=125`) + Exact Per-Slice Diagonal SDP | Exact (`Fraction` / int) + Dense `float64` (`+1.396878 × 10⁻⁴` at `n=132`; `+3.892064 × 10⁻⁴` JSON / dense at `K=100, n=140`; `+4.553587 × 10⁻⁴` at `K=85, n=150`) | [`CERT_HJ42_CLASSIC_SDP_n132.json`](../certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n132.json) + [`.npz`](../certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n132_g.npz), [`K85_n150`](../certificates/hj42_upper/CERT_HJ42_CLASSIC_BRACKET_K85_n150.json), [`K100_n140`](../certificates/hj42_upper/CERT_HJ42_CLASSIC_BRACKET_K100_n140.json) | [`code/independent_audit_hj42_zero_float.py`](../code/independent_audit_hj42_zero_float.py), [`code/independent_audit_classic_hj42_sdp.py`](../code/independent_audit_classic_hj42_sdp.py), [`code/review/audit_hj42_independent.py`](../code/review/audit_hj42_independent.py) |
| **`HJ(4, 2) ≤ HJ^[88](4, 2) ≤ 91`** *(new global record, Theorem III)* | Profile-Free Zero-TV `(u₂, u₃)`-Slice Mixing Cholesky (`K_R=88`, `4,362` active tuples, `min_c=1`, `max_sum=89 ≤ 91`, `2,116` unique `(u₂ ≤ u₃)` slices, `ZERO TV ERROR`) | Exact (`Fraction` / 90-bit integer Gershgorin margin `+8.199326620918 × 10⁻⁶`; `tr(D_cert) = 0.044411647138 < 2/45`, `90-bit pad +3.319 × 10⁻¹¹`, `LHS ≥ 0.488897088216 > 44/90`) | [`CERT_HJ42_THM3_ZEROTV_n91.json`](../certificates/hj42_upper/CERT_HJ42_THM3_ZEROTV_n91.json) + [`_data.npz`](../certificates/hj42_upper/CERT_HJ42_THM3_ZEROTV_n91_data.npz) | [`code/independent_audit_hj42_thm3_zerotv.py`](../code/independent_audit_hj42_thm3_zerotv.py) |
| **`Φ*([4]⁴) = 1/15`** & **`Φ*_S5([4]⁵) = 1/5`** (`Φ*([4]⁵) ≤ 148/1575`) | `[4]⁴` (`369` lines, `7` orbits) primal–dual LP; `[4]⁵` (`2,101` lines) `S₅` `1/5` `620`-step DRUP + rational LP upper bound | Exact (`Fraction` LP + C99 2WL DRUP `620` steps) | [`CERT_CUBE4_PHI_EXACT_1_15.json`](../certificates/hj42_upper/CERT_CUBE4_PHI_EXACT_1_15.json), [`CERT_CUBE5_PHI_BOUNDS.json`](../certificates/hj42_upper/CERT_CUBE5_PHI_BOUNDS.json) | [`code/verify_all.py`](../code/verify_all.py), [`code/independent_audit_hj42_zero_float.py`](../code/independent_audit_hj42_zero_float.py) |

### 1B. Symmetric / One-Weight Bounds and Bracket-Line Ceilings (`κ_sym`, `κ_all`)

Let `HJ^[K](t, r)` denote the `[1..K]`-active-length Hales–Jewett threshold (`1 ≤ |γ| ≤ K`, and `HJ_sym^[K](t, r)` its `Sₙ`-invariant / simplex counterpart `1 ≤ k ≤ K`), and `κ_all(t, r) = sup{K : HJ^[K](t, r) = ∞}` (with `κ_ow(t, r) ≤ κ_sym(t, r) ≤ κ_all(t, r)`).

| Bound | Method | Verification | Certificate / Lean Theorem | Auditor |
| :--- | :--- | :--- | :--- | :--- |
| **`HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 37`** *(Theorem III-3D; also `K=35 → 37`, `K=30 → 38`, `K=25 → 45`, `K=22 → 59`; archived `38, 40, 42, 44`)* | `T₂⁽⁴⁾` 5-corner mod-4 parity (`7/15` cap) + Zero-TV Direct 3D `S₄`-Block 10-SYT Jucys–Murphy Cholesky (`V = 9,880` at `n = 37`, `tr(D_cert) = 0.133293150437 < 2/15` unrestricted / `0.133203550827 < 2/15` at `K=35`; `V = 10,660` at `K=30, n=38`; `V = 17,296` at `K=25, n=45`; `V = 37,820` at `K=22, n=59`; `ZERO TV ERROR`) | Exact (`Fraction` / 100-bit & 84-bit int Gershgorin: `n = 37` `+1.004572 × 10⁻⁵`; `K35_n37` `+3.244563 × 10⁻⁵`; `K30_n38` `+5.560292 × 10⁻⁵`; `K25_n45` `+1.559332 × 10⁻⁵`; `K22_n59` `+1.891609 × 10⁻⁵`; archived `n = 38` `+1.557134 × 10⁻⁴`) | [`CERT_HJsym42_ZEROTV3D_n37.json`](../certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_n37.json) + [`.npz`](../certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_n37_weights.npz), [`K35_n37`](../certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_K35_n37.json) + [`.npz`](../certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_K35_n37_weights.npz), [`K30_n38`](../certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_K30_n38.json), [`K25_n45`](../certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_K25_n45.json), [`K22_n59`](../certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_K22_n59.json), [`n38`](../certificates/hj42_upper/CERT_HJsym42_ZEROTV3D_n38.json) | [`code/independent_audit_hjsym42_zerotv3d.py`](../code/independent_audit_hjsym42_zerotv3d.py) |
| **`HJ_sym^[20](4, 2) ≤ 483` (Thm IV), `≤ 448` (Thm IVb), and `≤ 196` (Thm V)** *(84.18× below `16,499`)* | `T₂⁽⁴⁾` parity + Zero-TV 1D Szegő Fejér–Riesz (`n=483`), Finite-Slice Per-`m` Toeplitz (`n=448`), & Non-Homogeneous `S₄`-Orbit 1D Slice Cholesky (`n=196`, `9,702` unique `(u₂ ≤ u₃)` slices) | Exact (`Fraction` + 90-bit / 88-bit 2-limb `int64` Gershgorin: `n = 483` `+2.884475 × 10⁻⁶`; `n = 448` `+5.900913 × 10⁻⁶`; `n = 196` `tr = 0.133321443315`, 88-bit pad `+1.904 × 10⁻¹⁰`, `LHS ≥ 0.466669639171`, margin `+2.972505 × 10⁻⁶`) | [`CERT_HJsym42_SZEGO_SOS_K20_n483.json`](../certificates/hj42_upper/CERT_HJsym42_SZEGO_SOS_K20_n483.json), [`THM4B_FINITE_TOEP_K20_n448.json`](../certificates/hj42_upper/CERT_HJsym42_THM4B_FINITE_TOEP_K20_n448.json), [`THM5_1D_K20_n196.json`](../certificates/hj42_upper/CERT_HJsym42_THM5_1D_K20_n196.json) + [`_data.npz`](../certificates/hj42_upper/CERT_HJsym42_THM5_1D_K20_n196_data.npz) | [`code/independent_audit_hjsym42_thm4b.py`](../code/independent_audit_hjsym42_thm4b.py), [`code/independent_audit_hjsym42_thm5.py`](../code/independent_audit_hjsym42_thm5.py) |
| `HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 48` *(and `≤ 49`)* | `T₂⁽⁴⁾` 5-corner mod-4 parity (`7/15` cap) + Finite-Slice SDP + Exact Sparse-LP `S₄`-orbit TV | Exact (`Fraction` margin `+1.2849 × 10⁻⁴`) + Numerical (`+1.2920 × 10⁻⁴`; `+1.531 × 10⁻⁴` with review auditor) | [`CERT_HJsym42_T2_FINSDP_n48.json`](../certificates/hj42_upper/CERT_HJsym42_T2_FINSDP_n48.json) + [`.npz`](../certificates/hj42_upper/CERT_HJsym42_T2_FINSDP_n48_g.npz), [`n49`](../certificates/hj42_upper/CERT_HJsym42_T2_FINSDP_n49.json) | [`code/independent_audit_hj42_zero_float.py`](../code/independent_audit_hj42_zero_float.py), [`code/independent_audit_hjsym42_T2.py`](../code/independent_audit_hjsym42_T2.py), [`code/review/audit_hj42_independent.py`](../code/review/audit_hj42_independent.py) |
| **`HJ_sym(4, 2) = HJ_ow(4, 2) ≤ 1,266`** (elementary `≤ 1,297`) | `T₂⁽⁴⁾` parity + Exact Finite Fejér–Riesz SOS (`K = 60`, `D = 30`, `a₀ = 213,717 / 6,250,000 < 1/15`) | Lean kernel (`cert_K60_exact_n1266`, `cert_K60_elementary_n1297`) + Exact `Fraction` | [`EXACT_RATIONAL_SOS_HJsym42_K60_n1266.json`](../certificates/hj42_upper/EXACT_RATIONAL_SOS_HJsym42_K60_n1266.json) | [`code/verify_all.py`](../code/verify_all.py), [`SymmetricT2Parity.lean`](../lean/HJBounds/SymmetricT2Parity.lean) |
| **`HJ_sym^[40](4, 2) ≤ 50`**, **`HJ_sym^[35](4, 2) ≤ 51`**, **`HJ_sym^[30](4, 2) ≤ 59`** *(plus archived `51, 52, 62`)* | `T₂⁽⁴⁾` Bracket-Restricted Per-Slice SDP + Exact LP TV | Exact (`Fraction` margins `+5.296 × 10⁻⁶`, `+6.789 × 10⁻⁵`, `+2.128 × 10⁻⁵`; review auditor `+2.438 × 10⁻⁴`, `+2.221 × 10⁻⁴`, `+5.759 × 10⁻⁴`) | [`CERT_HJsym42_BRACKET_K40_n50.json`](../certificates/hj42_upper/CERT_HJsym42_BRACKET_K40_n50.json), [`K35_n51`](../certificates/hj42_upper/CERT_HJsym42_BRACKET_K35_n51.json), [`K30_n59`](../certificates/hj42_upper/CERT_HJsym42_BRACKET_K30_n59.json) | [`code/independent_audit_hj42_zero_float.py`](../code/independent_audit_hj42_zero_float.py), [`code/independent_audit_hjsym42_T2.py`](../code/independent_audit_hjsym42_T2.py), [`code/review/audit_hj42_independent.py`](../code/review/audit_hj42_independent.py) |
| **`τ_max(4, 2) ∈ [13, 16]`** (`(ℤ/13ℤ)³` SAT + `(ℤ/17..20ℤ)³` LP) | `(ℤ/13ℤ)³` 3D Torus SAT Witness + Non-Negative Slack 3D Torus Fourier LP on `(ℤ/Nℤ)³` (`N = 17, 18, 19, 20`) + Machin-`π` Zero-Float Enclosure | Exact (`Fraction` margins `+4.167 × 10⁻³`, `+4.167 × 10⁻³`, `+1.111 × 10⁻²`, `+1.261 × 10⁻²` above `-1/15`) + Exact Torus | [`CERT_tau_max_42_le_16_ZERO_FLOAT.json`](../certificates/hj42_upper/CERT_tau_max_42_le_16_ZERO_FLOAT.json), [`collapse_torus_and_6_invariants.json`](../certificates/sat_unsat/collapse_torus_and_6_invariants.json) | [`code/independent_audit_hj42_zero_float.py`](../code/independent_audit_hj42_zero_float.py), [`code/sat_equivariant/verify_collapse_and_6_invariants.py`](../code/sat_equivariant/verify_collapse_and_6_invariants.py) |
| **`κ_sym(4, 2) ≤ 19`** (`HJ_sym^[20](4, 2) ≤ 16,499` in Lean kernel) | `T₂⁽⁴⁾` parity + Exact Finite Fejér–Riesz SOS (`a₀ = 259,158 / 4,000,000 < 1/15`) | Lean kernel (`cert_K20_exact_n16499`) + Exact `Fraction` | [`EXACT_RATIONAL_SOS_HJsym42_K20_n16499.json`](../certificates/hj42_upper/EXACT_RATIONAL_SOS_HJsym42_K20_n16499.json) | [`code/verify_all.py`](../code/verify_all.py), [`SymmetricT2Parity.lean`](../lean/HJBounds/SymmetricT2Parity.lean) |
| **`κ_all(4, 2) ≤ 45`** (`HJ^[46](4, 2) ≤ 128,335`) | Exact 46-tuple Rational Fejér Realization (`P c = t^Fej(46)`, `1/92 < 1/90`) | Lean kernel (`cert_fejer_K46_n128335`) + Exact `Fraction` | [`EXACT_FEJER_K46_n128335.json`](../certificates/hj42_upper/EXACT_FEJER_K46_n128335.json) | [`code/verify_all.py`](../code/verify_all.py), [`ExactFejerKappaAll.lean`](../lean/HJBounds/ExactFejerKappaAll.lean) |
| **`HJ(3, 3) ≤ HJ^[554](3, 3) ≤ 571`**, **`κ_all(3, 3) ≤ 464`** (`HJ^[465] ≤ 1,169,998`) + bracket curve `K = 470..554` | Harmonic-Gap Spaced-Set Frame Theorem on `(138, 58)` (`E₂ = 98,461,206`) & `(441, 85, 45)` (`K=554`) | Paper proof + Lean kernel (`cert_kappa_all_3_3_le_464`, `cert_HJ33_bracket_K554_eq_571`) + Exact | [`harmonic_gap_bracket_hj33.json`](../certificates/hj3r_upper/harmonic_gap_bracket_hj33.json) | [`code/verify_all.py`](../code/verify_all.py), [`HarmonicGapFrame.lean`](../lean/HJBounds/HarmonicGapFrame.lean) |
| **`κ_all(3, 4) ≤ 21,669,473`** (`-315,898` below `HJ(3,4)-1`) & **`κ_all(3, 5) ≤ 3,240,088,745,232,689,175`** (`-64.97T` below `HJ(3,5)-1`) | `O(1)` 2nd-Moment Harmonic-Gap Frame Theorem (`harmonic_second_moment_bound`) | Paper proof + Lean kernel (`cert_kappa_all_3_4_le_21669473`, `cert_kappa_all_3_5_le_3240088745232689175`) + Exact | [`harmonic_gap_bracket_hj34.json`](../certificates/hj3r_upper/harmonic_gap_bracket_hj34.json), [`hj35.json`](../certificates/hj3r_upper/harmonic_gap_bracket_hj35.json) | [`code/verify_all.py`](../code/verify_all.py), [`HarmonicGapFrame.lean`](../lean/HJBounds/HarmonicGapFrame.lean) |
| **`κ_all(3, 3) = κ_sym(3, 3) ≤ 137`** (*optimal over 9-gadget 1S pool via `K=137` 2D dual barrier*; sharp zero-boundary curve **`HJ_sym^[138..300](3, 3) ≤ 48,978, 7,509, 1,836, 1,238, 930, 724, 652`**; unpruned `91,260..667`) | Theorem 1 (`κ_all(3,r) = κ_sym(3,r)`, `hypergraph_ramsey` + `indiscernible_boundary_insertion_t3`) + Zero-Boundary `S₃`-Orbit-Pruned Multi-Scale Potts Superposition + 2D Dual LP Barrier (`min_gap = -8.020475 × 10⁻⁶`) | Lean kernel (`pruned_gadget_shift_injective_3`, `cert_kappa_sym_3_3_le_137`, `cert_HJsym33_K138_le_48978`, `cert_HJsym33_K142_le_7509`, `cert_HJsym33_K160_le_1836`, `cert_HJsym33_K300_le_652`, plus `51626/7578/1839`) + Exact `Fraction` SOS & Dual LP + 2WL RUP (`7,207,728` steps) + SAT | [`CERT_kappa33_PRUNED_FINITE_K138_N48978.json`](../certificates/hj3r_upper/CERT_kappa33_PRUNED_FINITE_K138_N48978.json)..[`K300_N652.json`](../certificates/hj3r_upper/CERT_kappa33_PRUNED_FINITE_K300_N652.json), [`2D_DUAL_BARRIER_K137.json`](../certificates/hj3r_upper/CERT_kappa33_2D_DUAL_BARRIER_K137.json), [`zero_boundary_bracket_curve.json`](../certificates/hj3r_upper/CERT_HJsym33_zero_boundary_bracket_curve.json), [`pruned_rainbow_gadgets_v28_drup.json`](../certificates/sat_unsat/pruned_rainbow_gadgets_v28_drup.json) | [`code/independent_audit_kappa_sym33.py`](../code/independent_audit_kappa_sym33.py), [`code/verify_all.py`](../code/verify_all.py) |
| **Two-Sided & Periodic `(3, 3)`:** **`κ_sym^±(3, 3) ≤ 58`** (*`K=58` 2D dual barrier*), **`HJ_sym^±(3, 3) ≤ 460`** (`K=190`), & **`τ_max(3, 3) ∈ [13, 40]`** | 7-gadget two-sided rainbow forcing (`6,397,758`-step C99 2WL BDRUP across 6 `.bdrup.xz` shards) + 1D SOS (`K=59`) + `K=58` 2D dual barrier (`-9.052780 × 10⁻⁵`) + two-sided slice SDP (`n=460`) + Machin-`π` torus LP (`N=41..138`) | Lean kernel (`potts_per_row_gershgorin_psd`, `slice_sdp_potts_master_bridge`, `two_sided_simplex_monotone`, `BoundaryAndDichotomyTheorems`) + Exact `Fraction` zero-float + C99 2WL BDRUP replay (`6,397,758` RUP steps) | [`kappa_sym_pm_33_PUSH6_1D_SOS_K59`](../certificates/hj3r_upper/CERT_kappa_sym_pm_33_PUSH6_1D_SOS_K59.json), [`2D_DUAL_BARRIER_K58`](../certificates/hj3r_upper/CERT_kappa_sym_pm_33_PUSH6_2D_DUAL_BARRIER_K58.json), [`TWOSIDED_SUB571_n460`](../certificates/hj3r_upper/CERT_HJsym33_TWOSIDED_SUB571_n460_ZERO_FLOAT.json), [`tau_max_33_le_40`](../certificates/hj3r_upper/CERT_tau_max_33_PUSH6_le_40_ZERO_FLOAT.json), [`twosided_rainbow_gadgets_drup.json`](../certificates/sat_unsat/twosided_rainbow_gadgets_drup.json) | [`code/independent_audit_twosided_and_taumax33.py`](../code/independent_audit_twosided_and_taumax33.py), [`code/verify_all.py`](../code/verify_all.py) |

### 1C. Frame Valid-Pair Upper Bounds for `HJ(3, r)`

All frame partitions below are archived in [`certificates/hj3r_upper/frame_upper_bounds.json`](../certificates/hj3r_upper/frame_upper_bounds.json) and checked in [`code/verify_all.py`](../code/verify_all.py); in [`lean/HJBounds/HJ3rRecursion.lean`](../lean/HJBounds/HJ3rRecursion.lean), Lean 4 checks the integer recursion arithmetic (`levelCount` / `hj3rBound`) and `top_block_pigeonhole`, while the combinatorial frame-forcing criterion itself is a paper proof.

| `r` | Upper Bound | Previous (Conlon scheme, `arXiv:1810.09767` / exact) | Block Sizes `(n₁, …, n_r)` | Lean 4 Theorem |
| :--- | :--- | :--- | :--- | :--- |
| `2` | `HJ(3, 2) ≤ 8` | `4` (exact `HJ(3, 2)`) | `[6, 2]` | `hj32_level_bound` |
| `3` | `HJ(3, 3) ≤ 571` | `3³⁶ + 732` (Conlon scheme) | `[446, 85, 40]` | `hj33_level_bound` |
| `4` | `HJ(3, 4) ≤ 21,985,372` | `≈ 1.1 × 10¹³⁰` (Conlon scheme) | `[21607805, 316101, 45296, 16170]` | `hj34_level_bound` |
| `5` | `HJ(3, 5) ≤ 3,240,153,710,264,187,520` | `≈ 7.3 × 10⁹⁰⁵` (Conlon scheme) | `[3240076884632112528, 76338741782769, 440888111201, 35819949496, 10182231526]` | `hj35_level_bound` |
| `6` | `HJ(3, 6) ≤ 2.578606... × 10⁴³` (`44`-digit exact integer) | `≈ 8.0 × 10⁶⁰⁵⁰` (Conlon scheme) | 6-block partition in `frame_upper_bounds.json` | `hj36_level_bound` |

---

## 2. Lower Bounds

### 2A. Subgroup `m`-Fold Cyclic Zippers (`16` entries in `mfold_zipper_certificates.json`)

The bounds use the `p`-adic palette `f(p^ν u) = χ(u mod p) + (r/m)(u mod m)` (`p ∤ u`), whose hypotheses are Condition `(Z)` and `gcd(ε₂ - ε₁, …, εₜ - ε₁, m) = 1`. Both are checked in pure integer Python ([`code/verify_all.py`](../code/verify_all.py)) and in Lean 4 Tier 2 (`native_decide`, [`lean/HJBounds/AlgebraicCertificates.lean`](../lean/HJBounds/AlgebraicCertificates.lean)), together with Condition `(G)` of the period-`mp` variant (§4 of [`METHODS_AND_ALGORITHMS.md`](METHODS_AND_ALGORITHMS.md)); [`code/review/verify_zipper_theorem.py`](../code/review/verify_zipper_theorem.py) also evaluates both palettes directly in C. All `16` entries reside in [`certificates/algebraic/mfold_zipper_certificates.json`](../certificates/algebraic/mfold_zipper_certificates.json).

| `(t, r)` | `m` | `p` | `HJ_ow(t, r) ≥` | `κ_ow(t, r) ≥` | Previous (`arXiv:2611.22205`) | Status in Certificate JSON |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `(4, 5)` | `5` | `311` | `1,556` (`HJ ≥ 1,556`) | `1,554` | `1,302` | Record via `m=5` zipper |
| `(4, 6)` | `3` | `1,279` | `3,838` (`HJ ≥ 3,838`) | `3,836` | `3,548` | Record via `m=3` zipper |
| `(5, 5)` | `1` | `15,511` | `15,512` | `15,510` | `24,686` (transfer of `W(5, 5) > 98,741`) | Not a record (`37,090` below via blow-up) |
| `(5, 5)` | `5` | `2,381` | `11,906` | `11,904` | `24,686` (transfer of `W(5, 5) > 98,741`) | Not a record |
| `(5, 6)` | `3` | `11,731` | `35,194` | `35,192` | `34,034` | Superseded by the blow-up `107,236` |
| `(5, 6)` | `6` | `6,073` | `36,439` | `36,437` | `34,034` | Superseded by the blow-up `107,236` |
| `(5, 6)` | `2` | `19,507` | `39,015` | `39,013` | `34,034` | Superseded by the blow-up `107,236` |

### 2B. Power-Residue Polychromatic Blocks (`44` Blocks, `h = 3..9`) and Decoupled Blow-Ups (`50` Records)

All `44` modular polychromatic blocks (`h = 3..9`, `t = 6..18`, including non-symmetric `t = 12` `h = 5, 6` blocks, `(10, 5, 11)`, septimic `h = 7` blocks `q = 29, 43`, octic `h = 8` blocks `q = 17` at `t = 16, 17`, and nonic `h = 9` block `q = 19` at `t = 18`) are verified in pure integer Python ([`code/verify_all.py`](../code/verify_all.py), [`code/review/verify_blowup_chain.py`](../code/review/verify_blowup_chain.py)) and in Lean 4 Tier 2 (`AlgebraicCertificates.lean`):

| Block `(t, h, q)` | `g` | Weight Vector `S` | Lean 4 Tier-2 Lemma |
| :--- | :--- | :--- | :--- |
| `(6, 3, 13)` | `2` | `[0, 1, 2, 3, 6, 10]` | `thm_poly_block_6_3_13` |
| `(7, 3, 37)` | `2` | `[0, 1, 4, 9, 24, 29, 33]` | `thm_poly_block_7_3_37` |
| `(8, 3, 109)` | `6` | `[0, 1, 6, 12, 21, 81, 92, 94]` | `thm_poly_block_8_3_109` |
| `(8, 4, 13)` | `2` | `[0, 1, 2, 3, 4, 5, 8, 10]` | `thm_poly_block_8_4_13` |
| `(9, 3, 241)` | `7` | `[0, 1, 23, 61, 127, 165, 184, 229, 238]` | `thm_poly_block_9_3_241` |
| `(10, 3, 499)` | `7` | `[0, 1, 52, 71, 135, 254, 285, 328, 335, 371]` | `thm_poly_block_10_3_499` |
| `(9, 4, 37)` | `2` | `[0, 1, 9, 13, 19, 21, 27, 30, 31]` | `thm_poly_block_9_4_37` |
| `(10, 4, 61)` | `2` | `[0, 1, 22, 27, 30, 32, 35, 49, 52, 57]` | `thm_poly_block_10_4_61` |
| `(11, 4, 89)` | `3` | `[0, 5, 22, 29, 37, 41, 48, 52, 60, 67, 84]` | `thm_poly_block_11_4_89` |
| `(12, 4, 113)` | `3` | `[12, 27, 36, 39, 43, 56, 57, 70, 74, 77, 86, 101]` | `thm_poly_block_12_4_113` |
| `(13, 4, 137)` | `3` | `[0, 35, 37, 46, 53, 59, 63, 74, 78, 84, 91, 100, 102]` | `thm_poly_block_13_4_137` |
| `(14, 4, 257)` | `3` | `[68, 77, 84, 88, 97, 116, 117, 140, 141, 160, 169, 173, 180, 189]` | `thm_poly_block_14_4_257` |
| `(15, 4, 313)` | `10` | `[0, 13, 50, 66, 82, 114, 131, 154, 159, 182, 199, 231, 247, 263, 300]` | `thm_poly_block_15_4_313` |
| `(13, 5, 71)` | `7` | `[0, 8, 11, 14, 18, 30, 35, 36, 41, 53, 57, 60, 63]` | `thm_poly_block_13_5_71` |
| `(14, 5, 71)` | `7` | `[4, 6, 8, 13, 25, 26, 34, 37, 45, 46, 58, 63, 65, 67]` | `thm_poly_block_14_5_71` |
| `(15, 5, 71)` | `7` | `[0, 3, 4, 5, 9, 13, 16, 23, 48, 55, 58, 62, 66, 67, 68]` | `thm_poly_block_15_5_71` |
| `(16, 5, 131)` | `2` | `[10, 16, 36, 39, 41, 54, 55, 61, 70, 76, 77, 90, 92, 95, 115, 121]` | `thm_poly_block_16_5_131` |
| `(17, 5, 151)` | `6` | `[0, 9, 17, 30, 33, 47, 63, 72, 73, 78, 79, 88, 104, 118, 121, 134, 142]` | `thm_poly_block_17_5_151` |
| `(18, 5, 241)` | `7` | `[17, 23, 29, 55, 58, 75, 76, 77, 105, 136, 164, 165, 166, 183, 186, 212, 218, 224]` | `thm_poly_block_18_5_241` |
| `(13, 6, 19)` | `2` | `[0, 1, 3, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18]` | `thm_poly_block_13_6_19` |
| `(14, 6, 31)` | `3` | `[1, 2, 6, 7, 8, 9, 13, 18, 22, 23, 24, 25, 29, 30]` | `thm_poly_block_14_6_31` |
| `(15, 6, 67)` | `2` | `[8, 15, 22, 26, 28, 29, 31, 35, 37, 38, 44, 49, 51, 56, 58]` | `thm_poly_block_15_6_67` |
| `(16, 6, 79)` | `3` | `[3, 5, 10, 12, 20, 25, 26, 28, 51, 53, 54, 59, 67, 69, 74, 76]` | `thm_poly_block_16_6_79` |
| `(17, 6, 157)` | `5` | `[2, 12, 27, 47, 51, 55, 62, 65, 97, 98, 107, 111, 115, 130, 135, 150, 152]` | `thm_poly_block_17_6_157` |
| `(18, 6, 199)` | `3` | `[7, 19, 28, 31, 40, 57, 68, 92, 99, 100, 107, 131, 142, 159, 168, 171, 180, 192]` | `thm_poly_block_18_6_199` |
| `(14, 5, 101)` | `2` | `[1, 7, 24, 26, 39, 48, 57, 63, 64, 76, 79, 95, 96, 97]` | `thm_poly_block_14_5_101` |
| `(15, 5, 151)` | `6` | `[14, 31, 38, 44, 53, 61, 91, 92, 95, 97, 105, 128, 129, 132, 138]` | `thm_poly_block_15_5_151` |
| `(16, 5, 211)` | `2` | `[5, 22, 46, 48, 51, 64, 102, 124, 130, 133, 135, 146, 184, 197, 200, 208]` | `thm_poly_block_16_5_211` |
| `(17, 5, 311)` | `17` | `[3, 5, 6, 23, 91, 125, 147, 151, 160, 187, 203, 213, 239, 246, 275, 278, 296]` | `thm_poly_block_17_5_311` |
| `(18, 5, 401)` | `3` | `[26, 35, 51, 65, 67, 171, 178, 192, 214, 216, 297, 303, 305, 308, 317, 327, 341, 366]` | `thm_poly_block_18_5_401` |
| `(18, 4, 1321)` | `13` | `[60, 168, 215, 236, 348, 469, 486, 493, 759, 815, 1029, 1037, 1052, 1079, 1094, 1146, 1225, 1303]` | `thm_poly_block_18_4_1321` |
| `(12, 3, 1213)` | `2` | `[4, 199, 249, 268, 298, 502, 723, 874, 913, 1007, 1011, 1199]` | `thm_poly_block_12_3_1213` |
| `(13, 3, 1759)` | `6` | `[48, 72, 467, 487, 538, 542, 910, 929, 1070, 1367, 1380, 1499, 1558]` | `thm_poly_block_13_3_1759` |
| `(14, 3, 2557)` | `2` | `[48, 88, 509, 681, 692, 1086, 1263, 1520, 1608, 1828, 1836, 1901, 2263, 2555]` | `thm_poly_block_14_3_2557` |
| `(17, 3, 9619)` | `2` | `[404, 1024, 3178, 3239, 3438, 4057, 4200, 4315, 4599, 4634, 5339, 5593, 6133, 6192, 6589, 8608, 8996]` | `thm_poly_block_17_3_9619` |
| `(12, 5, 31)` | `3` | `[0, 4, 5, 7, 9, 10, 13, 15, 17, 23, 27, 28]` | `thm_poly_block_12_5_31` |
| `(12, 6, 13)` | `2` | `[0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12]` | `thm_poly_block_12_6_13` |
| `(16, 7, 29)` | `2` | `[0, 1, 3, 4, 5, 7, 9, 10, 12, 13, 15, 17, 18, 19, 21, 22]` | `thm_poly_block_16_7_29` |
| `(17, 7, 43)` | `3` | `[2, 5, 6, 7, 11, 12, 13, 14, 20, 23, 25, 29, 31, 33, 37, 39, 42]` | `thm_poly_block_17_7_43` |
| `(18, 7, 43)` | `3` | `[0, 2, 5, 7, 9, 13, 21, 22, 23, 24, 27, 28, 29, 30, 33, 35, 40, 41]` | `thm_poly_block_18_7_43` |
| `(10, 5, 11)` | `2` | `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]` | `thm_poly_block_10_5_11` |
| `(16, 8, 17)` | `3` | `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16]` | `thm_poly_block_16_8_17` |
| `(17, 8, 17)` | `3` | `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]` | `thm_poly_block_17_8_17` |
| `(18, 9, 19)` | `2` | `[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]` | `thm_poly_block_18_9_19` |

[`polychromatic_blocks_and_blowups.json`](../certificates/algebraic/polychromatic_blocks_and_blowups.json) (`50` explicit blow-up records) and [`blowup_chain.json`](../certificates/algebraic/blowup_chain.json) (`90` cells across `3 ≤ t ≤ 18, 2 ≤ r ≤ 9`, incorporating the 10 improved Rabung bases/blocks contributed by **Alexander LaVerdi** plus our C99-discovered `h = 3..9` blocks, checked by [`code/review/verify_blowup_chain.py`](../code/review/verify_blowup_chain.py)) establish:

| `(t, r)` | `HJ(t, r) ≥` | `κ_ow(t, r) ≥` | Multiplier `(h, q) × Base` | Previous Baseline |
| :--- | :--- | :--- | :--- | :--- |
| `(5, 5)` | `37,090` | `37,084` | `(5, 5) × HJ(5, 4) ≥ 7,418` | `24,686` |
| `(5, 6)` | `107,236` | `107,152` | `(2, 83) × HJ(5, 3) ≥ 1,292` | `34,034` |
| `(6, 3..6)` | `8,012` (LaVerdi; `6,552` via `(3,13)`) / `253,512` / `1,267,560` / `4,030,036` | `8,010` .. `4,029,532` | `R(6,3) p=8011`, `(2, 503)`, `(5, 5)` | `6,200` .. `311,110` |
| `(7, 3..6)` | `50,394` / `1,853,682` / `12,975,774` / `90,830,418` | `50,356` .. `90,763,728` | `(3, 37)`, `(2, 1361)`, `(7, 7)`, `(6, 7)` | `19,844` .. `18,658,800` |
| `(8, 3..6)` | `436,218` / `16,012,002` / `112,084,014` / `1,745,308,218` | `436,108` .. `1,744,872,108` | `(3, 109)`, `(2, 4001)`, `(5, 7)` | `62,402` .. `86,017,085` |
| `(9, 3)` & `(9, 6)` | `2,195,510` & `19,998,900,590` | `2,195,268` & `19,996,705,320` | `(3, 241) × HJ(9, 2)` & `(2, 9109) × HJ(9, 3)` | `992,990` & `9,045,145,890` |
| `(10, 3..6)` | `14,626,688` / `892,227,968` / `9,814,507,648` / `445,221,756,032` | `14,626,188` .. `445,206,566,970` | `(3, 499)`, `(4, 61)`, `(5, 11)` on LaVerdi `HJ(10,2) ≥ 29,312` | `1,115,220` .. `12,821,681,786` (`34.72×` at `r=6`) |
| `(11..18, 3..6)` | Up to `HJ(17, 6) ≥ 7,189,590,474,754,289,234`, `HJ(18, 5) ≥ 224,225,232,213,856,402` & `HJ(18, 6) ≥ 44,620,821,210,557,423,998` | Up to `4.462 × 10¹⁹` | `C12_1213`, `C13_1759`, `C14_2557`, `C17_9619`, `P14_h5_101`..`P18_h5_401`, `S14_h6_31`..`S18_h6_199`, & LaVerdi `R13`/`R15`/`R17`/`R18` | Kim ([arXiv:2610.32000](https://arxiv.org/abs/2610.32000)) |
| `(16, 7..8)` | `24,703,543,220,690,059,850` | `24,703,538,850,431,292,600` | `S16_h7_29` (`h=7, q=29`) × `HJ(16, 6)` | First septimic `r = 7, 8` blow-up |
| `(17, 7..8)` | `309,152,390,414,434,437,062` | `309,152,364,139,858,323,102` | `S17_h7_43` (`h=7, q=43`) × `HJ(17, 6)` | First septimic `r = 7, 8` blow-up |
| `(18, 7)` | `1,918,695,312,053,969,231,914` | `1,918,695,230,913,792,306,652` | `S17_h7_43` (`h=7, q=43`) × `HJ(18, 6)` | First septimic `r = 7` blow-up |
| `(18, 8)` | `58,944,104,819,146,357,101,358` | `58,944,102,326,444,642,722,990` | `Q18_1321` (`h=4, q=1321`) × `HJ(18, 6)` | `r = 8` tower |
| `(16, 9)` | `5,919,480,063,468,111,237,850` | `5,919,479,016,263,691,458,080` | `O16_h8_17` (`h=8, q=17`) × `HJ(16, 7)` | First octic `r = 9` blow-up |
| `(17, 9)` | `69,156,670,776,661,508,141,846` | `69,156,664,899,099,935,114,598` | `O17_h8_17` (`h=8, q=17`) × `HJ(17, 7)` | First octic `r = 9` blow-up |
| `(18, 9)` | `1,119,937,991,563,780,784,925,802` | `1,119,937,944,202,448,211,736,828` | `N18_h9_19` (`h=9, q=19`) × `HJ(18, 8)` | First nonic `r = 9` blow-up (`1.12 × 10²⁴`) |

### 2D. Off-Diagonal Contiguous-Line Witnesses (`HJ(k, 2)`, `HJ(3, 3, 2, 2; 4)`, `HJ(k, 3)`, Ordered-Triple & König/Coset Census)

Symmetry-reduced simplex & coset certificates in [`certificates/off_diagonal/offdiag_hj_k2_certificates.json`](../certificates/off_diagonal/offdiag_hj_k2_certificates.json), [`certificates/off_diagonal/offdiag_hj_extensions.json`](../certificates/off_diagonal/offdiag_hj_extensions.json), [`certificates/off_diagonal/collapse_and_symmetry_census.json`](../certificates/off_diagonal/collapse_and_symmetry_census.json), [`certificates/off_diagonal/konig_and_coset_palettes.json`](../certificates/off_diagonal/konig_and_coset_palettes.json), and [`certificates/off_diagonal/konig_unsat_drup.json.gz`](../certificates/off_diagonal/konig_unsat_drup.json.gz) (all `118 SAT, 19 UNSAT`, including `13` deterministic 2WL DRUP proofs, verified by [`code/off_diagonal/verify_offdiag_hj.py`](../code/off_diagonal/verify_offdiag_hj.py) and formalized in [`lean/HJBounds/OffDiagonalHJ.lean`](../lean/HJBounds/OffDiagonalHJ.lean) and [`HypergraphRamseyAndSlicePotts.lean`](../lean/HJBounds/HypergraphRamseyAndSlicePotts.lean)):

| Pair / Tuple | Certified Bound | Comparison with CFR `arXiv:2607.18111` | Verification |
| :--- | :--- | :--- | :--- |
| `(4, 2)` | `HJ_sym(4, 2) = 4` (`T_3^(4)` SAT, `T_4^(4)` UNSAT) | Matches `G(4, 2) = 4` | Full `[4]³` brute force (`61` lines) + CaDiCaL UNSAT + Lean lift |
| `(6, 2)` | `HJ_sym(6, 2) = 6` (`T_5^(6)` SAT, `T_6^(6)` UNSAT) | Matches `G(6, 2) = 6` | Full `[6]⁵` brute force (`9,031` lines) + CaDiCaL UNSAT + Lean lift |
| `(8, 2)` | `HJ(8, 2) ≥ HJ_sym(8, 2) ≥ 7` | Equals `G(8, 2) = 7` (CFR Conjecture A borderline; `T_7^(8)` open) | Full `[8]⁶` brute force (`269,297` lines) + Lean lift |
| `(9, 2)` | `HJ(9, 2) ≥ HJ_sym(9, 2) ≥ 8` | `Z_2`-rev `T_7^(9)` SAT (`6,435` cells) | Full `[9]^7` C99 brute force (`5,217,031` lines) + Lean lift |
| **`(10, 2)`** | **`HJ(10, 2) ≥ HJ_sym(10, 2) ≥ 8`** | **Refutes Open Question D (`HJ(10, 2) > 7 = G(10, 2)`)** | Full `[10]^7` C99 brute force (`9,487,171` lines) + Lean lift |
| `(11, 2)` | `HJ(11, 2) ≥ HJ_sym(11, 2) ≥ 9` | `Z_2`-rev `T_8^(11)` SAT (`43,758` cells; `T_9^(11)` open) | Simplex (`31,824` corners) + `100,000` `[11]^8` lines + Lean lift |
| `(12, 2)` | `HJ(12, 2) ≥ HJ_sym(12, 2) ≥ 9` | `Z_2`-rev `T_8^(12)` SAT (`75,582` cells; `T_9^(12)` open) | Simplex (`50,388` corners) + `100,000` `[12]^8` lines + Lean lift |
| **`(3, 3, 2, 2; 4)`** | **`HJ(3, 3, 2, 2; 4) ≥ 12`** (`T_11^(3)` SAT) | **Improves CFR Section 5.3 (`≥ 11`)** (`T_12^(3)` open) | Full `[3]^11` C99 brute force (`4,017,157` lines) + `HJ4_3322_Lower` |
| `(4, 3)` | `HJ_sym(4, 3) = 8` (`T_7^(4)` SAT, `T_8^(4)` UNSAT) | First exact off-diagonal `l = 3` simplex threshold | Full `[4]^7` C99 brute force (`61,741` lines) + CaDiCaL UNSAT (`27.94s`) + `offdiag_k3_simplex_lift` |
| `(5, 3)` | `HJ(5, 3) ≥ HJ_sym(5, 3) ≥ 11` (`T_10^(5)` SAT) | First simplex lower bound (`T_11^(5)` open) | Full `[5]^8` at `n = 8` (`1,288,991` lines) + simplex `T_9^(5), T_10^(5)` + `offdiag_k3_simplex_lift` |
| `(6, 3)` | `HJ(6, 3) ≥ HJ_sym(6, 3) ≥ 13` (`T_12^(6)` SAT) | First simplex lower bound (`T_13^(6)` open) | Full `[6]^7` at `n = 7` (`543,607` lines) + simplex `T_8^(6)..T_12^(6)` + `offdiag_k3_simplex_lift` |
| **`(7, 3)`** | **`HJ(7, 3) ≥ HJ_sym(7, 3) ≥ 15`** (`T_14^(7)` SAT) | First simplex lower bound (`38,760` cells) | `Z_2`-rev `T_10^(7)..T_14^(7)` SAT (`100k` `[7]^14` lines) + `offdiag_k3_simplex_lift` |
| `GHJ(3, 3)`, `(3,3,2;3)`, `(3,2,2;3)`, `(4,2;4)_off`, `(5,2;5)_off`, `(6,2;6)_off`, `(4,2,2;4)`, & `(3, 2^s; s=1..6)` | `HJ(4, 2; 4)_off = 4` (`cube_4_2_n4` UNSAT); `HJ(5, 2; 5)_off ≤ 5`; `HJ(6, 2; 6)_off = 6` (`cube_6_2_n6` UNSAT); `HJ(4, 2, 2; 4) ≤ 7`; `κ_all^Gal = 4, HJ_sym = 8`; `κ(3,3,2;3) = 6, HJ_sym = 9`; `κ(3,2,2;3) = 3, HJ_sym = 5`; `(4,2;4)` `κ_sym = 2 < 3`; exact `κ_{all,off}(3, 2^s) = 2, 3, 4, 6, 8, 9`; `HJ_{1-comp,off}(3,3,2) = 9` (`B_8` `511` words + `B_9` UNSAT); & König refutation `HJ_{sym,off}(3, 2^6) = 12 < 13` | Ordered-triple, unrestricted cube, & `GF(2^s)` König/coset census (`118 SAT, 24 UNSAT`) | Lean kernel (`gallai_bracket4_3_3_infinite`, `offdiag_332_bracket6_infinite`, `unconditional_offdiag_322_bracket4_finite`, `offdiag_42_sym_bracket3_unsat`) + `18` C99 2WL DRUPs (`950,734` steps across `konig_unsat_drup.json.gz` & `unrestricted_cubes_and_b9_drup.json.gz`) |

### 2C. `C₃`-Rotation Simplex Colourings for `HJ(3, r)`

| Bound | Simplex | Previous (`arXiv:2611.22205`) | Certificate |
| :--- | :--- | :--- | :--- |
| `HJ(3, 4) ≥ 54` | `T₅₃⁽³⁾` | `51` (`HJ34_T50.json`) | [`HJ34_T53_rot.json`](../certificates/simplex/HJ34_T53_rot.json) |
| `HJ(3, 5) ≥ 86` | `T₈₅⁽³⁾` | `85` (transfer of `W(5, 3) > 170`) | [`HJ35_T85_rot.json`](../certificates/simplex/HJ35_T85_rot.json) |
| `HJ(3, 6) ≥ 162` (`3 · HJ(3, 4)`; `T₁₁₉⁽³⁾` gives `120`) | `T₅₃⁽³⁾ × P3` / `T₁₁₉⁽³⁾` | `117` (transfer of `W(6, 3) > 233`) | [`blowup_chain.json`](../certificates/algebraic/blowup_chain.json), [`HJ36_T119_rot.json`](../certificates/simplex/HJ36_T119_rot.json) |
| `HJ(3, 7) ≥ 174` | `T₁₇₃⁽³⁾` | `172` (transfer of `W(7, 3) > 343`) | [`HJ37_T173_rot.json`](../certificates/simplex/HJ37_T173_rot.json) |

---

## 3. Restricted Colouring Classes, Equivariant SAT, and Cross-Field Structures

| Setting | Result | Verification | Evidence / Code |
| :--- | :--- | :--- | :--- |
| `C₄-flip` on `T₁₃⁽⁴⁾` | A line-free equivariant colouring exists (SAT; another proof of `HJ(4, 2) ≥ 14`) | Lean kernel (`hj42_c4flip_ge_14`) + Exact | [`CERT_t13c4_cms.json`](../certificates/simplex/CERT_t13c4_cms.json), [`CERT_t13_C4_flip_cadical195.json`](../certificates/simplex/CERT_t13_C4_flip_cadical195.json) |
| `C₄-flip` on `T₁₄⁽⁴⁾` | No line-free equivariant colouring (UNSAT, 64 cubes, 172 orbits, `25,011,349` DRUP lines). Empty whenever `4 ∣ n` (non-monotone in `n`), so no threshold is claimed | SAT + 2WL RUP-verified metadata (per-cube SHA-256; re-generable via `prove_t14c4_drup.py`) | [`T14_C4flip_drup_verified.json`](../certificates/sat_unsat/T14_C4flip_drup_verified.json), [`t14c4_independent.cnf`](../certificates/sat_unsat/t14c4_independent.cnf) |
| `V₄-flip` on `T₁₃⁽⁴⁾` | No line-free equivariant colouring (UNSAT, 16 cubes, 140 orbits, `4,749,715` DRUP lines). Empty whenever `2 ∣ n` (non-monotone in `n`), so no threshold is claimed | SAT + 2WL RUP-verified metadata (per-cube SHA-256; re-generable via `resolve_v4_flip.py`) | [`equivariant_probes_v4_c2d.json`](../certificates/sat_unsat/equivariant_probes_v4_c2d.json), [`resolve_v4_flip.py`](../code/sat_equivariant/resolve_v4_flip.py) |
| One-weight `D = 3..13` on `T₁₄⁽⁴⁾` | All `145` canonical coprime tuples `w = (0, w₁, w₂, D)` (`3 ≤ D ≤ 13`) are UNSAT | SAT solver (CaDiCaL 1.9.5) + Exact canonical tuple audit | [`T14_oneweight_D3_to_13_unsat.json`](../certificates/sat_unsat/T14_oneweight_D3_to_13_unsat.json), [`wscan_finish_D11_12.py`](../code/sat_equivariant/wscan_finish_D11_12.py) |
| Transposition flip (all `n`) & `C2d_flip` / `V4_flip` (even `n`) | Empty (fixed-cell parity contradiction) | Lean kernel | `no_transposition_flip`, `no_double_transposition_flip_even`, `t14_no_C2d_flip` ([`EquivariantAlgebra.lean`](../lean/HJBounds/EquivariantAlgebra.lean)) |
| Normalizer `D₄` & `120°` Potts bridge | `τ₀₂` normalizer symmetry breaking on `C₄-flip` / `C2d_inv` + rationalized Potts `0/-6` dichotomy & 2D Gram PSD | Lean kernel | [`PottsAndNormalizer.lean`](../lean/HJBounds/PottsAndNormalizer.lean) |
| NOF `Exactly-N_t` communication & two-sided `(3, 3)` ceilings | Two-sided corner-free bijection (`nof_cylinder_bijection_3`), `24` SAT witnesses (`HJ_sym^±(3, 3) ∈ [18, 460]`, exact `HJ_rot^±(3, 3) = 18`), `κ_sym^±(3, 3) ≤ 58` (`K=58` 2D dual barrier), `τ_max(3, 3) ∈ [13, 40]`, & protocol simulator (`p=7,13`, `mp=111`, `N=23`) | Lean kernel (`NOFCommunication`, `BoundaryAndDichotomyTheorems`) + Exact zero-float + C99 2WL BDRUP (`6,397,758` steps) | [`NOFCommunication.lean`](../lean/HJBounds/NOFCommunication.lean), [`BoundaryAndDichotomyTheorems.lean`](../lean/HJBounds/BoundaryAndDichotomyTheorems.lean), [`nof_two_sided_certificates.json`](../certificates/nof/nof_two_sided_certificates.json), [`twosided_rainbow_gadgets_drup.json`](../certificates/sat_unsat/twosided_rainbow_gadgets_drup.json), [`verify_nof_two_sided.py`](../code/nof/verify_nof_two_sided.py), [`independent_audit_twosided_and_taumax33.py`](../code/independent_audit_twosided_and_taumax33.py) |
| Collapse / Torus rigidity, `(ℤ/13ℤ)³`, `(ℤ/14ℤ)²`, `(ℤ/13ℤ)²`, `T₂₂⁽³⁾\|₁..₁₇`, & 6-invariant lab | Theorem 2 (`collapse_implies_symmetric_hj_lower`, `torus_quotient_two_sided_3`), `(ℤ/13ℤ)³` (`τ_max(4, 2) ≥ 13`), `105/105` `(ℤ/14ℤ)²` UNSAT at `K = 13`, `(ℤ/13ℤ)²` (`τ_max(3, 3) ≥ 13`), `T₂₂⁽³⁾\|₁..₁₇` (`HJ_sym^[17](3, 3) ≥ 23`), `B = 4` bulk-shell `T₂₁⁽³⁾`, & Gallai `(ℤ/6ℤ)²` | Lean kernel + Exact + CaDiCaL Cube-and-Conquer | [`CollapseAndBracketTheory.lean`](../lean/HJBounds/CollapseAndBracketTheory.lean), [`collapse_torus_and_6_invariants.json`](../certificates/sat_unsat/collapse_torus_and_6_invariants.json), [`verify_collapse_and_6_invariants.py`](../code/sat_equivariant/verify_collapse_and_6_invariants.py) |
| `C2d_inv` (`T₁₄⁽⁴⁾`) & `C₃-rot` (`T₂₂⁽³⁾`) full `L^[22]` | **Open** (`344` orbits / standalone CNF; `T₂₂⁽³⁾\|₁..₁₇` solved above) | SAT benchmark encoding | [`equivariant_atlas.py`](../code/sat_equivariant/equivariant_atlas.py), [`t22rot_independent.cnf`](../certificates/sat_unsat/t22rot_independent.cnf) |

### 3B. Finite-Bracket Phase Transition (`bracket_phase_transition.json`)

Certificates in [`certificates/sat_unsat/bracket_phase_transition.json`](../certificates/sat_unsat/bracket_phase_transition.json) (verified by [`code/sat_equivariant/verify_bracket_phase_transition.py`](../code/sat_equivariant/verify_bracket_phase_transition.py) and formalized in [`RadixAndBlowUp.lean`](../lean/HJBounds/RadixAndBlowUp.lean)):

* **Universal Carry-Free `r`-Adic Torus Theorem (`radic_torus_bracket_hj_infinite`, pure Lean 4 kernel):** For every `t ≥ 2` and `r ≥ 2` (prime or composite), `χ_{t,r}(w) = (∑_{j=1}^{t-1} ⌊count_j(w)/r^{j-1}⌋) mod r` proves **`HJ^[r^(t-1)-1](t, r) = ∞`** and `κ_sym(t, r) ≥ r^{t-1} - 1`.
* **`(t = 3, r = 2)` exact transition (`K = 1..6`):** `K = 1` (`1D cyclic Z_2`, `∞`), `K = 2` (`2D torus Z_3^2`, `∞`), `K = 3` (`2D torus Z_4^2`, `∞`), followed by exact collapse `HJ_sym^[4](3, 2) = HJ_sym^[5](3, 2) = HJ_sym^[6](3, 2) = 4` (`T_3^(3)` SAT, `T_4^(3)` UNSAT via CaDiCaL AND formally proved by the 12-leaf DPLL Lean 4 kernel theorem `hj_sym_bracket4_3_2_unsat`, establishing exact **`κ_sym(3, 2) = κ_all(3, 2) = 3`**).
* **`(t = 4, r = 2)` critical window & exhaustive 1D `Z_M` census (`K = 13`):** `K = 1..10` admit explicit `1D cyclic Z_M` witnesses (`M = 2..7` for `K = 1..6`, and `M = 11` for `K = 7..10`), proving `HJ^[10](4, 2) = ∞` (`K_inf(4, 2) ≥ 10`); using `W(4, 2) = 35`, standard weights `(0, 1, 2, 3)` have exact all-`M` ceiling `K_max = 10` (`M = 12..34` UNSAT at `K = 11`, and every `M ≥ 35` forced by `d ≤ ⌊34/3⌋ = 11`); general-weight `p = 13` Rabung on `Z_26` (`S = [0, 1, 3, 11]`) proves `HJ_sym^[12](4, 2) = ∞` (`κ_sym(4, 2) ≥ 12`); an exhaustive CaDiCaL census over all `56,846` non-colliding ordered general-weight 1D `Z_M` palettes `(0, s_1, s_2, s_3)` (`M = 14..36`) shows all `23` moduli UNSAT at `K = 13`; and above `K_inf`, `T_13^(4)` witnesses confirm `HJ_sym^[K](4, 2) ≥ 14` at `K ∈ {11, 13, 14, 18}`.
* **Generalized Rabung infinity corollaries:** Every Rabung prime `p` in [`algebraic.json`](../certificates/algebraic.json) satisfies `HJ^[p-1](t, r) = ∞` (up to `HJ^[23,646,672](18, 2) = ∞`).

---

## 4. Rabung Certificates, the `arXiv:2611.22205` Archive, PHJ, and Auxiliary Checks

| Result Family | Verified Content | Verification | Evidence |
| :--- | :--- | :--- | :--- |
| Generalized Rabung (`4 ≤ t ≤ 18`) | 46 records up to `HJ(18, 2) ≥ 23,646,674`: the 19 of Table 1 of `arXiv:2611.22205` (`t ≤ 11`), 3 more mentioned there, 14 from the lower-bounds preprint, and **10 larger-prime Proposition 3 certificates contributed by Alexander LaVerdi** (`(6, 3)` and `(10..18, 2)`) | Exact | [`certificates/algebraic.json`](../certificates/algebraic.json), [`code/verify_all.py`](../code/verify_all.py) (`p ≤ 100,000`), [`code/review/verify_rabung.py`](../code/review/verify_rabung.py) (all `61,445,656` translates) |
| One-weight lower bound (new in the lower-bounds preprint) | `HJ_ow(t, r) ≥ (1 - o(1)) · (log₂ r / (2(r-1))) · (t-1) r^(t-1)` | Analytic + Exact (`r=2..6`) | [`code/verify_all.py`](../code/verify_all.py), [`code/review/verify_recursion.py`](../code/review/verify_recursion.py) |
| Van der Waerden (`W(r, k)`) | `W(8, 3) > 522`, `W(11, 3) > 1,193`, `W(17, 3) > 3,620` | Exact | [`certificates/vdw/`](../certificates/vdw/), [`code/verify_all.py`](../code/verify_all.py) |
| Polynomial Hales–Jewett (`PHJ`) | Cyclic (`42, 98, 74`), interval (`14, 6, 8, 3`), & exact `PHJ(1,2;2) = 3` odd 7-cycle | Exact | [`phj_certificates.json`](../certificates/phj/phj_certificates.json), [`verify_phj.py`](../code/phj_and_vdw/verify_phj.py) |
| GR subspaces & `G([t]ⁿ)` | `gr_divisible_scales_tight`, `pencil_size_ge_4_all`, triangle counts on `[2]³, [2]⁴, [3]², [3]³, [3]⁴` | Exact + Lean kernel | [`RadixAndBlowUp.lean`](../lean/HJBounds/RadixAndBlowUp.lean), [`code/verify_all.py`](../code/verify_all.py) |

### 4A. Proposition 3 Rabung Certificates Contributed by Alexander LaVerdi ([`alexanderlvdi/new-records-2026-11`](https://github.com/alexanderlvdi/new-records-2026-11))

All `10` certificates below satisfy Proposition 3 of `arXiv:2611.22205` (primality, `r ∣ p - 1`, primitive root `g`, `t` distinct residues of both parities, and Condition `(R)` across all `p` translates) and are archived in [`certificates/algebraic.json`](../certificates/algebraic.json) alongside the propagated `3 ≤ r ≤ 6` blow-up bounds in [`blowup_chain.json`](../certificates/algebraic/blowup_chain.json):

| `(t, r)` | `p` | `g` | `HJ(t, r) ≥` | `κ_ow(t, r) ≥` | Previous Repo Bound | Propagated `r = 6` Blow-Up (`HJ(t, 6) ≥`) |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `(6, 3)` | `8,011` | `14` | `8,012` | `8,010` | `6,552` (`6,248` Rabung) | `4,030,036` (`503 · HJ(6, 3)`) |
| `(10, 2)` | `29,311` | `3` | `29,312` | `29,310` | `18,434` | `445,221,756,032` |
| `(11, 2)` | `63,611` | `2` | `63,612` | `63,610` | `36,872` | `6,689,415,083,292` |
| `(12, 2)` | `99,991` | `6` | `99,992` | `99,990` | `93,188` | `13,350,661,561,624` |
| `(13, 2)` | `340,687` | `3` | `340,688` | `340,686` | `189,188` | `181,878,513,151,952` |
| `(14, 2)` | `448,169` | `3` | `448,170` | `448,168` | `447,944` | `749,543,465,823,690` |
| `(15, 2)` | `1,560,539` | `2` | `1,560,540` | `1,560,538` | `914,778` | `10,230,626,113,983,060` |
| `(16, 2)` | `5,652,649` | `11` | `5,652,650` | `5,652,648` | `2,079,072` | `355,119,087,135,887,650` |
| `(17, 2)` | `11,766,217` | `5` | `11,766,218` | `11,766,216` | `4,363,244` | `962,046,482,214,019,394` |
| `(18, 2)` | `23,646,673` | `5` | `23,646,674` | `23,646,672` | `8,525,262` | `9,948,107,497,049,175,182` |
