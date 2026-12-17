# Historical Milestones & Superseded Intermediate Certificates

All certificates listed below remain archived in [`certificates/`](../certificates/) and indexed in [`certificates/manifest.json`](../certificates/manifest.json) to preserve reproducibility and SHA-256 reference integrity for published preprint [`arXiv:2612.00469v1`](https://arxiv.org/abs/2612.00469) (`v2.7`–`v2.18` progression, Zenodo [`10.5281/zenodo.24297573`](https://doi.org/10.5281/zenodo.24297573)). For active headline bounds, see [`README.md`](../README.md) and [`docs/RESULTS_AND_TABLES.md`](RESULTS_AND_TABLES.md).

---

## 1. Unrestricted `HJ(4, 2)` Descent (`10¹¹ → 10,688 → 6,931 → … → 67`)

| Bound | Method / Milestone | Archived Certificate(s) | Checker / Proof Tier |
| :--- | :--- | :--- | :--- |
| **`HJ(4, 2) ≤ 67`** *(Current best)* | 2-anchor square-parity chain (`1/11`) + odd-parity uniform completion (`57,008` embeddings / `45,202` orbits) | `CERT_HJ42_CHAIN_1OVER11_n67.json` + `_data.npz` | Lean Tier 1 (`ChainParityTheorem`) + Exact `Fraction`/`int` (zero SAT) |
| `HJ(4, 2) ≤ 77` | `[4]⁶` 4-star RUP (`β*(6) ≥ 1/13`) + odd-parity | `CERT_HJ42_D6_1OVER13_ODDPARITY_n77.json`, `cert_d6_4star_1_over_13_rup.json` | Exact `Fraction` + RUP |
| `HJ^[66](4, 2) ≤ 87`, `HJ^[60] ≤ 99` *(Wave 6)* | `[4]⁶` bracket tails superseded by Wave-7 `HJ^[64..62] ≤ 68`, `HJ^[60] ≤ 69` | `CERT_HJ42_D6_BRACKET_K66_n87.json`, `K60_n99.json` | Exact `Fraction` |
| `HJ(4, 2) ≤ HJ^[88](4, 2) ≤ 90` | Theorem III zero-TV + odd-parity rank-1 cuts | `CERT_HJ42_THM3_ODDPARITY_n90.json` + `_data.npz` | Lean Tier 1 + Exact `int`/`Fraction` |
| `HJ(4, 2) ≤ 91` | Theorem III zero-TV slice mixing (`K_R = 88`, `4,362` tuples) | `CERT_HJ42_THM3_ZEROTV_n91.json` + `_data.npz` | Exact `90`-bit integer Gershgorin |
| `HJ(4, 2) ≤ HJ^[125](4, 2) ≤ 132`, `134`, `136`, `150` | Shifted-Dirichlet product SDPs (`n=134` in `arXiv:2612.00469v1`) | `CERT_HJ42_CLASSIC_SDP_n132..n150.json` | Exact zero-float & dense `float64` |
| `HJ(4, 2) ≤ 276`, `340`, `420` | Simplex Nonparametric `S₄`-orbit, Chevalley-10, & Simplex SDPs | `CERT_HJ42_NONPARAM_n276.json`, `CHEV10_n340.json`, `SIMPLEX_n420.json` | Dense `float64` Gershgorin |
| `HJ(4, 2) ≤ 6,931` | Multinomial SOS quartic (`Q₀ / Q₁`) | `CERT_HJ42_FINAL_BEST_n6931.json` | Lean `SOSQuartic` + `Decimal` / `float64` |
| **`HJ(4, 2) ≤ 10,688`** *(Pure Lean baseline)* | Uniform Fejér realization (`K = 90`) | `EXACT_FEJER_K90_n10688.json` | Pure Lean 4 Kernel (`ExactFejerKappaAll`) |

---

## 2. Coordinate-Symmetric `HJ_sym(4, 2)` & Brackets (`1,266 → 48 → 37 → 36`)

| Bound | Method / Milestone | Archived Certificate(s) | Checker / Proof Tier |
| :--- | :--- | :--- | :--- |
| **`HJ_sym(4, 2) ≤ 36`** *(Current best)* | 3D 10-SYT Jucys–Murphy Block Cholesky + `433` `S₄`-invariant odd-parity orbits (`+2.220e-5`) | `CERT_HJsym42_3D_ODDPARITY_n36.json`, `K35_n36` | Lean Tier 1 + Exact `84`-bit `int`/`Fraction` |
| `HJ_sym(4, 2) ≤ 37`, `38..45` | Zero-TV 3D Block SDP without odd-parity cuts (`K=35→37`, `30→38`, `25→45`, `22→59` superseded by `36, 37, 44, 58`) | `CERT_HJsym42_ZEROTV3D_n37.json` (`K35`, `K30`, `K25`, `K22`) | Exact integer Gershgorin |
| `HJ_sym(4, 2) ≤ 48`, `49` (`K=40/35/30`) | 1D `T₂⁽⁴⁾` finite slice SDP (`n=48` in `arXiv:2612.00469v1`) | `CERT_HJsym42_T2_FINSDP_n48.json`, `n49.json`, `BRACKET_K*.json` | Exact zero-float & dense `float64` |
| **`HJ_sym^[20](4, 2) ≤ 192`** *(Current best)* | Wave-7 hybrid `int32`/`int64` BW-20 DP + 88-bit Cholesky (`1S` & `2S`) | `CERT_HJsym42_BW20_DP_K20_n192.json`, `2S_DP_K20_n192.json` | Exact DP + integer Cholesky |
| `HJ_sym^[20](4, 2) ≤ 194, 196, 448, 483, 16,499` | Wave-6 DP `194`, Thm V `1D` `196`, Thm IVb Toeplitz `448`, Thm IV Szegő `483`, Lean `16,499` | `BW20_DP_K20_n194.json`, `THM5_1D_K20_n196.json`, `THM4B_FINITE_TOEP_K20_n448.json`, `SZEGO_SOS_K20_n483.json`, `EXACT_RATIONAL_SOS_HJsym42_K20_n16499.json` | Exact / Lean Tier 1 (`SymmetricT2Parity`) |
| **`HJ_sym(4, 2) ≤ 1,266`** *(Pure Lean baseline)* | Finite `T₂⁽⁴⁾` rational Fejér–Riesz SOS (`K = 60`) | `EXACT_RATIONAL_SOS_HJsym42_K60_n1266.json` | Pure Lean 4 Kernel (`SymmetricT2Parity`) |

---

## 3. Symmetric `(3, 3)` One-/Two-Sided & Brackets (`460 → 150 → 144`, `376 → 332 → 229`, `159 → 137 → 135 → 132`)

| Bound | Method / Milestone | Archived Certificate(s) | Checker / Proof Tier |
| :--- | :--- | :--- | :--- |
| **`HJ_sym^±(3, 3) ≤ 144`** *(Current best)* | Direct zero-TV two-sided slice Potts SDP across 7 gadgets | `CERT_HJsym33_TWOSIDED_ZEROTV_n144.json` | Lean Tier 1 + Exact + C99 2WL BDRUP |
| `HJ_sym^±(3, 3) ≤ 150`, `460` | Earlier two-sided slice SDPs | `CERT_HJsym33_TWOSIDED_ZEROTV_n150.json`, `CERT_HJsym33_TWOSIDED_n460.json` | Exact + BDRUP |
| **`HJ_sym(3, 3) ≤ 229`** (`n=241`) | Nested-Simplex zero-Cholesky parity + Push-7 `CaDiCaL` 7-Venn SAT | `CERT_HJsym33_PUSH7_NESTED_n229.json`, `NESTED_n241.json`, `PUSH8_ALL_PROVED_GADGETS.json` | Exact `Fraction` + Solver-Trusted SAT |
| `HJ_sym(3, 3) ≤ 332` (`^[225] ≤ 366`), `376` | Direct 84-bit / pooled `int64` 1S slice Potts SDPs | `CERT_HJsym33_ONESIDED_DIRECTSDP_n332.json`, `K225_n366`, `ZEROTV_n376.json` | Exact `int`/`Fraction` + `T10_s7` BDRUP (see partial sub-gadget note in `README.md`) |
| **`κ_all(3, 3) ≤ 132`** (`^[133..135]`) | Push-8 `7`-Venn `CaDiCaL` UNSAT + 1D SOS | `CERT_KAPPA33_LE_132_PUSH8_1D_SOS.json`, `PUSH8_ALL_PROVED_GADGETS.json` | Exact `Fraction` + Solver-Trusted SAT |
| `κ_all(3, 3) ≤ 135` (`^[136..137]`), `137`, `141`, `159` | Pruned-10 SOS + `T10_s6_p ≥ 3` BDRUP (`135`); Lean pure-kernel pruned SOS (`137`, `K138..300`), unpruned (`141`), `T₁₁` (`159`, `arXiv:2612.00469v1`) | `CERT_kappa33_PRUNED10_SOS_K136.json`, `T10_s6_p_ge3_drup.json`, `CERT_kappa33_MULTISCALE_SOS*.json`, `CERT_kappa_sym_3_3_T11s18*.json` | Exact + BDRUP (`≤135`) / Pure Lean 4 (`≤137, 141`) |
