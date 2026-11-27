# Complete Master Tables of Verified Results

Every numerical bound, certificate, and classification below is independently checked by `python code/verify_all.py` and (where indicated) formally machine-checked in Lean 4.35.0 (`lean/HJBounds/`).

---

## Table 1: Upper Bounds on $\mathrm{HJ}(4, 2)$ and $\mathrm{HJ}(3, r)$

### 1A. $\mathrm{HJ}(4, 2)$ Upper-Bound Progression

| Stage / Method | $\mathrm{HJ}(4,2) \le$ | Improvement vs.\ $10^{11}$ | Verification Status |
| :--- | ---: | ---: | :--- |
| Lavrov (2016), *SIAM J. Discrete Math.* | $10^{11}$ | $1\times$ | Literature baseline |
| Analytic zero-LP quadratic kernel ($M=90, R\equiv 0$) | $95\,000$ | $1.05\times 10^6\times$ | Exact verifier (`MARGIN = +2.57e-4`) |
| Analytic zero-LP Gaussian kernel ($M=90, R\equiv 0$) | **$90\,000$** | $1.11\times 10^6\times$ | Exact verifier (`MARGIN = +1.32e-4`) |
| Equal-block $L^1$-residual Bochner–Toeplitz LP | $20\,500$ | $4.88\times 10^6\times$ | `CERT_HJ42_EXACTLP_n20500_M80_K320.json` |
| Equal-block direct banded Cholesky + Gershgorin | $18\,000$ | $5.56\times 10^6\times$ | `push_cholesky_hj42.py` |
| General $\mathbf{a}=(a_1,a_2,a_3,a_4)$ + $\beta_m$-Cholesky | $10\,000$ | $1.00\times 10^7\times$ | `CERT_HJ42_GENA_BETA_n10000_K110.json` |
| General $\mathbf{a}$ + 7-basis Halo + Cauchy–Schwarz TV | $7\,885$ | $1.27\times 10^7\times$ | `CERT_HJ42_HALO_BEST_n7885.json` (dense audited) |
| General $\mathbf{a}$ + 10-basis Halo + SOS `Q0, Q1` | $7\,100$ | $1.41\times 10^7\times$ | `CERT_HJ42_SUB7K_n7100_KR138.json` (dense audited) |
| General $\mathbf{a}$ + `RD17` ($c_d=0.12$) + `Halo10b` + SOS | $7\,000$ | $1.43\times 10^7\times$ | `CERT_HJ42_7000_KR140_cd12.json` |
| **Multinomial Polished `RD17` + `Halo10b` + SOS `Q0, Q1`** | **$\mathbf{6\,931}$** | **$\mathbf{1.443\times 10^7\times}$** | **`CERT_HJ42_FINAL_BEST_n6931.json` + Lean 4 + Pure-NumPy Full-Dense Audit (`MARGIN = +1.041e-7`, pad `7.04e-17`)** |
| Simplex-Reweighted 3D Gaussian ($T_{n-k}^{(4)}$ exact TV) | $420$ | $2.38\times 10^8\times$ | `CERT_HJ42_SIMPLEX_n420.json` |
| Simplex-Reweighted Deconvolved Background | $380$ | $2.63\times 10^8\times$ | `CERT_HJ42_DECONV_n380.json` |
| **Simplex-Reweighted `Chev10` (18 KB Pure JSON)** | **$\mathbf{340}$** | **$\mathbf{2.941\times 10^8\times}$** | **`CERT_HJ42_CHEV10_n340.json` + Lean 4 `SimplexReweight` (`MARGIN = +2.688e-4`, pad `1.01e-16`)** |
| **Simplex-Reweighted Joint Nonparametric $S_4$-Orbit** | **$\mathbf{276}$** | **$\mathbf{3.623\times 10^8\times}$** | **`CERT_HJ42_NONPARAM_n276.json` + `CERT_HJ42_NONPARAM_n276_g.npz` + Lean 4 `SimplexReweight` (`MARGIN = +7.921e-6`, pad `9.45e-17`)** |

*Theoretical Floors:* The multinomial Lavrov paradigm has an idealized flat-Toeplitz floor at $n \approx 3\,300$ (`6,931` is within $2.10\times$); the Simplex-Reweighted 3D Gaussian paradigm bypasses the $O(\sqrt{n})$ multinomial standard deviation by choosing $\sigma = \Theta(n)$ directly on $T_{n-k}^{(4)}$, collapsing the upper bound to $\mathbf{276}$.

### 1B. $\mathrm{HJ}(3, r)$ Frame Valid-Pair Disjointness Upper Bounds ($r = 2 \dots 6$)

| $r$ | Previous Best (Conlon 2022) | **Verified Bound (This Work)** | Certified Block Decomposition $[n_1, \dots, n_r]$ | Lean 4 Theorem |
| :---: | :--- | :--- | :--- | :--- |
| $2$ | $66$ (frame baseline; exact $=4$) | **$8$** | `[6, 2]` | `hj32_level_bound` |
| $3$ | $3^{36}+732 \approx 1.50\times 10^{17}$ | **$\mathbf{571}$** (exact global min) | `[446, 85, 40]` | `hj33_level_bound` |
| $4$ | $\approx 1.1\times 10^{130}$ | **$\mathbf{21\,985\,372}$** | `[21607805, 316101, 45296, 16170]` | `hj34_level_bound` |
| $5$ | double-exp | **$\mathbf{3\,240\,153\,710\,264\,187\,520}$** | `[3240076884632112528, 76338741782769, 440888111201, 35819949496, 10182231526]` | `hj35_level_bound` |
| $6$ | double-exp | **$\mathbf{25\,786\,061\,996\,950\,059\,084\,152\,353\,272\,059\,494\,870\,024\,756}$** | `[25786061996588247158087104866197352873198132, 361810309491278068314343603175424, 1612681534699292770334408704, 3654797978863254059876352, 192228108062814856282112, 45409551328959143084032]` | `hj36_level_bound` |

---

## Table 2: Lower Bounds on $\mathrm{HJ}(t, r)$ and $\kappa_{\mathrm{ow}}(t, r)$

### 2A. Small $t$ Simplex SAT & One-Weight Records

| $(t, r)$ | Best Verified Lower Bound | Upper Bound | Method / Witness |
| :---: | :---: | :---: | :--- |
| $(3, 2)$ | **$4$ (exact)** | $4$ | Hindman–Tressler (2014) |
| $(3, 3)$ | **$\ge 22$** ($T_{22}^{(3)}$ rot-UNSAT) | **$\le 571$** | $T_{21}^{(3)}$ (`HJ33_T21_calibration.json`, Lean 4 `hj33_sym_ge_22`) |
| $(3, 4)$ | **$\ge 54$** | **$\le 21\,985\,372$** | $T_{53}^{(3)}$ rot-equivariant (`HJ34_T53_rot.json`) |
| $(3, 5)$ | **$\ge 86$** | **$\le 3.2402\times 10^{18}$** | $T_{85}^{(3)}$ rot-equivariant (`HJ35_T85_rot.json`) |
| $(3, 6)$ | **$\ge 120$** | **$\le 2.5786\times 10^{43}$** | $T_{119}^{(3)}$ rot-equivariant (`HJ36_T119_rot.json`) |
| $(3, 7)$ | **$\ge 174$** | $< 7^{128}$ | $T_{173}^{(3)}$ rot-equivariant (`HJ37_T173_rot.json`) |
| $(4, 2)$ | **$\ge 14$** (ow $D\le 13$ UNSAT at 14) | **$\le 276$** ($\le 340$ JSON / $\le 6\,931$ Multinomial) | `WCERT_t4r2n13_0-1-5-6.json` & `T_13^(4)` $C_4$-flip (Lean 4) |

### 2B. Algebraic Lower-Bound Records ($4 \le t \le 18$, $2 \le r \le 6$)

| $(t, r)$ | Previous Best | **New $\mathrm{HJ}(t, r) \ge$** | **New $\kappa_{\mathrm{ow}}(t, r) \ge$** | Method & Parameters |
| :---: | ---: | ---: | ---: | :--- |
| $(4, 3)$ | $98$ | **$164$** | $162$ | Rabung ($p=163, g=2$) |
| $(4, 4)$ | $350$ | **$762$** | $760$ | Rabung ($p=761, g=6$) |
| $(4, 5)$ | $752$ | **$\mathbf{1\,556}$** | **$\mathbf{1\,554}$** | $m=5$ Zipper ($p=311, g=17, S=\{0,1,22,23\}$) |
| $(4, 6)$ | $3\,260$ | **$\mathbf{3\,838}$** | **$\mathbf{3\,836}$** | $m=3$ Zipper ($p=1\,279, g=3, S=\{0,1,23,24\}$) |
| $(5, 2)$ | $45$ | **$84$** | $82$ | Rabung ($p=83, g=2$) |
| $(5, 3)$ | $544$ | **$1\,292$** | $1\,290$ | Rabung ($p=1\,291, g=2$) |
| $(5, 4)$ | $4\,427$ | **$7\,418$** | $7\,416$ | Rabung ($p=7\,417, g=5$) |
| $(5, 5)$ | $3\,064$ | **$\mathbf{37\,090}$** (direct: $15\,512$) | **$\mathbf{37\,084}$** | Decoupled Blow-Up $(h=5, q=5) \times 7\,418$ |
| $(5, 6)$ | $24\,687$ | **$\mathbf{107\,236}$** (direct: $39\,015$) | **$\mathbf{107\,152}$** | Decoupled Blow-Up $(h=2, q=83) \times 1\,292$ |
| $(6, 2)$ | $227$ | **$504$** | $502$ | Rabung ($p=503, g=5$) |
| $(6, 3)$ | $2\,239$ | **$6\,248$** | $6\,246$ | Rabung ($p=6\,247, g=5$) |
| $(6, 4)$ | $51\,122$ | **$\mathbf{253\,512}$** | **$\mathbf{253\,008}$** | Decoupled Blow-Up $(h=2, q=503) \times 504$ |
| $(6, 5)$ | $63\,902$ | **$\mathbf{1\,267\,560}$** | **$\mathbf{1\,265\,044}$** | Decoupled Blow-Up $(h=5, q=5) \times 253\,512$ |
| $(6, 6)$ | $223\,832$ | **$\mathbf{3\,295\,656}$** | **$\mathbf{3\,289\,116}$** | Decoupled Blow-Up $(h=3, q=13) \times 253\,512$ |
| $(7, 2)$ | $618$ | **$1\,362$** | $1\,360$ | Rabung ($p=1\,361, g=3$) |
| $(7, 3)$ | $8\,136$ | **$22\,622$** | $22\,620$ | Rabung ($p=22\,621, g=2$) |
| $(7, 4)$ | $14\,916$ | **$\mathbf{1\,853\,682}$** | **$\mathbf{1\,852\,320}$** | Decoupled Blow-Up $(h=2, q=1\,361) \times 1\,362$ |
| $(7, 5)$ | $180\,352$ | **$\mathbf{12\,975\,774}$** | **$\mathbf{12\,966\,246}$** | Decoupled Blow-Up $(h=7, q=7) \times 1\,853\,682$ |
| $(7, 6)$ | $326\,090$ | **$\mathbf{68\,586\,234}$** | **$\mathbf{68\,535\,876}$** | Decoupled Blow-Up $(h=3, q=37) \times 1\,853\,682$ |
| $(8, 2)$ | $1\,643$ | **$4\,002$** | $4\,000$ | Rabung ($p=4\,001, g=3$) |
| $(8, 3)$ | $34\,058$ | **$72\,020$** | $72\,018$ | Rabung ($p=72\,019, g=2$) |
| $(8, 4)$ | $322\,337$ | **$\mathbf{16\,012\,002}$** | **$\mathbf{16\,008\,000}$** | Decoupled Blow-Up $(h=2, q=4\,001) \times 4\,002$ |
| $(8, 6)$ | --- | **$\mathbf{1\,745\,308\,218}$** | **$\mathbf{1\,744\,872\,108}$** | Decoupled Blow-Up $(h=3, q=109) \times 16\,012\,002$ |
| $(9, 2)$ | $5\,159$ | **$9\,110$** | $9\,108$ | Rabung ($p=9\,109, g=10$) |
| $(10, 2)$ | $11\,498$ | **$18\,434$** | $18\,432$ | Rabung ($p=18\,433, g=5$) |
| $(11, 2)$ | $19\,395$ | **$36\,872$** | $36\,870$ | Rabung ($p=36\,871, g=15$) |
| $(12, 2)$ | $58\,067$ | **$93\,188$** | $93\,186$ | Rabung ($p=93\,187, g=3$) |
| $(13, 2)$ | $136\,860$ | **$189\,188$** | $189\,186$ | Rabung ($p=189\,187, g=2$) |
| $(14, 2)$ | $239\,874$ | **$447\,944$** | $447\,942$ | Rabung ($p=447\,943, g=3$) |
| $(15, 2)$ | $608\,790$ | **$914\,778$** | $914\,776$ | Rabung ($p=914\,777, g=3$) |
| $(16, 2)$ | $1\,091\,340$ | **$2\,079\,072$** | $2\,079\,070$ | Rabung ($p=2\,079\,071, g=7$) |
| $(17, 2)$ | $2\,899\,862$ | **$4\,363\,244$** | $4\,363\,242$ | Rabung ($p=4\,363\,243, g=3$) |
| $(18, 2)$ | $5\,357\,604$ | **$8\,525\,262$** | $8\,525\,260$ | Rabung ($p=8\,525\,261, g=2$) |

---

## Table 3: Complete $S_4 \times \mathbb{Z}_2$ Equivariant Atlas on $T_{13}^{(4)}, T_{14}^{(4)}, T_{15}^{(4)}$

| Subgroup Action $(H, \chi)$ | $T_{13}^{(4)}$ (560 cells) | $T_{14}^{(4)}$ (680 cells) | $T_{15}^{(4)}$ (816 cells) |
| :--- | :--- | :--- | :--- |
| `C4_inv` ($\langle(1234)\rangle$, inv) | UNSAT (`0.01s`) | UNSAT (`0.01s`) | UNSAT (`0.01s`) |
| `C4_flip` ($\langle(1234)\rangle$, flip) | **SAT** (`1.4s`, Lean 4) | **UNSAT** (3 solvers + 64 cubes) | UNSAT (`52s`) |
| `V4_inv` (Klein 4-group, inv) | UNSAT (`0.00s`) | UNSAT (`0.01s`) | UNSAT (`0.01s`) |
| `V4_flip` (Klein 4-group, flip) | **UNSAT** (`519.8s`) | **ALG. IMPOSSIBLE** (Lean 4) | **UNSAT** (`59.7s`) |
| `V4p_inv` ($\langle(12),(34)\rangle$, inv) | UNSAT (`0.01s`) | UNSAT (`0.01s`) | UNSAT (`0.01s`) |
| `V4p_flip1`, `V4p_flip2` | **ALG. IMPOSSIBLE** (Lean 4) | **ALG. IMPOSSIBLE** (Lean 4) | **ALG. IMPOSSIBLE** (Lean 4) |
| `C3_inv`, `S3_inv`, `D4_inv`, `A4_inv` | ALL UNSAT ($\le 0.03\mathrm{s}$) | ALL UNSAT ($\le 0.03\mathrm{s}$) | ALL UNSAT ($\le 0.03\mathrm{s}$) |
| `C2s_inv` ($\langle(12)\rangle$, inv) | UNSAT (`0.36s`, 308 orb) | UNSAT (`0.38s`, 372 orb) | UNSAT (`0.37s`, 444 orb) |
| `C2s_flip` ($\langle(12)\rangle$, flip) | **ALG. IMPOSSIBLE** (Lean 4) | **ALG. IMPOSSIBLE** (Lean 4) | **ALG. IMPOSSIBLE** (Lean 4) |
| `C2d_flip` ($\langle(12)(34)\rangle$, flip) | `UNKNOWN` (2241s cap) | **ALG. IMPOSSIBLE** (Lean 4) | `UNKNOWN` (48s cap) |
| `C2d_inv` ($\langle(12)(34)\rangle$, inv) | `UNKNOWN` (1933s cap, 280 orb) | **`OPEN` (`UNKNOWN`, 3h cap, 344 orb)** | `UNKNOWN` (39s cap, 408 orb) |

---

## Table 4: Van der Waerden, Gallai, Rado, Graham–Rothschild, and PHJ Results

| Family | Verified Exact / Lower Bound | Certificate / Method |
| :--- | :--- | :--- |
| Van der Waerden | $W(3; 8) > \mathbf{522}$, $W(3; 11) > \mathbf{1\,193}$, $W(3; 17) > \mathbf{3\,620}$ | `certificates/vdw/` (whole-colouring tabu search) |
| Gallai numbers | $G_3(\{0,2,5\}) = \mathbf{77}$, $G_2(\{0,2,3,5\}) = \mathbf{67}$, $G_2(\{0,1,5,6\}) = \mathbf{80}$, $G_4(\{0,1,3\}) \ge 94$ | SAT + 119 MB DRAT (`arXiv:2606.22155v2`) |
| Ceilings | $\kappa_{\mathrm{sum}}(3,3)=11 < 12 \le \kappa_{\mathrm{ow}}(3,3)$; $\kappa_{\mathrm{sum}}(4,2)=10 < 12 \le \kappa_{\mathrm{ow}}(4,2)$; $\kappa_{\mathrm{sum}}(4,3)=96$ | Periodic SAT + mod-13 one-weight palettes |
| Interval ceiling | $\lambda_{\mathrm{sym}}(t,r)=0$; $\lambda_{\mathrm{all}}(3,r) = r-1$ (odd $r$) or $r-2$ (even $r$); $\mathrm{HJ}^{(1)}(3,2)=5$ | Prefix parity colourings + projection |
| Anti-HJ | $\operatorname{ah}(3, 4) \ge \mathbf{25}$ | Rainbow-free surjective colouring |
| Graham–Rothschild | $\mathrm{GR}_{\mathrm{ow}}(t, m, 0, r) \ge m \cdot m_0 p + 1$ | Linear-in-$m$ subspace scale pigeonhole (Lean 4) |
| Polynomial HJ | $\mathrm{PHJ}(1,2;2) = \mathbf{3}$, $\mathrm{PHJ}(2,2;2) \ge \mathbf{14}$, $\mathrm{PHJ}(2,2;3) \ge \mathbf{42}$, $\mathrm{PHJ}(2,2;4) \ge \mathbf{98}$, $\mathrm{PHJ}(2,3;3) \ge \mathbf{74}$, $\mathrm{PHJ}(1,2;3)\ge 6$, $\mathrm{PHJ}(1,2;4)\ge 8$ | `certificates/phj/phj_certificates.json` |
| Line graph $G([t]^n)$ | Non-pencil cliques have size $\mathbf{3}$, count $\binom{t}{2}((t+2)^n-2(t+1)^n+t^n)$; word-pencils $=$ maximal cliques of size $\ge 4$ ($\forall n\ge 4$) | Exact 2-parameter plane proof + Lean 4 `pencil_size_ge_4_all` |
