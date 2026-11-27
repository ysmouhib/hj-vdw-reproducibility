# Hales–Jewett & Van der Waerden Bounds: Lean 4 Formal Proofs, Certificates, and Algorithms (`v2.0.0`)

[![CI](https://github.com/ysmouhib/hj-vdw-reproducibility/actions/workflows/verify.yml/badge.svg)](https://github.com/ysmouhib/hj-vdw-reproducibility/actions/workflows/verify.yml)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0-blue.svg)](lean/lean-toolchain)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24297572.svg)](https://doi.org/10.5281/zenodo.24297572)
[![arXiv](https://img.shields.io/badge/arXiv-2611.22205-b31b1b.svg)](https://arxiv.org/abs/2611.22205)
[![Live Explorer](https://img.shields.io/badge/Interactive%20Explorer-ysmouhib.github.io-1f6feb)](https://ysmouhib.github.io/hales-jewett-explorer/)

**Author:** Younes Mouhib (Department of Mathematics, ETH Zürich, `ymouhib@ethz.ch`)

Reproducible machine-checkable certificates, **Lean 4.35.0** pure-kernel formal proof library (`HJBounds`), zero-shared-code pure-NumPy full-dense Gershgorin auditors, and C++/Python search algorithms for upper and lower bounds on Hales–Jewett numbers $\mathrm{HJ}(t, r)$, Van der Waerden numbers $W(t; r)$, Graham–Rothschild numbers, Polynomial Hales–Jewett numbers, and line intersection graphs $G([t]^n)$.

- **Companion Preprints & Interactive Observatory:**
  - *More Lower Bounds for Hales–Jewett and van der Waerden Numbers*, [arXiv:2611.22205](https://arxiv.org/abs/2611.22205) (all `v1`/`v2` paths `src/verify_all.py`, `certificates/algebraic.json`, `methods/METHODS.md`, and `REFERENCES.md` are preserved at their original locations).
  - *Lower Bounds for the Hales–Jewett Numbers via Symmetric and One-Weight Colorings*, [arXiv:2606.22155](https://arxiv.org/abs/2606.22255) ([`ysmouhib/hj-certificates`](https://github.com/ysmouhib/hj-certificates), Zenodo [`10.5281/zenodo.21537624`](https://doi.org/10.5281/zenodo.21537624)).
  - **Interactive Browser Companion:** [The Hales–Jewett Explorer v2.0](https://ysmouhib.github.io/hales-jewett-explorer/) ([`ysmouhib/hales-jewett-explorer`](https://github.com/ysmouhib/hales-jewett-explorer)).

No article PDFs, LaTeX sources, solver binary dumps, or unrelated files are stored in this repository.

---

## Headline Verified Bounds & Formal Theorems (`v2.0.0`)

| Quantity / Problem | Previous Best | **Verified Bound (`v2.0.0`)** | Primary Verification Artifact in This Repo |
| :--- | :--- | :--- | :--- |
| **$\mathrm{HJ}(4, 2)$ Upper Bound** | $\le 10^{11}$ (Lavrov 2016) | **$\mathbf{\le 276}$** ($3.62\times 10^8\times$ reduction via Simplex-Reweighted 3D Gaussian collapse; **$\le 340$** compact 18 KB JSON; **$\le 6\,931$** Multinomial SOS; **$\le 90\,000$** zero-LP) | `certificates/hj42_upper/CERT_HJ42_NONPARAM_n276.json`, `CERT_HJ42_CHEV10_n340.json`, `CERT_HJ42_FINAL_BEST_n6931.json`, `code/independent_audit_simplex_hj42.py`, Lean 4 `SimplexReweight`, `LavrovParity`, `SOSQuartic`, `SpectralBridge` |
| **$\mathrm{HJ}(3, 3)$ Upper Bound** | $\le 3^{36}+732 \approx 1.50\times 10^{17}$ (Conlon 2022) | **$\mathbf{\le 571}$** ($2.63\times 10^{14}\times$ reduction; exact global min via `[446, 85, 40]` under Frame Valid-Pair & Sunflower Diagonal Witnesses) | `certificates/hj3r_upper/frame_upper_bounds.json`, Lean 4 `HJ3rRecursion.hj33_level_bound`, `diagActive_disjoint` |
| **$\mathrm{HJ}(3, 4), \mathrm{HJ}(3, 5), \mathrm{HJ}(3, 6)$** | Double-exponential (Conlon 2022) | **$\le 21\,985\,372$**, **$\le 3.2402\times 10^{18}$**, **$\le 2.5786\times 10^{43}$**; base $\le r - 1 - \frac{1}{r} + O(r^{-2})$ | Lean 4 pure-kernel `decide`: `hj34..hj36_level_bound` |
| **Direct $m$-Fold Cyclic Zippers** | Rabung / vdW transfers | **$\mathrm{HJ}(4,5)\ge 1\,556$**, **$\mathrm{HJ}(4,6)\ge 3\,838$**, **$\mathrm{HJ}_{\mathrm{ow}}(5,5)\ge 15\,512$**, **$\mathrm{HJ}_{\mathrm{ow}}(5,6)\ge 39\,015$** | 16 certificates in `certificates/algebraic/mfold_zipper_certificates.json`, Lean 4 `RadixAndBlowUp.crt_lift_mod_m` |
| **Decoupled Simplex Blow-Ups** | $\mathrm{HJ}_{\mathrm{sum}}$ / Rabung | **10 World Records:** $(5,5)\ge 37\,090$, $(5,6)\ge 107\,236$, $(6,4)\ge 253\,512$, $(6,5)\ge 1.27\times 10^6$, $(6,6)\ge 3.30\times 10^6$, $(7,4)\ge 1.85\times 10^6$, $(7,5)\ge 1.30\times 10^7$, $(7,6)\ge 6.86\times 10^7$, $(8,4)\ge 1.60\times 10^7$, $(8,6)\ge 1.75\times 10^9$ | `certificates/algebraic/polychromatic_blocks_and_blowups.json`, Lean 4 `RadixAndBlowUp.simplex_quotient_step` |
| **Generalized Rabung ($t=4..18$)** | Pouly / Berlekamp / vdW | **36 certificates** up to **$\mathrm{HJ}(18, 2) \ge 8\,525\,262$**, $\mathrm{HJ}(4,3)\ge 164$, $\mathrm{HJ}(5,4)\ge 7\,418$ | `certificates/algebraic/algebraic.json` (`certificates/algebraic.json`) |
| **Sharpened Weil & Fourier-$L^1$** | $\Omega(r^t/t)$ (vdW transfer) | $\mathrm{HJ}_{\mathrm{ow}}(t,r) \ge (1-o(1))\frac{\log_2 r}{2(r-1)}(t-1)r^{t-1}$; sharp $\operatorname{SNR}(P) \le ((M-2)2^{M-1}+1)^{-1}$ | `code/verify_all.py` Section `[9/11]` |
| **Equivariant SAT & Frontiers** | Open at $n=14, 22$ | **$\mathrm{HJ}_{C_4\text{-flip}}(4,2) = 14$**, **$\mathrm{HJ}_{V_4\text{-flip}}(4,2) = 12$**, one-weight $D\le 13$ UNSAT (142/142), `t22rot` UNSAT, $\mathrm{HJ}(3,4..7) \ge 54, 86, 120, 174$ | `certificates/sat_unsat/`, `certificates/simplex/`, Lean 4 `Witnesses`, `EquivariantAlgebra` |
| **vdW, GR, PHJ & $G([t]^n)$** | Literature baselines / Open Q.\,7.35 | $W(3;8)>522$, $W(3;11)>1\,193$, $W(3;17)>3\,620$; $\mathrm{GR}_{\mathrm{ow}}\ge m\cdot m_0 p+1$; $\mathrm{PHJ}(1,2;2)=3$, $\mathrm{PHJ}(2,2;4)\ge 98$; non-pencil cliques in $G([t]^n)$ have size $3$, word-pencils $= K_{\ge 4}$ ($\forall n\ge 4$) | `certificates/vdw/`, `certificates/phj/`, Lean 4 `RadixAndBlowUp.pencil_size_ge_4_all` |

---

## Quickstart: Independent Verification

### 1. Run the Complete Verification Suite (Lean 4.35.0 + All 49 Certificates)
```bash
pip install numpy
python3 code/verify_all.py --skip-upper
python3 code/verify_simplex_identities_4_6.py
```

### 2. Run the Zero-Shared-Code Full-Dense Gershgorin Auditors for $\mathrm{HJ}(4, 2) \le 340$, $\le 276$, and $\le 6\,931$
```bash
python3 code/independent_audit_simplex_hj42.py certificates/hj42_upper/CERT_HJ42_CHEV10_n340.json
python3 code/independent_audit_simplex_hj42.py certificates/hj42_upper/CERT_HJ42_NONPARAM_n276.json
python3 code/independent_audit_hj42.py certificates/hj42_upper/CERT_HJ42_FINAL_BEST_n6931.json
```

### 3. Build the Pure-Kernel Lean 4.35.0 Formal Proof Library (`< 15s`, Zero Mathlib!)
```bash
cd lean
lake build HJBounds
```

### 4. Run the Backward-Compatible `arXiv:2611.22205` Verifier (Python Stdlib Only)
```bash
python3 src/verify_all.py
```

---

## Repository Map

```text
hj-vdw-reproducibility/
├── README.md                           # Overview and verification quickstart
├── LICENSE                             # MIT License
├── CITATION.cff                        # GitHub citation metadata (v2.0.0)
├── .zenodo.json                        # Automated Zenodo release metadata
├── requirements.txt                    # Python dependencies (numpy for upper-bound auditors)
├── REFERENCES.md                       # Software and bibliographic references
├── lean/
│   ├── lean-toolchain                  # leanprover/lean4:v4.35.0
│   ├── lakefile.toml                   # Pure core Lean 4 build (zero Mathlib)
│   ├── README.md                       # Formal architecture & axiom audit guide
│   ├── HJBounds.lean                   # Tier 1 pure-kernel root (zero sorry, zero native_decide)
│   └── HJBounds/
│       ├── Basic.lean                  # Combinatorial lines, 4-point identity, simplex & OW lifts
│       ├── LavrovParity.lean           # 15-line parity lemma across ALL 24 permutations in S_4
│       ├── SOSQuartic.lean             # Exact homogenized SOS proofs of Q0 and Q1
│       ├── SpectralBridge.lean         # Cholesky + Gershgorin PSD bridge & contradiction theorem
│       ├── SimplexReweight.lean        # 3D Simplex Gaussian orthogonal collapse & TV transfer (HJ(4,2)<=276)
│       ├── EquivariantAlgebra.lean     # S_4 x Z_2 fixed-cell parity obstructions
│       ├── Witnesses.lean              # GMP-bitpacked kernel witnesses: HJ(4,2)>=14, C4-flip, HJ(3,3)>=22
│       ├── HJ3rRecursion.lean          # Kernel decide proofs of HJ(3,r) upper bounds (r=2..6) & diagonal witnesses
│       ├── RadixAndBlowUp.lean         # Radix injectivity, pi_q quotient, CRT lift, GR, G([t]^n) >= 4
│       └── AlgebraicCertificates.lean  # Tier 2 optional native_decide verifier (16 zippers + 4 blocks)
├── certificates/
│   ├── manifest.json                   # SHA-256 checksum index of all 49 certificate files
│   ├── algebraic.json                  # Backward-compatible 36 Generalized Rabung records
│   ├── hj42_upper/                     # Simplex-Reweighted (276, 340, 380, 420) & Multinomial (6,931..20,500) certs
│   ├── hj3r_upper/                     # Exact frame & diagonal-witness block decompositions (r = 2..6)
│   ├── algebraic/                      # 36 Rabung, 16 m-fold zippers, 4 polychromatic blocks, 10 blow-ups
│   ├── simplex/                        # 13 SAT simplex & one-weight witnesses (T_13^(4)..T_173^(3))
│   ├── sat_unsat/                      # Independent CNFs, 64-cube UNSAT JSON, atlas & D<=13 scan logs
│   ├── phj/                            # Polynomial Hales–Jewett cyclic, interval, and exact certificates
│   └── vdw/                            # Whole-colouring tabu Van der Waerden certificates
├── code/
│   ├── verify_all.py                   # Master 11-part end-to-end verification suite
│   ├── independent_audit_simplex_hj42.py # Zero-shared-code pure-NumPy auditor for Simplex-Reweighted HJ(4,2)<=276 & 340
│   ├── independent_audit_hj42.py       # Zero-shared-code pure-NumPy/110-digit Decimal auditor for HJ(4,2)<=6,931
│   ├── verify_simplex_identities_4_6.py # Exact brute-force checker of Simplex-Reweighted Identities 1 & 2 on [4]^6
│   ├── upper_hj42/                     # Simplex-Reweighted & Multinomial LP/SDP solvers and MaxSAT scripts
│   ├── upper_hj3r/                     # Frame & Sunflower diagonal-witness recursion optimizers and sharpness testers
│   ├── algebraic_search/               # Rabung, m-fold zipper, polychromatic block, and Weil searchers
│   ├── sat_equivariant/                # Independent CNF encoders, DRUP drivers, C++ simplex search, wscan
│   └── phj_and_vdw/                    # Tabu vdW solver and PHJ cyclic/interval generators
├── src/                                # Backward-compatible arXiv:2611.22205 entrypoints (verify_all.py, C++ scanners)
├── docs/
│   ├── EXECUTIVE_BREAKTHROUGHS.md      # Concise summary of major quantitative & structural breakthroughs
│   ├── METHODS_AND_ALGORITHMS.md       # Complete catalogue of all 12 methods & algorithms
│   ├── RESULTS_AND_TABLES.md           # Consolidated master tables of all verified bounds
│   ├── OPEN_PROBLEMS_AND_DIRECTIONS.md # 12 prioritized open problems with concrete attack plans
│   └── VERIFICATION_AND_AUDIT_PROTOCOL.md # Two-layer verification architecture & audit log
├── methods/
│   └── METHODS.md                      # Backward-compatible arXiv:2611.22205 reproduction notes
└── illustrations/
    └── 01..06_*.svg                    # 6 standalone SVG diagrams of core mathematical concepts
```
