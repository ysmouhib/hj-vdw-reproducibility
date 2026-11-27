# Methods and Algorithms Reference

This document catalogues all twelve mathematical and computational methods developed and unified in this monograph, together with complexity notes, algorithmic specifications, and exact pointers to implementations and certificates in this repository.

---

## 1. Generalized $(a_1, a_2, a_3, a_4)$-Embedding + Exact $S_4$-Averaged Falling-Factorial Moments
- **Goal:** Eliminate $\bmod 4$ arithmetic parity oscillations in Lavrov's $[4]^4 \hookrightarrow [4]^n$ embedding while evaluating exact higher moments ($m_2, m_3, m_4$) of $\rho_{\mathbf{a},S} = d\mu_{\mathbf{a},S}/d\nu_k$ without Monte Carlo or asymptotic approximation.
- **Key Formula:** For $k = \sum_{r\in S} a_r$ and passive block sizes $(b_1,\dots,b_s)$ ($r\notin S$),
  $$\rho_{\mathbf{a},S}(X) = \frac{4^{\sum b_j}}{(n-k)_{\underline{\sum b_j}}}\cdot\frac{1}{24}\sum_{\pi\in S_4}\prod_{j=1}^s (X_{\pi(j)})_{\underline{b_j}}, \qquad \mathbb{E}\!\left[\prod_{i=1}^4 (X_i)_{\underline{u_i}}\right] = \frac{(n-k)_{\underline{\sum u_i}}}{4^{\sum u_i}}.$$
- **Implementation:** `code/independent_audit_hj42.py` (`exact_moments_indep`, 110-digit `Decimal`), `code/upper_hj42/break_7000_hj42.py`.
- **Gain:** Slashes residual mass $\sum R_k$ from $\approx 0.520$ (equal blocks) to $0.038817$ (69 active 4-tuples, $K_{\mathrm{tup}}=125, K_R=140$).

---

## 2. Exact-Rational Sum-of-Squares (SOS) Quartic Total Variation Envelopes (`Q0`, `Q1`)
- **Goal:** Tighten $\mathrm{TV}(\mu,\nu) = \sigma\,\mathbb{E}[\max(0,-T)]$ beyond Cauchy–Schwarz ($\frac{1}{2}\sigma$) by exploiting positive skewness $\gamma_1 \in [1.85, 2.10]$ and kurtosis $\kappa_4$.
- **Method:** Solve for rational quartics $P_i(t) = a_i(t-v_i)^2((t-w_i)^2 + \eta_i) \ge 0$ such that $P_i(t)+t = a_i(t-r_i)^2((t-s_i)^2 + \delta_i) \ge 0$ with exact rational parameters:
  - `Q0`: $(r,v,w) = (-1671/2500, 279/250, 233/50)$
  - `Q1`: $(r,v,w) = (-1691/2500, 109/100, 51/10)$
- **Verification:** Exact Python `Fraction` arithmetic (zero error) AND Lean 4 homogenized integer proofs (`lean/HJBounds/SOSQuartic.lean`).
- **Gain:** 14.3% reduction in Lemma 4.2 TV error ($0.428\sigma$ vs $0.500\sigma$); within $0.18\%$ of degree-6 optimum.

---

## 3. Maximal-Chain Conditioning, 10-Basis Halo-Mixture SDP (`Halo10b`), and Full-Dense Gershgorin Certification
- **Goal:** Lower-bound $\sum_k t_k p_k$ for an arbitrary $2$-colouring of $[4]^n$ with ZERO reliance on floating-point LAPACK correctness.
- **Algorithm (for each integer $m \in [m_{\min}, m_{\max}]$ individually):**
  1. Condition on a uniformly random maximal chain $C_0 \subsetneq \dots \subsetneq C_m$ in $\{u,v\}^M \cong [2]^m$, yielding deterministic spins $x_i = 2c(C_i)-1 \in \{-1,+1\}$ ($x_i^2=1$).
  2. Construct strictly positive probability vector $d^{(m)} = \sum_{r=0}^9 w_r^{(m)} \phi_r^{(m)}$ on central window $\mathcal{I}_m = [\mathrm{lo}_m, \mathrm{hi}_m]$ combining 6 tempered binomials $p_m(i)^\beta$ ($\beta\in\{1.0, 0.72, 0.48, 0.28, 0.12, 0.03\}$) with 4 sub-/super-Gaussian halo profiles.
  3. Form normalized banded matrix $H^{(m)} = (D^{(m)})^{-1/2} W^{(m)} (D^{(m)})^{-1/2}$ and find tight $\Lambda_m > 0$ with approximate Cholesky factor $L$ of $A^{(m)} = \Lambda_m I + H^{(m)}$.
  4. Explicitly reconstruct full dense $N_m\times N_m$ matrices $L L^T$ and $A^{(m)}$ and compute exact $\ell_\infty$ Gershgorin residual $\epsilon_m = \|LL^T - A^{(m)}\|_\infty$.
  5. Certify $(\Lambda_m + \epsilon_m) I + H^{(m)} \succeq 0$ unconditionally via Gershgorin Circle Theorem (formalized in `lean/HJBounds/SpectralBridge.lean`).
- **Implementation:** `code/independent_audit_hj42.py`, `code/upper_hj42/break_7000_hj42.py`.

---

## 4. Right-Dense 17-Node Damped Linear Program (`RD17`), Analytic Zero-LP Kernels, and Simplex-Reweighted 3D Gaussian Collapse ($\mathrm{HJ}(4,2) \le 276$)
- **Goal:** Jointly optimize sparse 4-tuple weights $c(\mathbf{a})$ and residual target $t_k = (Pc)_k + R_k$ to maximize $\mathrm{LHS}_{\mathrm{lower}} - \mathrm{RHS}_{\mathrm{upper}}$, and break the $O(\sqrt{n})$ multinomial TV barrier by reweighting background passive letter counts directly on the 3D simplex $T_{n-k}^{(4)}$.
- **Multinomial `RD17` Features:** 53,145 candidate tuples ($\sum a_r \le K_{\mathrm{tup}}=125$), decoupled residual cutoff $K_R=140$, spectral dual constraints on a right-dense 17-node grid in $m$, tail-damping penalty $c_{\mathrm{damp}}=0.12$ ($\mathrm{HJ}(4,2) \le 6\,931$).
- **Zero-LP Alternative:** Closed-form Gaussian kernel $c_j \propto \exp(-4.5(j/M)^2)$ ($M=90, R_k\equiv 0$) certifies $\mathrm{HJ}(4,2) \le 90\,000$ via Bochner–Toeplitz (`code/upper_hj42/certify_analytic_hj42.py`, `bochner_L1_hj42.py`).
- **Simplex-Reweighted 3D Gaussian Collapse (`SimplexReweight.lean`):** Sampling passive letter counts $y \in T_{n-\sum a_r}^{(4)}$ from an $S_4$-symmetric distribution $g_{\mathbf{a}}$ of macroscopic width $\sigma = \Theta(n)$ and matching against the 3D Simplex Gaussian $h_M(u) \propto \exp(-\sum_{j=0}^3 (u_j - M/4)^2 / (2\sigma^2))$ uses the exact algebraic orthogonal decomposition $\sum_{j=0}^3 (u_j - M/4)^2 = \frac{1}{2}(u_0-u_1)^2 + \frac{1}{2}(u_2-u_3)^2 + \frac{1}{4}(m - M/2)^2$ ($m = u_0 + u_1$) to decouple the 4-simplex into 1D slice Toeplitz matrices while replacing asymptotic moments with 100% exact finite-simplex pooled Total Variation ($1/6$ factor from $q(k,u) \in [1/3, 1/2]$). This yields $\mathrm{HJ}(4,2) \le 420$ (Gaussian), $\le 380$ (deconvolved), $\le 340$ (18 KB pure-JSON Chevalley-10 mixture `CERT_HJ42_CHEV10_n340.json`), and **$\mathbf{\mathrm{HJ}(4,2) \le 276}$** (joint nonparametric $S_4$-orbit distribution `CERT_HJ42_NONPARAM_n276.json`).

---

## 5. Frame Valid-Pair Disjointness, Sunflower Criterion & Diagonal Witness Optimization for $\mathrm{HJ}(3,r)$
- **Goal:** Establish sharp explicit upper bounds for $\mathrm{HJ}(3,r)$ ($r=2..6$) and asymptotic base $r - 1 - 1/r + O(r^{-2})$ via two independent mechanisms: Frame Valid-Pair Disjointness (Part I) and the Three-Line Sunflower Criterion with Diagonal Chain Witnesses $w_p = 1^p 2^{n-p}$ (Part II).
- **Algorithm:** Exact arbitrary-precision Python integer evaluation of $(E_k, s_k)$ via balanced-pair convexity $\mathrm{bp}(T,P)$, coupled with multi-scale discrete coordinate descent on inner block sizes $[n_2,\dots,n_r]$ to minimize $N = \lfloor E_{r-1}/s_{r-1}\rfloor + \sum_{j=2}^r n_j$.
- **Implementation:** `code/upper_hj3r/bound.py, code/upper_hj3r/part2_opt_sizes.py`, `lean/HJBounds/HJ3rRecursion.lean`.

---

## 6. Symmetric Reduction, Radix Equivalence, and Gallai–Rado SAT Encoding
- **Goal:** Compress $[t]^n$ ($t^n$ words) exponentially to the discrete type simplex $T_n^{(t)}$ ($\binom{n+t-1}{t-1}$ cells, $\binom{n+t-1}{t}$ corners) and one-weight integer intervals $[0, n D_\omega]$.
- **Key Equivalence:** Base-$(n+1)$ radix weights $\omega^{\mathrm{rad}} = (0, 1, n+1, \dots, (n+1)^{t-2})$ prove $\mathcal{C}_{\mathrm{ow}} = \mathcal{C}_{\mathrm{sym}}$ in fixed dimension $n$.
- **Implementation:** `code/sat_equivariant/`, `lean/HJBounds/Basic.lean`, `lean/HJBounds/RadixAndBlowUp.lean`.

---

## 7. Subgroup $m$-Fold Cyclic Zipper Search with Central-Symmetry Folding & $K$-Bit Active-Constraint Reduction
- **Goal:** Discover CRT-lifted one-weight palettes of period $mp$ ($1 \le m \mid r$, $p\equiv 1\pmod r$) certifying $\mathrm{HJ}_{\mathrm{ow}}(t,r) \ge mp+1$ and $\kappa_{\mathrm{ow}}(t,r) \ge mp-1$.
- **Algorithm:**
  1. Exploit central symmetry $c - S = S$ to fold $p$ shifts into $(p+1)/2$ independent pairs and restrict $t=4,5$ to $O(p)$ canonical normal forms $S_a^{(4)} = \{0,1,a,1-a\}$ and $S_a^{(5)} = \{0,1,a,1-a,(p+1)/2\}$.
  2. Precompute the $K \approx mp/r + 2m$ active pairs $(y_j, q_j)\in\mathbb{F}_p\times\mathbb{Z}_m$ where $\{0,1\}$ is monochromatic under $\chi(y+s)+\frac{r}{m}q\epsilon_s \pmod r$.
  3. Pack each candidate $(x, e)$ into a $K$-bit failure mask $B(x,e)$; test Condition ($\mathrm{Z}_{p,r}^{(m)}$) in $O(K/64)$ bitwise AND operations: $B(s_3,\epsilon_3)\mathbin{\&}\cdots\mathbin{\&} B(s_t,\epsilon_t) = 0$.
- **Complexity:** Speeds up candidate testing by $>10^3\times$ over naive shift loops.
- **Implementation:** `code/algebraic_search/exhaust_mfold_numpy.py, code/algebraic_search/exhaust_4_6.py`, `certificates/algebraic/mfold_zipper_certificates.json`.

---

## 8. Decoupled Simplex Polychromatic Blow-Up Engine ($\pi_q$)
- **Goal:** Amplify existing one-weight lower bounds multiplicatively across colours: $\mathrm{HJ}_{\mathrm{ow}}(t,r) \ge q\cdot\mathrm{HJ}_{\mathrm{ow}}(t, r-\lceil r/h\rceil)$.
- **Method:** Combine coordinatewise quotient projection $\pi_q : T_n^{(t)} \to T_{\lfloor n/q\rfloor}^{(t)}$ (exact homomorphism on scale-$qk'$ corners) with $(S_\omega, h)$-polychromatic power-residue blocks ($h\in\{2,3,4\}$) and pigeonhole blocks ($h=q\le t$ prime).
- **Implementation:** `code/algebraic_search/t5_progressive_central.py, code/verify_all.py`, `lean/HJBounds/RadixAndBlowUp.lean`, `certificates/algebraic/polychromatic_blocks_and_blowups.json`.

---

## 9. Sharpened Weil Greedy Character-Sum Recursion
- **Goal:** Construct non-explicit existence proofs for Condition ($\mathrm{R}_{p,r}$) establishing $\mathrm{HJ}_{\mathrm{ow}}(t,r) \ge (1-o(1))\frac{\log_2 r}{2(r-1)}(t-1)r^{t-1}$ and exact certified primes for moderate $t$.
- **Method:** Replace loose subset majorizations by exact binomial degree/omission sums $N_M^{\mathrm{sharp}}, H_M^{\mathrm{sharp}}$ and iterate integer greedy hit bounds until bad-translate count reaches $0$.
- **Implementation:** `code/verify_all.py`, `code/verify_all.py`.

---

## 10. $(H, \chi)$-Equivariant Simplex Quotients & Parallel Cube-and-Conquer SAT
- **Goal:** Push exact SAT/UNSAT frontiers on $T_n^{(t)}$ by factoring out colour-permuting symmetry groups $(H, \chi)$ ($H \le S_t$, $\chi : H \to S_r$).
- **Method:**
  1. Algebraic pre-filter: check orbit consistency on fixed cells (e.g., $(0,0,n,0)$ for transpositions; $(k,k,0,0)$ for double transpositions at even $n$).
  2. Orbit-quotient CNF encoding: assign one variable (or one-hot block) per $H$-orbit, propagate signs/permutations through all corners $C_{k,v}$, and eliminate redundant clauses.
  3. Dual-encoder / multi-solver verification: cross-check UNSAT across independent encoders and solvers (`CaDiCaL 1.9.5`, `CaDiCaL 3.0.0` with DRUP traces, `CryptoMiniSat 5.18.0`) and 64-cube parallel Cube-and-Conquer (`T14_C4flip_64cubes_unsat.json`).
- **Implementation:** `code/sat_equivariant/`, `certificates/sat_unsat/`, `certificates/simplex/`.

---

## 11. Whole-Colouring Tabu Search for Van der Waerden Numbers
- **Goal:** Construct progression-free $r$-colourings of $[1, N]$ for $3$-term APs ($W(3; r)$) beyond algebraic templates.
- **Method:** Maintain full conflict counts on all $3$-APs $(a, a+d, a+2d) \subseteq [1,N]$, execute greedy minimum-conflict single-position recolourings with dynamic tabu tenure, adaptive restarts, and incremental $O(N)$ conflict delta updates.
- **Implementation:** `code/phj_and_vdw/`, `certificates/vdw/` ($W(3;8) > 522$, $W(3;11) > 1\,193$, $W(3;17) > 3\,620$).

---

## 12. Cyclic $d$-th Power Subgroup Shadows for Polynomial Hales–Jewett ($\mathrm{PHJ}$)
- **Goal:** Establish non-trivial lower bounds for Bergelson–Leibman polynomial Hales–Jewett numbers $\mathrm{PHJ}(q, d; r)$.
- **Method:** Project $[N]^d\times [q]$ onto $\mathbb{Z}_P$ using a weight vector $S$ so polynomial lines $\gamma^d \times \{i\}$ translate by multiples $m^d \bmod P$ constrained to the multiplicative $d$-th power subgroup $H_d \le \mathbb{F}_P^\times$ of reduced index $|H_d| = (P-1)/\gcd(d, P-1)$, combined with empty-set recolouring at $N = P$.
- **Implementation:** `code/phj_and_vdw/`, `certificates/phj/phj_certificates.json`.
