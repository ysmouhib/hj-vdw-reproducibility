# Executive Summary of Major Breakthroughs and Methods

This document summarizes the key verified quantitative and structural breakthroughs in `hj-bounds-and-formal-proofs`:

1. **$\operatorname{HJ}(4, 2) \le 276$ (Simplex-Reweighted 3D Gaussian Collapse), $\le 340$ (18 KB Pure JSON), $\le 6\,931$ (Multinomial SOS), $\le 90\,000$ (Zero-LP Analytic):**
   - Breaks Lavrov's $2016$ bound $\operatorname{HJ}(4, 2) \le 10^{11}$ by a factor of **$3.62 \times 10^8$**.
   - Bypasses the $O(\sqrt{n})$ multinomial standard-deviation floor ($n \approx 3\,300$) by sampling passive letter counts $y \in T_{n-\sum a_r}^{(4)}$ from an $S_4$-symmetric distribution of macroscopic width $\sigma = \Theta(n)$ and exploiting the exact orthogonal decomposition $\sum_{j=0}^3 (u_j - M/4)^2 = \frac{1}{2}(u_0-u_1)^2 + \frac{1}{2}(u_2-u_3)^2 + \frac{1}{4}(m - M/2)^2$ (`HJBounds.SimplexReweight.simplex4_orthogonal_decomp`).
2. **$\operatorname{HJ}(3, 3) \le 571$ and Universal $\operatorname{HJ}(3, r) < (r-1)^{2^r}$ via Frame Valid-Pair Disjointness (Part I) & Sunflower Diagonal Witnesses (Part II):**
   - Reduces Conlon's $3^{36}+732 \approx 1.50 \times 10^{17}$ bound to $571$ via blocks $(446, 85, 40)$, and tightens $\operatorname{HJ}(3, 4) \le 21\,985\,372$, $\operatorname{HJ}(3, 5) \le 3.2402 \times 10^{18}$, $\operatorname{HJ}(3, 6) \le 2.5786 \times 10^{43}$ (`HJBounds.HJ3rRecursion`).
3. **Subgroup $m$-Fold Cyclic Zippers ($m \mid r$) & Central-Symmetry Folding ($c - S = S$):**
   - Certifies $\operatorname{HJ}_{\mathrm{ow}}(t, r) \ge mp + 1$ and $\kappa_{\mathrm{ow}}(t, r) \ge mp - 1$, yielding $\operatorname{HJ}(4, 5) \ge 1\,556$ ($m=5, p=311$), $\operatorname{HJ}(4, 6) \ge 3\,838$ ($m=3, p=1\,279$), $\operatorname{HJ}_{\mathrm{ow}}(5, 5) \ge 15\,512$, and $\operatorname{HJ}_{\mathrm{ow}}(5, 6) \ge 39\,015$ ($m=2, p=19\,507$).
4. **Decoupled Simplex Polychromatic Blow-Ups ($\pi_q : T_n^{(t)} \to T_{\lfloor n/q\rfloor}^{(t)}$):**
   - Eliminates the van der Waerden $(t-1)$ division penalty, establishing 10 world records up to $\operatorname{HJ}(6, 6) \ge 3\,295\,656$, $\operatorname{HJ}(7, 6) \ge 68\,586\,234$, and $\operatorname{HJ}(8, 6) \ge 1\,745\,308\,218$.
5. **Sharpened Weil Character-Sum Greedy Bound, Sharp Fourier-$L^1$ Optimality, and Fixed-$t$ Corner-Free Covering:**
   - Proves $\operatorname{HJ}_{\mathrm{ow}}(t, 2) \ge (1-o(1))(t-1)2^{t-2}$ (beating vdW transfers by $(t-1)/2$), proves the sharp Fourier-$L^1$ ceiling $\operatorname{SNR}(P) \le ((M-2)2^{M-1}+1)^{-1}$ for all $M, r \ge 2$, and establishes the two-sided quasipolynomial sandwich $2^{(0.30118-o(1))(\log_2 r)^2} \le \operatorname{HJ}_{\mathrm{sym}}(3, r) \le \exp(O((\log r)^{1200}))$.
6. **Exact Equivariant SAT Thresholds, Graham–Rothschild, Polynomial HJ, and Intrinsic 4-Clique Reconstruction of $G([t]^n)$:**
   - Determines $\operatorname{HJ}_{C_4\text{-flip}}(4, 2) = 14$ and $\operatorname{HJ}_{V_4\text{-flip}}(4, 2) = 12$ exactly, proves `t22rot` UNSAT and $D \le 13$ one-weight $142/142$ UNSAT at $n=14$, and resolves Question 7.35 by proving that non-pencil cliques in $G([t]^n)$ are 2-parameter plane triangles $K_3$ while word-pencils are the maximal cliques of size $\ge 4$ for all $n \ge 4$ (`HJBounds.RadixAndBlowUp.pencil_size_ge_4_all`).
