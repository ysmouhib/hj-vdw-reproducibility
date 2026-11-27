# Open Problems and Directions for Further Research

This document maps twelve prioritized open problems emerging from this monograph, organized by theme with concrete entry points, known obstructions, and suggested computational or analytical attacks.

---

## Part I: Upper-Bound Frontiers

### Problem 1: Closing the $\mathrm{HJ}(4, 2) \in [14, 276]$ Gap
- **Status:** $\mathrm{HJ}(4, 2) \in [14, 276]$, where the multinomial Lavrov paradigm had an idealized flat-Toeplitz floor at $n \approx 3\,300$ ($\le 6\,931$ certified) and our Simplex-Reweighted 3D Gaussian collapse broke through that barrier down to $\le 340$ (18 KB pure JSON) and $\le 276$ (nonparametric $S_4$-orbit certificate).
- **Why it is stuck:** MaxSAT on $[4]^4$ and SAT on $[4]^5$ confirm that $14/15$ odd lines is sharp under every non-uniform weighting across $|S|\in\{1,2,3,4\}$ and simultaneously across all 720 embedded Lavrov configurations on $[4]^5$.
- **Attack directions:**
  1. Replace the 15-line star on $[4]^4$ by a larger multi-line gadget on $[4]^d$ ($d=5, 6$) or a higher-order parity / flag-algebra / Razborov SDP certificate that forces strictly more balanced lines per embedding (pushing the gap strictly above $1/90$).
  2. Replace the binary-subcube $[2]^m$ pair-energy lower bound with a genuine 3-point or 4-point spectral lower bound on $[3]^m$ or $[4]^m$ (using Fourier analysis over $\mathbb{Z}_4^n$ or hypercontractive / Gowers $U^2$ bounds).

### Problem 2: Closing the $\mathrm{HJ}(3, 3) \in [22, 571]$ Gap
- **Status:** Both endpoints $22 \le \mathrm{HJ}(3, 3) \le 571$ are formally verified in Lean 4 (`Witnesses.hj33_sym_ge_22` and `HJ3rRecursion.hj33_level_bound`).
- **Obstructions already proved:** `571` is the exact global minimum of the 3-block frame recursion (attained by 46 triples including `(446, 85, 40)`); all 6 ordered valid pair types coexist simultaneously across all 120 colour-canonical orderings of $[3]^2$.
- **Attack directions:**
  1. Combine frame disjointness with the exact $[3]^3$ census (only $1\,644$ line-free $2$-colourings out of $2^{27}$, and $6\,456$ diagonal-only colourings) to impose global density or entropy constraints on the induced $(r-1)$-colourings from the $(r-1)$-Colouring Collapse Lemma.
  2. Explore non-uniform frame offsets $\phi$ or adaptive branching trees (rather than uniform $r$-block partitions) to break below $571$.

### Problem 3: Sub-Double-Exponential Upper Bounds for $\mathrm{HJ}(3, r)$
- **Status:** Theorem 4.4 proves $(\mathrm{HJ}(3, r))^{2^{-r}} \le r - 1 - \frac{1}{r} + O(r^{-2})$ (double-exponential in $r$), whereas $\mathrm{HJ}_{\mathrm{sym}}(3, r) \le \exp(O((\log r)^{1200}))$ (quasipolynomial in $r$ via JLLOS 2025!).
- **Open question:** Does $\mathrm{HJ}(3, r)$ grow at most single-exponentially (or even quasipolynomially) in $r$? Note that Density Hales–Jewett ($\mathrm{DHJ}(3)$) currently gives tower-type bounds, so a single-exponential upper bound on $\mathrm{HJ}(3, r)$ would be a landmark breakthrough.

---

## Part II: Exact Small-Dimension SAT & Symmetry Frontiers

### Problem 4: Resolving $T_{14}^{(4)}$ and the Solitary Open Action `C2d_inv`
- **Status:** On $T_{14}^{(4)}$ (680 cells, 2,380 corners), every non-trivial $(H, \chi) \in S_4 \times \mathbb{Z}_2$ action is settled (either UNSAT or algebraically impossible in Lean 4) **except** `C2d_inv` $= \langle(12)(34)\rangle$ with trivial character (344 orbits, `UNKNOWN` at 3h timeout).
- **Concrete task:** Run parallel Cube-and-Conquer (e.g., 256–1,024 cubes with lookahead cube selection via `march_cu` + `CaDiCaL 3.0.0` + DRAT/LRAT proof checking) on `t14_C2d_inv` (344 variables, 4,761 clauses). Resolving `C2d_inv` completes the entire $S_4 \times \mathbb{Z}_2$ atlas on $T_{14}^{(4)}$.
- **Bigger prize:** Determine $\mathrm{HJ}_{\mathrm{sym}}(4, 2)$ (is $T_{14}^{(4)}$ SAT or UNSAT without symmetry assumptions?) and $\mathrm{HJ}_{\mathrm{sym}}(3, 3)$ (is $T_{22}^{(3)}$ SAT or UNSAT without `(012)`-rotation symmetry?).

### Problem 5: One-Weight Frontier for $\mathrm{HJ}_{\mathrm{ow}}(4, 2)$ at $D \ge 14$
- **Status:** All $142$ normalized 4-letter weights with diameter $D \le 13$ are proved UNSAT at $n = 14$. Two weights at $D = 14$, `(0, 1, 11, 14)` and `(0, 1, 13, 14)`, reached our 10M-conflict budget.
- **Concrete task:** Resolve $D = 14$ completely via longer CDCL/Cube-and-Conquer runs, and test whether any sparse Sidon-like 4-point set $S$ with $D \in [14, 40]$ beats $\mathrm{HJ}_{\mathrm{ow}}(4, 2) \ge 14$.

### Problem 6: Pushing Rotation-Equivariant & Block-Symmetric $\mathrm{HJ}(3, r)$ Lower Bounds
- **Status:** $\mathrm{HJ}(3,4)\ge 54$, $\mathrm{HJ}(3,5)\ge 86$, $\mathrm{HJ}(3,6)\ge 120$, $\mathrm{HJ}(3,7)\ge 174$ via $C_3$-rotation-equivariant SAT, plus open block-symmetric instances `blk33_21_1_rot_eq` (for $\mathrm{HJ}(3,3)\ge 23$) and `blk42_13_1_C4_flip` (for $\mathrm{HJ}(4,2)\ge 15$).
- **Concrete task:** Extend $C_3$-equivariant SAT / local-search + CDCL hybrid solvers to $T_{54}^{(3)}$ ($r=4$), $T_{86}^{(3)}$ ($r=5$), and non-symmetric block decompositions $[3]^{n-1} \times [3]^1$.

---

## Part III: Algebraic & Asymptotic Lower Bounds

### Problem 7: Symmetric Extremality vs.\ JLLOS Quasipolynomiality
- **Question:** Does $\mathrm{HJ}(t, r) = \mathrm{HJ}_{\mathrm{sym}}(t, r)$ hold for all $t, r$ (or even for $(3, 3)$ and $(4, 2)$)?
- **Why this is dramatic:** For $t = 3$, Theorem 6.3 shows $\mathrm{HJ}_{\mathrm{sym}}(3, r) \le \exp(O((\log r)^{1200}))$ via JLLOS (2025). Therefore, **either** $\mathrm{HJ}(3, r)$ is genuinely quasipolynomial in $r$ (an extraordinary collapse of the Shelah/Conlon tower!), **or** non-symmetric colourings strictly beat symmetric colourings for $t = 3$ as $r \to \infty$! Determining whether $\mathrm{HJ}(3, 3) > \mathrm{HJ}_{\mathrm{sym}}(3, 3)$ or $\mathrm{HJ}(4, 2) > \mathrm{HJ}_{\mathrm{sym}}(4, 2)$ is a flagship structural question.

### Problem 8: Breaking the $\Theta(t r^{t-1})$ Ceiling for $\mathrm{HJ}(t, 2)$ as $t \to \infty$
- **Status:** Our sharpened Weil greedy recursion gives $\mathrm{HJ}_{\mathrm{ow}}(t, 2) \ge (1-o(1))\frac{t-1}{2} 2^{t-1}$, and Theorem 6.2 proves that $((M-2)2^{M-1}+1)^{-1}$ is the exact ceiling of single-step Weil triangle-inequality detectors.
- **Attack directions:** Apply the Lovász Local Lemma (symmetric or asymmetric, following Szabó 1990 / Kozik–Shabanov 2016 / Campos–Fox–Schildkraut 2026) directly to the corner hypergraph $\mathcal{C}_n^{(t)}$ or to random $t$-subsets $S \subset \mathbb{F}_p$ using second-moment / higher-moment character-sum bounds (avoiding the single-step triangle inequality). Can one reach $\Omega(t^c 2^t)$ with $c > 1$, or even $2^{(1+\varepsilon)t}$?

### Problem 9: Optimal Polychromatic Blocks for Theorem 5.4 ($h \ge 3$)
- **Status:** Our four power-residue $(S_\omega, h)$-polychromatic blocks for $h=3,4$ drove 10 world records up to $\mathrm{HJ}(8,6)\ge 1.745\times 10^9$.
- **Concrete task:** Search systematically for larger primes $q$ supporting $(S_\omega, h)$-polychromatic blocks for $t \in \{5, 6, 7, 8, 9, 10\}$ and $h \in \{3, 4, 5\}$ (using the same $K$-bit bitwise engine as our $m$-fold zipper search!). Also combine $m$-fold cyclic zippers directly as polychromatic outer blocks in Theorem 5.4.

---

## Part IV: Structural Extensions (GR, PHJ, and $G([t]^n)$)

### Problem 10: Density and Quantitative Polynomial Hales–Jewett ($\mathrm{PHJ}$)
- **Status:** We established $\mathrm{PHJ}(1,2;2) = 3$ and cyclic $d$-th power subgroup bounds up to $\mathrm{PHJ}(2,2;4) \ge 98$, $\mathrm{PHJ}(2,3;3) \ge 74$.
- **Open questions:** Compute exact $\mathrm{PHJ}(2, 2; 2)$ (currently $\ge 14$), extend cyclic $d$-th power zippers to $q \ge 3$ and $d \ge 3$, and investigate quantitative upper bounds on $\mathrm{PHJ}(1, 2; r)$ via frame disjointness adapted to quadratic sets $\gamma \times \gamma$.

### Problem 11: Sharp Bracket Ceilings $\kappa_{\mathrm{ow}}(t, r)$ vs.\ $\mathrm{HJ}_{\mathrm{ow}}(t, r)$
- **Question:** Every periodic one-weight certificate of period $M$ gives $\kappa_{\mathrm{ow}}(t,r) \ge M-1$ and $\mathrm{HJ}_{\mathrm{ow}}(t,r) \ge M+1$. Does $\kappa_{\mathrm{ow}}(t,r) < \mathrm{HJ}_{\mathrm{ow}}(t,r)$ always hold, and how close is $\kappa_{\mathrm{ow}}(3,3)$ to $\mathrm{HJ}_{\mathrm{ow}}(3,3)$? Determine exact $\kappa_{\mathrm{ow}}(3,3)$ (currently $\ge 12$) and $\kappa_{\mathrm{ow}}(4,2)$ (currently $\ge 12$).

### Problem 12: 4-Clique-Coherent Star-Forcing and Ramsey Colourings on $G([t]^n)$
- **Status:** Theorem 8.3 resolves Question 7.35 by proving that word-pencils in $G([t]^n)$ are precisely the maximal cliques of size $\ge 4$ for all $n \ge 4$.
- **Open direction:** Reformulate the Hales–Jewett theorem purely as an edge/vertex Ramsey problem on 4-clique-coherent graphs (graphs whose maximal cliques of size $\ge 4$ intersect pairwise in at most one vertex and induce an incidence geometry). Can spectral graph theory or Hoffman-type bounds on the adjacency eigenvalues of $G([t]^n)$ yield new upper bounds on $\mathrm{HJ}(t, r)$?
