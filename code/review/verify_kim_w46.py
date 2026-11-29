#!/usr/bin/env python3
"""Check W(4,6) > 255 606, Remark 3.5 of the lower-bounds preprint (standard library only).

Remark 3.5 applies Kim's polychromatic blow-up (arXiv:2610.32000, Cor. 2.2) to the
cyclic-zipper block of Kim's Lemma 4.2 with p = 113, k = 6:

  m    : Z_226 -> {0,1},  m(x) = L(x mod 113) xor (x mod 2) if 113 does not divide x,
                          m(0) = 0, m(113) = 1   (L = indicator of quadratic non-residues);
  beta : {0,...,1130} -> {0,1}, the linear zipper of the same lemma, with the multiples
         j*113 (0 <= j <= 10) coloured by the indicator of j in {0, 5}.

The two finite facts checked here are
  (i)  m is 6-polychromatic: every 6-term progression in Z_226 with nonzero difference
       meets both colours (226 * 225 = 50 850 progressions);
  (ii) beta has no monochromatic 6-term progression (127 351 progressions).
Kim's Theorem 2.1 / Corollary 2.2 then gives the 4-colouring
  chi(226*s + u) = 2*m(u) + beta(s)  of {0, ..., 255 605}  with no monochromatic 6-AP,
so W(4,6) > 255 606 and, by (1) of the paper, HJ(6,4) >= 51 122.  The periodic colouring
  chi2(x) = 2*m(x mod 226) + m(floor(x/226) mod 226)  of Z
has no monochromatic 6-AP with gap < 226^2 (proof in the paper, using only (i)), so the
sum-type colouring chi2(letter sum) gives kappa_sum(6,4) >= 51 075.

The script also runs negative controls (planted defects must be detected) and checks a
random sample of progressions of chi and chi2 directly.  The exhaustive direct checks of
chi (6 533 314 921 progressions) and chi2 over one period (2 608 706 700 progressions)
are in kim_w46_check.c.
"""
from __future__ import annotations

import random

P = 113
Q = 2 * P
K = 6


def qnr(y: int) -> int:
    """1 if y is a quadratic non-residue modulo P, else 0 (y not divisible by P)."""
    return int(pow(y % P, (P - 1) // 2, P) == P - 1)


def block() -> list[int]:
    m = [0] * Q
    for x in range(Q):
        if x % P:
            m[x] = qnr(x) ^ (x % 2)
    m[0], m[P] = 0, 1
    return m


def base() -> list[int]:
    n = 2 * (K - 1) * P + 1  # 1131 integers 0..1130
    special = {0, K - 1}     # Kim's example for k even: indicator of {0, k-1}
    beta = [0] * n
    for x in range(n):
        beta[x] = (qnr(x) ^ (x % 2)) if x % P else int(x // P in special)
    return beta


def polychromatic(m: list[int], k: int) -> tuple[bool, int]:
    q, count = len(m), 0
    for d in range(1, q):
        for a in range(q):
            count += 1
            if len({m[(a + i * d) % q] for i in range(k)}) < 2:
                return False, count
    return True, count


def ap_free(c: list[int], k: int) -> tuple[bool, int]:
    n, count = len(c), 0
    for d in range(1, (n - 1) // (k - 1) + 1):
        for a in range(n - (k - 1) * d):
            count += 1
            if all(c[a + i * d] == c[a] for i in range(1, k)):
                return False, count
    return True, count


def main() -> None:
    # Hypotheses (Z1), (Z2) of Kim's Lemma 4.2 for p = 113, k = 6 (every cyclic window of Z_p).
    for u in range(P):
        window = [(i, (u + i) % P) for i in range(K) if (u + i) % P]
        assert len({qnr(y) for _, y in window}) == 2, "(Z1) fails"
        assert len({qnr(y) ^ (i % 2) for i, y in window}) == 2, "(Z2) fails"
    print("OK hypotheses (Z1), (Z2) of Kim's Lemma 4.2 hold for p = 113, k = 6")
    m, beta = block(), base()
    ok_block, n_block = polychromatic(m, K)
    ok_base, n_base = ap_free(beta, K)
    assert ok_block and n_block == Q * (Q - 1), "block check failed"
    assert ok_base and n_base == 127351, "base check failed"
    print(f"OK block: m on Z_{Q} is {K}-polychromatic ({n_block} progressions)")
    print(f"OK base : beta on {{0..{len(beta) - 1}}} has no monochromatic {K}-AP ({n_base} progressions)")

    N = Q * len(beta)
    hj = (N - 1) // (K - 1) + 1
    kappa = Q * Q - 1
    assert (N, hj, kappa) == (255606, 51122, 51075)

    # Direct sample of the two composite colourings.
    rng = random.Random(20261121)
    chi = lambda x: 2 * m[x % Q] + beta[x // Q]
    chi2 = lambda x: 2 * m[x % Q] + m[(x // Q) % Q]
    for _ in range(200000):
        d = rng.randrange(1, (N - 1) // (K - 1) + 1)
        a = rng.randrange(0, N - (K - 1) * d)
        assert len({chi(a + i * d) for i in range(K)}) > 1
        D = rng.randrange(1, Q * Q)
        x0 = rng.randrange(0, Q * Q)
        assert len({chi2(x0 + i * D) for i in range(K)}) > 1
    for D in (Q, 2 * Q, (Q - 1) * Q):            # gaps divisible by 226 use the second component
        for x0 in range(0, Q * Q, 97):
            assert len({chi2(x0 + i * D) for i in range(K)}) > 1
    print("OK sample: 200000 random progressions of each composite colouring are not monochromatic")

    # Negative controls: planted defects must be detected.
    bad_m = m[:]
    for i in range(K):
        bad_m[(7 + 3 * i) % Q] = bad_m[7]
    assert not polychromatic(bad_m, K)[0]
    bad_beta = beta[:]
    for i in range(K):
        bad_beta[100 + 37 * i] = bad_beta[100]
    assert not ap_free(bad_beta, K)[0]
    print("OK controls: a planted monochromatic progression is detected in the block and in the base")

    print(f"=> W(4,6) > {N}; HJ(6,4) >= {hj}; kappa_sum(6,4) >= {kappa} (hence kappa_ow(6,4) >= {kappa})")


if __name__ == "__main__":
    main()
