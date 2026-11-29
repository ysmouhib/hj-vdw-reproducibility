#!/usr/bin/env python3
"""Exact check of the greedy Weil character-sum recursion and Fourier-L^1 optimality (stdlib only).

1. Checks every line 't r p' of certificates/algebraic/recursion.txt (deterministic Miller-Rabin
   primality below 3.18e23, r | p-1) under BOTH the coarse Weil envelope NH_coarse and the
   sharpened exact binomial envelope NH_sharp, in exact Fraction arithmetic (bounding sqrt(p)
   above by isqrt(p)+1).
2. Checks the strictly larger primes certified by NH_sharp ((8,2,277), (10,2,1459), (12,2,7541),
   (14,2,34549), (16,2,167413), (20,2,3454967)).
3. Checks Remark 7.2: the boundary-vanishing Fourier-L^1 identity and exact ceiling
   ((n-2)*2^(n-1) + 1)^(-1) on mu_r^n for 2 <= r <= 4, 2 <= n <= 4."""
import cmath
import itertools
import math
import random
from fractions import Fraction as F
from math import isqrt
from pathlib import Path


def is_prime(n: int) -> bool:
    assert n < 318665857834031151167461
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def NH_coarse(p: int, n: int, r: int) -> tuple[F, F]:
    s = isqrt(p) + 1
    f = F(r - 1, r) ** n
    N = f * (p - n - F(n * 2 ** n, 2) * s - n * 2 ** n)
    H = f * F(p + F(r * n * 2 ** n, 2) * s + r * (n + 1) * 2 ** n, r)
    return N, H


def NH_sharp(p: int, n: int, r: int) -> tuple[F, F]:
    s = isqrt(p) + 1
    f = F(r - 1, r) ** n
    if n == 0:
        return F(p, 1), F(p - 1, r)
    N = f * (p - n - ((n - 2) * (2 ** (n - 1)) + 1) * s - n * (2 ** (n - 1) - 1))
    H = f * F(p + ((r * n - 2) * (2 ** (n - 1)) + 1) * s + (r * n + 2) * (2 ** (n - 1)) - 2 * n - 2, r)
    return N, H


def recursion(t: int, r: int, p: int, nh_fn=NH_sharp) -> tuple[bool, list[tuple[int, int, int]]]:
    mu, trace, cache = (p - 1) // r + 1, [], {}
    for i in range(2, t):
        best = None
        n = 0
        while n <= mu:
            if n not in cache:
                cache[n] = nh_fn(p, n, r)
            N, H = cache[n]
            if N <= i:
                break
            v = (mu - n) * (H + 1) / (N - i)
            v = v.numerator // v.denominator
            if best is None or v < best[0]:
                best = (v, n)
            n += 1
        assert best is not None
        trace.append((i, mu, best[1]))
        mu = best[0]
        if mu == 0:
            return True, trace
    return mu == 0, trace


def check_fourier_detector_remark() -> None:
    rng = random.Random(42)
    for n in range(2, 8):
        assert sum((k - 1) * math.comb(n, k) for k in range(1, n + 1)) == (n - 2) * (2 ** (n - 1)) + 1

    for r in (2, 3, 4):
        for n in (2, 3, 4):
            if r ** n > 256:
                continue
            pts = list(itertools.product(range(r), repeat=n))
            omega = {z for z in pts if all(zj != 0 for zj in z)}
            ceil_inv = (n - 2) * (2 ** (n - 1)) + 1
            zeta = [cmath.exp(-2j * math.pi * k / r) for k in range(r)]

            def dft(P: dict[tuple[int, ...], float]) -> dict[tuple[int, ...], complex]:
                out = {}
                for al in pts:
                    s = 0j
                    for z, pz in P.items():
                        if pz:
                            s += pz * zeta[sum(a * b for a, b in zip(al, z)) % r]
                    out[al] = s / (r ** n)
                return out

            p0_ind = F(r - 1, r) ** n
            den_ind = sum((k - 1) * math.comb(n, k) * p0_ind for k in range(1, n + 1))
            assert p0_ind / den_ind == F(1, ceil_inv)

            for _ in range(10):
                P = {z: (rng.random() if z in omega else 0.0) for z in pts}
                hat = dft(P)
                for al in pts:
                    for j in range(n):
                        if al[j] == 0:
                            rhs = -sum(hat[tuple(al[i] + (c if i == j else 0) for i in range(n))] for c in range(1, r))
                            assert abs(hat[al] - rhs) < 1e-12
                p0 = hat[(0,) * n].real
                den = sum(
                    (sum(1 for a in al if a != 0) - 1) * abs(val)
                    for al, val in hat.items()
                    if any(a != 0 for a in al)
                )
                assert p0 / den <= (1.0 / ceil_inv) + 1e-12
    print("OK Remark 7.2: boundary-vanishing identity and ((n-2)*2^(n-1)+1)^(-1) ceiling verified")


def main() -> None:
    root = Path(__file__).resolve().parent.parent.parent
    path = root / "certificates" / "algebraic" / "recursion.txt"
    for line in path.read_text(encoding="utf-8").split("\n"):
        if not line.strip() or line.startswith("#"):
            continue
        t, r, p = map(int, line.split())
        assert is_prime(p) and (p - 1) % r == 0, (t, r, p)
        ok_c, _ = recursion(t, r, p, NH_coarse)
        ok_s, trace = recursion(t, r, p, NH_sharp)
        assert ok_c and ok_s, f"recursion does not reach 0 for (t,r,p)=({t},{r},{p})"
        print(f"OK recursion.txt: (t,r)=({t},{r}) p={p}: HJ >= {p + 1}; last steps (i, mu_i, n) {trace[-3:]}")
    for t, r, p in [(8, 2, 277), (10, 2, 1459), (12, 2, 7541), (14, 2, 34549), (16, 2, 167413), (20, 2, 3454967)]:
        assert is_prime(p) and (p - 1) % r == 0
        ok_s, trace = recursion(t, r, p, NH_sharp)
        assert ok_s
        print(f"OK sharpened Weil: (t,r)=({t},{r}) p={p}: HJ >= {p + 1}; last steps {trace[-2:]}")
    check_fourier_detector_remark()
    print("ALL RECURSION CERTIFICATES VERIFIED")


if __name__ == "__main__":
    main()
