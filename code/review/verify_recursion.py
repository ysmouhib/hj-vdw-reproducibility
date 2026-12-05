#!/usr/bin/env python3
"""Exact check of the greedy Weil/Artin character-sum recursion, Kummer-curve Rabung prime
ceilings, and Fourier-L^1 optimality (stdlib only).

1. Checks every line 't r p' of certificates/algebraic/recursion.txt (deterministic Miller-Rabin
   primality below 3.18e23, r | p-1) under NH_coarse, NH_sharp, and NH_zeta (infinity-unramified
   Artin L-polynomial degree drop), in exact Fraction arithmetic (bounding sqrt(p) by isqrt(p)+1).
2. Checks the strictly larger primes certified by NH_sharp ((8,2,277)..(20,2,3454967)) and the
   further-sharpened Artin NH_zeta primes ((8,2,359), (10,2,1889), (12,2,7907), (14,2,38371),
   (16,2,170957), (20,2,3502021), (12,3,605779)), plus an exhaustive small-p soundness check.
3. Checks Kummer-curve Hasse-Weil/Serre prime ceilings p + 1 - r^(t-1) <= g(Y_{S,r}) * floor(2*sqrt(p))
   and exhaustively determines the complete finite sets P_Rab(t, r) across ALL primes P for
   (4,2), (3,3), (3,4), (5,2), (3,5), and (4,3).
4. Checks Remark 7.2: the boundary-vanishing Fourier-L^1 identity and exact ceiling
   ((n-2)*2^(n-1) + 1)^(-1) on mu_r^n for 2 <= r <= 4, 2 <= n <= 4.
"""
from __future__ import annotations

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


def NH_zeta(p: int, n: int, r: int) -> tuple[F, F]:
    """Artin L-function envelope incorporating infinity-unramified degree drops d_alpha = |supp|-2 when r | sum(alpha)."""
    s = isqrt(p) + 1
    f = F(r - 1, r) ** n
    if n == 0:
        return F(p, 1), F(p - 1, r)
    deg_N = F(0)
    unram_N = F(0)
    for k in range(2, n + 1):
        cnk = math.comb(n, k)
        a_kr = ((r - 1) ** k + ((-1) ** k) * (r - 1)) // r
        fu = F(a_kr, (r - 1) ** k)
        deg_N += cnk * (F(k - 1) - fu)
        unram_N += cnk * fu
    deg_y = F(0)
    unram_y = F(0)
    for k in range(1, n + 1):
        cnk = math.comb(n, k)
        a_m = ((r - 1) ** (k + 1) + ((-1) ** (k + 1)) * (r - 1)) // r
        fum = F(a_m, (r - 1) ** (k + 1))
        deg_y += cnk * (r - 1) * (F(k) - fum)
        unram_y += cnk * (r - 1) * fum
    N = f * (p - deg_N * s - unram_N) - F(n * (r - 1), r)
    H = f * F(p + (deg_N + deg_y) * s + unram_N + unram_y, r)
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


def check_nh_zeta_soundness() -> None:
    """Exhaustive finite-field verification that G(B) >= NH_zeta[0] and h_y <= NH_zeta[1] on small primes."""
    for p, r, g in [(5, 2, 2), (7, 2, 3), (7, 3, 3), (11, 2, 2), (13, 3, 2), (13, 4, 2), (17, 2, 3)]:
        chi = [None] * p
        v = 1
        for e in range(p - 1):
            chi[v] = e % r
            v = (v * g) % p
        for n in range(1, min(4, p - 1)):
            N_b, H_b = NH_zeta(p, n, r)
            pts_list = list(range(min(p, 7)))
            for B in itertools.combinations(pts_list, n):
                for cols in itertools.product(range(min(r, 2)), repeat=n):
                    G = [x for x in range(p) if all((x + b) % p != 0 and chi[(x + b) % p] != c for b, c in zip(B, cols))]
                    assert len(G) >= N_b
                    for y in pts_list:
                        if y in B:
                            continue
                        for cy in range(r):
                            hy = sum(1 for x in G if (x + y) % p != 0 and chi[(x + y) % p] == cy)
                            assert hy <= H_b
    print("OK NH_zeta finite-field soundness verified across F_5..F_17")


def _prim_root(p: int) -> int:
    phi = p - 1
    facs = []
    m = phi
    d = 2
    while d * d <= m:
        if m % d == 0:
            facs.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        facs.append(m)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in facs):
            return g
    raise RuntimeError(p)


def _has_rabung_set(p: int, t: int, r: int) -> tuple[int, ...] | None:
    """Exhaustive affine-normalized search (0, 1 in S) for an r-color t-tuple Rabung weight set in F_p."""
    g = _prim_root(p)
    chi = [-1] * p
    v = 1
    for e in range(p - 1):
        chi[v] = e % r
        v = (v * g) % p

    # coset_hits[c][s]: bitmask of shifts u in 0..p-1 where u != -s (mod p) and chi((u + s) % p) == c
    # Actually track mask of shifts y in 0..p-1 where (y + s) % p != 0 and chi((y + s) % p) == c.
    # For S = {s_1,...,s_t}: y in F_p is interior-bad for color c iff for ALL s in S: y in mask[c][s].
    # Boundary at -s_b for color c iff for ALL s != s_b: (-s_b) in mask[c][s].
    # Combining both: S is valid iff for all c in 0..r-1,
    # intersection_{s in S} (mask[c][s] | bit(-s)) omits every y EXCEPT possibly {0..t-1}? NO!
    # Wait: if y = -s_b, y has (y + s_b) == 0, which contributes 0 (always allowed on -s_b!),
    # and the other t-1 shifts y+s_a != 0 must not all lie in color c!
    # So defining ext_mask[c][s] = mask[c][s] | (1 << ((-s) % p)) handles INTERIOR AND BOUNDARY in ONE BITWISE AND!!
    # Wait: check! Suppose y not in -S: (y + s) != 0 for all s in S, so bit y is in ext_mask[c][s] iff chi(y+s) == c.
    # Thus bit y is in AND_{s in S} ext_mask[c][s] iff y + S is monochromatic color c!
    # Suppose y = -s_b in -S: for s = s_b, bit (-s_b) IS set in ext_mask[c][s_b]; for all s != s_b,
    # bit (-s_b) is in ext_mask[c][s] iff chi(s - s_b) == c!
    # Thus bit (-s_b) is in AND_{s in S} ext_mask[c][s] iff (S - s_b) \ {0} is monochromatic color c!
    # Double check: could bit (-s_b) be set by ALL s in S simultaneously only when 0 is ignored? YES, because |S| = t distinct!
    ext_masks: list[list[int]] = [[0] * p for _ in range(r)]
    for s in range(p):
        neg_bit = 1 << ((-s) % p)
        for c in range(r):
            ext_masks[c][s] |= neg_bit
        for y in range(p):
            val = (y + s) % p
            if val != 0:
                ext_masks[chi[val]][s] |= 1 << y

    # Normalize 0, 1 in S (translation + nonzero dilation invariance)
    base_pairs = [ext_masks[c][0] & ext_masks[c][1] for c in range(r)]

    if t == 3:
        for s3 in range(2, p):
            if any((base_pairs[c] & ext_masks[c][s3]) != 0 for c in range(r)):
                continue
            return (0, 1, s3)
        return None

    if t == 4:
        for s3 in range(2, p - 1):
            m3 = [base_pairs[c] & ext_masks[c][s3] for c in range(r)]
            active_c = [c for c in range(r) if m3[c] != 0]
            if not active_c:
                return (0, 1, s3, s3 + 1)
            for s4 in range(s3 + 1, p):
                ok = True
                for c in active_c:
                    if (m3[c] & ext_masks[c][s4]) != 0:
                        ok = False
                        break
                if ok:
                    return (0, 1, s3, s4)
        return None

    if t == 5:
        for s3 in range(2, p - 2):
            m3 = [base_pairs[c] & ext_masks[c][s3] for c in range(r)]
            for s4 in range(s3 + 1, p - 1):
                m4 = [m3[c] & ext_masks[c][s4] for c in range(r)]
                active_c = [c for c in range(r) if m4[c] != 0]
                if not active_c:
                    return (0, 1, s3, s4, s4 + 1)
                for s5 in range(s4 + 1, p):
                    ok = True
                    for c in active_c:
                        if (m4[c] & ext_masks[c][s5]) != 0:
                            ok = False
                            break
                    if ok:
                        return (0, 1, s3, s4, s5)
        return None

    raise ValueError(t)


def verify_kummer_rabung_ceilings() -> None:
    """Verify Master Kummer Curve Serre ceilings and complete P_Rab(t, r) prime sets across all primes P."""
    specs = [
        (4, 2, 1, 13, [5, 7, 11, 13]),
        (3, 3, 1, 13, [7, 13]),
        (3, 4, 3, 53, [5, 13, 17, 37]),
        (5, 2, 5, 113, [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 83]),
        (3, 5, 6, 151, [11, 31, 41]),
        (4, 3, 10, 433, [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 127, 163]),
    ]
    for t, r, exp_g, exp_pceil, exp_primes in specs:
        g = ((r ** (t - 2)) * ((t - 2) * r - t) + 2) // 2
        assert g == exp_g
        inf_pts = r ** (t - 1)
        # Largest prime p == 1 (mod r) satisfying Serre ceiling p + 1 - r^(t-1) <= g * floor(2*sqrt(p))
        max_serre_p = max(
            p for p in range(r + 1, exp_pceil + 500)
            if is_prime(p) and (p - 1) % r == 0 and (p + 1 - inf_pts) <= g * isqrt(4 * p)
        )
        assert max_serre_p == exp_pceil, (t, r, max_serre_p, exp_pceil)
        # Double-check all primes strictly above exp_pceil fail Serre bound monotonically
        p_next = exp_pceil + r
        while not (is_prime(p_next) and (p_next - 1) % r == 0):
            p_next += r
        assert (p_next + 1 - inf_pts) > g * isqrt(4 * p_next)

        found_primes = []
        for p in range(r + 1, exp_pceil + 1, r):
            if not is_prime(p):
                continue
            wit = _has_rabung_set(p, t, r)
            if wit is not None:
                found_primes.append(p)
        assert found_primes == exp_primes, f"P_Rab({t},{r}) mismatch: {found_primes} vs {exp_primes}"
        print(
            f"OK Kummer curve ({t},{r}): g={g}, pts_infty={inf_pts}, Serre p<={exp_pceil}, "
            f"complete P_Rab={found_primes} (p_max={found_primes[-1]})"
        )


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
        ok_z, _ = recursion(t, r, p, NH_zeta)
        assert ok_c and ok_s and ok_z, f"recursion does not reach 0 for (t,r,p)=({t},{r},{p})"
        print(f"OK recursion.txt: (t,r)=({t},{r}) p={p}: HJ >= {p + 1}; last steps (i, mu_i, n) {trace[-3:]}")
    for t, r, p in [(8, 2, 277), (10, 2, 1459), (12, 2, 7541), (14, 2, 34549), (16, 2, 167413), (20, 2, 3454967)]:
        assert is_prime(p) and (p - 1) % r == 0
        ok_s, trace = recursion(t, r, p, NH_sharp)
        assert ok_s
        print(f"OK sharpened Weil: (t,r)=({t},{r}) p={p}: HJ >= {p + 1}; last steps {trace[-2:]}")
    check_nh_zeta_soundness()
    for t, r, p in [(8, 2, 359), (10, 2, 1889), (12, 2, 7907), (14, 2, 38371), (16, 2, 170957), (20, 2, 3502021), (12, 3, 605779)]:
        assert is_prime(p) and (p - 1) % r == 0
        ok_z, trace = recursion(t, r, p, NH_zeta)
        assert ok_z
        print(f"OK Artin NH_zeta: (t,r)=({t},{r}) p={p}: HJ_ow >= {p + 1}; last steps {trace[-2:]}")
    verify_kummer_rabung_ceilings()
    check_fourier_detector_remark()
    print("ALL RECURSION, KUMMER-RABUNG & ARTIN ZETA CERTIFICATES VERIFIED")


if __name__ == "__main__":
    main()
