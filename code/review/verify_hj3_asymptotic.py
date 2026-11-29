#!/usr/bin/env python3
"""HJ(3, r) upper bounds: the frame recursion and its asymptotics (standard library only).

1. certificates/hj3r_upper/frame_upper_bounds.json: n_1 = floor(E_{r-1}/s_{r-1}) and the sum of the
   blocks are recomputed for r = 2..6; for r = 3 all n_2, n_3 >= 1 with n_2 + n_3 < 571 are searched
   (571 is the least value the recursion gives; larger n_2 + n_3 cannot give less).
2. Pi_r = r^(2^(r-1)) prod_{i<r} (r-i)^(2^(r-1-i)) equals rho_{r-1} of rho_1 = r^2 (r-1),
   rho_{k+1} = (r-k-1) rho_k^2 (the limit of E_{r-1}/s_{r-1} for large blocks).
3. With lambda = r^2 2^r, R_1 = lambda r and R_{k+1} = ceil(lambda E_k / s_k) (exact integers) the
   recursion gives HJ(3, r) <= (1 + r^-2) Pi_r < r^(2^r) for 5 <= r <= 14; the r = 4 record is below
   (17/16) Pi_4.  Hence HJ(3,r)^(2^-r) <= r - 1 - 1/r - 3/r^2 - 14/r^3 + O(r^-4).
4. The coefficients 1, -1, -1, -3, -14, -86, -650, -5822 of prod_{i>=1} (1 - i x)^(2^(-i-1)) are
   computed exactly from the ordered Bell numbers, and Pi_r^(2^-r) is evaluated at 60 digits for
   r up to 1600.
Usage: python code/review/verify_hj3_asymptotic.py"""
import json, math
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path
ROOT = Path(__file__).resolve().parent.parent.parent

def bp(total, parts):
    q, rem = divmod(total, parts)
    return rem * math.comb(q + 1, 2) + (parts - rem) * math.comb(q, 2)

def frames(r, inner):
    """inner = [n_2, ..., n_r]; returns n_1 or None."""
    nb = inner[-1]; E = math.comb(nb + 1, 2) * r * (r - 1); s = bp(nb + 1, r); k = 1
    for n in reversed(inner[:-1]):
        R = n + 1; s, E = bp(s * R, E), math.comb(R, 2) * E * (r - k - 1); k += 1
    return E // s if s else None

def global_r3():
    best, opt = None, []
    for n3 in range(1, 571):
        for n2 in range(1, 571 - n3):
            n1 = frames(3, [n2, n3])
            if n1 is None:
                continue
            tot = n1 + n2 + n3
            if best is None or tot < best:
                best, opt = tot, [(n1, n2, n3)]
            elif tot == best:
                opt.append((n1, n2, n3))
    assert best == 571 and (446, 85, 40) in opt
    n3s = sorted({o[2] for o in opt})
    assert len(opt) == 46 and n3s[0] == 40 and n3s[-1] == 49
    print('OK r=3: over all n_2 + n_3 < 571 the least value is 571 (%d choices, %d <= n_3 <= %d)'
          % (len(opt), n3s[0], n3s[-1]))

def Pi(r):
    v = r ** (2 ** (r - 1))
    for i in range(1, r):
        v *= (r - i) ** (2 ** (r - 1 - i))
    return v

def rho(r):
    x = r * r * (r - 1)
    for k in range(1, r - 1):
        x = (r - k - 1) * x * x
    return x

def proof_blocks(r):
    """The blocks of the proof of Theorem 3.3 of the upper-bounds preprint: lambda = r^2 2^r; exact integers."""
    lam = r * r * 2 ** r
    R = [lam * r]                                   # ceil(lambda r) = lambda r
    E = math.comb(R[0], 2) * r * (r - 1); s = bp(R[0], r)
    for k in range(1, r - 1):
        Rn = -(-lam * E // s)                       # ceil(lambda / alpha_k), alpha_k = s / E
        R.append(Rn)
        s, E = bp(s * Rn, E), math.comb(Rn, 2) * E * (r - k - 1)
    assert s > 0
    return E // s + sum(x - 1 for x in R)

def log_int(n):
    """log of a positive integer to double precision, for integers of any size."""
    sh = max(n.bit_length() - 64, 0)
    return math.log(n >> sh) + sh * math.log(2)

def series_check():
    J = 8
    a = [Fraction(1)]
    for n in range(1, J + 1):                       # ordered Bell numbers: a_n = sum_k C(n,k) a_{n-k}
        a.append(sum(math.comb(n, k) * a[n - k] for k in range(1, n + 1)))
    assert a[1:6] == [1, 3, 13, 75, 541]
    for j in range(1, 6):                           # a_j = sum_{i>=1} i^j 2^(-i-1), to 30 digits
        getcontext().prec = 40
        s = sum(Decimal(i) ** j / Decimal(2) ** (i + 1) for i in range(1, 400))
        assert abs(s - Decimal(int(a[j]))) < Decimal(10) ** -30
    L = [Fraction(0)] + [-a[j] / j for j in range(1, J + 1)]
    c = [Fraction(1)] + [Fraction(0)] * J           # c = exp(L) as a power series
    for n in range(1, J + 1):
        c[n] = sum(k * L[k] * c[n - k] for k in range(1, n + 1)) / n
    assert c[:8] == [1, -1, -1, -3, -14, -86, -650, -5822]
    getcontext().prec = 60
    for r in (100, 200, 400, 800, 1600):
        R = Decimal(r)
        lg = (1 - Decimal(2) ** -r) * R.ln() + sum(Decimal(2) ** (-i - 1) * (1 - Decimal(i) / R).ln()
                                                    for i in range(1, r))
        base = lg.exp()
        approx = R - 1 - 1 / R - 3 / R ** 2 - 14 / R ** 3
        dev = (base - approx) * R ** 4
        assert abs(dev + 86) < Decimal(1000) / R, (r, dev)
        print('OK r=%d: Pi_r^(2^-r) = %s; (Pi_r^(2^-r) - (r-1-1/r-3/r^2-14/r^3)) r^4 = %.4f'
              % (r, format(base, '.15f'), float(dev)))
    print('OK expansion: ordered Bell numbers 1,3,13,75,541; coefficients 1,-1,-1,-3,-14,-86,-650,-5822')

def main():
    doc = json.loads((ROOT / 'certificates' / 'hj3r_upper' / 'frame_upper_bounds.json').read_text(encoding='utf-8'))
    for rec in doc['records']:
        r, sizes, claimed = rec['r'], rec['blocks'], rec['upper_bound']
        n1 = frames(r, sizes[1:])
        assert n1 == sizes[0] and sum(sizes) == claimed, (r, n1, sizes[0], sum(sizes), claimed)
        assert claimed < r ** (2 ** r)
        if r == 4:
            assert 16 * claimed < 17 * Pi(4)
        print('OK frames r=%d: HJ(3,%d) <= %d  (< r^(2^r); %.12g Pi_r)' % (r, r, claimed, claimed / Pi(r)))
    global_r3()
    for r in range(2, 15):
        assert Pi(r) == rho(r)
    assert (Pi(3), Pi(4), Pi(5)) == (324, 21233664, 324 * 10 ** 16)
    print('OK Pi_r = rho_{r-1} for 2 <= r <= 14; Pi_3 = 324, Pi_4 = 21233664, Pi_5 = 324e16')
    for r in range(5, 15):
        N, P = proof_blocks(r), Pi(r)
        assert N * r * r <= (r * r + 1) * P and N < r ** (2 ** r)
        print('OK r=%2d: lambda = r^2 2^r gives HJ(3,%d) <= (1 + %.4f/r^2) Pi_r,  log10 Pi_r = %.1f'
              % (r, r, float(Fraction(N - P, P) * r * r), log_int(P) / math.log(10)))
    series_check()
    print('ALL HJ(3,r) UPPER-BOUND AND ASYMPTOTIC CHECKS PASSED')


if __name__ == '__main__':
    main()
