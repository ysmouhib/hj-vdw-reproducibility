#!/usr/bin/env python3
"""Check every translate of the 46 generalised Rabung certificates (certificates/algebraic.json).

For each record (t, r, p, g, S): p prime, r | p-1, g a primitive root mod p, S a set of t distinct
residues of both parities, and for EVERY y in F_p the colours chi(y + s) (s in S, y + s != 0, chi the
r-th power-residue character ind_g mod r) take at least two values.  Then the period-2p palette
(chi on residues prime to p, 0 at x = 0 and 1 at x = p) gives HJ(t, r) >= p + 1 and
kappa_ow(t, r) >= p - 1.  The SHA-256 of that palette is compared with the stored palette_sha256.

Includes the 36 certificates from arXiv:2611.22205 and the lower-bounds preprint together with the 10
improved certificates contributed by Alexander LaVerdi ((6, 3) and (10..18, 2)).
code/verify_all.py and src/verify_all.py run the translate check only for p <= 100,000; this script
checks all 61,445,656 translates across all 46 records (including the 14 records with p > 100,000).
Standard library only; ~25 seconds, < 50 MB."""
import hashlib, json, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPECTED_RECORDS, EXPECTED_TRANSLATES = 46, 61_445_656

def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13):
        if n % q == 0:
            return n == q
    d = 17
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True

def prime_factors(n):
    fs, d = set(), 2
    while d * d <= n:
        while n % d == 0:
            fs.add(d); n //= d
        d += 1
    if n > 1:
        fs.add(n)
    return fs

def check(rec):
    t, r, p, g, S = rec['t'], rec['r'], rec['p'], rec['g'], rec['S']
    assert len(S) == t == len(set(S)) and all(type(s) is int and 0 <= s < p for s in S)
    assert is_prime(p) and (p - 1) % r == 0 and 2 <= r <= 10
    assert all(pow(g, (p - 1) // q, p) != 1 for q in prime_factors(p - 1)), 'g not primitive'
    assert len({s % 2 for s in S}) == 2, 'S needs both parities for HJ >= p + 1'
    chi = bytearray(p)                       # ASCII digit of ind_g(x) mod r; chi[0] unused
    x = 1
    for i in range(p - 1):
        chi[x] = 48 + i % r
        x = x * g % p
    assert x == 1 and 0 not in chi[1:], 'g not primitive'
    for y in range(p):                       # every translate
        c0, ok = None, False
        for s in S:
            z = y + s
            if z >= p:
                z -= p
            if z:
                if c0 is None:
                    c0 = chi[z]
                elif chi[z] != c0:
                    ok = True
                    break
        assert ok, ('translate fails', t, r, p, y)
    h = hashlib.sha256()                     # palette on [0, 2p): 0 at x = 0, 1 at x = p
    h.update(b'0'); h.update(memoryview(chi)[1:])
    h.update(b'1'); h.update(memoryview(chi)[1:])
    assert h.hexdigest() == rec['palette_sha256'], ('palette hash', p)
    assert rec['HJ'] == p + 1 and rec['kappa_ow'] == p - 1 and rec.get('R_bad', 0) == 0
    assert rec.get('R_translates_checked', p) == p
    return p

def main():
    path = HERE.parent.parent / 'certificates' / 'algebraic.json'
    recs = json.loads(path.read_text(encoding='utf-8'))['records']
    total = 0
    for rec in recs:
        total += check(rec)
        print('OK Rabung (t,r)=(%d,%d) p=%d g=%d: all %d translates, palette hash => HJ >= %d, kappa_ow >= %d'
              % (rec['t'], rec['r'], rec['p'], rec['g'], rec['p'], rec['p'] + 1, rec['p'] - 1))
    assert len(recs) == EXPECTED_RECORDS and total == EXPECTED_TRANSLATES, (len(recs), total)
    print('ALL %d RABUNG CERTIFICATES VERIFIED (%s translates)' % (len(recs), format(total, ',')))

if __name__ == '__main__':
    main()
