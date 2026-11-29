#!/usr/bin/env python3
"""Check the m-fold zipper certificates (certificates/algebraic/mfold_zipper_certificates.json).

For each record: p prime, r | p-1, m | r, g a primitive root, S distinct modulo p, the CRT lift W,
condition (Z) for every y in F_p and q in Z_m, and condition (E): gcd(eps_2-eps_1, ..., eps_t-eps_1, m) = 1.
By the zipper theorem (Theorem 6.1 of the lower-bounds preprint, with the p-adic palette
f(0) = 0, f(x) = chi(u mod p) + (r/m)(u mod m) for x = p^nu u, p not dividing u) these imply
HJ(t,r) >= mp+1 and kappa_ow(t,r) >= mp-1.  Condition (G) of the period-mp variant (Remark 6.2 there:
Psi on Z_mp with only the constant word 1^{mp} recoloured; needs s_1 = eps_1 = 0) is checked as well;
(G) implies (E).
If a C compiler is available (--no-c uses the fallback below instead):
  zipper_check.c evaluates the palette f directly (every (k, B) with 1 <= k < mp and 0 <= B < p^2 m
  when that range is small, 10^6 random pairs with |B| < 10^15 including multiples of p, p^2, p^3,
  and the diagonal of [t]^{mp});
  zipper_periodic_check.c evaluates the period-mp palette on every (k, B mod mp) and
  every line through the constant word 1^{mp}.
Without a C compiler, or with --no-c: a pure-Python spot check of f (20,000 random pairs per record and the diagonal)
and, if NumPy is installed, a direct check of the period-mp palette for mp <= 5000 (all records with
--numpy-all)."""
import json, math, os, random, shutil, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent

def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, int(n ** 0.5) + 1))

def primitive(g, p):
    m = p - 1; d = 2; fs = set()
    while d * d <= m:
        while m % d == 0: fs.add(d); m //= d
        d += 1
    if m > 1: fs.add(m)
    return 1 <= g < p and all(pow(g, (p - 1) // q, p) != 1 for q in fs)

def check(rec):
    t, r, m, p, g, S, e = rec['t'], rec['r'], rec['m'], rec['p'], rec['g'], rec['S'], rec['epsilon']
    assert is_prime(p) and (p - 1) % r == 0 and r % m == 0 and primitive(g, p)
    assert len(S) == t == len(set(x % p for x in S)) and all(0 <= x < m for x in e)
    W = rec['crt_weights']
    assert all(0 <= W[a] < m * p and W[a] % p == S[a] % p and W[a] % m == e[a] for a in range(t))
    ind = [None] * p; x = 1
    for i in range(p - 1): ind[x] = i; x = (x * g) % p
    assert x == 1 and None not in ind[1:]
    step = r // m
    for y in range(p):                                             # condition (Z)
        for q in range(m):
            cols = {(ind[(y + s) % p] + step * q * ea) % r for s, ea in zip(S, e) if (y + s) % p}
            assert len(cols) >= 2, ('(Z) fails', y, q)
    gE = m                                                         # condition (E)
    for ea in e[1:]:
        gE = math.gcd(gE, (ea - e[0]) % m)
    assert gE == 1, ('(E) fails', gE)
    assert S[0] == 0 and e[0] == 0                                 # normalisation used in Remark 6.2
    for q in range(1, m):                                          # condition (G) of Remark 6.2
        assert len({(q * ea) % m for ea in e[1:]}) >= 2, ('(G) fails', q)
    assert rec['HJ_lower_bound'] == m * p + 1 and rec['kappa_ow_lower_bound'] == m * p - 1
    return m * p

def direct_padic_check(rec, trials=20000, seed=1):
    """Spot check of the p-adic palette f: levels B + k W_a for random 1 <= k < mp and random B
    (|B| < 10^15, also multiples of p, p^2, p^3), and the diagonal of [t]^{mp} (k = mp, B = 0)."""
    t, r, m, p, g = rec['t'], rec['r'], rec['m'], rec['p'], rec['g']
    W = rec['crt_weights']
    mp = m * p
    ind = [0] * p; x = 1
    for i in range(p - 1):
        ind[x] = i % r; x = (x * g) % p
    step = r // m

    def f(x):
        if x == 0:
            return 0
        while x % p == 0:
            x //= p
        return (ind[x % p] + step * (x % m)) % r

    rng = random.Random(seed)
    for _ in range(trials):
        k = rng.randrange(1, mp)
        B = rng.randrange(10 ** 9)
        for _ in range(rng.randrange(4)):
            if B < 10 ** 15 // p:
                B *= p
        if rng.random() < 0.5:
            B = -B
        assert len({f(B + k * w) for w in W}) >= 2, ('direct f mono', k, B)
    assert len({f(mp * w) for w in W}) >= 2, 'direct f: diagonal mono'
    return trials + 1

def direct_numpy_check(rec):
    import numpy as np
    t, r, m, p, g, S, e = rec['t'], rec['r'], rec['m'], rec['p'], rec['g'], rec['S'], rec['epsilon']
    W = rec['crt_weights']; mp = m * p; rm = r // m
    ind = np.zeros(p, dtype=np.int32); x = 1
    for i in range(p - 1): ind[x] = i; x = (x * g) % p
    y = np.arange(mp)
    psi = np.where(y % p != 0, (ind[y % p] % r + rm * (y % m)) % r, (rm * ((y // p) % m)) % r).astype(np.uint8)
    for k in range(1, mp):
        offs = [(k * w) % mp for w in W]
        c0 = np.roll(psi, -offs[0])
        same = np.ones(mp, dtype=bool)
        for off in offs[1:]:
            same &= (np.roll(psi, -off) == c0)
            if not same.any(): break
        assert not same.any(), ('Psi0 mono', k)
    adm = []
    for sigma in range(1, r):
        ok = True
        for k in range(1, mp + 1):
            cols = {int(psi[(k * w) % mp]) for w in W[1:]}
            if cols == {sigma}: ok = False; break
        if ok: adm.append(sigma)
    assert adm, 'no admissible sigma for 1^{mp}'
    return (mp - 1) * mp

def main():
    recs = json.loads((HERE.parent.parent / 'certificates' / 'algebraic' / 'mfold_zipper_certificates.json').read_text(encoding='utf-8'))['records']
    for rec in recs:
        mp = check(rec)
        print('OK zipper (t,r)=(%d,%d) m=%d p=%d: (Z), (E) and (G) hold => HJ >= %d, kappa_ow >= %d'
              % (rec['t'], rec['r'], rec['m'], rec['p'], mp + 1, mp - 1))
    cc = shutil.which('cc') or shutil.which('gcc')
    if cc and '--no-c' not in sys.argv:
        with tempfile.TemporaryDirectory() as d:
            for src in ('zipper_check.c', 'zipper_periodic_check.c'):
                exe = os.path.join(d, src[:-2] + ('.exe' if os.name == 'nt' else ''))
                subprocess.run([cc, '-O2', '-o', exe, str(HERE / src)], check=True)
                for rec in recs:
                    args = [str(x) for x in [rec['t'], rec['r'], rec['m'], rec['p'], rec['g']] + rec['S'] + rec['epsilon']]
                    out = subprocess.run([exe] + args, capture_output=True, text=True)
                    assert out.returncode == 0, out.stdout + out.stderr
                    print('   %s: %s' % (src, out.stdout.strip().splitlines()[-1]))
    else:
        for rec in recs:
            n = direct_padic_check(rec)
            print('   direct f (Python): (%d,%d) m=%d p=%d: 0/%d mono lines'
                  % (rec['t'], rec['r'], rec['m'], rec['p'], n))
        try:
            import numpy as _np  # noqa: F401
        except ImportError:
            pass
        else:
            cap = 10 ** 9 if '--numpy-all' in sys.argv else 5000
            for rec in recs:
                if rec['m'] * rec['p'] <= cap:
                    npairs = direct_numpy_check(rec)
                    print('   direct Psi (NumPy): (%d,%d) m=%d p=%d: 0/%d mono pairs & 1^{mp} ok'
                          % (rec['t'], rec['r'], rec['m'], rec['p'], npairs))
    print('ALL %d ZIPPER CERTIFICATES VERIFIED' % len(recs))

if __name__ == '__main__':
    main()
