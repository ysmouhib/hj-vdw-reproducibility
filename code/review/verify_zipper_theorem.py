#!/usr/bin/env python3
"""Check the m-fold zipper certificates (certificates/algebraic/mfold_zipper_certificates.json) against
the corrected zipper theorem: Psi on Z_mp, and the constant word 1^{mp} (W_1 = 0) recoloured.

For each record: p prime, r | p-1, m | r, g a primitive root, S distinct with s_1 = 0, eps_1 = 0,
the CRT lift W, condition (Z) for every y in F_p and q in Z_m, and condition (G).
By Theorem 6.1 these imply HJ(t,r) >= mp+1 and kappa_ow(t,r) >= mp-1.
If a C compiler is available, zipper_check.c additionally evaluates every pair (k, B) with
1 <= k < mp, B in Z_mp, and every line through the recoloured constant word (independent check)."""
import json, os, shutil, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent

def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))

def primitive(g, p):
    phi = p - 1
    fs = {d for d in range(2, phi + 1) if phi % d == 0 and is_prime(d)}
    return all(pow(g, phi // f, p) != 1 for f in fs)

def check(rec):
    t, r, m, p, g, S, e = rec['t'], rec['r'], rec['m'], rec['p'], rec['g'], rec['S'], rec['epsilon']
    assert is_prime(p) and (p - 1) % r == 0 and r % m == 0 and primitive(g, p)
    assert len(S) == t == len(set(x % p for x in S)) and S[0] == 0 and e[0] == 0
    assert all(0 <= x < m for x in e)
    W = rec['crt_weights']
    assert all(0 <= W[a] < m * p and W[a] % p == S[a] % p and W[a] % m == e[a] for a in range(t))
    ind = [None] * p; x = 1
    for i in range(p - 1):
        ind[x] = i; x = x * g % p
    step = r // m
    for y in range(p):                                             # condition (Z)
        for q in range(m):
            cols = {(ind[(y + s) % p] + step * q * ea) % r for s, ea in zip(S, e) if (y + s) % p}
            assert len(cols) >= 2, ('(Z) fails', y, q)
    for q in range(1, m):                                          # condition (G)
        assert len({(q * ea) % m for ea in e[1:]}) >= 2, ('(G) fails', q)
    assert rec['HJ_lower_bound'] == m * p + 1 and rec['kappa_ow_lower_bound'] == m * p - 1
    return m * p

def direct_numpy_check(rec):
    import numpy as np
    t, r, m, p, g, S, e = rec['t'], rec['r'], rec['m'], rec['p'], rec['g'], rec['S'], rec['epsilon']
    W = rec['crt_weights']
    mp = m * p
    ind = [0] * p; x = 1
    for i in range(p - 1):
        ind[x] = i % r; x = (x * g) % p
    step = r // m
    psi = np.empty(mp, dtype=np.int8)
    for z in range(mp):
        psi[z] = (ind[z % p] + step * (z % m)) % r if (z % p) else (step * ((z // p) % m)) % r
    B = np.arange(mp, dtype=np.int64)
    for k in range(1, mp):
        c0 = psi[(B + k * W[0]) % mp]
        same = np.ones(mp, dtype=bool)
        for a in range(1, t):
            same &= (psi[(B + k * W[a]) % mp] == c0)
            if not np.any(same):
                break
        assert not np.any(same), ('direct (k, B) mono', k)
    for sigma in range(1, r):
        for k in range(1, mp + 1):
            cols = {sigma} | {int(psi[(k * W[a]) % mp]) for a in range(1, t)}
            assert len(cols) >= 2, ('direct 1^{mp} mono', sigma, k)
    return (mp - 1) * mp


def main():
    recs = json.loads((HERE.parent.parent / 'certificates' / 'algebraic' / 'mfold_zipper_certificates.json').read_text())['records']
    for rec in recs:
        mp = check(rec)
        print('OK zipper (t,r)=(%d,%d) m=%d p=%d: (Z) and (G) hold => HJ >= %d, kappa_ow >= %d'
              % (rec['t'], rec['r'], rec['m'], rec['p'], mp + 1, mp - 1))
    cc = shutil.which('cc') or shutil.which('gcc')
    if cc and '--no-c' not in sys.argv:
        with tempfile.TemporaryDirectory() as d:
            exe = os.path.join(d, 'zipper_check.exe' if os.name == 'nt' else 'zipper_check')
            subprocess.run([cc, '-O2', '-o', exe, str(HERE / 'zipper_check.c')], check=True)
            for rec in recs:
                args = [str(x) for x in [rec['t'], rec['r'], rec['m'], rec['p'], rec['g']] + rec['S'] + rec['epsilon']]
                out = subprocess.run([exe] + args, capture_output=True, text=True)
                assert out.returncode == 0, out.stdout
                print('   direct: ' + out.stdout.strip().splitlines()[-1])
    elif '--no-c' not in sys.argv:
        try:
            import numpy as _np  # noqa: F401
        except ImportError:
            _np = None
        if _np is not None:
            cap = 10 ** 9 if '--numpy-all' in sys.argv else 5000
            for rec in recs:
                if rec['m'] * rec['p'] <= cap:
                    npairs = direct_numpy_check(rec)
                    print('   direct (NumPy): (%d,%d) m=%d p=%d: 0/%d mono pairs & 1^{mp} ok'
                          % (rec['t'], rec['r'], rec['m'], rec['p'], npairs))
    print('ALL %d ZIPPER CERTIFICATES VERIFIED' % len(recs))

if __name__ == '__main__':
    main()
