#!/usr/bin/env python3
"""Verify the blow-up results (Section 3-5): every block, every step of the chain, and direct constructions.

  A. Blocks (certificates/blowup_chain.json): power-residue blocks by Lemma 4.3 for every value m(0),
     two-colour certificates as 2-polychromatic blocks, Kim's blocks and arc palettes, pigeonhole and
     Z_4 blocks by enumerating all homothets.  Only blocks used by some step are required to pass.
  B. Chain: each cell is a base certificate (Rabung, zipper, three-letter colouring) or
     q * value(t, s) with s = r - ceil(r/h') for a valid block (or s = 3, r = 5 for an arc palette).
     Bracket bounds: kappa+1 = q*(kappa_s + 1), with the CRT compatibility of Remark 3.4 checked.
  C. Direct constructions: the 6-colouring of T_161^(3) obtained from the rotation-equivariant
     colouring of T_53 (all 708,561 corners: HJ(3,6) >= 162), the blow-up of the (4,2) Rabung colouring
     of T_13^(4) by the pigeonhole block q = 3 (all corners of T_41^(4)), a negative control with a bad
     block, and Lemma 3.1 on small simplices.
Standard library + NumPy."""
import itertools, json, math, sys
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent.parent.parent
CERT = HERE / 'certificates'

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True
def prime_factors(n):
    fs, d = set(), 2
    while d * d <= n:
        while n % d == 0:
            fs.add(d); n //= d
        d += 1
    if n > 1: fs.add(n)
    return fs
def primitive(g, p):
    return 1 < g < p and all(pow(g, (p - 1) // f, p) != 1 for f in prime_factors(p - 1))
def primroot(p): return next(g for g in range(2, p) if primitive(g, p))
def index_table(p, g):
    ind = np.zeros(p, dtype=np.int64); x = 1
    for i in range(p - 1): ind[x] = i; x = x * g % p
    return ind

# ---------------------------------------------------------------- A. blocks
def power_residue_ok(q, h, S, g, z0):
    """Lemma 4.3: for every c in Z_h and y in Z_q, {c + m(y+s)} (y+s != 0) and z0 (y+s = 0) cover Z_h."""
    assert is_prime(q) and (q - 1) % h == 0 and primitive(g, q)
    ind = index_table(q, g) % h
    y = np.arange(q)
    for c in range(h):
        seen = np.zeros((q, h), dtype=bool)
        for s in S:
            v = (y + s) % q
            col = np.where(v != 0, (c + ind[v]) % h, z0)
            seen[np.arange(q), col] = True
        if not seen.all(): return False
    return True

def direct_ok(q, h, S, m):
    """all homothets y + kS, k = 1..q-1 (any q), must meet all h classes of m."""
    m = np.asarray(m)
    for k in range(1, q):
        for y in range(q):
            if len({int(m[(y + k * s) % q]) for s in S}) < h: return False
    return True

def two_colour_ok(q, S, g):
    """(R) for r = 2: the nonzero elements of every translate y+S have both quadratic classes."""
    ind = index_table(q, g) % 2
    y = np.arange(q); has = np.zeros((q, 2), dtype=bool)
    for s in S:
        v = (y + s) % q; nz = v != 0
        has[y[nz], ind[v[nz]]] = True
    return bool(has.all())

def arc_ok(q, k, g, a, z, r=5, s=3):
    assert is_prime(q) and (q - 1) % r == 0 and primitive(g, q)
    ind = index_table(q, g); psi = (a * ind) % r
    full = (1 << r) - 1
    pal = [sum(1 << ((c + j) % r) for j in range(s)) for c in range(r)]
    for tau in range(r):
        for u in range(q):
            inter = full
            for j in range(k):
                v = (u + j) % q
                inter &= pal[z] if v == 0 else pal[(tau + psi[v]) % r]
                if not inter: break
            if inter: return False
    return True

def kneser_arc_ok(q, r, s_arc, t, g, S):
    assert is_prime(q) and (q - 1) % r == 0 and primitive(g, q)
    assert len(S) == t == len(set(S)) and all(0 <= x < q for x in S)
    ind = index_table(q, g) % r
    L = r - s_arc
    kill = [sum(1 << ((c + s_arc + j) % r) for j in range(L)) for c in range(r)]
    full = (1 << r) - 1
    for u in range(q):
        mask = 0
        for s in S:
            v = (u + s) % q
            if v != 0:
                mask |= kill[int(ind[v])]
                if mask == full:
                    break
        if mask != full:
            return False
    return True

def rrpal_ok(q, r, s, t, S, palettes):
    assert len(palettes) == q and len(S) == t == len(set(S))
    masks = []
    for p in palettes:
        assert len(p) == s == len(set(p)) and all(0 <= c < r for c in p)
        m = 0
        for c in p:
            m |= 1 << c
        masks.append(m)
    for k in range(1, q):
        for u in range(q):
            inter = (1 << r) - 1
            for a in S:
                inter &= masks[(u + k * a) % q]
                if not inter:
                    break
            if inter:
                return False
    return True

def check_block(bid, b, t_use, h_use):
    kind = b['kind']
    if kind == 'power_residue':
        zs = [z for z in range(b['h']) if power_residue_ok(b['q'], b['h'], b['S'], b['g'], z)]
        assert len(zs) == b['h'], (bid, zs)
        return 'power-residue block, every m(0) works'
    if kind == 'two_colour_certificate':
        assert is_prime(b['q']) and primitive(b['g'], b['q']) and two_colour_ok(b['q'], b['S'], b['g'])
        return 'condition (R) with r = 2 (Lemma 4.2)'
    if kind == 'kim_power_residue':
        g = primroot(b['q'])
        assert power_residue_ok(b['q'], b['h'], b['S'], g, 0), bid
        return "Kim's power-residue block (m(0) = 0)"
    if kind in ('kim_pigeonhole',):
        assert direct_ok(b['q'], b['h'], b['S'], [j % b['h'] for j in range(b['q'])]), bid
        return 'pigeonhole colouring j mod h, all homothets'
    if kind == 'pigeonhole':
        q = b['q']; assert is_prime(q)
        S = list(range(t_use))
        assert direct_ok(q, h_use, S, [j % h_use for j in range(q)]), (bid, t_use, h_use)
        return 'm(j) = j mod %d, omega = (0..%d), all homothets' % (h_use, t_use - 1)
    if kind == 'explicit':
        assert direct_ok(b['q'], b['h'], b['S'], b['m']), bid
        return 'explicit block, all homothets'
    if kind == 'kim_arc':
        assert arc_ok(b['q'], b['t'], b['g'], b['a'], b['z']), bid
        return 'arc palettes, empty intersection on every homothet'
    if kind == 'kneser_arc':
        assert kneser_arc_ok(b['q'], b['r'], b['s'], b['t'], b['g'], b['S']), bid
        return 'Kneser co-arc(%d,%d) block, all F_q* homothets' % (b['r'], b['s'])
    if kind == 'round_robin_palette':
        assert rrpal_ok(b['q'], b['r'], b['s'], b['t'], b['S'], b['palettes']), bid
        return 'round-robin palette(%d,%d) block, all homothets' % (b['r'], b['s'])
    if kind == 'shell_wedge_poly':
        comps = b['components']
        mods = [c['M'] ** c['k'] for c in comps]
        assert len(comps) >= 1 and all(c['k'] >= 1 for c in comps), bid
        assert math.prod(mods) == b['q'], bid
        for i, j in itertools.combinations(range(len(mods)), 2):
            assert math.gcd(mods[i], mods[j]) == 1, bid
        letters = 1 + sum(c['k'] * (c['t0'] - 1) for c in comps)
        assert letters == b['t'], (bid, letters, b['t'])
        for comp in comps:
            ck, M, S0, h = comp['kind'], comp['M'], comp['S0'], comp['h']
            assert h >= b['h'] and 0 in S0 and len(S0) == len(set(x % M for x in S0)) == comp['t0'], (bid, comp)
            if ck == 'power_residue':
                assert power_residue_ok(M, h, S0, comp['g'], comp.get('z', 0)), (bid, comp)
            elif ck == 'pigeonhole':
                assert is_prime(M) and M >= h and len(S0) >= M - M // h + 1, (bid, comp)
                assert direct_ok(M, h, S0, [j % h for j in range(M)]), (bid, comp)
            elif ck == 'explicit':
                assert direct_ok(M, h, S0, comp['m']), (bid, comp)
            else:
                raise ValueError(ck)
        return 'prime-power shell / CRT wedge (%d arm(s), h>=%d)' % (len(comps), b['h'])
    raise ValueError(kind)

# ---------------------------------------------------------------- B. chain
def main_chain():
    D = json.loads((CERT / 'algebraic' / 'blowup_chain.json').read_text())
    blocks, cells = D['blocks'], D['cells']
    alg = json.loads((CERT / 'algebraic.json').read_text())['records']
    cyc_path = CERT / 'algebraic' / 'cyclotomic_and_2orbit_rabung.json'
    if cyc_path.exists():
        alg = alg + json.loads(cyc_path.read_text())['records']
    zip_ = json.loads((CERT / 'algebraic' / 'mfold_zipper_certificates.json').read_text())['records']
    val = {(c['t'], c['r']): c for c in cells}
    used = {}
    for c in cells:
        st = c['step']
        if st['type'] in ('block', 'arc', 'kneser_arc', 'round_robin_palette'):
            b = blocks[st['block']]
            if b['kind'] == 'pigeonhole':
                used[(st['block'], c['t'], st['h'] if 'h' in st else st.get('r'))] = b
            else:
                used[(st['block'], None, None)] = b
    print('A. %d distinct blocks used' % len(used))
    for (bid, t_use, h_use), b in sorted(used.items(), key=lambda kv: (kv[0][0], kv[0][1] or 0, kv[0][2] or 0)):
        msg = check_block(bid, b, t_use, h_use)
        print('   OK %-18s q=%-7d %s' % (bid, b['q'], msg))
    def base_ok(c):
        src, t, r, v = c['step']['source'], c['t'], c['r'], c['HJ']
        if src == 'trivial': return r == 1 and v == 1
        if src.startswith('mono t='):
            tp = int(src[7:])
            return tp < t and val[(tp, r)]['HJ'] == v and c['kappa_ow'] == val[(tp, r)]['kappa_ow']
        if src.startswith('R p='):
            p = int(src[4:])
            rec = [x for x in alg if x['t'] == t and x['r'] == r and x['p'] == p and x.get('R_bad', 0) == 0]
            return bool(rec) and v == p + 1 and c['kappa_ow'] == p - 1
        if src.startswith('Z m='):
            m_, p = src[4:].split(' p=')
            rec = [x for x in zip_ if x['t'] == t and x['r'] == r and x['m'] == int(m_) and x['p'] == int(p)]
            return bool(rec) and v == int(m_) * int(p) + 1
        if src.startswith('rot T'):
            n = int(src[5:]); f = CERT / 'simplex' / ('HJ3%d_T%d_rot.json' % (r, n))
            return t == 3 and f.exists() and json.loads(f.read_text())['n'] == n and v == n + 1
        if src == 'T21 (v1)':
            return t == 3 and r == 3 and v == 22 and (CERT / 'simplex' / 'HJ33_T21_calibration.json').exists()
        return False
    def shell_wedge_base_ok(c):
        st, t, r = c['step'], c['t'], c['r']
        comps = st['components']
        mods = [cp['M'] ** cp['k'] for cp in comps]
        assert len(comps) >= 1 and all(cp['k'] >= 1 for cp in comps), c
        assert math.prod(mods) == st['q'], c
        for i, j in itertools.combinations(range(len(mods)), 2):
            assert math.gcd(mods[i], mods[j]) == 1, c
        letters = 1 + sum(cp['k'] * (cp['t0'] - 1) for cp in comps)
        assert letters <= t, (c, letters)
        for cp in comps:
            assert cp['colours'] <= r and 0 in cp['S0'] and len(cp['S0']) == len(set(x % cp['M'] for x in cp['S0'])) == cp['t0'], (c, cp)
            if cp['kind'] == 'rabung':
                assert is_prime(cp['M']) and (cp['M'] - 1) % cp['r'] == 0 and primitive(cp['g'], cp['M'])
                ind = index_table(cp['M'], cp['g']) % cp['r']
                m_arr = [cp.get('z', 0) if x == 0 else int(ind[x]) for x in range(cp['M'])]
                for y in range(cp['M']):
                    cols = {m_arr[(y + s) % cp['M']] for s in cp['S0'] if (y + s) % cp['M'] != 0}
                    assert len(cols) >= 2, (c, cp, y)
                if st['punctured']:
                    nzS = [s for s in cp['S0'] if s != 0]
                    assert len({m_arr[s] for s in nzS}) >= 2, (c, cp)
            elif cp['kind'] == 'zipper_periodic':
                M, p, mm, rr, gg = cp['M'], cp['p'], cp['m'], cp['r'], cp['g']
                assert M == mm * p and is_prime(p) and (p - 1) % rr == 0 and rr % mm == 0 and primitive(gg, p)
                ind_p = index_table(p, gg) % rr; rm = rr // mm
                m_arr = [(ind_p[x % p] + rm * (x % mm)) % rr if x % p else (rm * ((x // p) % mm)) % rr for x in range(M)]
                S_arr = np.array(cp['S0'], dtype=np.int64); y_arr = np.arange(M, dtype=np.int64)
                m_np = np.array(m_arr, dtype=np.int64); nzS = S_arr[S_arr != 0]
                for u in range(1, M):
                    cols = m_np[(y_arr[:, None] + u * S_arr[None, :]) % M]
                    assert np.all(cols.max(axis=1) != cols.min(axis=1)), (c, cp, u)
                    if st['punctured']:
                        assert m_np[(u * nzS) % M].max() != m_np[(u * nzS) % M].min(), (c, cp, u)
            else:
                raise ValueError(cp['kind'])
        W = st['omega']
        assert len(W) == t == len(set(W)) and 0 in W and all(0 <= w < st['q'] for w in W), c
        natural = 0
        for w in W:
            if w == 0: continue
            arms = [i for i, qi in enumerate(mods) if w % qi != 0]
            if len(arms) != 1: continue
            i = arms[0]; cp = comps[i]
            shell_w = {cp['M'] ** j * s for j in range(cp['k']) for s in cp['S0']}
            if w % mods[i] in shell_w: natural += 1
        assert natural >= letters - 1 and c['HJ'] == st['q'] + (1 if st['punctured'] else 0), c
        expected_k = st['q'] - 1 if st['punctured'] else None
        assert c['kappa_ow'] == expected_k, (c, expected_k)
        return True
    moduli = {}
    def tower(t, r):
        """list of (modulus, identity of the weight vector) along the fixed-weight tower of (t, r)"""
        c = val[(t, r)]; st = c['step']
        if st['type'] == 'base':
            src = st['source']
            if src.startswith('mono t='): return tower(int(src[7:]), r)
            if src.startswith('R p='): return [(int(src[4:]), 'R%d_%s' % (t, src[4:]))] if r == 2 else [(int(src[4:]), 'R(%d,%d)' % (t, r))]
            if src.startswith('Z m='): m_, p = src[4:].split(' p='); return [(int(p), 'Z(%d,%d)' % (t, r)), (int(m_), 'Zm(%d,%d)' % (t, r))]
            return []
        if st['type'] == 'shell_wedge_base':
            return [(cp['M'] ** cp['k'], 'SWB:%s:k%d' % (cp['block'], cp['k'])) for cp in st['components']]
        b = blocks[st['block']]
        if b['kind'] == 'shell_wedge_poly':
            cur = [(cp['M'] ** cp['k'], 'SWP:%s:k%d' % (cp['block'], cp['k'])) for cp in b['components']]
        else:
            ident = st['block'] if b['kind'] != 'two_colour_certificate' else 'R%d_%d' % (b['t'], b['q'])
            cur = [(st['q'], ident)]
        return cur + (tower(t, st['s']) if st['s'] >= 2 else [])
    nb = 0
    for c in cells:
        t, r, st = c['t'], c['r'], c['step']
        if st['type'] == 'base':
            assert base_ok(c), c; nb += 1; continue
        if st['type'] == 'shell_wedge_base':
            assert shell_wedge_base_ok(c), c; nb += 1; continue
        b = blocks[st['block']]
        if st['type'] == 'arc':
            assert r == 5 and st['s'] == 3 and b['t'] <= t
        elif st['type'] == 'kneser_arc':
            assert b['kind'] == 'kneser_arc' and b['r'] == r and st['s'] == b['s'] and b['t'] <= t and c['kappa_ow'] is None, c
        elif st['type'] == 'round_robin_palette':
            assert b['kind'] == 'round_robin_palette' and b['r'] == r and st['s'] == b['s'] and b['t'] <= t and c['kappa_ow'] is None, c
        else:
            hb = b['q'] if b['kind'] == 'pigeonhole' else b['h']
            if b['kind'] != 'pigeonhole': assert b['t'] <= t, c
            if b['kind'] == 'shell_wedge_poly':
                assert st['h'] <= hb and st['h'] >= 2 and st['h'] <= r, c
            else:
                assert st['h'] == min(hb, r) >= 2
            assert st['s'] == r - math.ceil(r / st['h'])
        inner = val[(t, st['s'])] if st['s'] >= 2 else {'HJ': 1, 'kappa_ow': None}   # HJ(t,1) = 1
        assert inner is not None and c['HJ'] == st['q'] * inner['HJ'], c
        if c['kappa_ow'] is not None:
            assert inner['kappa_ow'] is not None and c['kappa_ow'] + 1 == st['q'] * (inner['kappa_ow'] + 1), c
            tw = tower(t, r); seen = {}; seen_p = {}
            for q, ident in tw:
                if q in seen: assert seen[q] == ident or (ident.startswith('R') and seen[q].startswith('R')), (c, tw)
                seen[q] = ident
                for p in prime_factors(q):
                    if p in seen_p:
                        pq, pid = seen_p[p]
                        assert pq == q and (pid == ident or (ident.startswith('R') and pid.startswith('R'))), (c, tw)
                    seen_p[p] = (q, ident)
    print('B. chain: %d cells (%d bases), every step and bracket value recomputed' % (len(cells), nb))
    # improvements over the comparison values recorded in the file
    imp = [(c['t'], c['r']) for c in cells if c.get('previous') and c['HJ'] > c['previous']]
    print('   cells improving the recorded comparison value: %d' % len(imp))
    return val

# ---------------------------------------------------------------- C. direct constructions
def corners_ok(col, n, t):
    """col: dict or array over T_n^(t) indexed by tuples; returns number of monochromatic corners."""
    cells = [v for v in itertools.product(range(n + 1), repeat=t - 1) if sum(v) <= n]
    bad = 0
    for k in range(1, n + 1):
        for u in itertools.product(range(n - k + 1), repeat=t - 1):
            if sum(u) > n - k: continue
            pts = [u] + [tuple(u[j] + (k if j == a else 0) for j in range(t - 1)) for a in range(t - 1)]
            cs = {col[p] for p in pts}
            bad += len(cs) == 1
    return bad

def direct_hj36():
    rec = json.loads((CERT / 'simplex' / 'HJ34_T53_rot.json').read_text())
    n1, rows = rec['n'], rec['rows']                       # rows[a][b] = colour of (a, b, n1-a-b)
    q = 3; n = q * (n1 + 1) - 1                              # 161
    B = {0: [0, 1], 1: [2, 3], 2: [4, 5]}                    # partition of the 6 colours
    phi = {u: [c for c in range(6) if c not in B[u]] for u in range(3)}   # bijections [4] -> [6]\B_u
    # colour of (a, b, c) in T_161: residue <omega, v> mod 3 with omega = (0,1,2); projection pi_3
    A = np.zeros((n + 1, n + 1), dtype=np.int8) - 1
    for a in range(n + 1):
        for b in range(n + 1 - a):
            c = n - a - b
            u = (b + 2 * c) % 3
            pb, pc = b // q, c // q; pa = n1 - pb - pc
            inner = int(rows[pa][pb])
            A[a, b] = phi[u][inner]
    # corners {(a+k,b), (a,b+k), (a,b)} with (a,b) in T_{n-k} (the third coordinate is implicit)
    bad = 0; total = 0
    for k in range(1, n + 1):
        for a in range(n - k + 1):
            b = np.arange(n - k - a + 1)
            x, y, z = A[a + k, b], A[a, b + k], A[a, b]
            bad += int(np.sum((x == y) & (y == z))); total += len(b)
    assert total == math.comb(n + 2, 3)
    print('C. HJ(3,6) >= 162: blown-up 6-colouring of T_161^(3): %d corners, %d monochromatic' % (total, bad))
    assert bad == 0

def rabung_T13():
    """corner-free 2-colouring of T_13^(4) from the (4,2) Rabung certificate p = 13 (period-26 palette)."""
    p, g, S = 13, 2, [0, 1, 3, 11]
    ind = index_table(p, g)
    def psi(x):
        x %= 2 * p
        if x % p: return int(ind[x % p] % 2)
        return 0 if x == 0 else 1
    return {v: psi(sum(w * c for w, c in zip(S, v))) for v in itertools.product(range(14), repeat=4) if sum(v) == 13}

def blowup_T41(block_m):
    base = rabung_T13(); n1 = 13; q = 3; n = q * (n1 + 1) - 1        # 41
    B = {0: [0], 1: [1], 2: [2]}; phi = {u: [c for c in range(3) if c not in B[u]] for u in range(3)}
    col = {}
    for v in itertools.product(range(n + 1), repeat=3):
        if sum(v) > n: continue
        full = (n - sum(v),) + v
        u = (0 * full[0] + 1 * full[1] + 2 * full[2] + 0 * full[3]) % 3   # omega = (0,1,2,0) covers Z_3
        proj = (n1 - sum(x // q for x in full[1:]),) + tuple(x // q for x in full[1:])
        col[v] = phi[block_m[u]][base[proj]]
    return col, n

def direct_t4():
    base = rabung_T13()
    bad0 = sum(1 for k in range(1, 14) for u in itertools.product(range(14 - k), repeat=4) if sum(u) == 13 - k
               and len({base[tuple(u[j] + (k if j == a else 0) for j in range(4))] for a in range(4)}) == 1)
    assert bad0 == 0
    col, n = blowup_T41([0, 1, 2])
    cols = {v: c for v, c in col.items()}
    bad = corners_ok(cols, n, 4)
    print('C. blow-up of the (4,2) certificate by the pigeonhole block q = 3: T_41^(4), %d monochromatic corners' % bad)
    assert bad == 0
    col2, _ = blowup_T41([0, 0, 2])            # not 3-polychromatic: class 1 is never met
    bad2 = corners_ok(col2, n, 4)
    print('C. negative control (bad block m = (0,0,2)): %d monochromatic corners detected' % bad2)
    assert bad2 > 0

def projection_lemma():
    for t, n, q in [(3, 17, 2), (3, 20, 3), (4, 14, 3), (4, 15, 5), (5, 9, 2)]:
        np_ = n // q
        for k1 in range(1, np_ + 1):
            k = q * k1
            for u in itertools.product(range(n - k + 1), repeat=t):
                if sum(u) != n - k: continue
                up = (np_ - k1 - sum(x // q for x in u[1:]),) + tuple(x // q for x in u[1:])
                assert up[0] >= 0
                for a in range(t):
                    w = list(u); w[a] += k
                    pw = (np_ - sum(x // q for x in w[1:]),) + tuple(x // q for x in w[1:])
                    e = list(up); e[a] += k1
                    assert pw == tuple(e)
    print('C. Lemma 3.1 (pi_q maps corners of scale qk to corners of scale k) checked on 5 simplices')

if __name__ == '__main__':
    main_chain()
    direct_hj36()
    direct_t4()
    projection_lemma()
    print('ALL BLOW-UP CHECKS PASSED')
