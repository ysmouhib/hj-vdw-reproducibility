"""Brute-force check (exact rationals) of the two identities behind the HJ(4,2) upper bound, on [4]^n, n = 5, 6:
 (1) embedding translation: for a random embedding Phi built from (a, g_a, pi, partition),
     E q(Phi(l^{pi,S})) = sum_u mu_{a,S}(u) qbar_k(u),  k = a_S;
 (2) chain decomposition: sum_u h(u) q_k^{(0,1)}(u) = average over (P2, P3, chain) of
     sum_i h(i, m-k-i, u2, u3) [c(C_i) = c(C_{i+k})].
Letters are 0..3; a random 2-colouring c of [4]^n is used (the identities hold for every colouring)."""
import itertools, random
from fractions import Fraction as Fr
from math import comb, factorial
random.seed(7)
L4 = range(4)
def typ(w): return tuple(w.count(j) for j in L4)
def simplex(M): return [u for u in itertools.product(range(M + 1), repeat=4) if sum(u) == M]
def roots(n, k, u):
    """all roots with k stars and u_j letters j, as tuples over {0,1,2,3,'*'}"""
    out = []
    for pos in itertools.combinations(range(n), k):
        rest = [i for i in range(n) if i not in pos]
        # distribute letters on rest with counts u
        letters = [j for j in L4 for _ in range(u[j])]
        for perm in set(itertools.permutations(letters)):
            w = ['*'] * n
            for i, x in zip(rest, perm): w[i] = x
            out.append(tuple(w))
    return out
def point(tau, x): return tuple(x if s == '*' else s for s in tau)
def q_line(c, tau):
    cols = [c[point(tau, x)] for x in L4]
    return Fr(sum(cols[a] == cols[b] for a in L4 for b in L4 if a < b), 6)
def check(n):
    words = list(itertools.product(L4, repeat=n))
    c = {w: random.randint(0, 1) for w in words}
    # ---- (1) embedding translation
    for a in [(1, 1, 1, 1), (1, 2, 1, 1)][: (2 if n >= 5 else 1)]:
        if sum(a) > n: continue
        Mb = n - sum(a)
        # random S4-symmetric distribution on T_Mb
        orbit_w = {}
        for y in simplex(Mb): orbit_w.setdefault(tuple(sorted(y)), Fr(random.randint(1, 9)))
        Zg = sum(orbit_w[tuple(sorted(y))] for y in simplex(Mb))
        g = {y: orbit_w[tuple(sorted(y))] / Zg for y in simplex(Mb)}
        for S in [(0,), (0, 1), (1, 2, 3), (0, 1, 2, 3)]:
            k = sum(a[r] for r in S)
            # exact expectation over (y, pi, uniform ordered partition)
            lhs = Fr(0)
            for y, gy in g.items():
                for pi in itertools.permutations(L4):
                    sizes = list(a) + list(y)        # A1..A4, Y0..Y3
                    tot = Fr(0); cnt = 0
                    # enumerate ordered partitions of positions into blocks of the given sizes
                    def parts(pos, i):
                        if i == len(sizes):
                            yield []
                            return
                        for blk in itertools.combinations(pos, sizes[i]):
                            rest = [p for p in pos if p not in blk]
                            for tail in parts(rest, i + 1): yield [blk] + tail
                    for P in parts(list(range(n)), 0):
                        tau = [None] * n
                        for r in range(4):
                            for p_ in P[r]: tau[p_] = '*' if r in S else pi[r]
                        for j in L4:
                            for p_ in P[4 + j]: tau[p_] = j
                        tot += q_line(c, tuple(tau)); cnt += 1
                    lhs += gy * Fr(1, 24) * tot / cnt
            # right side: sum_u mu(u) qbar_k(u)
            rhs = Fr(0)
            for u in simplex(n - k):
                mu = Fr(0)
                for pi in itertools.permutations(L4):
                    b = [0] * 4
                    for r in range(4):
                        if r not in S: b[pi[r]] += a[r]
                    yv = tuple(u[j] - b[j] for j in L4)
                    if min(yv) >= 0 and yv in g: mu += g[yv] / 24
                if mu:
                    R = roots(n, k, u)
                    rhs += mu * sum(q_line(c, tau) for tau in R) / len(R)
            assert lhs == rhs, (a, S, lhs, rhs)
            print("n=%d a=%s S=%s: embedding identity holds exactly (%s)" % (n, a, S, lhs))
    # ---- (2) chain decomposition for the pair (0,1)
    for k in (1, 2):
        h = {u: Fr(random.randint(1, 9)) for u in simplex(n - k)}
        Zh = sum(h.values()); h = {u: v / Zh for u, v in h.items()}
        lhs = Fr(0)
        for u, hu in h.items():
            R = roots(n, k, u)
            lhs += hu * Fr(sum(c[point(tau, 0)] == c[point(tau, 1)] for tau in R), len(R))
        rhs = Fr(0)
        for u2 in range(n - k + 1):
            for u3 in range(n - k + 1 - u2):
                m = n - u2 - u3
                acc = Fr(0); cnt = 0
                for P2 in itertools.combinations(range(n), u2):
                    rest = [p for p in range(n) if p not in P2]
                    for P3 in itertools.combinations(rest, u3):
                        F = [p for p in rest if p not in P3]
                        for order in itertools.permutations(F):
                            def C(i):
                                w = [None] * n
                                for p in P2: w[p] = 2
                                for p in P3: w[p] = 3
                                for idx, p in enumerate(order): w[p] = 0 if idx < i else 1
                                return tuple(w)
                            s = Fr(0)
                            for i in range(m - k + 1):
                                s += h[(i, m - k - i, u2, u3)] * (c[C(i)] == c[C(i + k)])
                            acc += s; cnt += 1
                rhs += acc / cnt
        assert lhs == rhs, (k, lhs, rhs)
        print("n=%d k=%d: chain decomposition holds exactly (%s)" % (n, k, lhs))
check(5)
