"""Exact checks (rationals) of the three facts behind HJ_sym(4,2) <= 48 (Section 4 of the upper-bounds preprint):
 (1) five corners: every point of u + d T_2 lies in exactly two of C_{d,u+de_r} (r = 0..3) and C_{2d,u},
     and every 2-colouring of the 10 points without a monochromatic one among these five corners has
     (1/5) sum q <= 7/15 (exhaustive over the 2^10 colourings; the maximum 7/15 is attained);
 (2) pooled law: for random dilation weights c_d, random symmetric laws g_d on T_{n-2d} and a random
     colouring of T_n,  sum_d c_d E_{u~g_d} (1/5)[sum_r q(C_{d,u+de_r}) + q(C_{2d,u})] = sum_k sum_v P_k(v) q(C_{k,v})
     with P_k(v) = (c_k/5) sum_r 1[v_r >= k] g_k(v - k e_r) + (c_{k/2}/5) g_{k/2}(v), of mass p_k = (4c_k + c_{k/2})/5;
 (3) chains: sum_{u in T_{n-k}} h(u) [c(u+ke_0) = c(u+ke_1)] = sum_{u2,u3} sum_i h(i, m-k-i, u2, u3) [x_i = x_{i+k}],
     x_i = c(i, m-i, u2, u3), m = n - u2 - u3, for a random product target h.
Letters are 0..3 and points of T_n are 4-tuples with sum n."""
import itertools, random
from fractions import Fraction as Fr
random.seed(11)
L4 = range(4)
def simplex(M): return [u for u in itertools.product(range(M + 1), repeat=4) if sum(u) == M]
def add(u, r, k):
    v = list(u); v[r] += k; return tuple(v)
def e(r): return add((0, 0, 0, 0), r, 1)
def corner(u, k): return [add(u, s, k) for s in L4]
def q(c, pts):
    col = [c[p] for p in pts]
    return Fr(sum(col[a] == col[b] for a in L4 for b in L4 if a < b), 6)

# (1) the ten points of T_2 and the five corners
pts = sorted(set(add(e(r), s, 1) for r in L4 for s in L4))
five = [corner(e(r), 1) for r in L4] + [corner((0, 0, 0, 0), 2)]
assert len(pts) == 10 and all(sum(p in C for C in five) == 2 for p in pts)
best = Fr(0); admissible = 0
for bits in range(1 << 10):
    c = {p: (bits >> i) & 1 for i, p in enumerate(pts)}
    if any(len(set(c[p] for p in C)) == 1 for C in five): continue
    admissible += 1
    best = max(best, sum(q(c, C) for C in five) / 5)
assert best == Fr(7, 15), best
print("five corners: every point in exactly 2 corners; %d admissible colourings, max (1/5) sum q = %s" % (admissible, best))

# (2) pooled law and (3) chains, on T_n
for n, D in ((8, 4), (9, 3)):
    cbar = {v: random.randint(0, 1) for v in simplex(n)}
    w = [Fr(random.randint(1, 9)) for _ in range(D)]
    cd = [x / sum(w) for x in w]
    g = {}
    for d in range(1, D + 1):
        orb = {}
        for u in simplex(n - 2 * d):
            orb.setdefault(tuple(sorted(u)), Fr(random.randint(1, 9)))
        gd = {u: orb[tuple(sorted(u))] for u in simplex(n - 2 * d)}
        Zg = sum(gd.values()); g[d] = {u: x / Zg for u, x in gd.items()}
    lhs = Fr(0)
    for d in range(1, D + 1):
        for u, gu in g[d].items():
            lhs += cd[d - 1] * gu * (sum(q(cbar, corner(add(u, r, d), d)) for r in L4) + q(cbar, corner(u, 2 * d))) / 5
    rhs = Fr(0)
    for k in range(1, 2 * D + 1):
        mass = Fr(0)
        for v in simplex(n - k):
            P = Fr(0)
            if k <= D:
                P += cd[k - 1] / 5 * sum(g[k][add(v, r, -k)] for r in L4 if v[r] >= k)
            if k % 2 == 0:
                P += cd[k // 2 - 1] / 5 * g[k // 2][v]
            mass += P
            rhs += P * q(cbar, corner(v, k))
        pk = (4 * (cd[k - 1] if k <= D else 0) + (cd[k // 2 - 1] if k % 2 == 0 else 0)) / 5
        assert mass == pk, (k, mass, pk)
    assert lhs == rhs, (lhs, rhs)
    print("n=%d D=%d: pooled-law identity holds exactly (%s), masses p_k correct" % (n, D, lhs))
    f = [Fr(random.randint(1, 9)) for _ in range(n + 1)]
    for k in range(1, n + 1):
        h = {u: f[u[0]] * f[u[1]] * f[u[2]] * f[u[3]] for u in simplex(n - k)}
        Zh = sum(h.values()); h = {u: x / Zh for u, x in h.items()}
        a = sum(hu * (cbar[add(u, 0, k)] == cbar[add(u, 1, k)]) for u, hu in h.items())
        b = Fr(0)
        for u2 in range(n - k + 1):
            for u3 in range(n - k + 1 - u2):
                m = n - u2 - u3
                x = [cbar[(i, m - i, u2, u3)] for i in range(m + 1)]
                b += sum(h[(i, m - k - i, u2, u3)] * (x[i] == x[i + k]) for i in range(m - k + 1))
        assert a == b, (k, a, b)
    print("n=%d: chain decomposition holds exactly for k = 1..%d" % (n, n))
print("ALL SYMMETRIC IDENTITIES VERIFIED")
