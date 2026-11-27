#!/usr/bin/env python3
"""Independent checker for certificates.json (standard library only).  Run:  python3 verify_phj.py

Cyclic certificate (P prime, r, d, S = {0, w1, w2}, f: Z_P -> [r], optional colour e of the empty set).
  Colour a subset a of [N]^d x {1,2} by f(l(a) mod P), l(a) = w1|a cap ([N]^d x {1})| + w2|a cap ([N]^d x {2})|.
  A polynomial line with |g| = m has weights l(a) + m^d * {0, w1, w2}.  For N = P-1, m^d mod P runs through the
  group H_d of nonzero d-th powers, so it suffices that no b + s*S (b in Z_P, s in H_d) is monochromatic:
  then PHJ(2,d;r) >= P.  For N = P the only new line is {empty, [P]^d x {1}, [P]^d x {2}} (g = [P] forces a = empty);
  recolouring the empty set by e != f(0) fixes it, provided no s in H_d has f(w1 s) = f(w2 s) = e (these are the
  lines through the empty set).  Then PHJ(2,d;r) >= P+1.
Interval certificate (S with min 0 and q = |S|-1 <= 2, d, r, colouring g of L consecutive integers with no
  monochromatic x + m^d * S).  Weights: base = middle element of S (q = 2) or 0 (q = 1); l(a) then takes
  D*N^d + 1 consecutive values (D = max S), so PHJ(q,d;r) >= N+1 whenever D*N^d + 1 <= L.
Also: brute-force checks of both liftings on the real PHJ space for N = 3, and the exact value PHJ(1,2;2) = 3."""
import json, itertools, os
C = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificates.json")))
def isprime(n): return n > 1 and all(n % p for p in range(2, int(n ** 0.5) + 1))
ok_all = True
print("Cyclic certificates")
for c in C["cyclic"]:
    P, r, d, S, f, e = c["P"], c["r"], c["d"], c["S"], list(map(int, c["f"])), c["empty"]
    assert isprime(P) and len(f) == P and S[0] == 0 and len(set(x % P for x in S)) == len(S) and max(f) < r
    H = {pow(m, d, P) for m in range(1, P)}; assert 0 not in H
    ok = all(len({f[(b + s * w) % P] for w in S}) > 1 for s in H for b in range(P))
    bound = P
    if e is not None:
        ok = ok and e != f[0] and 0 <= e < r and not any(all(f[(s * w) % P] == e for w in S[1:]) for s in H)
        bound = P + 1
    ok_all &= ok
    print(f"  P={P} r={r} d={d} S={S} |H_d|={len(H)} empty->{e}:  {'OK' if ok else 'FAILED'}  => bound {bound}   [{c['claim']}]")
print("Interval certificates")
for c in C["interval"]:
    S, d, r, g = c["S"], c["d"], c["r"], list(map(int, c["g"])); L, D = len(g), max(S)
    assert S[0] == 0 and len(S) in (2, 3) and max(g) < r
    ok, m = True, 1
    while D * m ** d <= L - 1:
        ok &= all(len({g[x + s * m ** d] for s in S}) > 1 for x in range(L - D * m ** d)); m += 1
    N = 0
    while D * (N + 1) ** d + 1 <= L: N += 1
    ok_all &= ok
    print(f"  S={S} d={d} r={r} L={L}:  {'OK' if ok else 'FAILED'}  => PHJ({len(S)-1},{d};{r}) >= {N+1}   [{c['claim']}]")
# ---- brute force on the real space [N]^2 x {1,2}, N = 3 -------------------------------------------------
def lines(N, q=2, d=2):
    cells = list(itertools.product(*([range(N)] * d), range(1, q + 1))); idx = {x: k for k, x in enumerate(cells)}
    layer = [sum(1 << idx[x] for x in cells if x[-1] == i) for i in range(1, q + 1)]
    for size in range(1, N + 1):
        for g in itertools.combinations(range(N), size):
            G = [sum(1 << idx[x + (i,)] for x in itertools.product(*([g] * d))) for i in range(1, q + 1)]
            U = 0
            for x in G: U |= x
            free = [k for k in range(len(cells)) if not (U >> k) & 1]
            for bits in range(1 << len(free)):
                a = sum(1 << free[t] for t in range(len(free)) if (bits >> t) & 1)
                yield [a] + [a | x for x in G], layer
def count_mono(N, colour):
    bad = 0
    for pts, layer in lines(N):
        cols = {colour(p, layer) for p in pts}; bad += (len(cols) == 1)
    return bad
pc = lambda x: bin(x).count("1")
print("Brute force on subsets of [3]^2 x {1,2} (199,681 lines each)")
f7 = [0, 2, 1, 1, 0, 1, 0]   # cyclic colouring mod 7 for S = {0,1,4}, d = 2, three colours
t1 = count_mono(3, lambda a, L: f7[(pc(a & L[0]) + 4 * pc(a & L[1])) % 7])
f3 = [0, 0, 1]               # mod 3, S = {0,1,2}: N = 3 = P has exactly one bad line; recolouring the empty set fixes it
t2 = count_mono(3, lambda a, L: f3[(pc(a & L[0]) + 2 * pc(a & L[1])) % 3])
t3 = count_mono(3, lambda a, L: 1 if a == 0 else f3[(pc(a & L[0]) + 2 * pc(a & L[1])) % 3])
g = list(map(int, C["interval"][0]["g"]))  # interval lift, weights (-1, 3) (base = middle of {0,1,4}), N = 3
t4 = count_mono(3, lambda a, L: g[-pc(a & L[0]) + 3 * pc(a & L[1]) + 9])
t5 = count_mono(3, lambda a, L: [0, 2, 1, 1, 0, 1, 1][(pc(a & L[0]) + 4 * pc(a & L[1])) % 7])  # corrupted control
res = [("cyclic mod 7", t1, 0), ("mod 3 without +1 step", t2, 1), ("mod 3 with +1 step", t3, 0), ("interval lift", t4, 0)]
for name, got, want in res:
    ok_all &= (got == want); print(f"  {name}: {got} monochromatic lines (expected {want})")
ok_all &= (t5 > 0); print(f"  corrupted control: {t5} monochromatic lines (expected > 0)")
# ---- PHJ(1,2;2) = 3 ---------------------------------------------------------------------------------------
def is_line(A, B, N):           # {A, B} is a line {a, a u g^2} with a cap g^2 = empty
    a, b = (A, B) if len(A) < len(B) else (B, A)
    if not a <= b: return False
    diff = b - a; g = {i for (i, j) in diff} | {j for (i, j) in diff}
    return len(g) > 0 and diff == {(i, j) for i in g for j in g}
cyc = [{(int(s[0]), int(s[1])) for s in z} for z in C["exact"][0]["upper_odd_cycle"]]
odd = len(cyc) % 2 == 1 and all(is_line(cyc[i], cyc[(i + 1) % len(cyc)], 3) for i in range(len(cyc)))
cells2 = [(i, j) for i in (1, 2) for j in (1, 2)]
col = lambda a: (len(a & {(1, 1), (2, 2)}) % 2) ^ int({(1, 2), (2, 1)} <= a)
sets2 = [set(x for k, x in enumerate(cells2) if (bits >> k) & 1) for bits in range(16)]
lower = all(col(A) != col(B) for A in sets2 for B in sets2 if A != B and is_line(A, B, 2))
ok_all &= odd and lower
print(f"PHJ(1,2;2) = 3: N=2 colouring proper: {lower}; odd cycle of {len(cyc)} lines at N=3: {odd}")
print("ALL CHECKS PASSED" if ok_all else "SOME CHECK FAILED")
