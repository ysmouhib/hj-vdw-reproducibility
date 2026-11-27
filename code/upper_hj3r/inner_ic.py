"""Inner condition for the HJ(3,r) argument with three blocks (top block 1, inner blocks 2,3).
For a colouring g of W2 x W3 (block words of blocks 2,3; split words s_p and middle words t_pq) a frame pair
(pi2=(p2<q2), pi3=(p3<q3)) is VALID if g is constant on {s_q2, s_p2} x {s_q3, s_p3} and g(s_q2, t3) = g(s_p2, t3),
t3 = t_{p3 q3}.  We look for line-free g (no monochromatic line of the 2-block product family) with few valid pairs.
Usage: inner_ic.py r n2 n3 [maxsat]"""
import sys, itertools, time
from pysat.solvers import Solver
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2
r, n2, n3 = map(int, sys.argv[1:4]); do_max = len(sys.argv) > 4
def words(n): return [('s', p) for p in range(n + 1)] + [('t', p, q) for p in range(n + 1) for q in range(p + 1, n + 1)]
def frames(n): return [(p, q) for p in range(n + 1) for q in range(p + 1, n + 1)]
W2, W3 = words(n2), words(n3); F2, F3 = frames(n2), frames(n3)
id2 = {w: i for i, w in enumerate(W2)}; id3 = {w: i for i, w in enumerate(W3)}
def mid(idx, fr, c):
    p, q = fr
    return idx[('s', q)] if c == 1 else idx[('s', p)] if c == 2 else idx[('t', p, q)]
N3 = len(W3); cell = lambda a, b: a * N3 + b; V = len(W2) * N3
top = [0]
def new():
    top[0] += 1; return top[0]
X = [[new() for c in range(r)] for _ in range(V)]
hard = []
for w in range(V):
    hard.append(X[w][:])
    for c in range(r):
        for d in range(c + 1, r): hard.append([-X[w][c], -X[w][d]])
# line-freeness of the inner product family
nl = 0
for fr2 in F2:        # block 2 active, block 3 fixed
    for b in range(N3):
        pts = [cell(mid(id2, fr2, c), b) for c in (1, 2, 3)]; nl += 1
        for col in range(r): hard.append([-X[p][col] for p in pts])
for fr3 in F3:        # block 3 active, block 2 fixed
    for a in range(len(W2)):
        pts = [cell(a, mid(id3, fr3, c)) for c in (1, 2, 3)]; nl += 1
        for col in range(r): hard.append([-X[p][col] for p in pts])
for fr2 in F2:
    for fr3 in F3:    # both active
        pts = [cell(mid(id2, fr2, c), mid(id3, fr3, c)) for c in (1, 2, 3)]; nl += 1
        for col in range(r): hard.append([-X[p][col] for p in pts])
eqv = {}
def eq(u, v):   # variable forced TRUE whenever g(u) == g(v)
    key = (min(u, v), max(u, v))
    if key not in eqv:
        e = new(); eqv[key] = e
        for c in range(r): hard.append([-X[u][c], -X[v][c], e])
    return eqv[key]
valid = []
for (p2, q2) in F2:
    for (p3, q3) in F3:
        u2, l2 = id2[('s', q2)], id2[('s', p2)]; u3, l3, t3 = id3[('s', q3)], id3[('s', p3)], id3[('t', p3, q3)]
        es = [eq(cell(u2, u3), cell(u2, l3)), eq(cell(l2, u3), cell(l2, l3)), eq(cell(u2, u3), cell(l2, u3)), eq(cell(u2, t3), cell(l2, t3))]
        v = new(); valid.append(v); hard.append([-e for e in es] + [v])
nF = len(valid)
t0 = time.time()
if not do_max:
    S = Solver(name="cadical195", bootstrap_with=hard + [[-v] for v in valid]); res = S.solve()
    print(f"r={r} (n2,n3)=({n2},{n3}): {V} cells, {nl} inner lines, {nF} frame pairs: "
          f"{'a line-free g with NO valid pair exists' if res else 'every line-free g has a valid pair'} ({time.time()-t0:.1f}s)", flush=True)
else:
    w = WCNF()
    for c in hard: w.append(c)
    for v in valid: w.append([-v], weight=1)
    with RC2(w, solver="g4") as rc2:
        m = rc2.compute(); cost = rc2.cost
    print(f"r={r} (n2,n3)=({n2},{n3}): {nF} frame pairs, min #valid over line-free g = {cost} ({time.time()-t0:.1f}s)", flush=True)
