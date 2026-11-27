"""Top-level contradiction relation for the three-block argument.
Embedded [3]^3 via frames (pi1=(x1,x2), pi2, pi3): layer a1=1 is the pattern of g_{x2} (upper), layer a1=2 that of
g_{x1} (lower), layer a1=3 (tau_1) is free.  A pattern is a 3-colouring L of [3]^2 (rows a2, columns a3) that is
line-free on [3]^2.  (L1 lower, L2 upper) is contradictory if no colouring of layer 3 makes [3]^3 line-free."""
import itertools
cells2 = [(a, b) for a in (1, 2, 3) for b in (1, 2, 3)]
def lines(dim):
    L = []
    for act in itertools.product([0, 1], repeat=dim):
        if not any(act): continue
        frees = [i for i in range(dim) if not act[i]]
        for fix in itertools.product((1, 2, 3), repeat=len(frees)):
            pts = []
            for c in (1, 2, 3):
                w = [0] * dim; it = iter(fix)
                for i in range(dim): w[i] = c if act[i] else next(it)
                pts.append(tuple(w))
            L.append(pts)
    return L
L2 = lines(2); L3 = lines(3)
def linefree2(P): return all(len({P[p] for p in l}) > 1 for l in L2)
pats = [dict(zip(cells2, cols)) for cols in itertools.product(range(3), repeat=9)]
pats = [P for P in pats if linefree2(P)]
print("line-free patterns of [3]^2:", len(pats))
def valid(P):   # constant on {1,2}^2, equal on (1,3),(2,3)
    c = P[(1, 1)]
    return all(P[(a, b)] == c for a in (1, 2) for b in (1, 2)) and P[(1, 3)] == P[(2, 3)]
V = [P for P in pats if valid(P)]
print("valid patterns:", len(V))
def contradictory(Llow, Lup):
    # layer index: a1=1 -> Lup, a1=2 -> Llow, a1=3 -> free H
    for H in itertools.product(range(3), repeat=9):
        Hd = dict(zip(cells2, H))
        col = lambda w: Lup[(w[1], w[2])] if w[0] == 1 else Llow[(w[1], w[2])] if w[0] == 2 else Hd[(w[1], w[2])]
        if all(len({col(p) for p in l}) > 1 for l in L3): return False
    return True
key = lambda P: (P[(1, 1)], P[(1, 3)])
classes = {}
for P in V: classes.setdefault(key(P), []).append(P)
print("valid classes (c11,c13):", {k: len(v) for k, v in classes.items()})
# relation between classes: is EVERY pair (lower in class A, upper in class B) contradictory?
import sys
ks = sorted(classes)
for A in ks:
    row = []
    for B in ks:
        allc = all(contradictory(P, Q) for P in classes[A] for Q in classes[B])
        anyc = any(contradictory(P, Q) for P in classes[A] for Q in classes[B])
        row.append('X' if allc else ('x' if anyc else '.'))
    print(A, ' '.join(row), flush=True)
