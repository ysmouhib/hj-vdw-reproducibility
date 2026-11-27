"""+1 step: with N = P the only polynomial line with |gamma| = P is {empty, [P]^2x{1}, [P]^2x{2}}, all mapped to
residue 0.  Recolour the empty set with c* != f(0).  Lines through the empty set are {empty, g^2x{1}, g^2x{2}},
with weight residues 0, w1*s, w2*s (s = m^2 mod P), so we need: no s in QR* with f(w1 s) = f(w2 s) = c*.
Search f (cyclic condition for S = {0,w1,w2}) together with that extra condition, for each choice of base element.
Usage: plus1.py P r w1 w2"""
import sys
from pysat.solvers import Solver
P, r, w1, w2 = map(int, sys.argv[1:5]); d = int(sys.argv[5]) if len(sys.argv) > 5 else 2; S = (0, w1, w2)
QR = sorted({pow(m, d, P) for m in range(1, P)})  # d-th powers (name kept)
v = lambda i, c: i * r + c + 1
cls = [[v(i, c) for c in range(r)] for i in range(P)]
for s in QR:
    for b in range(P):
        pts = sorted({(b + s * w) % P for w in S})
        for c in range(r): cls.append([-v(i, c) for i in pts])
cls.append([v(0, 0)])
cstar = 1                                   # WLOG (colours other than f(0)=0 are interchangeable)
for s in QR: cls.append([-v(w1 * s % P, cstar), -v(w2 * s % P, cstar)])
with Solver(name="cadical195", bootstrap_with=cls) as sol:
    if sol.solve():
        mm = set(y for y in sol.get_model() if y > 0); f = [min(c for c in range(r) if v(i, c) in mm) for i in range(P)]
        assert all(len({f[(b + s * w) % P] for w in S}) > 1 for s in QR for b in range(P))
        assert f[0] != cstar and not any(f[w1 * s % P] == f[w2 * s % P] == cstar for s in QR)
        print(f"P={P} S={S}: SAT  f={''.join(map(str, f))}  (colour of the empty set: {cstar})")
    else: print(f"P={P} S={S}: UNSAT")
