"""Which pairs of inner patterns, placed in top rows x1<x2, are contradictory inside the 27-point subspace?
Coordinates (a1,a2,a3): a1: 1=sigma(x2), 2=sigma(x1), 3=tau(x1,x2); a2: 1=sigma(y2),2=sigma(y1),3=tau(eta); a3: 1=sigma(q),2=sigma(p),3=tau(pi).
Inner point names: G1p=(2,2) G1q=(2,1) G2p=(1,2) G2q=(1,1) t1=(2,3) t2=(1,3) u_p=(3,2) u_q=(3,1) v=(3,3)."""
import itertools
from pysat.solvers import Glucose4
pts = list(itertools.product((1,2,3), repeat=3))
idx = {p:i for i,p in enumerate(pts)}
def var(p, c): return 3*idx[p] + c + 1
lines = []
for tmpl in itertools.product((0,1,2,3), repeat=3):
    if 0 not in tmpl: continue
    lines.append([tuple(a if s == 0 else s for s in tmpl) for a in (1,2,3)])
base = []
for p in pts:
    base.append([var(p,c) for c in range(3)])
    for c in range(3):
        for d in range(c+1,3): base.append([-var(p,c), -var(p,d)])
for L in lines:
    for c in range(3): base.append([-var(q,c) for q in L])
NAME = {'G1p':(2,2),'G1q':(2,1),'G2p':(1,2),'G2q':(1,1),'t1':(2,3),'t2':(1,3),'up':(3,2),'uq':(3,1),'v':(3,3)}
def sat(assign):
    with Glucose4(bootstrap_with=base) as s:
        return s.solve(assumptions=[var(p,c) for p,c in assign])
def pat(row, d):   # row: 1 (x2) or 2 (x1); d: name -> colour
    return [((row,)+NAME[k], c) for k,c in d.items()]
c, cp = 0, 1
W  = {'G1p':c,'G2q':c,'t1':cp,'t2':cp}
F1 = {'G1p':c,'G2p':c,'G2q':c,'t1':cp,'t2':cp}
F2 = {'G1p':c,'G1q':c,'G2q':c,'t1':cp,'t2':cp}
S  = {'G1p':c,'G1q':c,'G2p':c,'G2q':c,'t1':cp,'t2':cp}
D  = {'G1p':c,'G2q':c}
H1 = {'G1p':c,'t1':cp}            # left half (level 1) in row y1
H2 = {'G2q':c,'t2':cp}
pats = {'W':W,'F1':F1,'F2':F2,'S':S}
for (n1,P1),(n2,P2) in itertools.product(pats.items(), repeat=2):
    print(f"x1:{n1:3s} x2:{n2:3s} ->", "SAT" if sat(pat(2,P1)+pat(1,P2)) else "CONTRADICTION")
