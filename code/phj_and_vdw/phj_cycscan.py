"""Cyclic colourings for polynomial lines, all weight sets of size k up to the affine group of Z_P.
Prime P, r colours, power d, shape size k = q+1.  For each class of S: local search (c/cycsa2) to find a
colouring; if none, Glucose with a conflict budget to refute.  A colouring for S certifies PHJ(q,d;r) >= P.
Usage: cycscan2.py r d k Pmin Pmax [flips] [conf_budget] [onlyP_mod]"""
import sys, subprocess, itertools
from pysat.solvers import Solver
r, d, k, Pmin, Pmax = map(int, sys.argv[1:6])
flips = int(sys.argv[6]) if len(sys.argv) > 6 else 300000; budget = int(sys.argv[7]) if len(sys.argv) > 7 else 100000
def isprime(n): return n > 1 and all(n % p for p in range(2, int(n ** 0.5) + 1))
def canon(S, P):
    best = None
    for p0, p1 in itertools.permutations(S, 2):
        inv = pow((p1 - p0) % P, P - 2, P)
        img = tuple(sorted(((t - p0) * inv) % P for t in S if t not in (p0, p1)))
        if best is None or img < best: best = img
    return best
overall = None
for P in range(Pmin, Pmax + 1):
    if not isprime(P) or P <= k: continue
    M = sorted({pow(m, d, P) for m in range(1, P)})
    classes = sorted({canon((0, 1) + rest, P) for rest in itertools.combinations(range(2, P), k - 2)})
    sat, uns, unk = [], 0, []
    for rest in classes:
        S = (0, 1) + rest
        out = subprocess.run(["c/cycsa2", str(P), str(r), str(d), "7", str(flips)] + list(map(str, S)), capture_output=True, text=True).stdout
        if out.startswith("SAT"): sat.append((S, out.split("=")[1].strip())); continue
        v = lambda i, c: i * r + c + 1
        cls = [[v(i, c) for c in range(r)] for i in range(P)]
        for s in M:
            for b in range(P):
                pts = sorted({(b + s * w) % P for w in S})
                for c in range(r): cls.append([-v(i, c) for i in pts])
        cls.append([v(0, 0)])
        with Solver(name="glucose4", bootstrap_with=cls) as sol:
            sol.conf_budget(budget); res = sol.solve_limited()
            if res is False: uns += 1
            elif res is True:
                mm = set(y for y in sol.get_model() if y > 0)
                f = "".join(str(min(c for c in range(r) if v(i, c) in mm)) for i in range(P)); sat.append((S, f))
            else: unk.append(S)
    for S, f in sat:  # independent re-check of every colouring reported
        F = list(map(int, f)); assert all(len({F[(b + s * w) % P] for w in S}) > 1 for s in M for b in range(P))
    if sat: overall = P
    print(f"P={P} |M|={len(M)} classes={len(classes)}: SAT={len(sat)} UNSAT={uns} UNKNOWN={len(unk)}"
          + (f"  e.g. S={sat[0][0]} f={sat[0][1]}" if sat else "") + (f"  unknown={unk[:4]}" if unk else ""), flush=True)
print("largest prime with a colouring:", overall)
