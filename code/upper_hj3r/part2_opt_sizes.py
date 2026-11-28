"""Explicit upper bounds for HJ(3,r) from the level-counting argument (exact integer arithmetic).

Blocks 1..r of sizes n_1 (top) ... n_r (bottom).  With R = n+1 split positions per block:
  bottom level : E_1 = C(n_r+1,2) * r*(r-1),  s_1 = min #monochromatic pairs among n_r+1 points in r colours
  level k -> k+1 (next block up, R rows):  s_{k+1} = min sum C(a_i,2) over E_k parts with sum a_i = s_k*R,
                                           E_{k+1} = C(R,2) * E_k * (r-k-1)
  top block: a monochromatic line is forced as soon as (n_1+1)*s_{r-1} > E_{r-1}.
So HJ(3,r) <= n_1 + ... + n_r with n_1 = floor(E_{r-1}/s_{r-1}).
Usage: python3 part2_opt_sizes.py          (evaluates the configurations in NEW)
       python3 part2_opt_sizes.py search   (coordinate descent from CERTIFIED)
NEW is an earlier snapshot of the optimisation: for r = 5 it gives 3,240,153,710,277,830,409, slightly
above the archived record 3,240,153,710,264,187,520 in certificates/hj3r_upper/frame_upper_bounds.json,
and for r = 4 a different partition with the same total 21,985,372.  To evaluate a given configuration
use code/upper_hj3r/bound.py r n_2 ... n_r."""
import sys
from math import comb, log10
def bp(total, parts):
    q, rem = divmod(total, parts)
    return rem * comb(q + 1, 2) + (parts - rem) * comb(q, 2)
def top_block(r, inner):
    """inner = [n_2, ..., n_r]; returns (n_1, trace) or (None, trace) if the counting gives nothing."""
    nb = inner[-1]; E = comb(nb + 1, 2) * r * (r - 1); s = bp(nb + 1, r)
    trace = [("level 1 (block %d, n=%d)" % (r, nb), E, s)]
    k = 1
    for idx, n in zip(range(r - 1, 1, -1), reversed(inner[:-1])):
        R = n + 1; s, E = bp(s * R, E), comb(R, 2) * E * (r - k - 1); k += 1
        trace.append(("level %d (block %d, n=%d)" % (k, idx, n), E, s))
        if s == 0: return None, trace
    if s == 0: return None, trace
    return E // s, trace

CERTIFIED = {3: [85, 40], 4: [316101, 45296, 15570], 5: [3000000000000, 30000000, 16000, 800]}
NEW = {4: [316101, 45296, 16185], 5: [76421789382610, 440900385313, 35819480450, 10182231423]}
def N(r, inner):
    n1, _ = top_block(r, inner)
    return None if n1 is None else n1 + sum(inner)
def descend(r, x):
    best = N(r, x)
    for st in [0.5,0.2,0.1,0.05,0.02,0.01,0.005,0.002,0.001,0.0005,0.0002,0.0001]:
        improved = True
        while improved:
            improved = False
            for i in range(len(x)):
                for sgn in (1, -1):
                    y = x[:]; y[i] += sgn*max(1, int(x[i]*st))
                    if y[i] < 1: continue
                    v = N(r, y)
                    if v is not None and v < best: best, x, improved = v, y, True
    return best, x
if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "search":
        for r in (4, 5):
            print(r, *descend(r, CERTIFIED[r][:]), flush=True)
    for r, inner in NEW.items():
        n1, trace = top_block(r, inner)
        for name, E, s in trace: print(f"  r={r} {name}: E = {E}, s = {s}")
        print(f"HJ(3,{r}) <= {n1 + sum(inner)}  (n_1..n_{r} = {[n1] + inner})")
