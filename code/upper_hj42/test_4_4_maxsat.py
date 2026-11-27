#!/usr/bin/env python3
"""
test_4_4_maxsat.py -- Use exact MaxSAT (RC2) on [4]^4 (256 vars, 369 lines) to test:
1. When the diagonal (x,x,x,x) is ODD and NO line is monochromatic, what is the EXACT
   MINIMUM number of even lines among:
     (a) ALL 368 non-diagonal lines?
     (b) ONLY the 16 len-3 lines (requiring len-1, len-2 all odd)?
     (c) ONLY the 96 len-2 lines (requiring len-1, len-3 all odd)?
     (d) ONLY the 256 len-1 lines (requiring len-2, len-3 all odd)?
     (e) ONLY the 14 non-diagonal lines of a SINGLE Lavrov 15-line config?
     (f) Weighted sum over ALL 369 lines with weights (w1, w2, w3, w4) by length!
     (g) Weighted sum over DISTINCT-constant lines (union of 24 Lavrov configs)!
"""
import itertools
import time
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2
from pysat.solvers import Solver

pts = list(itertools.product(range(4), repeat=4))
pt_id = {p: i for i, p in enumerate(pts)}
lines = []
for tpl in itertools.product((0, 1, 2, 3, -1), repeat=4):
    if -1 not in tpl:
        continue
    lpts = tuple(pt_id[tuple(x if c == -1 else c for c in tpl)] for x in range(4))
    length = tpl.count(-1)
    consts = [c for c in tpl if c != -1]
    distinct_consts = (len(set(consts)) == len(consts))
    lines.append((tpl, lpts, length, distinct_consts))

# Auxiliary variable e_j (var = 257 + j) = 1 iff line j is EVEN (2+2, since monochromatic is forbidden).
# Since no line is monochromatic, line j is ODD iff NOT any of the 6 balanced (2+2) patterns!
# So: (balanced pattern -> e_j) means: clause [balanced_negation, +e_j]!
# Wait: if we MINIMIZE sum w_j * e_j, we only need (balanced -> e_j): if line is 2+2, e_j MUST be 1;
# if line is odd, e_j can be 0 (and minimization will set e_j = 0)!
def solve_min_even(name, weight_fn, force_diag_odd=True, force_other_odd=False):
    t0 = time.perf_counter()
    wcnf = WCNF()
    # Hard: no monochromatic line on ANY of the 369 lines
    for j, (tpl, (a, b, c, d), length, dc) in enumerate(lines):
        va, vb, vc, vd = a + 1, b + 1, c + 1, d + 1
        wcnf.append([va, vb, vc, vd])
        wcnf.append([-va, -vb, -vc, -vd])
        ej = 257 + j
        w = weight_fn(tpl, length, dc)
        if length == 4 and force_diag_odd:
            # Force diagonal ODD
            for negs in itertools.combinations((va, vb, vc, vd), 2):
                pos = [v for v in (va, vb, vc, vd) if v not in negs]
                wcnf.append(pos + [-v for v in negs])
        elif w > 0:
            # Soft penalty w if line is balanced (2+2)
            for negs in itertools.combinations((va, vb, vc, vd), 2):
                pos = [v for v in (va, vb, vc, vd) if v not in negs]
                wcnf.append(pos + [-v for v in negs] + [ej])
            wcnf.append([-ej], weight=w)
        elif force_other_odd:
            for negs in itertools.combinations((va, vb, vc, vd), 2):
                pos = [v for v in (va, vb, vc, vd) if v not in negs]
                wcnf.append(pos + [-v for v in negs])
    with RC2(wcnf, solver="cadical195") as rc2:
        model = rc2.compute()
        dt = time.perf_counter() - t0
        if model is None:
            print(f"{name:52s}: UNSAT [{dt:.2f}s]", flush=True)
            return None
        cost = rc2.cost
        # Verify by direct count on model!
        col = [1 if model[i] > 0 else 0 for i in range(256)]
        ev_by_len = {1: 0, 2: 0, 3: 0, 4: 0}
        ev_dc_by_len = {1: 0, 2: 0, 3: 0, 4: 0}
        mono = 0
        for tpl, (a, b, c, d), length, dc in lines:
            s = col[a] + col[b] + col[c] + col[d]
            if s in (0, 4):
                mono += 1
            if s == 2:
                ev_by_len[length] += 1
                if dc:
                    ev_dc_by_len[length] += 1
        assert mono == 0
        print(f"{name:52s}: min_cost={cost:5d} ev_all={ev_by_len} ev_dc={ev_dc_by_len} [{dt:.2f}s]", flush=True)
        return cost, ev_by_len, ev_dc_by_len

# 1. If diagonal is ODD, min total even lines among ALL 368 non-diagonal lines!
solve_min_even("Diag ODD: min total even (all 368)", lambda t, l, dc: 1 if l < 4 else 0, force_diag_odd=True)
# 2. If diagonal is ODD, min even among distinct-const lines (Lavrov union: 96 len1, 72 len2, 16 len3)
#    normalized by class size so weights match 4:6:4 (Wait: in Lavrov 15-line config, len1=4/15 of 96, len2=6/15 of 72, len3=4/15 of 16 -> per-line weight = 1/24 for len1, 2/24 for len2, 6/24 for len3!)
solve_min_even("Diag ODD: Lavrov-avg weights (1,2,6) on dc lines",
               lambda t, l, dc: (1 if l == 1 else (2 if l == 2 else (6 if l == 3 else 0))) if dc else 0,
               force_diag_odd=True)
# 3. Same with ALL 369 lines, normalized per length:
#    Wait: len1 has 256 lines, len2 has 96, len3 has 16, len4 has 1.
#    If total weight per length is (W1, W2, W3, W4), per-line weight is (W1/256, W2/96, W3/16, W4/1).
#    Choose integer per-line weights: len1=3 (tot 768), len2=8 (tot 768), len3=48 (tot 768), len4=768!
#    Wait: with equal class totals (W1=W2=W3=W4=768), total weight = 3072! If min_cost > 3072/15 = 204.8 -> BEATS LAVROV!!
solve_min_even("ALL lines equal-class (W1=W2=W3=W4=768, tot=3072)",
               lambda t, l, dc: {1: 3, 2: 8, 3: 48, 4: 768}[l],
               force_diag_odd=False)
# 4. Also test Lavrov-like ratio W = (4, 6, 4, 1) * 768? Wait: W4=768 -> W1=3072 (12/line), W2=4608 (48/line), W3=3072 (192/line), W4=768 -> tot=11520, Lavrov=768!
solve_min_even("ALL lines Lavrov-class (W=4:6:4:1, tot=11520)",
               lambda t, l, dc: {1: 12, 2: 48, 3: 192, 4: 768}[l],
               force_diag_odd=False)
# 5. What about HEAVIER weight on len-4 & len-3? Say W = (1, 1, 1, 1) on dc lines:
#    dc counts: len1=96, len2=72, len3=16, len4=1. LCM(96,72,16)=288!
#    Per-line weights: len1=3 (288), len2=4 (288), len3=18 (288), len4=288 -> tot=1152!
solve_min_even("DC lines equal-class (W=1:1:1:1, tot=1152)",
               lambda t, l, dc: ({1: 3, 2: 4, 3: 18, 4: 288}[l] if dc else 0),
               force_diag_odd=False)
# 6. What if we ONLY penalize len-3 when diag is odd (and forbid len-1, len-2 even)?
solve_min_even("Diag ODD + len1,2 ODD: min even len-3 (of 16)",
               lambda t, l, dc: 1 if l == 3 else 0,
               force_diag_odd=True, force_other_odd=True)
# 7. What if we ONLY penalize len-2 when diag is odd (and forbid len-1, len-3 even)?
solve_min_even("Diag ODD + len1,3 ODD: min even len-2 (of 96)",
               lambda t, l, dc: 1 if l == 2 else 0,
               force_diag_odd=True, force_other_odd=True)
# 8. What if we ONLY penalize len-1 when diag is odd (and forbid len-2, len-3 even)?
solve_min_even("Diag ODD + len2,3 ODD: min even len-1 (of 256)",
               lambda t, l, dc: 1 if l == 1 else 0,
               force_diag_odd=True, force_other_odd=True)
