#!/usr/bin/env python3
"""Generate and exactly verify K=60 (D=30) zero-float rational Fejer-Riesz SOS certificate
for symmetric HJ_sym(4, 2) on uniform T_n^(4) (n <= 1,266 exact / 1,297 elementary Cmin)."""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, r"C:\Users\youne\.gemini\antigravity\brain\35135398-fc6d-4130-b5c6-5274cedceb07\scratch")
from gen_lean_step3 import find_sym_lean_uniform_cert


def eval_exact_and_cmin(K: int, D: int, n: int, p_f: list[Fraction], c_f: list[Fraction]):
    t_f = [2 * sum(p_f[j] * p_f[j + k] for j in range(K + 1 - k)) for k in range(1, K + 1)]
    a0_f = sum(x * x for x in p_f)
    dom_diffs = []
    for k in range(1, K + 1):
        pk = (Fraction(4, 5) * c_f[k - 1] if k <= D else Fraction(0)) + (
            Fraction(1, 5) * c_f[k // 2 - 1] if (k % 2 == 0 and k // 2 <= D) else Fraction(0)
        )
        dom_diffs.append(t_f[k - 1] - pk)
        assert t_f[k - 1] >= pk, f"Dominance failed at k={k}"
    assert a0_f < Fraction(1, 15)
    Cn = math.comb(n + 3, 3)
    Cmin = math.comb(n - D + 3, 3)
    sum_R = sum(t_f) - 1
    lhs = Fraction(1, 2) * sum(t_f[k - 1] * Fraction(math.comb(n - k + 3, 3), Cn) for k in range(1, K + 1)) - a0_f / 2
    tv_elem = sum(
        Fraction(4, 5) * c_f[d - 1] * Fraction(math.comb(n - d + 3, 3) - math.comb(n - 2 * d + 3, 3), Cmin)
        for d in range(1, D + 1)
    )
    tv_ex = Fraction(0)
    for d in range(1, D + 1):
        c1, c2 = math.comb(n - d + 3, 3), math.comb(n - 2 * d + 3, 3)
        if 3 * c1 <= 4 * c2:
            tv_ex += Fraction(4, 5) * c_f[d - 1] * math.comb(n - 5 * d + 3, 3) * (Fraction(1, c2) - Fraction(1, c1))
        else:
            tv_ex += Fraction(4, 5) * c_f[d - 1] * (1 - Fraction(c2, c1))
    rhs_elem = Fraction(7, 15) + sum_R / 2 + tv_elem / 6
    rhs_ex = Fraction(7, 15) + sum_R / 2 + tv_ex / 6
    return a0_f, sum_R, lhs, rhs_ex, rhs_elem, min(dom_diffs)


def main():
    res = find_sym_lean_uniform_cert(60, n_est=1200)
    assert res is not None
    K, D = res["K"], res["D"]
    den_p, den_c = res["den_p"], res["den_c"]
    p_nums, c_nums = res["p_nums"], res["c_nums"]
    p_f = [Fraction(x, den_p) for x in p_nums]
    c_f = [Fraction(x, den_c) for x in c_nums]

    n_exact = res["n_exact"]
    n_cmin = res["n_cmin"]
    a0_f, sum_R, lhs_ex, rhs_ex, _, min_dom = eval_exact_and_cmin(K, D, n_exact, p_f, c_f)
    _, _, lhs_cm, _, rhs_cm, _ = eval_exact_and_cmin(K, D, n_cmin, p_f, c_f)
    assert lhs_ex > rhs_ex and lhs_cm > rhs_cm

    out = {
        "K": K,
        "D": D,
        "n_bound": n_exact,
        "elementary_Cmin_bound": n_cmin,
        "den_p": den_p,
        "p_nums": p_nums,
        "den_c": den_c,
        "c_nums": c_nums,
        "a0_rat": f"{a0_f.numerator}/{a0_f.denominator}",
        "a0_float": float(a0_f),
        "gap_1_15_minus_a0": float(Fraction(1, 15) - a0_f),
        "sum_R": float(sum_R),
        "lhs": float(lhs_ex),
        "rhs": float(rhs_ex),
        "margin": float(lhs_ex - rhs_ex),
        "lhs_elementary_Cmin": float(lhs_cm),
        "rhs_elementary_Cmin": float(rhs_cm),
        "margin_elementary_Cmin": float(lhs_cm - rhs_cm),
        "min_dom": float(min_dom),
    }
    p_out = Path(r"c:\Users\youne\Desktop\Research\hj-vdw-reproducibility\certificates\hj42_upper\EXACT_RATIONAL_SOS_HJsym42_K60_n1266.json")
    with open(p_out, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(out, fh, indent=2)
        fh.write("\n")
    print(f"Wrote {p_out.name}: exact_n={n_exact}, elem_Cmin_n={n_cmin}, a0={float(a0_f):.6f}, mgn_ex={out['margin']:.3e}, mgn_cm={out['margin_elementary_Cmin']:.3e}")


if __name__ == "__main__":
    main()
