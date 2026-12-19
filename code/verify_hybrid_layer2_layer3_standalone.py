#!/usr/bin/env python3
"""100% pure-stdlib zero-float auditor for CERT_HYBRID_LAYER2_LAYER3_KAPPA_SYM_42_LE_17.json."""
from __future__ import annotations

from fractions import Fraction
import json
from math import comb
from pathlib import Path
import sys

from verify_zero_sat_f2_cohomology_kappa_sym_17_standalone import (
    verify_all_f2_cycles,
    verify_elementary_parity_lemmas,
)

ROOT = Path(__file__).resolve().parent.parent
CERTS = ROOT / "certificates" / "forcing_grammar"


def audit_hybrid_pure_stdlib(path: Path) -> None:
    top = json.loads(path.read_text(encoding="utf-8"))
    print("=" * 90)
    print(f"=== 100% ZERO-FLOAT PURE-STDLIB AUDIT: {path.name} ===")
    print("=" * 90)
    verify_elementary_parity_lemmas()
    v_cycles = verify_all_f2_cycles(top["f2_cohomology_cycles"])

    gmap = {nm: (m_sp, max_sc, wd, 1, sc) for nm, (m_sp, max_sc, wd, sc) in v_cycles.items()}
    t10_doc = json.loads((CERTS / "PROVED_EXACT_T10_ALL_T2_AMO_UNSAT.json").read_text(encoding="utf-8"))
    assert int(t10_doc["W_num"]) == 297 and int(t10_doc["W_den"]) == 1475
    t10_sc: dict[int, int] = {}
    for d in range(1, 6):
        ns = comb(10 - 2 * d + 3, 3)
        t10_sc[d] = t10_sc.get(d, 0) + 4 * ns
        t10_sc[2 * d] = t10_sc.get(2 * d, 0) + ns
    gmap["T10_allamo"] = (10, 10, 1475, 297, t10_sc)

    for tag, fn in (("T6_k19", "PROVED_EXACT_T6_K19_GADGET_UNSAT.json"), ("T6_k18_g1", "PROVED_EXACT_T6_K18_G1_UNSAT.json")):
        d6 = json.loads((CERTS / fn).read_text(encoding="utf-8"))
        sc6 = {int(k): int(v) for k, v in d6["scale_counts"].items()}
        assert sum(sc6.values()) == int(d6["W_den"])
        gmap[tag] = (6, 5, int(d6["W_den"]), int(d6["W_num"]), sc6)

    for k_str, doc in sorted(top["certificates_by_K"].items(), key=lambda kv: int(kv[0])):
        K = int(doc["K"])
        den_c = int(doc["DEN_C"])
        den_w = int(doc["DEN_W"])
        assert sum(int(ad["c_num"]) for ad in doc["active_dilations"]) == den_c
        pk = [Fraction(0)] * K
        bon = Fraction(0)
        for ad in doc["active_dilations"]:
            m_sp, mreq, wd, wn, sc = gmap[ad["gadget"]]
            d = int(ad["d"])
            cn = int(ad["c_num"])
            assert cn > 0 and d >= 1 and mreq * d <= K and max(sc) * d <= K
            cf = Fraction(cn, den_c)
            bon += cf * Fraction(wn, 3 * wd)
            for s, cnt in sc.items():
                pk[s * d - 1] += cf * Fraction(cnt, wd)

        rk = [Fraction(0)] * K
        a0_odd = Fraction(0)
        for aw in doc["active_windows"]:
            qt = [int(x) for x in aw["q_int"]]
            Lw = len(qt) - 1
            wn_w = int(aw["w_num"])
            par = 1 if (sum(qt) % 2 != 0) else 0
            wf = Fraction(wn_w, den_w)
            a0_odd += wf * Fraction(sum(x * x for x in qt) - par, 2)
            for s in range(1, Lw + 1):
                rs = sum(qt[j] * qt[j + s] for j in range(Lw + 1 - s))
                if rs:
                    rk[s - 1] += wf * rs

        for s in range(1, K + 1):
            assert rk[s - 1] >= pk[s - 1]
        mgn = bon - a0_odd
        assert mgn > 0 and mgn == Fraction(int(doc["asymptotic_margin_num"]), int(doc["asymptotic_margin_den"]))
        N_sharp = int(doc["HJ_sym_bracket_K_upper"])

        def fgap(Nv: int) -> Fraction:
            vN = comb(Nv + 3, 3)
            lhs = Fraction(0)
            for ad in doc["active_dilations"]:
                m_g, _, wd, wn, _ = gmap[ad["gadget"]]
                rem = Nv - m_g * int(ad["d"])
                if rem >= 0:
                    lhs += Fraction(int(ad["c_num"]) * wn, 3 * wd * den_c) * Fraction(comb(rem + 3, 3), vN)
            rhs = Fraction(0)
            for aw in doc["active_windows"]:
                qt = [int(x) for x in aw["q_int"]]
                Lw = len(qt) - 1
                par = 1 if (sum(qt) % 2 != 0) else 0
                rem_w = Nv - Lw
                c_par = Fraction(comb(rem_w + 3, 3), vN) if rem_w >= 0 else Fraction(0)
                rhs += Fraction(int(aw["w_num"]), den_w) * (Fraction(sum(x * x for x in qt), 2) - Fraction(par, 2) * c_par)
            return lhs - rhs

        assert fgap(N_sharp - 1) <= 0 and fgap(N_sharp) > 0
        print(
            f"  [PASS HYBRID K={K:2d}] kappa_sym(4,2) <= {K-1} & HJ_sym^[{K}](4,2) <= {N_sharp:,d} | "
            f"exact_margin = {mgn.numerator}/{mgn.denominator}"
        )
    print("ALL ZERO-FLOAT HYBRID CHECKS PASSED (EXIT 0)")


if __name__ == "__main__":
    p = Path(sys.argv[1]) if len(sys.argv) > 1 else (CERTS / "CERT_HYBRID_LAYER2_LAYER3_KAPPA_SYM_42_LE_17.json")
    audit_hybrid_pure_stdlib(p)
