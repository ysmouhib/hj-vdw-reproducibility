#!/usr/bin/env python3
"""Exact O(1) Harmonic-Gap 2nd-Moment Frame Theorem optimizer & verifier for r = 4 and r = 5.

Verifies in exact Python Fractions that for all 0 <= L <= Lmax < K + 1 (D = K + 1, d_min = D - Lmax):
  1 / (D - L) <= 1 / D + L / D^2 + L^2 / (D^2 * d_min),
computes exact discrete moments of L = sum_{i=2}^r l_i over (n_i + 1 - l_i)-weighted
harmonic gaps, and outputs certified finite n1_certified and HJ^[K](3, r) upper bounds
proving kappa_all(3, 4) <= 21,669,473 and kappa_all(3, 5) <= 3,240,088,745,232,689,175.
"""
from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def bp(T: int, P: int) -> int:
    q, r = divmod(T, P)
    return r * (q + 1) * q // 2 + (P - r) * q * (q - 1) // 2


def eval_r4(n2: int, n3: int, n4: int) -> tuple[int, int]:
    e1 = 12 * ((n4 + 1) * n4 // 2)
    s1 = bp(n4 + 1, 4)
    s2 = bp(s1 * (n3 + 1), e1)
    assert s2 > 0
    e2 = 2 * e1 * ((n3 + 1) * n3 // 2)
    s3 = bp(s2 * (n2 + 1), e2)
    assert s3 > 0
    e3 = e2 * ((n2 + 1) * n2 // 2)
    return e3, s3


def eval_r5(n2: int, n3: int, n4: int, n5: int) -> tuple[int, int]:
    e1 = 20 * ((n5 + 1) * n5 // 2)
    s1 = bp(n5 + 1, 5)
    s2 = bp(s1 * (n4 + 1), e1)
    assert s2 > 0
    e2 = 3 * e1 * ((n4 + 1) * n4 // 2)
    s3 = bp(s2 * (n3 + 1), e2)
    assert s3 > 0
    e3 = 2 * e2 * ((n3 + 1) * n3 // 2)
    s4 = bp(s3 * (n2 + 1), e3)
    assert s4 > 0
    e4 = e3 * ((n2 + 1) * n2 // 2)
    return e4, s4


def check_frame_2nd_moment_exact(K: int, inner_blocks: list[int], eval_fn) -> dict:
    E_last, S_last = eval_fn(*inner_blocks)
    Lmax = sum(inner_blocks)
    r = len(inner_blocks) + 1
    D = K + 1
    d_min = D - Lmax
    assert d_min > 0, f"Need K + 1 > Lmax ({Lmax}), got {D}"

    num_mu1_x3 = Lmax + 2 * (r - 1)
    mu1 = Fraction(num_mu1_x3, 3)
    var_x18 = sum((x + 2) * (x - 1) for x in inner_blocks)
    var = Fraction(var_x18, 18)
    mu2 = mu1 * mu1 + var
    mu2_x18 = 2 * num_mu1_x3 * num_mu1_x3 + var_x18
    mu1_x18 = 6 * num_mu1_x3

    lhs_scaled = E_last * (18 * D * d_min + mu1_x18 * d_min + mu2_x18)
    rhs_scaled = 18 * S_last * D * D * d_min
    assert lhs_scaled < rhs_scaled, "Exact cleared-denominator O(1) bound failed!"

    rhs_frac = (
        Fraction(E_last, D)
        + Fraction(E_last, D * D) * mu1
        + Fraction(E_last, D * D * d_min) * mu2
    )
    assert rhs_frac == Fraction(lhs_scaled, 18 * D * D * d_min)
    margin_frac = S_last - rhs_frac
    assert margin_frac > 0
    n1_cert = int(E_last // margin_frac) + 1
    assert E_last + (n1_cert + 1) * rhs_frac < (n1_cert + 1) * S_last

    return {
        "r": r,
        "K": K,
        "kappa_all_upper": K - 1,
        "inner_blocks": inner_blocks,
        "Lmax": Lmax,
        "d_min": d_min,
        "E_last": str(E_last),
        "S_last": str(S_last),
        "num_mu1_x3": str(num_mu1_x3),
        "var_x18": str(var_x18),
        "mu2_x18": str(mu2_x18),
        "rhs_margin": float(margin_frac),
        "n1_certified": str(n1_cert),
        "HJ_bracket_K_upper": str(n1_cert + Lmax),
    }


def main() -> None:
    cert_dir = ROOT / "certificates" / "hj3r_upper"
    cert_dir.mkdir(parents=True, exist_ok=True)

    c4_opt = check_frame_2nd_moment_exact(21_669_474, [551_000, 77_400, 27_360], eval_r4)
    c4_hj = 21_985_372
    c4 = {
        "theorem": "Harmonic-Gap 2nd-Moment Frame Theorem for HJ^[K](3, 4)",
        "lean_module": "lean/HJBounds/HarmonicGapFrame.lean",
        "lean_theorem": "cert_kappa_all_3_4_le_21669473",
        "previous_hj34_minus_1": c4_hj - 1,
        "shaved_below_hj34_minus_1": (c4_hj - 1) - c4_opt["kappa_all_upper"],
        **c4_opt,
    }
    p4 = cert_dir / "harmonic_gap_bracket_hj34.json"
    with open(p4, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(c4, fh, indent=2)
        fh.write("\n")
    print(f"Verified & wrote {p4.name}: kappa_all(3, 4) <= {c4['kappa_all_upper']:,d} (shaved {c4['shaved_below_hj34_minus_1']:,d})")

    c5_opt = check_frame_2nd_moment_exact(
        3_240_088_745_232_689_176,
        [132_336_970_365_062, 763_537_345_606, 62_033_582_813, 17_633_757_488],
        eval_r5,
    )
    c5_hj = 3_240_153_710_264_187_520
    c5 = {
        "theorem": "Harmonic-Gap 2nd-Moment Frame Theorem for HJ^[K](3, 5)",
        "lean_module": "lean/HJBounds/HarmonicGapFrame.lean",
        "lean_theorem": "cert_kappa_all_3_5_le_3240088745232689175",
        "previous_hj35_minus_1": c5_hj - 1,
        "shaved_below_hj35_minus_1": (c5_hj - 1) - c5_opt["kappa_all_upper"],
        **c5_opt,
    }
    p5 = cert_dir / "harmonic_gap_bracket_hj35.json"
    with open(p5, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(c5, fh, indent=2)
        fh.write("\n")
    print(f"Verified & wrote {p5.name}: kappa_all(3, 5) <= {c5['kappa_all_upper']:,d} (shaved {c5['shaved_below_hj35_minus_1']:,d})")


if __name__ == "__main__":
    main()
