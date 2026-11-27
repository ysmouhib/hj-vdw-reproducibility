#!/usr/bin/env python3
r"""
certify_analytic_hj42.py -- Certify a completely explicit, zero-LP, closed-form analytic kernel
    c_j proportional to (M + 1 - j)^2  (j = 1..M),   R_k = 0
using our 100%-rigorous zero-approximation L1-residual finite verifier!
Also checks pure Fejer c_j proportional to (M + 1 - j), R_k = 0!
"""
import sys
from pathlib import Path
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from bochner_L1_hj42 import certify_L1_exact  # noqa: E402


def main():
    for name, fn, M, n_list in [
        ("Pure Fejer c_j ~ (M+1-j), R=0",     lambda M: (M + 1 - np.arange(1, M + 1, dtype=float)),        80, [175_000, 150_000, 130_000]),
        ("Pure Quad  c_j ~ (M+1-j)^2, R=0",   lambda M: (M + 1 - np.arange(1, M + 1, dtype=float)) ** 2.0, 90, [95_000, 85_000, 80_000]),
        ("Pure Gauss c_j ~ exp(-4.5(j/M)^2)", lambda M: np.exp(-4.5 * (np.arange(1, M + 1, dtype=float) / M) ** 2), 90, [90_000, 80_000, 75_000]),
    ]:
        print(f"\n=== {name} (M={M}) ===", flush=True)
        c = fn(M)
        c /= c.sum()
        sol = dict(n=n_list[0], M=M, c0=0.8 * M, c=c.tolist(), R=[0.0] * (4 * M))
        for n in n_list:
            mrg = certify_L1_exact(sol, n_override=n)
            if mrg <= 0:
                break


if __name__ == "__main__":
    main()
