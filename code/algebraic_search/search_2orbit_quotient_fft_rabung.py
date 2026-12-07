#!/usr/bin/env python3
"""
search_2orbit_quotient_fft_rabung.py --
  Exact 1D-FFT Quotient Cross-Correlation Searcher for 2-Orbit Cyclotomic Rabung Witnesses:
    S = ({0} if t odd else {}) U mu_{d0} U g^j mu_{d0},   d0 = floor(t / 2),  p = 1 mod (2 * d0).

  Mathematical Foundation (see `lean/HJBounds/BreakthroughsFormal.lean`, `two_orbit_quotient_color_invariance`):
    When M = (p - 1) / d0 is even, the unique subgroup mu_{d0} < F_p^* lies inside the quadratic-residue
    kernel ker(chi) (chi(zeta) = 0), so translating by y in g^k mu_{d0} preserves the QR coloring on both
    mu_{d0} and g^j mu_{d0} simultaneously. Choosing odd j in {1, 3, ..., M - 1} flips the color parity
    on the second orbit (chi(g^j v) = 1 - chi(v)), reducing the p-translate Rabung condition to two
    exact circular cross-correlations of length M over F_p^* / mu_{d0}:
      (Bad0_{S0} * Bad1_{H0})[j] = 0   and   (Bad1_{S0} * Bad0_{H0})[j] = 0.
    This evaluates up to 4,000,000+ candidate second orbits per prime in ~0.25s-2s via 1D FFT, followed
    by 100% exhaustive verification across all p translates in Z_p.

  Discovers the three new all-workspace base records:
    - (15, 2): p = 1,615,223  (g = 5,  j = 13,515,    d0 = 7)  => HJ(15, 2) >= 1,615,224
    - (19, 2): p = 37,259,569 (g = 11, j = 1,326,191, d0 = 9)  => HJ(19, 2) >= 37,259,570
    - (20, 2): p = 81,347,821 (g = 2,  j = 1,346,837, d0 = 10) => HJ(20, 2) >= 81,347,822
"""
from __future__ import annotations

import os
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import argparse
import json
import time
from pathlib import Path

import numpy as np
from scipy.fft import irfft as sp_irfft, next_fast_len, rfft as sp_rfft


def is_prime_64(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def prime_factors(n: int) -> list[int]:
    fs: list[int] = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fs.append(n)
    return fs


def smallest_primroot(p: int) -> int:
    fs = prime_factors(p - 1)
    g = 2
    while True:
        if all(pow(g, (p - 1) // q, p) != 1 for q in fs):
            return g
        g += 1


def fill_qr(p: int) -> np.ndarray:
    chi = np.empty(p, dtype=np.uint8)
    chi[0] = 255
    chi[1:].fill(1)
    half = (p - 1) >> 1
    blk = 1 << 19
    for s in range(1, half + 1, blk):
        e = min(s + blk, half + 1)
        arr = np.arange(s, e, dtype=np.int64)
        chi[(arr * arr) % p] = 0
    return chi


def verify_all_p_translates(p: int, chi: np.ndarray, S: list[int]) -> bool:
    if len({s & 1 for s in S}) < 2:
        return False
    chunk = 262144
    for lo in range(0, p, chunk):
        hi = min(lo + chunk, p)
        y = np.arange(lo, hi, dtype=np.int64)
        first = np.full(hi - lo, 255, dtype=np.uint8)
        alive = np.arange(hi - lo, dtype=np.int64)
        for s in S:
            if len(alive) == 0:
                break
            cs = chi[(y[alive] + s) % p]
            fa = first[alive]
            init_m = (cs != 255) & (fa == 255)
            if np.any(init_m):
                first[alive[init_m]] = cs[init_m]
                fa = first[alive]
            kill_m = (cs != 255) & (fa != 255) & (cs != fa)
            if np.any(kill_m):
                alive = alive[~kill_m]
        if len(alive) > 0:
            return False
    return True


def build_g_powers_mod(p: int, g: int, M: int) -> np.ndarray:
    chunk = 8192
    out = np.empty(M, dtype=np.int64)
    row = np.empty(min(chunk, M), dtype=np.int64)
    v = 1
    for i in range(len(row)):
        row[i] = v
        v = (v * g) % p
    step = v
    cur = 1
    for off in range(0, M, chunk):
        end = min(off + chunk, M)
        L = end - off
        out[off:end] = (row[:L] * cur) % p
        cur = (cur * step) % p
    return out


def circ_xcorr_zero_mask(A_idx: np.ndarray, B_idx: np.ndarray, M: int, L_fft: int) -> np.ndarray:
    if len(A_idx) == 0 or len(B_idx) == 0:
        return np.zeros(M, dtype=bool)
    if len(A_idx) * len(B_idx) <= 4_000_000:
        hit = np.zeros(M, dtype=bool)
        bs = max(1, 2_000_000 // max(1, len(B_idx)))
        for i in range(0, len(A_idx), bs):
            diff = (A_idx[i : i + bs, None] - B_idx[None, :]) % M
            hit[diff.ravel()] = True
        return hit

    u = np.zeros(L_fft, dtype=np.float32)
    v = np.zeros(L_fft, dtype=np.float32)
    u[A_idx] = 1.0
    v[(M - 1) - B_idx] = 1.0
    lin = sp_irfft(sp_rfft(u) * sp_rfft(v), n=L_fft)
    c_nowrap = lin[M - 1 : 2 * M - 1]
    c_wrap = np.empty(M, dtype=np.float32)
    c_wrap[0] = 0.0
    c_wrap[1:] = lin[: M - 1]
    return (c_nowrap + c_wrap) > 0.45


def solve_2orbit_prime(p: int, t: int) -> dict | None:
    d0 = t // 2
    use_zero = (t % 2 == 1)
    if not is_prime_64(p) or (p - 1) % (2 * d0) != 0:
        return None
    M = (p - 1) // d0
    g = smallest_primroot(p)
    zeta = pow(g, M, p)
    H0 = [1]
    for _ in range(d0 - 1):
        H0.append((H0[-1] * zeta) % p)

    chi = fill_qr(p)
    reps = build_g_powers_mod(p, g, M)

    surv0 = np.arange(M, dtype=np.int64)
    surv1 = np.arange(M, dtype=np.int64)
    for h_val in H0:
        if len(surv0) > 0:
            c0 = chi[(reps[surv0] + h_val) % p]
            surv0 = surv0[(c0 == 0) | (c0 == 255)]
        if len(surv1) > 0:
            c1 = chi[(reps[surv1] + h_val) % p]
            surv1 = surv1[(c1 == 1) | (c1 == 255)]

    bad0_H0, bad1_H0 = surv0, surv1
    if use_zero:
        bad0_S0 = bad0_H0[(bad0_H0 & 1) == 0]
        bad1_S0 = bad1_H0[(bad1_H0 & 1) == 1]
    else:
        bad0_S0, bad1_S0 = bad0_H0, bad1_H0

    need_fft = (len(bad0_S0) * len(bad1_H0) > 4_000_000) or (len(bad1_S0) * len(bad0_H0) > 4_000_000)
    L_fft = int(next_fast_len(2 * M)) if need_fft else 0
    kill_A = circ_xcorr_zero_mask(bad0_S0, bad1_H0, M, L_fft)
    kill_B = circ_xcorr_zero_mask(bad1_S0, bad0_H0, M, L_fft)

    odd_j = np.arange(1, M, 2, dtype=np.int64)
    good_j = odd_j[(~kill_A[odd_j]) & (~kill_B[odd_j])]
    for j in good_j[:20]:
        gj = int(reps[int(j)])
        H1 = [(gj * x) % p for x in H0]
        S = sorted(([0] if use_zero else []) + H0 + H1)
        if len(set(S)) != t or len({s & 1 for s in S}) < 2:
            continue
        if verify_all_p_translates(p, chi, S):
            return {
                "t": t,
                "r": 2,
                "p": int(p),
                "HJ": int(p + 1),
                "kappa_ow": int(p - 1),
                "g": int(g),
                "j_orbit": int(j),
                "d0": int(d0),
                "S": [int(x) for x in S],
                "method": f"2orbit_mu{d0}{'_zero' if use_zero else ''}_fft",
            }
    return None


def main() -> None:
    ap = argparse.ArgumentParser(description="2-orbit quotient 1D-FFT Rabung prime searcher")
    ap.add_argument("--t", type=int, default=15, help="Line length t >= 6")
    ap.add_argument("--p-lo", type=int, default=1_610_000, help="Lower prime bound")
    ap.add_argument("--p-hi", type=int, default=1_620_000, help="Upper prime bound")
    ap.add_argument("--out", type=Path, default=None, help="Optional JSON output path")
    args = ap.parse_args()

    t0 = time.perf_counter()
    d0 = args.t // 2
    step = 2 * d0
    k_lo = args.p_lo // step + 1
    k_hi = args.p_hi // step
    cands = [k * step + 1 for k in range(k_lo, k_hi + 1) if is_prime_64(k * step + 1)]
    best = None
    for p in reversed(cands):
        res = solve_2orbit_prime(p, args.t)
        if res is not None:
            best = res
            print(
                f"[HIT] (t={args.t}, r=2) p={p:,d} => HJ >= {res['HJ']:,d} "
                f"(g={res['g']}, j={res['j_orbit']}, d0={d0}) [{time.perf_counter()-t0:.2f}s]",
                flush=True,
            )
            break
    if best is not None and args.out is not None:
        args.out.write_bytes((json.dumps(best, indent=2) + "\n").encode("utf-8"))


if __name__ == "__main__":
    main()
