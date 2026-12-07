#!/usr/bin/env python3
"""
search_power_residue_blocks_tabu.py --
  Reproducible Vectorized WalkSAT + Tabu Bad-Translate Repair Searcher for Lemma-4.3
  Power-Residue Blow-Up Blocks (verifying every zero-color z0 = m(0) in Z_h).
"""
from __future__ import annotations

import argparse
import json
import random
import time

import numpy as np


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def prime_factors(n: int) -> set[int]:
    fs, d = set(), 2
    while d * d <= n:
        while n % d == 0:
            fs.add(d)
            n //= d
        d += 1
    if n > 1:
        fs.add(n)
    return fs


def primroot(p: int) -> int:
    fs = prime_factors(p - 1)
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // f, p) != 1 for f in fs))


def ind_table(p: int, g: int) -> np.ndarray:
    ind = np.full(p, -1, dtype=np.int64)
    x = 1
    for i in range(p - 1):
        ind[x] = i
        x = (x * g) % p
    return ind


def full_lemma43_check(q: int, h: int, S: list[int], g: int) -> bool:
    ind = ind_table(q, g) % h
    y = np.arange(q)
    for z0 in range(h):
        for c in range(h):
            seen = np.zeros((q, h), dtype=bool)
            for s in S:
                v = (y + s) % q
                col = np.where(v != 0, (c + ind[v]) % h, z0)
                seen[y, col] = True
            if not seen.all():
                return False
    return True


def walksat_tabu_block(q: int, h: int, t: int, time_limit: float = 8.0, n_restarts: int = 8):
    g = primroot(q)
    ind = ind_table(q, g)
    cls = np.where(ind >= 0, ind % h, -1)
    Y = np.arange(q)[:, None]
    X = np.arange(q)[None, :]
    M = cls[(Y + X) % q]
    onehot = np.zeros((q, q, h), dtype=np.int16)
    for c in range(h):
        onehot[:, :, c] = (M == c)
    fixers = [[np.flatnonzero((M[y] == c) & (np.arange(q) > 0)) for c in range(h)] for y in range(q)]

    t_start = time.perf_counter()
    per_run = time_limit / max(1, n_restarts)
    overall_best = 999999
    best_S = None

    for r_i in range(n_restarts):
        if time.perf_counter() - t_start >= time_limit:
            break
        rng = random.Random(20261207 + 97 * r_i + 13 * q + t)
        S = [0] + rng.sample(range(1, q), t - 1)
        in_S = np.zeros(q, dtype=bool)
        in_S[S] = True
        cnt = onehot[:, S, :].sum(axis=1)
        tabu = np.zeros(q, dtype=np.int64)
        step = 0
        t_r = time.perf_counter()
        while time.perf_counter() - t_r < per_run:
            step += 1
            bad_y, bad_c = np.nonzero(cnt == 0)
            nb = len(bad_y)
            if nb < overall_best:
                overall_best = nb
                best_S = sorted(S)
                if nb == 0:
                    return best_S, g, 0
            pick = rng.randrange(nb)
            y0, c0 = int(bad_y[pick]), int(bad_c[pick])
            cands_in = fixers[y0][c0]
            cands_in = cands_in[~in_S[cands_in]]
            if len(cands_in) == 0:
                continue
            if len(cands_in) > 48:
                cands_in = cands_in[np.random.default_rng(step).choice(len(cands_in), 48, replace=False)]

            z0 = cnt == 0
            z1 = cnt == 1
            oh_ins = onehot[:, cands_in, :]
            best_move = None
            best_nc = 999999
            for pos in range(1, t):
                out_x = S[pos]
                unc_after_rem = z0 | (z1 & (onehot[:, out_x, :] == 1))
                base_rem = int(unc_after_rem.sum())
                fixed = np.sum(unc_after_rem[:, None, :] & (oh_ins == 1), axis=(0, 2))
                ncs = base_rem - fixed
                for ki in range(len(cands_in)):
                    ix = int(cands_in[ki])
                    nc = int(ncs[ki])
                    if ((tabu[ix] > step) or (tabu[out_x] > step)) and nc >= overall_best:
                        continue
                    if nc < best_nc or (nc == best_nc and rng.random() < 0.25):
                        best_nc = nc
                        best_move = (pos, out_x, ix)
            if best_move is None:
                pos = rng.randrange(1, t)
                out_x = S[pos]
                ix = int(cands_in[rng.randrange(len(cands_in))])
            else:
                pos, out_x, ix = best_move
            S[pos] = ix
            in_S[out_x] = False
            in_S[ix] = True
            cnt = cnt - onehot[:, out_x, :] + onehot[:, ix, :]
            tenure = rng.randint(5, 14)
            tabu[out_x] = step + tenure
            tabu[ix] = step + tenure // 2
    return best_S, g, overall_best


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--t", type=int, required=True)
    ap.add_argument("--h", type=int, required=True)
    ap.add_argument("--q", type=int, required=True)
    ap.add_argument("--time", type=float, default=8.0)
    args = ap.parse_args()
    S, g, bad = walksat_tabu_block(args.q, args.h, args.t, time_limit=args.time)
    if bad == 0 and S is not None and full_lemma43_check(args.q, args.h, S, g):
        print(json.dumps({"kind": "power_residue", "t": args.t, "h": args.h, "q": args.q, "g": g, "S": S}))
    else:
        raise SystemExit(f"best_bad={bad}")
