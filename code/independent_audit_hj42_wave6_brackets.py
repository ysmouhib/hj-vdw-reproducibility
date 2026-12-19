#!/usr/bin/env python3
"""
independent_audit_hj42_wave6_brackets.py --
  100% Standalone, Zero-Shared-Code, Zero-Float Independent Verifier for Wave-6 HJ(4, 2) Records:
    1. Unrestricted Sub-67 Brackets: HJ^[66](4, 2) <= 87 and HJ^[60](4, 2) <= 99
       (cert_d6_4star_1_over_13_rup.json pure-Python 2WL RUP + beta*(6) == 1/13 LP dual +
        2-limb int64 push + pure-Python int argmax orbit cross-check).
    2. Standard One-Sided 1D-Slice Bracket: HJ_sym^[20](4, 2) <= 194
       (hybrid pure-int32/int64 BW-20 treewidth DP + 88-bit 2-limb Cholesky-Gershgorin).
    3. Standard One-Sided 3D Signed-Odd-Parity + C_4/LineC5 Brackets:
       HJ_sym^[25](4, 2) <= 44 and HJ_sym^[22](4, 2) <= 58
       (10-SYT S_4 Jucys-Murphy integer Cholesky + exact Ozaki/2-limb integer GEMM +
        full Python object-int row cross-check).

Zero scipy, zero ctypes, zero subprocess, zero solver-script imports.
"""
from __future__ import annotations

import os
os.environ.setdefault("OMP_NUM_THREADS", "2")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
os.environ.setdefault("MKL_NUM_THREADS", "2")

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Fr
import hashlib
import itertools
import json
import math
from math import comb
from pathlib import Path
import random
import sys
import time

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates" / "hj42_upper"

PERMS4 = list(itertools.permutations(range(4)))
SYT_SHAPES_ZF = [
    ("4", 1, [(1, 2, 3)]),
    ("1,1,1,1", 1, [(-1, -2, -3)]),
    ("2,2", 2, [(1, -1, 0), (-1, 1, 0)]),
    ("3,1", 3, [(1, 2, -1), (1, -1, 2), (-1, 1, 2)]),
    ("2,1,1", 3, [(1, -1, -2), (-1, 1, -2), (-1, -2, 1)]),
]


def _mult4(c: tuple[int, int, int, int]) -> int:
    m = 24
    for v in Counter(c).values():
        m //= (1, 1, 2, 6, 24)[v]
    return m


def _sort4_vec(a: np.ndarray, b: np.ndarray, c: np.ndarray, d: np.ndarray):
    t = np.minimum(a, b); b = np.maximum(a, b); a = t
    t = np.minimum(c, d); d = np.maximum(c, d); c = t
    t = np.minimum(a, c); c = np.maximum(a, c); a = t
    t = np.minimum(b, d); d = np.maximum(b, d); b = t
    t = np.minimum(b, c); c = np.maximum(b, c); b = t
    return a, b, c, d


def _build_orbits_int(M: int):
    u0_c, u1_c, u2_c, u3_c = [], [], [], []
    off = np.full((M // 4 + 2, M // 3 + 3), -1, dtype=np.int32)
    cur = 0
    for u0 in range(M // 4 + 1):
        rem1 = M - u0
        for u1 in range(u0, rem1 // 3 + 1):
            off[u0, u1] = cur
            rem2 = rem1 - u1
            u2_hi = rem2 // 2
            L = u2_hi - u1 + 1
            if L <= 0:
                continue
            u2 = np.arange(u1, u2_hi + 1, dtype=np.int32)
            u0_c.append(np.full(L, u0, dtype=np.int32))
            u1_c.append(np.full(L, u1, dtype=np.int32))
            u2_c.append(u2)
            u3_c.append(rem2 - u2)
            cur += L
    if not u0_c:
        return np.zeros((0, 4), dtype=np.int32), np.zeros(0, dtype=np.int64), off
    orbs = np.column_stack([np.concatenate(u0_c), np.concatenate(u1_c), np.concatenate(u2_c), np.concatenate(u3_c)])
    e01 = orbs[:, 0] == orbs[:, 1]
    e12 = orbs[:, 1] == orbs[:, 2]
    e23 = orbs[:, 2] == orbs[:, 3]
    mults = np.full(orbs.shape[0], 24, dtype=np.int64)
    mults[e01 | e12 | e23] = 12
    mults[e01 & e23] = 6
    mults[(e01 & e12) | (e12 & e23)] = 4
    mults[e01 & e12 & e23] = 1
    assert int(mults.sum()) == (M + 3) * (M + 2) * (M + 1) // 6
    return orbs, mults, off


def _nullspace_frac(M_int: list[list[int]]) -> list[list[Fr]]:
    nr, nc = len(M_int), len(M_int[0])
    A = [[Fr(x) for x in row] for row in M_int]
    pivs = []
    r = 0
    for c in range(nc):
        piv = next((i for i in range(r, nr) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(nr):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(nc)]
        pivs.append(c)
        r += 1
        if r == nr:
            break
    pset = set(pivs)
    basis = []
    for fc in range(nc):
        if fc not in pset:
            v = [Fr(0)] * nc
            v[fc] = Fr(1)
            for ip, pc in enumerate(pivs):
                v[pc] = -A[ip][fc]
            basis.append(v)
    return basis


def _ortho_int(vecs: list[list[Fr]]) -> list[list[int]]:
    ortho, nsq = [], []
    for v in vecs:
        u = list(v)
        for b, bn in zip(ortho, nsq):
            dt = sum(x * y for x, y in zip(u, b))
            if dt != 0:
                u = [x - (dt / bn) * y for x, y in zip(u, b)]
        n2 = sum(x * x for x in u)
        assert n2 > 0
        ortho.append(u)
        nsq.append(n2)
    out = []
    for u in ortho:
        ld = 1
        for x in u:
            ld = math.lcm(ld, x.denominator)
        iv = [int(x * ld) for x in u]
        g = 0
        for val in iv:
            g = math.gcd(g, abs(val))
        out.append([val // g for val in iv] if g > 1 else iv)
    return out


def _build_jm_templates_int():
    reps = [(0,0,0,0), (0,0,0,1), (0,1,1,1), (0,0,1,1), (0,0,1,2), (0,1,1,2), (0,1,2,2), (0,1,2,3)]
    t_j2 = [(1, 0, 2, 3)]
    t_j3 = [(2, 1, 0, 3), (0, 2, 1, 3)]
    t_j4 = [(3, 1, 2, 0), (0, 3, 2, 1), (0, 1, 3, 2)]
    tmpls = {}
    for rep in reps:
        pat = (rep[0] == rep[1], rep[1] == rep[2], rep[2] == rep[3])
        orb = sorted(set(itertools.permutations(rep)))
        m = len(orb)
        idx = {p: i for i, p in enumerate(orb)}

        def pmat(perms):
            M = [[0] * m for _ in range(m)]
            for prm in perms:
                for i, pt in enumerate(orb):
                    M[idx[(pt[prm[0]], pt[prm[1]], pt[prm[2]], pt[prm[3]])]][i] += 1
            return M

        J2, J3, J4 = pmat(t_j2), pmat(t_j3), pmat(t_j4)
        by_trp = {}
        all_v = []
        for _, _, trps in SYT_SHAPES_ZF:
            for c2, c3, c4 in trps:
                rows = []
                for J, cv in ((J2, c2), (J3, c3), (J4, c4)):
                    for r in range(m):
                        rw = list(J[r])
                        rw[r] -= cv
                        rows.append(rw)
                ns = _nullspace_frac(rows)
                ivs = _ortho_int(ns) if ns else []
                by_trp[(c2, c3, c4)] = ivs
                all_v.extend(ivs)
        assert len(all_v) == m
        B = np.array(all_v, dtype=np.int64)
        G = B @ B.T
        assert np.all(np.diag(G) > 0) and np.all(G - np.diag(np.diag(G)) == 0)
        tmpls[pat] = by_trp
    return tmpls


def _bw20_dp_int64_on_Q88(W_lo_88: np.ndarray, W_hi_88: np.ndarray, sh_dp: int = 54) -> int:
    N = W_lo_88.shape[0]
    bw = 0
    for k in range(1, min(N, 21)):
        if np.any(W_hi_88[np.arange(N - k), np.arange(k, N)] > 0):
            bw = k
    if bw == 0:
        return 0
    assert bw <= 20
    Q_tilde = (W_lo_88 >> sh_dp).astype(np.int64)
    sum_tilde = 0
    pad_88 = 0
    for i in range(N):
        j_hi = min(N, i + bw + 1)
        for j in range(i + 1, j_hi):
            wt = int(Q_tilde[i, j])
            hi_val = int(W_hi_88[i, j])
            if hi_val > 0 or wt > 0:
                sum_tilde += wt
                rem = hi_val - (wt << sh_dp)
                assert rem >= 0
                pad_88 += 2 * rem
    assert 2 * sum_tilde < (1 << 59)
    dt = np.int32 if (2 * sum_tilde < (1 << 30)) else np.int64

    dp = np.zeros(2, dtype=dt)
    for i in range(1, min(N, bw)):
        m_prev = 1 << i
        idx = np.arange(m_prev, dtype=np.uint32)
        c = np.zeros(m_prev, dtype=dt)
        for j in range(i):
            w = int(Q_tilde[j, i])
            if w != 0:
                w2, nw2 = dt(2 * w), dt(-2 * w)
                c += np.where((idx >> (i - 1 - j)) & 1, w2, nw2)
        dp_next = np.empty(m_prev * 2, dtype=dt)
        dp_next[0::2] = dp + c
        dp_next[1::2] = dp - c
        dp = dp_next

    if N <= bw:
        return (int(np.max(dp)) << sh_dp) + pad_88

    b_lo = min(10, bw - 1)
    b_hi = (bw - 1) - b_lo
    n_lo = 1 << b_lo
    n_hi = 1 << b_hi
    half = 1 << (bw - 1)
    m_lo = [((np.arange(n_lo, dtype=np.uint32) >> k) & 1).astype(np.bool_) for k in range(b_lo)]
    m_hi = [((np.arange(n_hi, dtype=np.uint32) >> k) & 1).astype(np.bool_) for k in range(b_hi)]
    dp_new = np.empty((half, 2), dtype=dt)
    buf0 = np.empty(half, dtype=dt)
    buf1 = np.empty(half, dtype=dt)
    c2 = np.empty((n_hi, n_lo), dtype=dt)
    llo = np.empty(n_lo, dtype=dt)
    lhi = np.empty(n_hi, dtype=dt)

    for i in range(bw, N):
        llo.fill(0)
        for k in range(b_lo):
            w = int(Q_tilde[i - 1 - k, i])
            if w != 0:
                w2k, nw2k = dt(2 * w), dt(-2 * w)
                llo += np.where(m_lo[k], w2k, nw2k)
        lhi.fill(0)
        for k in range(b_hi):
            w = int(Q_tilde[i - 1 - b_lo - k, i])
            if w != 0:
                w2k, nw2k = dt(2 * w), dt(-2 * w)
                lhi += np.where(m_hi[k], w2k, nw2k)
        np.add(lhi[:, None], llo[None, :], out=c2)
        c2_flat = c2.ravel()
        w2 = dt(2 * int(Q_tilde[i - bw, i]))
        d_2 = dp.reshape(2, half)
        d0, d1 = d_2[0], d_2[1]
        np.maximum(d0 - w2, d1 + w2, out=buf0)
        np.add(buf0, c2_flat, out=dp_new[:, 0])
        np.maximum(d0 + w2, d1 - w2, out=buf1)
        np.subtract(buf1, c2_flat, out=dp_new[:, 1])
        dp, dp_new = dp_new.ravel(), dp.reshape(half, 2)
    return (int(np.max(dp)) << sh_dp) + pad_88


def _exact_ozaki_llt_row_strip(L_i64: np.ndarray, r0: int, r1: int) -> np.ndarray:
    """Exact 3-limb 14-bit lower-triangular L[r0:r1, :] @ L.T with strict < 2^52 guard."""
    N_b = L_i64.shape[0]
    MASK14 = (1 << 14) - 1
    L0 = L_i64 & MASK14
    L1 = (L_i64 >> 14) & MASK14
    L2 = L_i64 >> 28
    assert bool(np.all(((L2 << 28) + (L1 << 14) + L0) == L_i64))
    max_mx = max(int(np.max(np.abs(L0))), int(np.max(np.abs(L1))), int(np.max(np.abs(L2))))
    assert N_b * max_mx * max_mx < (1 << 52)

    a0 = L0[r0:r1, :r1].astype(np.float64)
    a1 = L1[r0:r1, :r1].astype(np.float64)
    a2 = L2[r0:r1, :r1].astype(np.float64)
    b0 = L0[:, :r1].T.astype(np.float64)
    b1 = L1[:, :r1].T.astype(np.float64)
    b2 = L2[:, :r1].T.astype(np.float64)

    def _ex_prod(X, Y):
        P = X @ Y
        assert bool(np.array_equal(P, np.trunc(P)))
        return P.astype(np.int64).astype(object)

    return (
        (_ex_prod(a2, b2) << 56)
        + ((_ex_prod(a2, b1) + _ex_prod(a1, b2)) << 42)
        + ((_ex_prod(a2, b0) + _ex_prod(a1, b1) + _ex_prod(a0, b2)) << 28)
        + ((_ex_prod(a1, b0) + _ex_prod(a0, b1)) << 14)
        + _ex_prod(a0, b0)
    )


def run_self_tests() -> None:
    t0 = time.perf_counter()
    rng = random.Random(20261208)
    N_b, bw_b = 14, 8
    for trial in range(4):
        W_lo = np.zeros((N_b, N_b), dtype=object)
        W_hi = np.zeros((N_b, N_b), dtype=object)
        W_mid = np.zeros((N_b, N_b), dtype=object)
        for i in range(N_b):
            for j in range(i + 1, min(N_b, i + bw_b + 1)):
                v = (rng.randrange(1 << 19) if trial < 2 else rng.randrange(1 << 26, 1 << 28)) << 54
                err = 0 if (trial % 2 == 0) else rng.randrange(1 << 40)
                W_lo[i, j] = W_lo[j, i] = v
                W_mid[i, j] = W_mid[j, i] = v + (err // 2)
                W_hi[i, j] = W_hi[j, i] = v + err
        dp_bound = _bw20_dp_int64_on_Q88(W_lo, W_hi, sh_dp=54)
        brute_max = -1
        for mask in range(1 << N_b):
            x = [1 if ((mask >> k) & 1) else -1 for k in range(N_b)]
            s = sum(-2 * x[i] * x[j] * int(W_mid[i, j]) for i in range(N_b) for j in range(i + 1, min(N_b, i + bw_b + 1)))
            if s > brute_max:
                brute_max = s
        if trial % 2 == 0:
            assert dp_bound == brute_max
        else:
            assert dp_bound >= brute_max

    for lf in [f for f in itertools.product((-1, 1), repeat=4) if abs(sum(f)) < 4]:
        fa, fb, fc, fd = lf
        assert -(fa + fb) * (fc + fd) in (0, 4)
        for fw in (-1, 1):
            for sig in (-1, 1):
                assert 1 - fa * fb - fb * fc - fc * fd + sig * fw * (fa + fd) >= 0

    L_oz = np.tril(np.array([[rng.randrange(-(1 << 41), (1 << 41) + 1) for _ in range(32)] for _ in range(32)], dtype=np.int64))
    ref_oz = L_oz.astype(object) @ L_oz.T.astype(object)
    for r0, r1 in ((0, 17), (17, 32)):
        assert bool(np.array_equal(_exact_ozaki_llt_row_strip(L_oz, r0, r1), ref_oz[r0:r1]))

    print(f"  [SELF-TESTS PASS] BW-20 DP vs 2^14 brute-force, 14-case C_4/LineC5, & Ozaki GEMM [{time.perf_counter()-t0:.2f}s]", flush=True)


def _verify_rup_pure_python(init_clauses: list[list[int]], drat_lines: list[str]) -> tuple[int, int]:
    clauses: dict[int, list[int] | None] = {}
    clause_by_key: dict[tuple[int, ...], list[int]] = {}
    watches: dict[int, list[int]] = {}
    next_cid = 0
    units: list[tuple[int, int]] = []

    def add_cl(cl: list[int]):
        nonlocal next_cid
        dedup = list(dict.fromkeys(cl))
        s_lit = set(dedup)
        if any(-x in s_lit for x in dedup):
            return
        cid = next_cid
        next_cid += 1
        clauses[cid] = dedup
        clause_by_key.setdefault(tuple(sorted(dedup)), []).append(cid)
        if len(dedup) >= 1:
            watches.setdefault(dedup[0], []).append(cid)
        if len(dedup) >= 2:
            watches.setdefault(dedup[1], []).append(cid)
        if len(dedup) == 1:
            units.append((cid, dedup[0]))

    def del_cl(cl: list[int]):
        dedup = list(dict.fromkeys(cl))
        lst = clause_by_key.get(tuple(sorted(dedup)))
        if lst:
            clauses[lst.pop()] = None

    for cl in init_clauses:
        add_cl(list(cl))

    def is_rup(cl: list[int]) -> bool:
        val: dict[int, int] = {}
        trail: list[int] = []

        def assign(lit: int) -> bool:
            v = abs(lit)
            s = 1 if lit > 0 else -1
            cur = val.get(v)
            if cur is not None:
                return cur == s
            val[v] = s
            trail.append(lit)
            return True

        for u_cid, u_lit in units:
            if clauses[u_cid] is not None and not assign(u_lit):
                return True
        for lit in cl:
            if not assign(-lit):
                return True
        qi = 0
        while qi < len(trail):
            false_lit = -trail[qi]
            qi += 1
            wlist = watches.get(false_lit)
            if not wlist:
                continue
            i = 0
            while i < len(wlist):
                cid = wlist[i]
                c = clauses[cid]
                if c is None:
                    wlist[i] = wlist[-1]
                    wlist.pop()
                    continue
                if len(c) < 2:
                    i += 1
                    continue
                if c[0] == false_lit:
                    c[0], c[1] = c[1], c[0]
                l0 = c[0]
                v0 = val.get(abs(l0))
                if v0 is not None and ((l0 > 0 and v0 == 1) or (l0 < 0 and v0 == -1)):
                    i += 1
                    continue
                found = False
                for j in range(2, len(c)):
                    lj = c[j]
                    vj = val.get(abs(lj))
                    if vj is None or (lj > 0 and vj == 1) or (lj < 0 and vj == -1):
                        c[1], c[j] = c[j], c[1]
                        wlist[i] = wlist[-1]
                        wlist.pop()
                        watches.setdefault(c[1], []).append(cid)
                        found = True
                        break
                if found:
                    continue
                if not assign(l0):
                    return True
                i += 1
        return False

    n_add = n_del = 0
    derived_empty = False
    for line in drat_lines:
        toks = line.strip().split()
        if not toks:
            continue
        if toks[0] == "d":
            del_cl([int(x) for x in toks[1:] if int(x) != 0])
            n_del += 1
        else:
            cl = [int(x) for x in toks if int(x) != 0]
            assert is_rup(cl), f"RUP FAILED at #{n_add}: {cl}"
            add_cl(cl)
            n_add += 1
            if len(cl) == 0:
                derived_empty = True
                break
    assert derived_empty
    return n_add, n_del


def verify_d6_sub67_brackets(cert_paths: list[Path]) -> None:
    t0 = time.perf_counter()
    first_cert = json.loads(cert_paths[0].read_text(encoding="utf-8"))
    C = json.loads((cert_paths[0].parent / first_cert["drat_cert_file"]).read_text(encoding="utf-8"))

    d = 6
    pts = list(itertools.product(range(4), repeat=d))
    p_idx = {p: i for i, p in enumerate(pts)}
    roots = [r for r in itertools.product(range(5), repeat=d) if 4 in r]
    LINES = [[p_idx[tuple(t if r == 4 else r for r in root)] for t in range(4)] for root in roots]
    words = ["".join("*" if v == 4 else str(v) for v in r) for r in roots]
    w2id = {w: i for i, w in enumerate(words)}

    def cls_key(w: str):
        cnt = sorted((w.count(str(c)) for c in range(4)), reverse=True)
        return (w.count("*"), tuple(c for c in cnt if c > 0))

    size_map = Counter(cls_key(w) for w in words)
    keys = sorted(size_map)
    assert len(keys) == 18

    st_lids = []
    orb_cnt = [0] * 6
    seen_s = set()
    for st in C["stars"]:
        sk = json.dumps(st, sort_keys=True)
        assert sk not in seen_s
        seen_s.add(sk)
        blocks = [tuple(B) for B in st["blocks"]]
        fx = {int(k): int(v) for k, v in st["fixed"].items()}
        anchor = st["anchor"]
        lens_raw = [len(B) for B in blocks]
        lens = tuple(sorted(lens_raw, reverse=True))
        n_fx = len(fx)
        if n_fx == 2 and lens == (1, 1, 1, 1):
            orb = 0 if len(set(fx.values())) == 1 else 1
        elif n_fx == 1 and lens == (2, 1, 1, 1):
            orb = 2 if next(iter(fx.values())) == anchor[lens_raw.index(2)] else 3
        elif n_fx == 0 and lens == (3, 1, 1, 1):
            orb = 4
        elif n_fx == 0 and lens == (2, 2, 1, 1):
            orb = 5
        else:
            raise AssertionError("Invalid [4]^6 star")
        lids = []
        for mask in range(1, 16):
            arr = [None] * d
            for k, v in fx.items():
                arr[k] = str(v)
            for bi, B in enumerate(blocks):
                ch = "*" if ((mask >> bi) & 1) else str(anchor[bi])
                for c in B:
                    arr[c] = ch
            lids.append(w2id["".join(arr)])
        assert len(set(lids)) == 15
        st_lids.append(lids)
        orb_cnt[orb] += 1

    forb_words = list(C["forbidden_words"])
    forb_lids = [w2id[w] for w in forb_words]
    for lid in forb_lids:
        for si in C["shared_star_indices"]:
            assert lid in st_lids[si]

    pts_sub = {p for sl in st_lids for l in sl for p in LINES[l]}
    sub_lines = [l for l, lp in enumerate(LINES) if all(p in pts_sub for p in lp)]
    act_lines = {l for sl in st_lids for l in sl}
    n_pts = 4096
    base_cls = []
    for l in sub_lines:
        a, b, c, dd = [p + 1 for p in LINES[l]]
        base_cls.extend([[a, b, c, dd], [-a, -b, -c, -dd]])
        if l in act_lines:
            e = n_pts + l + 1
            for sa in (-1, 1):
                for sb in (-1, 1):
                    for sc in (-1, 1):
                        for sd in (-1, 1):
                            cb = (sa < 0) + (sb < 0) + (sc < 0) + (sd < 0)
                            if cb == 2:
                                base_cls.append([sa * a, sb * b, sc * c, sd * dd, e])
                            elif cb in (1, 3):
                                base_cls.append([sa * a, sb * b, sc * c, sd * dd, -e])
    for sl in st_lids:
        for i in range(15):
            for j in range(i + 1, 15):
                base_cls.append([-(n_pts + sl[i] + 1), -(n_pts + sl[j] + 1)])

    tot_adds = tot_dels = 0
    for w, lid in zip(forb_words, forb_lids):
        na, nd = _verify_rup_pure_python(base_cls + [[n_pts + lid + 1]], C["drat_proofs"][w])
        tot_adds += na
        tot_dels += nd

    N_ORB = [0] * 6
    INC_cnt = [Counter() for _ in range(6)]

    def cnt_star(blocks, fixed, pi, orb):
        N_ORB[orb] += 1
        for mask in range(1, 16):
            arr = [None] * d
            for k, v in fixed.items():
                arr[k] = str(v)
            for bi, B in enumerate(blocks):
                ch = "*" if ((mask >> bi) & 1) else str(pi[bi])
                for c in B:
                    arr[c] = ch
            INC_cnt[orb][cls_key("".join(arr))] += 1

    for i1, i2 in itertools.combinations(range(d), 2):
        rem = [(c,) for c in range(d) if c not in (i1, i2)]
        for v1 in range(4):
            for v2 in range(4):
                o = 0 if v1 == v2 else 1
                for pi in PERMS4:
                    cnt_star(rem, {i1: v1, i2: v2}, pi, o)
    for j in range(d):
        other = [c for c in range(d) if c != j]
        for i1, i2 in itertools.combinations(other, 2):
            blks = [(i1, i2)] + [(c,) for c in other if c not in (i1, i2)]
            for v in range(4):
                for pi in PERMS4:
                    cnt_star(blks, {j: v}, pi, 2 if v == pi[0] else 3)
    for grp in itertools.combinations(range(d), 3):
        blks = [grp] + [(c,) for c in range(d) if c not in grp]
        for pi in PERMS4:
            cnt_star(blks, {}, pi, 4)
    for g1 in itertools.combinations(range(d), 2):
        rem1 = [c for c in range(d) if c not in g1]
        for g2 in itertools.combinations(rem1, 2):
            if g2 < g1:
                continue
            blks = [g1, g2] + [(c,) for c in rem1 if c not in g2]
            for pi in PERMS4:
                cnt_star(blks, {}, pi, 5)
    assert N_ORB == [1440, 4320, 1440, 4320, 480, 1080]
    INC = [{k: Fr(INC_cnt[o][k], size_map[k]) for k in keys} for o in range(6)]
    nu = [Fr(x) for x in C["nu"]]
    z_g = Fr(C["z_global"])
    c_cls = Counter(cls_key(w) for w in forb_words)
    u_v = [-z_g * Fr(orb_cnt[o], N_ORB[o]) for o in range(6)]
    alpha = {k: nu[i] / size_map[k] + 2 * z_g * Fr(c_cls[k], size_map[k]) + sum(u_v[o] * INC[o][k] for o in range(6)) for i, k in enumerate(keys)}
    beta6 = sum(-u_v[o] * N_ORB[o] for o in range(6)) + sum(size_map[k] * min(Fr(0), alpha[k]) for k in keys)
    assert beta6 == Fr(1, 13)

    rep_w = {}
    for w in words:
        ck = cls_key(w)
        if ck not in rep_w:
            rep_w[ck] = w
    Q_nu = 52
    active_classes = []
    for k_ck, v_nu in zip(keys, nu):
        if v_nu > 0:
            rw = rep_w[k_ck]
            active_classes.append((int(v_nu * Q_nu), [i for i, ch in enumerate(rw) if ch == "*"], [[i for i, ch in enumerate(rw) if ch == str(c)] for c in range(4)]))

    TOT_PER_D6 = 17280 * Q_nu
    SH_W = 20
    MASK_W = (1 << SH_W) - 1

    for cp in cert_paths:
        oc = json.loads(cp.read_text(encoding="utf-8"))
        K_cap = int(oc["K"])
        n_o = int(oc["certified_n"])
        npz_path = cp.with_name(oc["weights_file"])
        assert hashlib.sha256(npz_path.read_bytes()).hexdigest() == oc["data_sha256"]
        npz = np.load(npz_path)
        a_arr = npz["a"].astype(np.int32)
        b_arr = npz["b"].astype(np.int32)
        w_arr = npz["w"].astype(np.int64)
        assert a_arr.shape[0] == b_arr.shape[0] == w_arr.shape[0] == int(oc["n_active_cols"])
        assert int(np.min(a_arr)) >= 1 and int(np.min(b_arr)) >= 0 and int(np.min(w_arr)) > 0
        assert bool(np.all(np.sum(a_arr, axis=1) <= K_cap))
        assert bool(np.all(np.sum(a_arr, axis=1) + np.sum(b_arr, axis=1) == n_o))
        tot_w = sum(int(x) for x in w_arr.tolist())

        R = 0
        roff = {}
        mult_parts = []
        lut3 = {}
        id_to_meta = []
        for k in range(1, n_o + 1):
            M = n_o - k
            reps, mults, _ = _build_orbits_int(M)
            roff[k] = R
            R += len(reps)
            mult_parts.append(mults.astype(np.int64))
            for rep in reps:
                id_to_meta.append((k, (int(rep[0]), int(rep[1]), int(rep[2]), int(rep[3]))))
            tab = np.full((M // 4 + 1, M // 3 + 1, M // 2 + 1), -1, dtype=np.int32)
            tab[reps[:, 0], reps[:, 1], reps[:, 2]] = roff[k] + np.arange(len(reps), dtype=np.int32)
            lut3[M] = tab
        all_mults = np.concatenate(mult_parts)
        inv_mult = 24 // all_mults

        by_a: dict[tuple[int, ...], list[int]] = {}
        for idx_row, a_row in enumerate(a_arr.tolist()):
            by_a.setdefault(tuple(int(x) for x in a_row), []).append(idx_row)

        sh_cache = {}
        push_hi = np.zeros(R, dtype=np.int64)
        push_lo = np.zeros(R, dtype=np.int64)
        for at, idxs in by_a.items():
            if at not in sh_cache:
                d_ap = set(itertools.permutations(at))
                mult_a = 720 // len(d_ap)
                by_ks: Counter = Counter()
                for ap in d_ap:
                    for po, spos, lpos in active_classes:
                        ss = sorted((sum(ap[i] for i in lpos[c]) for c in range(4)))
                        by_ks[(sum(ap[i] for i in spos), ss[0], ss[1], ss[2], ss[3])] += po * mult_a
                cnt: Counter = Counter()
                for (kk, s0, s1, s2, s3), mul in by_ks.items():
                    dps = set(itertools.permutations((s0, s1, s2, s3)))
                    add_m = mul * (24 // len(dps))
                    for dp in dps:
                        cnt[(kk, dp[0], dp[1], dp[2], dp[3])] += add_m
                assert sum(cnt.values()) == TOT_PER_D6
                sh_cache[at] = [(kk, d0, d1, d2, d3, mul) for (kk, d0, d1, d2, d3), mul in cnt.items()]

            sh_int = sh_cache[at]
            idx_np = np.asarray(idxs, dtype=np.int32)
            b_sub = b_arr[idx_np]
            b0, b1, b2, b3 = b_sub[:, 0], b_sub[:, 1], b_sub[:, 2], b_sub[:, 3]
            w_sub = w_arr[idx_np]
            w_hi = w_sub >> SH_W
            w_lo = w_sub & MASK_W
            rids_blk = np.empty((len(idx_np), len(sh_int)), dtype=np.int32)
            chi_blk = np.empty((len(idx_np), len(sh_int)), dtype=np.int64)
            clo_blk = np.empty((len(idx_np), len(sh_int)), dtype=np.int64)
            for sj, (kk, d0, d1, d2, d3, mul) in enumerate(sh_int):
                assert 1 <= kk <= K_cap
                c0, c1, c2, _ = _sort4_vec(b0 + d0, b1 + d1, b2 + d2, b3 + d3)
                rids = lut3[n_o - kk][c0, c1, c2]
                assert int(np.min(rids)) >= 0
                rids_blk[:, sj] = rids
                chi_blk[:, sj] = w_hi * mul
                clo_blk[:, sj] = w_lo * mul
            flat_r = rids_blk.ravel()
            np.add.at(push_hi, flat_r, chi_blk.ravel())
            np.add.at(push_lo, flat_r, clo_blk.ravel())
            carry = push_lo >> SH_W
            push_hi += carry
            push_lo &= MASK_W

        push_tot = (push_hi.astype(object) << SH_W) + push_lo.astype(object)
        assert sum(int(x) for x in push_tot.tolist()) == TOT_PER_D6 * tot_w
        max_sc = -1
        rid_best = -1
        for rid in np.flatnonzero(push_tot).tolist():
            sc = int(push_tot[rid]) * int(inv_mult[rid])
            if sc > max_sc:
                max_sc = sc
                rid_best = rid

        k_best, u_best = id_to_meta[rid_best]
        u_best_list = list(u_best)
        chk_val = 0
        b_list = b_arr.tolist()
        w_list = w_arr.tolist()
        for at, idxs in by_a.items():
            sub_sh = [(d0, d1, d2, d3, mul) for kk, d0, d1, d2, d3, mul in sh_cache[at] if kk == k_best]
            if not sub_sh:
                continue
            for idx_row in idxs:
                b0, b1, b2, b3 = b_list[idx_row]
                wi = w_list[idx_row]
                for d0, d1, d2, d3, mul in sub_sh:
                    if sorted((b0 + d0, b1 + d1, b2 + d2, b3 + d3)) == u_best_list:
                        chk_val += wi * mul
        assert chk_val == int(push_tot[rid_best])

        N_tot = comb(n_o + 3, 4)
        lam_ex = Fr(max_sc * N_tot, 24 * TOT_PER_D6 * tot_w)
        J_odd = Fr(sum((n_o - m + 1) * (2 * ((m + 1) // 2)) for m in range(1, n_o + 1)), N_tot)
        margin_o = Fr(2, 3) * beta6 - lam_ex * J_odd
        assert margin_o > 0 and str(margin_o) == oc["margin_frac"]
        print(f"  [PASS D6 K={K_cap:2d}] RUP ({tot_adds:,}+{tot_dels:,}, beta=1/13) -> HJ^[{K_cap}](4,2) <= {n_o} (mgn=+{float(margin_o):.3e})", flush=True)
    print(f"  Verified D6 sub-67 brackets in {time.perf_counter()-t0:.2f}s", flush=True)


def verify_bw20_dp_194(cert_path: Path) -> None:
    t0 = time.perf_counter()
    p6b = json.loads(cert_path.read_text(encoding="utf-8"))
    npz_path = cert_path.with_name(p6b["weights_file"])
    assert hashlib.sha256(npz_path.read_bytes()).hexdigest() == p6b["data_sha256"]
    npz = np.load(npz_path)

    n = int(p6b["certified_n"])
    K = int(p6b["K"])
    D = K // 2
    assert K == 20 and n == 194
    M_raw = [npz[f"p6b_M_{di}"].astype(np.float64) for di in range(D)]
    r_raw = [npz[f"p6b_r_{ki}"].astype(np.float64) for ki in range(1, K + 1)]
    d_all_fl = npz["p6b_d_slices"].astype(np.float64)
    dp_set = {int(x) for x in npz["p6b_dp_slice_ids"].tolist()}
    assert len(dp_set) >= 1

    orb_cache = {n - k: _build_orbits_int(n - k) for k in range(1, K + 1)}
    Y_DEN = 10 ** 15
    P_DEN = 5 * Y_DEN
    R_DEN = 10 ** 15
    Q_SHIFT = 88
    L_SHIFT = 44
    HALF_SH = 22
    MASK_22 = (1 << HALF_SH) - 1
    LIMB_BASE = 1 << 44
    LIMB_MASK = LIMB_BASE - 1
    L_SCALE = float(1 << L_SHIFT)

    my_fl, tot_fl = [], 0.0
    for di in range(D):
        d = di + 1
        _, mD, _ = orb_cache[n - 2 * d]
        my = np.maximum(0.0, M_raw[di]) * mD
        my_fl.append(my)
        tot_fl += float(my.sum())
    my_int = []
    s_my = 0
    bl = (0, 0, -1)
    for di in range(D):
        ai = [max(0, int(round(float(x) / tot_fl * Y_DEN))) for x in my_fl[di]]
        my_int.append(ai)
        for oi, v in enumerate(ai):
            s_my += v
            if v > bl[2]:
                bl = (di, oi, v)
    my_int[bl[0]][bl[1]] += Y_DEN - s_my
    assert sum(sum(x) for x in my_int) == Y_DEN

    P_num = {k: [0] * len(orb_cache[n - k][1]) for k in range(1, K + 1)}
    for di in range(D):
        d = di + 1
        oD, _, _ = orb_cache[n - 2 * d]
        for oi, v in enumerate(my_int[di]):
            if v:
                P_num[2 * d][oi] += v
        _, _, off_in = orb_cache[n - d]
        for rc in range(4):
            sh = oD.copy()
            sh[:, rc] += d
            a, b, c, _ = _sort4_vec(sh[:, 0], sh[:, 1], sh[:, 2], sh[:, 3])
            dst = off_in[a, b] + (c - b)
            for oi, v in enumerate(my_int[di]):
                if v:
                    P_num[d][int(dst[oi])] += v
    assert sum(sum(x) for x in P_num.values()) == P_DEN

    W_lo88_k, W_hi88_k, W_lh_k, W_ll_k, W_hh_k, W_hl_k, W_fl_k = {}, {}, {}, {}, {}, {}, {}
    for k in range(1, K + 1):
        _, mK, _ = orb_cache[n - k]
        n_ok = len(mK)
        r_int = [max(0, int(round(float(x) * R_DEN))) for x in np.maximum(0.0, r_raw[k - 1])]
        wlo88 = np.empty(n_ok, dtype=object)
        whi88 = np.empty(n_ok, dtype=object)
        wlh = np.empty(n_ok, dtype=np.int64)
        wll = np.empty(n_ok, dtype=np.int64)
        whh = np.empty(n_ok, dtype=np.int64)
        whl = np.empty(n_ok, dtype=np.int64)
        wfl = np.empty(n_ok, dtype=np.float64)
        for oi in range(n_ok):
            mk = int(mK[oi])
            nc = P_num[k][oi] + r_int[oi] * (5 * mk)
            dc = mk * P_DEN
            nsh = nc << Q_SHIFT
            qlo = nsh // dc
            qhi = (nsh + dc - 1) // dc
            wlo88[oi] = qlo
            whi88[oi] = qhi
            wlh[oi] = qlo >> L_SHIFT
            wll[oi] = qlo & LIMB_MASK
            whh[oi] = qhi >> L_SHIFT
            whl[oi] = qhi & LIMB_MASK
            wfl[oi] = float(nc) / float(dc)
        W_lo88_k[k] = wlo88
        W_hi88_k[k] = whi88
        W_lh_k[k] = wlh
        W_ll_k[k] = wll
        W_hh_k[k] = whh
        W_hl_k[k] = whl
        W_fl_k[k] = wfl

    slices = []
    vo = 0
    for u2 in range(n):
        for u3 in range(u2, n - u2):
            slices.append((u2, u3, 1 if u2 == u3 else 2, vo))
            vo += n - u2 - u3 + 1
    assert len(d_all_fl) == vo

    def _abs_diff_2limb(ah, al, bh, bl):
        dh = ah - bh
        dl = al - bl
        ge = (dh > 0) | ((dh == 0) & (dl >= 0))
        sh = np.where(ge, dh, -dh)
        sl = np.where(ge, dl, -dl)
        return np.where(sl < 0, sh - 1, sh), np.where(sl < 0, sl + LIMB_BASE, sl)

    total_tr_int = 0
    dp_jobs = []
    for s_idx, (u2, u3, mult, v0) in enumerate(slices):
        if s_idx in dp_set:
            dp_jobs.append((s_idx, u2, u3, mult))
            continue
        m = n - u2 - u3
        N = m + 1
        Q_lh = np.zeros((N, N), dtype=np.int64)
        Q_ll = np.zeros((N, N), dtype=np.int64)
        Q_hh = np.zeros((N, N), dtype=np.int64)
        Q_hl = np.zeros((N, N), dtype=np.int64)
        Q_fl = np.zeros((N, N), dtype=np.float64)
        has_nz = False
        for k in range(1, min(K, m) + 1):
            _, _, offK = orb_cache[n - k]
            u1 = np.arange(m - k + 1, dtype=np.int32)
            aa, bb, cc, _ = _sort4_vec((m - k) - u1, u1, np.full(len(u1), u2, dtype=np.int32), np.full(len(u1), u3, dtype=np.int32))
            oids = offK[aa, bb] + (cc - bb)
            wh = W_hh_k[k][oids]
            if bool(np.any(wh > 0)) or bool(np.any(W_hl_k[k][oids] > 0)):
                has_nz = True
            Q_lh[u1, u1 + k] = W_lh_k[k][oids]; Q_lh[u1 + k, u1] = Q_lh[u1, u1 + k]
            Q_ll[u1, u1 + k] = W_ll_k[k][oids]; Q_ll[u1 + k, u1] = Q_ll[u1, u1 + k]
            Q_hh[u1, u1 + k] = wh; Q_hh[u1 + k, u1] = wh
            Q_hl[u1, u1 + k] = W_hl_k[k][oids]; Q_hl[u1 + k, u1] = Q_hl[u1, u1 + k]
            Q_fl[u1, u1 + k] = W_fl_k[k][oids]; Q_fl[u1 + k, u1] = Q_fl[u1, u1 + k]
        if not has_nz:
            continue
        ds_fl = np.maximum(0.0, d_all_fl[v0 : v0 + N].copy()) * (1.0 + 1e-9) + max(1e-18, float(np.max(Q_fl)) * 1e-10)
        M_fl = Q_fl.copy()
        M_fl[np.arange(N), np.arange(N)] += ds_fl
        L_fl = None
        for _ in range(8):
            try:
                L_fl = np.linalg.cholesky(M_fl)
                break
            except np.linalg.LinAlgError:
                ds_fl = ds_fl * 1.0005 + max(1e-15, float(np.max(Q_fl)) * 1e-6)
                M_fl = Q_fl.copy()
                M_fl[np.arange(N), np.arange(N)] += ds_fl
        assert L_fl is not None
        L_i64 = np.rint(L_fl * L_SCALE).astype(np.int64)
        assert int(np.min(np.diag(L_i64))) > 0
        L_lo = L_i64 & MASK_22
        L_hi = L_i64 >> HALF_SH
        assert bool(np.all(((L_hi << HALF_SH) + L_lo) == L_i64))
        G_hh = L_hi @ L_hi.T
        G_hl = L_hi @ L_lo.T
        G_mid = G_hl + G_hl.T
        G_ll = L_lo @ L_lo.T
        g_ll_hi = G_ll >> L_SHIFT
        g_ll_lo = G_ll & LIMB_MASK
        s_lo = ((G_mid & MASK_22) << HALF_SH) + g_ll_lo
        B_lo = s_lo & LIMB_MASK
        B_hi = G_hh + (G_mid >> HALF_SH) + g_ll_hi + (s_lo >> L_SHIFT)
        ar = np.arange(N)
        sum_diag = (int(np.sum(B_hi[ar, ar])) << L_SHIFT) + int(np.sum(B_lo[ar, ar]))
        T_lo_hi, T_lo_lo = Q_lh.copy(), Q_ll.copy()
        T_hi_hi, T_hi_lo = Q_hh.copy(), Q_hl.copy()
        T_lo_hi[ar, ar] = T_hi_hi[ar, ar] = B_hi[ar, ar]
        T_lo_lo[ar, ar] = T_hi_lo[ar, ar] = B_lo[ar, ar]
        e1h, e1l = _abs_diff_2limb(B_hi, B_lo, T_lo_hi, T_lo_lo)
        e2h, e2l = _abs_diff_2limb(B_hi, B_lo, T_hi_hi, T_hi_lo)
        use1 = (e1h > e2h) | ((e1h == e2h) & (e1l >= e2l))
        eh = np.where(use1, e1h, e2h)
        el = np.where(use1, e1l, e2l)
        eh[ar, ar] = 0
        el[ar, ar] = 0
        slice_err = (int(np.sum(eh)) << L_SHIFT) + int(np.sum(el))
        total_tr_int += mult * (sum_diag + slice_err)

    def _run_dp_job(job: tuple[int, int, int, int]) -> int:
        _, u2, u3, mult = job
        m = n - u2 - u3
        N = m + 1
        Q_lo88 = np.zeros((N, N), dtype=object)
        Q_hi88 = np.zeros((N, N), dtype=object)
        has_nz = False
        for k in range(1, min(K, m) + 1):
            _, _, offK = orb_cache[n - k]
            u1 = np.arange(m - k + 1, dtype=np.int32)
            aa, bb, cc, _ = _sort4_vec((m - k) - u1, u1, np.full(len(u1), u2, dtype=np.int32), np.full(len(u1), u3, dtype=np.int32))
            oids = offK[aa, bb] + (cc - bb)
            if bool(np.any(W_hh_k[k][oids] > 0)) or bool(np.any(W_hl_k[k][oids] > 0)):
                has_nz = True
            Q_lo88[u1, u1 + k] = W_lo88_k[k][oids]; Q_lo88[u1 + k, u1] = Q_lo88[u1, u1 + k]
            Q_hi88[u1, u1 + k] = W_hi88_k[k][oids]; Q_hi88[u1 + k, u1] = Q_hi88[u1, u1 + k]
        if not has_nz:
            return 0
        return mult * _bw20_dp_int64_on_Q88(Q_lo88, Q_hi88, sh_dp=54)

    with ThreadPoolExecutor(max_workers=6) as ex:
        for contrib in ex.map(_run_dp_job, dp_jobs):
            total_tr_int += contrib

    assert 15 * total_tr_int < (2 << Q_SHIFT)
    margin = Fr(1, 2) - Fr(1, 4) * Fr(total_tr_int, 1 << Q_SHIFT) - Fr(7, 15)
    stored_mgn = Fr(p6b["margin_frac"])
    assert margin > 0 and abs(margin - stored_mgn) < Fr(1, 10 ** 11), (
        f"BW20 n=194: {float(margin):.16e} vs {float(stored_mgn):.16e}"
    )
    print(f"  [PASS BW20 K=20] DP ({len(dp_set)} slices) + 88-bit Cholesky -> HJ_sym^[20](4,2) <= {n} (mgn=+{float(margin):.3e}) [{time.perf_counter()-t0:.2f}s]", flush=True)


def _is_valid_K_line(pts: list[tuple[int, int, int, int]], vs4: tuple[int, int, int, int], K: int) -> bool:
    if len(set(vs4)) != 4:
        return False
    coords = [pts[v] for v in vs4]
    mn = [min(c[j] for c in coords) for j in range(4)]
    k_u = sum(coords[0]) - sum(mn)
    if 1 <= k_u <= K:
        exp_u = {(k_u, 0, 0, 0), (0, k_u, 0, 0), (0, 0, k_u, 0), (0, 0, 0, k_u)}
        if {tuple(c[j] - mn[j] for j in range(4)) for c in coords} == exp_u:
            return True
    return False


def verify_3d_signed_cert(cert_path: Path) -> None:
    t0 = time.perf_counter()
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    npz_path = cert_path.with_name(cert["weights_file"])
    assert hashlib.sha256(npz_path.read_bytes()).hexdigest() == cert["data_sha256"]
    npz = np.load(npz_path)

    lbl = cert["label"]
    n = int(cert["n"])
    K = int(cert["K"])
    assert cert["two_sided"] is False
    D_up = K // 2

    pts = []
    lut = -np.ones((n + 1, n + 1, n + 1), dtype=np.int32)
    orbits = []
    for u0 in range(n // 4 + 1):
        for u1 in range(u0, (n - u0) // 3 + 1):
            for u2 in range(u1, (n - u0 - u1) // 2 + 1):
                rep = (u0, u1, u2, n - u0 - u1 - u2)
                pat = (rep[0] == rep[1], rep[1] == rep[2], rep[2] == rep[3])
                op = sorted(set(itertools.permutations(rep)))
                st = len(pts)
                for p in op:
                    lut[p[0], p[1], p[2]] = len(pts)
                    pts.append(p)
                orbits.append((pat, st, len(op)))
    V = len(pts)
    assert V == int(cert["V"]) == comb(n + 3, 3)

    ptab = np.zeros((24, V), dtype=np.int32)
    for pi, prm in enumerate(PERMS4):
        for vi, p in enumerate(pts):
            ptab[pi, vi] = int(lut[p[prm[0]], p[prm[1]], p[prm[2]]])

    Y_DEN = 10 ** 12
    W_DEN = 5 * Y_DEN
    y_fl = np.maximum(0.0, np.asarray(npz["y"], dtype=np.float64))
    y_fl /= float(y_fl.sum())
    y_int = [max(0, int(round(float(x) * Y_DEN))) for x in y_fl]
    y_int[int(np.argmax(y_int))] += Y_DEN - sum(y_int)
    assert sum(y_int) == Y_DEN

    r_fl = np.maximum(0.0, np.asarray(npz["r"], dtype=np.float64))
    r_int = [max(0, int(round(float(x) * W_DEN))) for x in r_fl]

    orb_cache = {M: _build_orbits_int(M) for M in range(0, n + 1)}
    c_up_off = {}
    c_mults, c_orbs_all = [], []
    cur_c = 0
    for k in range(1, K + 1):
        ok_l, mk_l, _ = orb_cache[n - k]
        c_up_off[k] = cur_c
        c_mults.extend(int(x) for x in mk_l)
        c_orbs_all.extend(("U", k, tuple(int(z) for z in r)) for r in ok_l)
        cur_c += len(ok_l)
    assert cur_c == len(r_int)

    w_num = list(r_int)
    cur_g = 0
    for d in range(1, D_up + 1):
        o2, _, _ = orb_cache[n - 2 * d]
        _, _, off_d = orb_cache[n - d]
        c2d, cd = c_up_off[2 * d], c_up_off[d]
        for oi, rep in enumerate(o2):
            yg = y_int[cur_g + oi]
            if yg:
                w_num[c2d + oi] += yg
                for rc in range(4):
                    sh = list(rep)
                    sh[rc] += d
                    sh.sort()
                    w_num[cd + int(off_d[sh[0], sh[1]]) + (sh[2] - sh[1])] += yg
        cur_g += len(o2)
    assert cur_g == len(y_int) and sum(w_num) == W_DEN + sum(r_int)

    d_fl = np.asarray(npz["d_orb"], dtype=np.float64)
    orb_sz = [o[2] for o in orbits]
    d_fl_s = float(sum(sz * x for sz, x in zip(orb_sz, d_fl)))
    d_orb_int = [max(1, int(round((float(x) / d_fl_s) * (1 << 34)))) for x in d_fl]
    D_SUM = sum(sz * di for sz, di in zip(orb_sz, d_orb_int))

    W_SHIFT = 56
    W_SCALE = 1 << W_SHIFT
    r_all, c_all, wlo_all, whi_all, wfl_all = [], [], [], [], []
    for cid in range(cur_c):
        wn = w_num[cid]
        if wn == 0:
            continue
        _, k, rep = c_orbs_all[cid]
        mc = c_mults[cid]
        den = 6 * mc * W_DEN
        nsh = wn << W_SHIFT
        q_lo = nsh // den
        q_hi = (nsh + den - 1) // den
        w_fl = float(wn) / float(den)
        for p in set(itertools.permutations(rep)):
            vs = (int(lut[p[0]+k,p[1],p[2]]), int(lut[p[0],p[1]+k,p[2]]), int(lut[p[0],p[1],p[2]+k]), int(lut[p[0],p[1],p[2]]))
            for a in range(4):
                for b in range(a + 1, 4):
                    r_all.extend([vs[a], vs[b]])
                    c_all.extend([vs[b], vs[a]])
                    wlo_all.extend([q_lo, q_lo])
                    whi_all.extend([q_hi, q_hi])
                    wfl_all.extend([w_fl, w_fl])

    n_c4_ver = 0
    c4_vals = np.asarray(npz["c4_val"], dtype=np.float64) if "c4_val" in npz else np.zeros(0, dtype=np.float64)
    c4_keys = cert.get("c4_keys", [])
    assert len(c4_keys) == len(c4_vals)
    for (typ_c4, k_c4, grp_pair), rv in zip(c4_keys, c4_vals.tolist()):
        if rv <= 0.0:
            continue
        r_int_c4 = max(0, int(round(rv * W_SCALE)))
        if r_int_c4 == 0:
            continue
        k_c4 = int(k_c4)
        assert typ_c4 == "U" and 1 <= k_c4 <= K
        g0, g1 = tuple(int(x) for x in grp_pair[0]), tuple(int(x) for x in grp_pair[1])
        ps = (g0[0], g0[1], g1[0], g1[1])
        assert sum(ps) + k_c4 == n
        v0 = (int(lut[ps[0] + k_c4, ps[1], ps[2]]), int(lut[ps[0], ps[1] + k_c4, ps[2]]),
              int(lut[ps[0], ps[1], ps[2] + k_c4]), int(lut[ps[0], ps[1], ps[2]]))
        assert _is_valid_K_line(pts, v0, K)
        seen_m = set()
        m_imgs = []
        for pi in range(24):
            pa, pb, pc, pd = int(ptab[pi, v0[0]]), int(ptab[pi, v0[1]]), int(ptab[pi, v0[2]]), int(ptab[pi, v0[3]])
            p1 = (pa, pb) if pa < pb else (pb, pa)
            p2 = (pc, pd) if pc < pd else (pd, pc)
            mk_c4 = (p1, p2) if p1 < p2 else (p2, p1)
            if mk_c4 not in seen_m:
                seen_m.add(mk_c4)
                m_imgs.append((p1[0], p1[1], p2[0], p2[1]))
        mc4 = len(m_imgs)
        den4 = 4 * mc4
        q_lo = r_int_c4 // den4
        q_hi = (r_int_c4 + den4 - 1) // den4
        w_fl = float(r_int_c4) / float(den4 * W_SCALE)
        for va, vb, vc, vd in m_imgs:
            for u_e, v_e in ((va, vc), (vc, va), (va, vd), (vd, va), (vb, vc), (vc, vb), (vb, vd), (vd, vb)):
                r_all.append(u_e); c_all.append(v_e)
                wlo_all.append(q_lo); whi_all.append(q_hi); wfl_all.append(w_fl)
        n_c4_ver += 1

    pen_exact = Fr(0)

    def _can5(a, b, c, d, w, s):
        return (d, c, b, a, w, s) if (a, b, c, d) > (d, c, b, a) else (a, b, c, d, w, s)

    n_lc5_ver = 0
    for item in cert.get("lc5_orbits", []):
        lam_f = float(item["lam"])
        if lam_f <= 0.0:
            continue
        lam_int = max(0, int(round(lam_f * W_SCALE)))
        if lam_int == 0:
            continue
        imgs = [tuple(int(x) for x in t) for t in item["imgs"]]
        mc5 = len(imgs)
        for a, b, c, d, w, sig in imgs:
            assert sig in (-1, 1) and 0 <= w < V and len({a, b, c, d, w}) == 5
            assert _is_valid_K_line(pts, (a, b, c, d), K)
        a0, b0, c0, d0, w0, s0 = imgs[0]
        gen5 = {_can5(int(ptab[pi, a0]), int(ptab[pi, b0]), int(ptab[pi, c0]), int(ptab[pi, d0]), int(ptab[pi, w0]), s0) for pi in range(24)}
        assert gen5 == {_can5(*t) for t in imgs}
        pen_exact += Fr(lam_int, W_SCALE)
        den5 = 2 * mc5
        q_lo = lam_int // den5
        q_hi = (lam_int + den5 - 1) // den5
        w_fl = float(lam_int) / float(den5 * W_SCALE)
        for a, b, c, d, w, sig in imgs:
            for u_e, v_e in ((a, b), (b, a), (b, c), (c, b), (c, d), (d, c)):
                r_all.append(u_e); c_all.append(v_e)
                wlo_all.append(q_lo); whi_all.append(q_hi); wfl_all.append(w_fl)
            wl_w, wh_w, wf_w = (-q_hi, -q_lo, -w_fl) if sig == 1 else (q_lo, q_hi, w_fl)
            for u_e, v_e in ((w, a), (a, w), (w, d), (d, w)):
                r_all.append(u_e); c_all.append(v_e)
                wlo_all.append(wl_w); whi_all.append(wh_w); wfl_all.append(wf_w)
        n_lc5_ver += 1

    def _cst(vs, ss):
        pairs = sorted(zip(vs, ss), key=lambda x: x[0])
        v2 = tuple(int(v) for v, _ in pairs)
        s2 = tuple(int(s) for _, s in pairs)
        if s2[0] < 0:
            s2 = tuple(-x for x in s2)
        return v2, s2

    verified_sets = []
    dH_int = [0] * V
    for oc in cert["orbits"]:
        sz = int(oc["sz"])
        assert sz >= 3 and sz % 2 == 1
        orbs_raw = oc["orbs"]
        sgns_raw = oc["signs"]
        orb_pairs = set()
        for ar, sg in zip(orbs_raw, sgns_raw):
            assert len(ar) == sz and len(sg) == sz and all(s in (-1, 1) for s in sg)
            assert ar == sorted(ar) and len(set(ar)) == sz and sg[0] == 1
            orb_pairs.add((tuple(ar), tuple(sg)))
        m_orb = len(orb_pairs)
        assert 24 % m_orb == 0 and len(orbs_raw) == m_orb
        ar0, sg0 = orbs_raw[0], sgns_raw[0]
        assert {_cst([int(ptab[pi, v]) for v in ar0], sg0) for pi in range(24)} == orb_pairs
        lam_raw = int(round(float(oc["lam"]) * W_SCALE))
        lam_int = max(0, (lam_raw // m_orb) * m_orb)
        if lam_int == 0:
            continue
        c_int = lam_int // m_orb
        pen_exact += Fr(lam_int * (sz - 1), W_SCALE)
        for vs_c, ss_c in orb_pairs:
            ar = np.array(vs_c, dtype=np.int32)
            sg = np.array(ss_c, dtype=np.int64)
            verified_sets.append((c_int, ar, sg))
            for vi in vs_c:
                dH_int[vi] += c_int

    rows_q = np.asarray(r_all, dtype=np.int32)
    cols_q = np.asarray(c_all, dtype=np.int32)
    wlo_q = np.asarray(wlo_all, dtype=np.int64)
    whi_q = np.asarray(whi_all, dtype=np.int64)
    wfl_q = np.asarray(wfl_all, dtype=np.float64)

    tmpls = _build_jm_templates_int()
    lam_hi_fl = float(cert["tr_Deff"]) * (1.0 + 3e-7) + 1e-9
    lam_frac = Fr(int(round(lam_hi_fl * (1 << 40))), 1 << 40)
    S_SHIFT = 22
    S_DEN = 1 << S_SHIFT
    L_SHIFT = 42
    L_SCALE = 1 << L_SHIFT
    TOT_SH = W_SHIFT + 2 * S_SHIFT
    sh_g = TOT_SH - 2 * L_SHIFT
    total_cols = 0
    max_rel_eps = Fr(0)

    for _, _, trps in SYT_SHAPES_ZF:
        for trp in trps:
            v_to_cols = [[] for _ in range(V)]
            c_orb, w_norm_sq, s_num_list = [], [], []
            cid_m = 0
            for oi, (pat, st, _) in enumerate(orbits):
                d_oi_fl = float(d_orb_int[oi]) / float(D_SUM)
                for iv in tmpls[pat][trp]:
                    wj = sum(x * x for x in iv)
                    sn = max(1, int(math.floor(S_DEN / math.sqrt(wj * d_oi_fl))))
                    for li, x in enumerate(iv):
                        if x != 0:
                            v_to_cols[st + li].append((cid_m, x))
                    c_orb.append(oi)
                    w_norm_sq.append(wj)
                    s_num_list.append(sn)
                    cid_m += 1
            N_b = cid_m
            total_cols += N_b
            if N_b == 0:
                continue
            delta_frac = [Fr(s_num_list[j] * s_num_list[j] * w_norm_sq[j] * d_orb_int[c_orb[j]], S_DEN * S_DEN * D_SUM) for j in range(N_b)]
            assert min(delta_frac) > Fr(1, 2)

            max_sl = max((len(x) for x in v_to_cols), default=0)
            sl_c = np.full((max_sl, V), -1, dtype=np.int32)
            sl_x = np.zeros((max_sl, V), dtype=np.int64)
            for vi, lst in enumerate(v_to_cols):
                for si, (c_id, x_i) in enumerate(lst):
                    sl_c[si, vi] = c_id
                    sl_x[si, vi] = x_i

            acc_lo_hi = np.zeros((N_b, N_b), dtype=np.int64)
            acc_lo_lo = np.zeros((N_b, N_b), dtype=np.int64)
            acc_hi_hi = np.zeros((N_b, N_b), dtype=np.int64)
            acc_hi_lo = np.zeros((N_b, N_b), dtype=np.int64)
            Qb_fl = np.zeros((N_b, N_b), dtype=np.float64)
            MASK_20 = (1 << 20) - 1
            chunk_e = 250000
            for e0 in range(0, len(rows_q), chunk_e):
                e1 = min(len(rows_q), e0 + chunk_e)
                rq = rows_q[e0:e1]
                cq = cols_q[e0:e1]
                wlo_c = wlo_q[e0:e1]
                whi_c = whi_q[e0:e1]
                wfl_c = wfl_q[e0:e1]
                for s1 in range(max_sl):
                    c1 = sl_c[s1, rq]
                    ok1 = c1 >= 0
                    if not np.any(ok1):
                        continue
                    r_s, k_s = rq[ok1], cq[ok1]
                    x1, c1_s = sl_x[s1, r_s], c1[ok1]
                    wl1, wh1, wf1 = wlo_c[ok1], whi_c[ok1], wfl_c[ok1]
                    for s2 in range(max_sl):
                        c2_s = sl_c[s2, k_s]
                        ok2 = c2_s >= 0
                        if not np.any(ok2):
                            continue
                        rr, cc = c1_s[ok2], c2_s[ok2]
                        px = x1[ok2] * sl_x[s2, k_s[ok2]]
                        lo_add = np.where(px >= 0, px * wl1[ok2], px * wh1[ok2])
                        hi_add = np.where(px >= 0, px * wh1[ok2], px * wl1[ok2])
                        np.add.at(acc_lo_hi, (rr, cc), lo_add >> 20)
                        np.add.at(acc_lo_lo, (rr, cc), lo_add & MASK_20)
                        np.add.at(acc_hi_hi, (rr, cc), hi_add >> 20)
                        np.add.at(acc_hi_lo, (rr, cc), hi_add & MASK_20)
                        np.add.at(Qb_fl, (rr, cc), px.astype(np.float64) * wf1[ok2])
                acc_lo_hi += acc_lo_lo >> 20; acc_lo_lo &= MASK_20
                acc_hi_hi += acc_hi_lo >> 20; acc_hi_lo &= MASK_20
                assert int(np.max(np.abs(acc_lo_hi))) < (1 << 58) and int(np.max(np.abs(acc_hi_hi))) < (1 << 58)

            big_sets = []
            for idx_s, (c_int, ar, sg) in enumerate(verified_sets):
                z = np.zeros(N_b, dtype=np.int64)
                for s1 in range(max_sl):
                    cs = sl_c[s1, ar]
                    ok = cs >= 0
                    if np.any(ok):
                        np.add.at(z, cs[ok], sg[ok] * sl_x[s1, ar[ok]])
                nz = np.flatnonzero(z)
                if len(nz) == 0:
                    continue
                zn = z[nz]
                zf = zn.astype(np.float64)
                ix = np.ix_(nz, nz)
                Qb_fl[ix] -= (float(c_int) / float(W_SCALE)) * np.outer(zf, zf)
                max_z = int(np.max(np.abs(zn)))
                if int(c_int) * max_z * max_z < (1 << 60):
                    outer_i64 = int(c_int) * (zn[:, None] * zn[None, :])
                    oh = outer_i64 >> 20
                    ol = outer_i64 & MASK_20
                    acc_lo_hi[ix] -= oh; acc_lo_lo[ix] -= ol
                    acc_hi_hi[ix] -= oh; acc_hi_lo[ix] -= ol
                    if (idx_s & 511) == 511:
                        acc_lo_hi += acc_lo_lo >> 20; acc_lo_lo &= MASK_20
                        acc_hi_hi += acc_hi_lo >> 20; acc_hi_lo &= MASK_20
                else:
                    big_sets.append((c_int, ix, zn))

            acc_lo_hi += acc_lo_lo >> 20; acc_lo_lo &= MASK_20
            acc_hi_hi += acc_hi_lo >> 20; acc_hi_lo &= MASK_20
            Qb_lo_obj = (acc_lo_hi.astype(object) << 20) + acc_lo_lo.astype(object)
            Qb_hi_obj = (acc_hi_hi.astype(object) << 20) + acc_hi_lo.astype(object)

            if any(dH_int):
                dH_obj = np.asarray(dH_int, dtype=object)
                for s1 in range(max_sl):
                    c1 = sl_c[s1]
                    vi_ok = np.flatnonzero(c1 >= 0)
                    if len(vi_ok) == 0:
                        continue
                    x1 = sl_x[s1, vi_ok].astype(object)
                    c1v = c1[vi_ok]
                    dhv = dH_obj[vi_ok]
                    for s2 in range(max_sl):
                        c2v = sl_c[s2, vi_ok]
                        ok2 = c2v >= 0
                        if not np.any(ok2):
                            continue
                        for r_i, c_i, av in zip(c1v[ok2], c2v[ok2], x1[ok2] * sl_x[s2, vi_ok[ok2]].astype(object) * dhv[ok2]):
                            Qb_lo_obj[int(r_i), int(c_i)] += av
                            Qb_hi_obj[int(r_i), int(c_i)] += av
                            Qb_fl[int(r_i), int(c_i)] += float(av) / float(W_SCALE)

            for c_int, ix, zn in big_sets:
                outer_int = (int(c_int) * zn.astype(object)[:, None]) * zn.astype(object)[None, :]
                Qb_lo_obj[ix] -= outer_int
                Qb_hi_obj[ix] -= outer_int

            s_fl = np.array(s_num_list, dtype=np.float64) / float(S_DEN)
            Mb_fl = (Qb_fl * s_fl[:, None]) * s_fl[None, :]
            Mb_fl = 0.5 * (Mb_fl + Mb_fl.T)
            Mb_fl[np.arange(N_b), np.arange(N_b)] += float(lam_frac) * np.array([float(df) for df in delta_frac])
            L_fl = np.linalg.cholesky(Mb_fl)
            L_i64 = np.rint(L_fl * L_SCALE).astype(np.int64)
            assert bool(np.all(np.diag(L_i64) > 0)) and bool(np.all(np.triu(L_i64, 1) == 0))

            sn_arr = np.array(s_num_list, dtype=object)
            use_ozaki = N_b > 2400
            if not use_ozaki:
                HALF_SH = 21
                MASK_LO = (1 << HALF_SH) - 1
                L_lo = np.ascontiguousarray(L_i64 & MASK_LO)
                L_hi = np.ascontiguousarray(L_i64 >> HALF_SH)
                L_lo_T = np.ascontiguousarray(L_lo.T)
                L_hi_T = np.ascontiguousarray(L_hi.T)
                assert int(np.max(np.abs(L_hi))) * int(np.max(np.abs(L_lo))) * N_b < (1 << 62)

            def _audit_strip(r0: int):
                r1 = min(N_b, r0 + 128)
                if not use_ozaki:
                    LLT_sub = (
                        ((L_hi[r0:r1, :r1] @ L_hi_T[:r1, :]).astype(object) << (2 * HALF_SH))
                        + (((L_hi[r0:r1, :r1] @ L_lo_T[:r1, :]).astype(object) + (L_lo[r0:r1, :r1] @ L_hi_T[:r1, :]).astype(object)) << HALF_SH)
                        + (L_lo[r0:r1, :r1] @ L_lo_T[:r1, :]).astype(object)
                    )
                else:
                    LLT_sub = _exact_ozaki_llt_row_strip(L_i64, r0, r1)
                S_sub = sn_arr[r0:r1, None] * sn_arr[None, :]
                T_lo_sub = S_sub * Qb_lo_obj[r0:r1]
                T_hi_sub = S_sub * Qb_hi_obj[r0:r1]
                for loc_i, i in enumerate(range(r0, r1)):
                    df = lam_frac * delta_frac[i]
                    T_lo_sub[loc_i, i] += (df.numerator << TOT_SH) // df.denominator
                    T_hi_sub[loc_i, i] += ((df.numerator << TOT_SH) + df.denominator - 1) // df.denominator
                G_sub = LLT_sub << sh_g
                err_sub = np.maximum(np.abs(G_sub - T_lo_sub), np.abs(G_sub - T_hi_sub))
                r_sums = np.sum(err_sub, axis=1)
                strip_max = Fr(0)
                worst_loc = 0
                for loc_i, i in enumerate(range(r0, r1)):
                    re = Fr(int(r_sums[loc_i]), 1 << TOT_SH) / delta_frac[i]
                    if re > strip_max:
                        strip_max = re
                        worst_loc = loc_i
                return strip_max, r0 + worst_loc, (LLT_sub[worst_loc].copy() if use_ozaki else None)

            strips = list(range(0, N_b, 128))
            if N_b > 512 and not use_ozaki:
                with ThreadPoolExecutor(max_workers=min(len(strips), 8)) as ex:
                    res_strips = list(ex.map(_audit_strip, strips))
            else:
                res_strips = [_audit_strip(r0) for r0 in strips]
            block_rel_eps, worst_i_blk, worst_llt_row = max(
                res_strips, key=lambda t: t[0], default=(Fr(0), 0, None)
            )
            if use_ozaki and worst_llt_row is not None:
                k_top = worst_i_blk + 1
                L_row_obj = L_i64[worst_i_blk, :k_top].astype(object)
                exact_row = L_row_obj @ L_i64[:, :k_top].astype(object).T
                assert bool(np.array_equal(worst_llt_row, exact_row))
            if block_rel_eps > max_rel_eps:
                max_rel_eps = block_rel_eps

    assert total_cols == V
    tot_cert = lam_frac + max_rel_eps + pen_exact
    margin = Fr(1, 2) - Fr(1, 4) * tot_cert - Fr(7, 15)
    assert margin > 0
    print(f"  [PASS 3D {lbl}] 1S HJ_sym^[{K}] <= {n} (c4={n_c4_ver}, lc5={n_lc5_ver}, par={len(cert['orbits'])}): tot={float(tot_cert):.8f} < 2/15 (mgn=+{float(margin):.3e}) [{time.perf_counter()-t0:.2f}s]", flush=True)


def main() -> None:
    t0 = time.perf_counter()
    only_n58 = "--only-n58" in sys.argv[1:]
    print("=" * 94, flush=True)
    print("=== ZERO-FLOAT INDEPENDENT AUDIT OF WAVE-6 HJ(4, 2) SUB-67 & SYMMETRIC BRACKETS ===", flush=True)
    print("=" * 94, flush=True)
    run_self_tests()
    if only_n58:
        verify_3d_signed_cert(CERT_DIR / "CERT_HJsym42_3D_SIGNED_K22_n58.json")
    else:
        verify_d6_sub67_brackets([
            CERT_DIR / "CERT_HJ42_D6_BRACKET_K66_n87.json",
            CERT_DIR / "CERT_HJ42_D6_BRACKET_K60_n99.json",
        ])
        verify_bw20_dp_194(CERT_DIR / "CERT_HJsym42_BW20_DP_K20_n194.json")
        verify_3d_signed_cert(CERT_DIR / "CERT_HJsym42_3D_SIGNED_K25_n44.json")
        verify_3d_signed_cert(CERT_DIR / "CERT_HJsym42_3D_SIGNED_K22_n58.json")
    print("=" * 94, flush=True)
    print(f"ALL WAVE-6 HJ(4, 2) BRACKET AUDITS PASSED IN {time.perf_counter()-t0:.2f}s!", flush=True)
    print("=" * 94, flush=True)


if __name__ == "__main__":
    main()
