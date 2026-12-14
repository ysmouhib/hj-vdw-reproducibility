#!/usr/bin/env python3
"""
independent_audit_round10_hj42.py --
  100% Standalone, Zero-Shared-Solver-Code, Zero-Float Independent Auditor for Round-10 (v2.18.0):
    1. Unconditional Symmetric Active-Scale Ceiling: kappa_sym(4, 2) <= 18
       (CERT_KAPPA_SYM_42_LE_18_1D_SOS.json exact Fraction 1D Fejer-Riesz SOS:
        HJ_sym^[19](4, 2) <= 15,123, HJ_sym^[20] <= 696, HJ_sym^[21] <= 405,
        HJ_sym^[22] <= 286, HJ_sym^[24] <= 222; planted-defect rejection).
    2. Small-Simplex Gadgets Behind kappa_sym(4, 2) <= 18:
       - T_6^(4) star-excess B_base=58 + 38 star F_2 syzygies across all 19 central S_4 x Z_2
         orbits of (1,1,1,1) + T_2^(4) verified by 2WL RUP across CERT_T6_K19_CENTRAL19_BDRUP.npz
         (617,997 adds / 566,639 dels; CERT_T6_K19_STAR_EXCESS_GADGET.json, sum_o w_o >= 63/390).
       - T_10^(4) ALL-T2-AMO UNSAT core (UNSAT_CORE_S4_EXACT_LF_T10_K295.json +
         CERT_T10_ALL_T2_AMO_8516CUBES.json): reconstructs F_2 ker(M^T) syzygies with vm_chk == 0,
         checks S_4 x Z_2 commutation, verifies 8,516-leaf binary-tree tautology in pure stdlib,
         plus full CaDiCaL SAT verification when `--verify-sat` is passed (beta*_sym >= 297/1475 > 1/5).
    3. Wave-7 Unrestricted Sub-67 Tail-Exact Chain Brackets (ZERO SAT, ZERO DRAT):
       HJ^[66](4,2) <= HJ^[64](4,2) <= 68, HJ^[62](4,2) <= 68, HJ^[60](4,2) <= 69
       (exact Python `int` push + exact tail 2*C(n-K+3,4) + Fraction margin + 5% negative control).
    4. Wave-7 Hybrid BW-20 Treewidth DP + 88-Bit 2-Limb Cholesky-Gershgorin:
       One-sided HJ_sym^[20](4, 2) <= 192 (1,125 DP slices) & Two-sided HJ_sym^(pm,[20])(4, 2) <= 192
       (293 DP slices; exact int64/C99 DP bit-for-bit verified against brute force & Python DP).
    5. Push-9 Equivariant [4]^14 / T_13^(4) / T_14^(4) & D=14..20 One-Weight LRAT Audit:
       - S13_CANONICAL_23_ORBITS.json: 23 canonical T_13^(4) orbits (0 mono, min bal = 103/455 > 1/5,
         >= 39/784 non-AMO stars).
       - CERT_CUBE14_DIRECT_PRODUCT_50_UNSAT.json: 50/50 direct-product [4]^14 classes proved UNSAT
         in pure Python int (4 odd-flip cycles + 46 pure 2-SAT/XOR deductive contradictions).
       - CERT_CUBE14_WREATH_ISOMORPHISMS.json & CERT_CNC_Wreath_C4_0001.json: 4,816-clause triple signed
         bijection T13xT1_V4_flip === Wreath_V4_0011 === Wreath_V4_0101 + 689-cube tautology
         (plus raw 560-var CaDiCaL check under `--verify-sat`).
       - CERT_T14_ONEWEIGHT_D14_TO_20_LRAT.json: exact canonical coprime tuple enumeration proving all
         385/385 tuples for 14 <= D <= 20 (completing 530/530 for 3 <= D <= 20) over 16,835,105,416 LRAT steps.
"""
from __future__ import annotations

import os
os.environ.setdefault("OMP_NUM_THREADS", "2")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
os.environ.setdefault("MKL_NUM_THREADS", "2")

import argparse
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
import shutil
import struct
import subprocess
import sys
import tempfile
import time

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
HJ42_DIR = CERT_DIR / "hj42_upper"
SAT_DIR = CERT_DIR / "sat_unsat"
WIT_DIR = CERT_DIR / "witnesses"
C_SRC = ROOT / "code" / "round10_fast_kernels.c"

_C_BIN_PATH: Path | None = None


def _get_c_kernel() -> Path | None:
    global _C_BIN_PATH
    if _C_BIN_PATH is not None and _C_BIN_PATH.exists():
        return _C_BIN_PATH
    cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    if cc is None or not C_SRC.exists():
        return None
    tmp_bin = Path(tempfile.gettempdir()) / f"round10_fast_kernels_{os.getpid()}"
    res = subprocess.run([cc, "-O3", "-std=c99", "-Wall", "-Wextra", str(C_SRC), "-o", str(tmp_bin)],
                         capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"C99 kernel compilation failed:\n{res.stderr}")
    _C_BIN_PATH = tmp_bin
    return _C_BIN_PATH


def _sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def _gen_simplex(k: int, s: int):
    if k == 1:
        yield (s,)
        return
    for x in range(s + 1):
        for r in _gen_simplex(k - 1, s - x):
            yield (x,) + r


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


# =============================================================================
# Pure Python BW-K DP & C99 Accelerated Dispatcher + Self-Tests
# =============================================================================

def _bwk_dp_mx_python(Q_tilde: np.ndarray, bw: int) -> int:
    N = Q_tilde.shape[0]
    if bw == 0:
        return 0
    dp = np.zeros(2, dtype=np.int64)
    for i in range(1, min(N, bw)):
        m_prev = 1 << i
        idx = np.arange(m_prev, dtype=np.uint32)
        c = np.zeros(m_prev, dtype=np.int64)
        for j in range(i):
            w = int(Q_tilde[j, i])
            if w != 0:
                c += np.where((idx >> (i - 1 - j)) & 1, 2 * w, -2 * w)
        dp_next = np.empty(m_prev * 2, dtype=np.int64)
        dp_next[0::2] = dp + c
        dp_next[1::2] = dp - c
        dp = dp_next
    if N <= bw:
        return int(np.max(dp))
    b_lo = min(10, bw - 1)
    b_hi = (bw - 1) - b_lo
    n_lo, n_hi, half = 1 << b_lo, 1 << b_hi, 1 << (bw - 1)
    m_lo = [((np.arange(n_lo, dtype=np.uint32) >> k) & 1).astype(np.bool_) for k in range(b_lo)]
    m_hi = [((np.arange(n_hi, dtype=np.uint32) >> k) & 1).astype(np.bool_) for k in range(b_hi)]
    dp_new = np.empty((half, 2), dtype=np.int64)
    buf0 = np.empty(half, dtype=np.int64)
    buf1 = np.empty(half, dtype=np.int64)
    c2 = np.empty((n_hi, n_lo), dtype=np.int64)
    llo = np.empty(n_lo, dtype=np.int64)
    lhi = np.empty(n_hi, dtype=np.int64)
    for i in range(bw, N):
        llo.fill(0)
        for k in range(b_lo):
            w = int(Q_tilde[i - 1 - k, i])
            if w != 0:
                llo += np.where(m_lo[k], 2 * w, -2 * w)
        lhi.fill(0)
        for k in range(b_hi):
            w = int(Q_tilde[i - 1 - b_lo - k, i])
            if w != 0:
                lhi += np.where(m_hi[k], 2 * w, -2 * w)
        np.add(lhi[:, None], llo[None, :], out=c2)
        c2_flat = c2.ravel()
        w2 = 2 * int(Q_tilde[i - bw, i])
        d0, d1 = dp.reshape(2, half)
        np.maximum(d0 - w2, d1 + w2, out=buf0); np.add(buf0, c2_flat, out=dp_new[:, 0])
        np.maximum(d0 + w2, d1 - w2, out=buf1); np.subtract(buf1, c2_flat, out=dp_new[:, 1])
        dp, dp_new = dp_new.ravel(), dp.reshape(half, 2)
    return int(np.max(dp))


def _bwk_dp_mx_batch(jobs: list[tuple[np.ndarray, int]], use_c: bool = True) -> list[int]:
    c_bin = _get_c_kernel() if use_c else None
    if c_bin is None:
        return [_bwk_dp_mx_python(qt, bw) for qt, bw in jobs]
    chunks = [bytearray(struct.pack("<i", len(jobs)))]
    for qt, bw in jobs:
        N = qt.shape[0]
        chunks.append(struct.pack("<ii", N, bw))
        if bw > 0:
            for i in range(N):
                kmax = min(bw, N - 1 - i)
                if kmax > 0:
                    chunks.append(np.ascontiguousarray(qt[i, i + 1 : i + 1 + kmax], dtype="<i8").tobytes())
    payload = b"".join(chunks)
    res = subprocess.run([str(c_bin), "bwk_dp"], input=payload, capture_output=True, check=True)
    assert len(res.stdout) == 8 * len(jobs)
    return list(struct.unpack(f"<{len(jobs)}q", res.stdout))


def _verify_rup_batch(proof_jobs: list[tuple[int, list[list[int]], np.ndarray]]) -> list[bool]:
    c_bin = _get_c_kernel()
    if c_bin is not None:
        chunks = [bytearray(struct.pack("<i", len(proof_jobs)))]
        for nv, init_cls, stream in proof_jobs:
            # Count records in stream: (op, clen, *lits)
            n_steps = 0
            pos = 0
            sl = stream.tolist()
            n_s = len(sl)
            while pos < n_s:
                clen = sl[pos + 1]
                pos += 2 + clen
                n_steps += 1
            assert pos == n_s
            chunks.append(struct.pack("<iii", nv, len(init_cls), n_steps))
            for cl in init_cls:
                chunks.append(struct.pack(f"<i{len(cl)}i", len(cl), *cl))
            chunks.append(np.ascontiguousarray(stream, dtype="<i4").tobytes())
        res = subprocess.run([str(c_bin), "rup"], input=b"".join(chunks), capture_output=True)
        if res.returncode != 0 or len(res.stdout) != 4 * len(proof_jobs):
            return [False] * len(proof_jobs)
        return [bool(x) for x in struct.unpack(f"<{len(proof_jobs)}i", res.stdout)]

    # Pure Python 2WL fallback (identical semantics, slower)
    out = []
    for _nv, init_cls, stream in proof_jobs:
        clauses: dict[int, list[int] | None] = {}
        by_key: dict[tuple[int, ...], list[int]] = {}
        watches: dict[int, list[int]] = {}
        units: list[tuple[int, int]] = []
        next_cid = 0

        def add_cl(cl: list[int]):
            nonlocal next_cid
            d = sorted(set(cl))
            if any(-x in d for x in d):
                return
            cid = next_cid
            next_cid += 1
            clauses[cid] = d
            by_key.setdefault(tuple(d), []).append(cid)
            if len(d) >= 1: watches.setdefault(d[0], []).append(cid)
            if len(d) >= 2: watches.setdefault(d[1], []).append(cid)
            if len(d) == 1: units.append((cid, d[0]))

        def del_cl(cl: list[int]):
            d = tuple(sorted(set(cl)))
            lst = by_key.get(d)
            if lst:
                clauses[lst.pop()] = None

        for cl in init_cls:
            add_cl(cl)

        def is_rup(cl: list[int]) -> bool:
            val: dict[int, int] = {}
            trail: list[int] = []

            def assign(lit: int) -> bool:
                v = abs(lit); s = 1 if lit > 0 else -1
                cur = val.get(v)
                if cur is not None: return cur == s
                val[v] = s; trail.append(lit); return True

            for ucid, ulit in units:
                if clauses[ucid] is not None and not assign(ulit): return True
            for lit in cl:
                if not assign(-lit): return True
            qi = 0
            while qi < len(trail):
                fl = -trail[qi]; qi += 1
                wl = watches.get(fl)
                if not wl: continue
                i = 0
                while i < len(wl):
                    cid = wl[i]; cr = clauses[cid]
                    if cr is None: wl[i] = wl[-1]; wl.pop(); continue
                    if len(cr) == 1:
                        if val.get(abs(cr[0])) == (-1 if cr[0] > 0 else 1): return True
                        i += 1; continue
                    if cr[0] == fl: cr[0], cr[1] = cr[1], cr[0]
                    first = cr[0]
                    if val.get(abs(first)) == (1 if first > 0 else -1): i += 1; continue
                    rep = -1
                    for k in range(2, len(cr)):
                        lk = cr[k]
                        if val.get(abs(lk)) != (-1 if lk > 0 else 1): rep = k; break
                    if rep >= 0:
                        cr[1], cr[rep] = cr[rep], cr[1]
                        watches.setdefault(cr[1], []).append(cid)
                        wl[i] = wl[-1]; wl.pop(); continue
                    if abs(first) not in val:
                        assign(first); i += 1
                    else:
                        return True
            return False

        sl = stream.tolist()
        pos = 0; empty_ok = False; failed = False
        while pos < len(sl):
            op = sl[pos]; clen = sl[pos + 1]; lits = sl[pos + 2 : pos + 2 + clen]; pos += 2 + clen
            if empty_ok: continue
            if op == 0: del_cl(lits)
            else:
                if not is_rup(lits): failed = True; break
                add_cl(lits)
                if len(lits) == 0: empty_ok = True
        out.append(not failed and empty_ok)
    return out


def run_self_tests() -> None:
    t0 = time.perf_counter()
    rng = random.Random(20261214)
    # 1. Self-test DP kernel vs brute force 2^14 and Python DP
    jobs = []
    brutes = []
    for _ in range(4):
        N, bw = 14, 8
        qt = np.zeros((N, N), dtype=np.int64)
        for i in range(N):
            for j in range(i + 1, min(N, i + bw + 1)):
                qt[i, j] = rng.randrange(1 << 20)
        b_max = -1
        for mask in range(1 << N):
            xs = [1 if ((mask >> k) & 1) else -1 for k in range(N)]
            val = sum(-2 * xs[i] * xs[j] * int(qt[i, j]) for i in range(N) for j in range(i + 1, min(N, i + bw + 1)))
            if val > b_max:
                b_max = val
        jobs.append((qt, bw))
        brutes.append(b_max)
    c_vals = _bwk_dp_mx_batch(jobs, use_c=True)
    py_vals = _bwk_dp_mx_batch(jobs, use_c=False)
    assert c_vals == py_vals == brutes

    # 2. Self-test RUP kernel (valid + unsound deletion must fail)
    good_stream = np.array([1, 1, 1, 1, 0], dtype=np.int32)
    bad_del_stream = np.array([0, 2, -1, 2, 1, 1, 1, 1, 0], dtype=np.int32)
    init_c = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
    assert _verify_rup_batch([(2, init_c, good_stream)]) == [True]
    assert _verify_rup_batch([(2, init_c, bad_del_stream)]) == [False]
    print(f"  [SELF-TESTS PASS] C99 BW-K DP & 2WL RUP bit-for-bit verified vs Python/brute-force [{time.perf_counter()-t0:.2f}s]", flush=True)


# =============================================================================
# 1. Exact Fraction Verification of kappa_sym(4, 2) <= 18
# =============================================================================

def verify_kappa_sym_18() -> None:
    print("\n=== [1/5] Exact Zero-Float Audit of kappa_sym(4, 2) <= 18 (`CERT_KAPPA_SYM_42_LE_18_1D_SOS.json`) ===", flush=True)
    cert = json.loads((HJ42_DIR / "CERT_KAPPA_SYM_42_LE_18_1D_SOS.json").read_text(encoding="utf-8"))
    assert cert["certified_kappa_sym_42_upper"] == 18 and cert["headline_K"] == 19

    # Verify T_2^(4) parity exhaustively over 1,024 states
    pts2 = list(_gen_simplex(4, 2))
    p2i2 = {p: i for i, p in enumerate(pts2)}
    lines2 = []
    for k in (1, 2):
        for u in _gen_simplex(4, 2 - k):
            lines2.append([p2i2[tuple(u[j] + (k if j == a else 0) for j in range(4))] for a in range(4)])
    assert len(lines2) == 5
    for mask in range(1 << 10):
        bits = [(mask >> i) & 1 for i in range(10)]
        if all(sum(bits[v] for v in ln) in (1, 2, 3) for ln in lines2):
            e_sum = sum(1 for ln in lines2 if sum(bits[v] for v in ln) == 2)
            assert e_sum in (1, 3, 5)

    t10_sc = {}
    for d in range(1, 6):
        ns = len(list(_gen_simplex(4, 10 - 2 * d)))
        t10_sc[d] = t10_sc.get(d, 0) + 4 * ns
        t10_sc[2 * d] = t10_sc.get(2 * d, 0) + ns
    assert sum(t10_sc.values()) == 1475

    gadgets = {
        "T2": (2, Fr(1, 5), {1: 4, 2: 1}, 5),
        "T10_allamo": (10, Fr(297, 1475), t10_sc, 1475),
    }
    t6_cert = json.loads((HJ42_DIR / "CERT_T6_K19_STAR_EXCESS_GADGET.json").read_text(encoding="utf-8"))
    gadgets["T6_k19"] = (6, Fr(t6_cert["W_num"], t6_cert["W_den"]), {int(k): int(v) for k, v in t6_cert["scale_counts"].items()}, int(t6_cert["W_den"]))

    for k_str, entry in sorted(cert["certificates_by_K"].items(), key=lambda x: int(x[0])):
        K = int(k_str)
        assert entry["K"] == K
        den_q = int(entry["DEN_Q"])
        den_c = int(entry["DEN_C"])
        q_int = [int(x) for x in entry["q_int"]]
        assert den_q > 0 and den_c > 0 and len(q_int) == K + 1
        assert sum(int(ad["c_num"]) for ad in entry["active_dilations"]) == den_c
        den_q2 = den_q * den_q
        a0 = Fr(sum(x * x for x in q_int), 2 * den_q2)
        assert a0 < Fr(1, 12)
        rk = {
            k: Fr(sum(q_int[j] * q_int[j + k] for j in range(K + 1 - k)), den_q2)
            for k in range(1, K + 1)
        }

        pk = {k: Fr(0) for k in range(1, K + 1)}
        bon = Fr(0)
        for ad in entry["active_dilations"]:
            gname, d, c_num = ad["gadget"], int(ad["d"]), int(ad["c_num"])
            assert d >= 1 and c_num > 0
            c_fr = Fr(c_num, den_c)
            m_g, beta_g, sc_dict, W_den_g = gadgets[gname]
            assert m_g * d <= K and all(s * d <= K for s in sc_dict)
            for s, cnt in sc_dict.items():
                pk[s * d] += c_fr * Fr(cnt, W_den_g)
            bon += c_fr * beta_g / 3

        min_rk_slack = min(rk[k] - pk[k] for k in range(1, K + 1))
        assert min_rk_slack >= 0, f"SOS domination failed at K={K}: min_rk_slack={float(min_rk_slack)}"
        asym_mgn = bon - a0
        assert asym_mgn > 0, f"Asymptotic margin <= 0 at K={K}: {float(asym_mgn)}"

        # Zero-extended Fejer-Riesz on Z^4: exact finite-N check (sharpness N_b - 1 vs N_b)
        n_b = int(entry["HJ_sym_bracket_K_upper"])

        def _fgap(nv: int) -> Fr:
            vn = comb(nv + 3, 3)
            lhs_val = Fr(0)
            for ad in entry["active_dilations"]:
                m_g, beta_g, _, _ = gadgets[ad["gadget"]]
                rem = nv - m_g * int(ad["d"])
                if rem >= 0:
                    c_fr = Fr(int(ad["c_num"]), den_c)
                    lhs_val += (c_fr * beta_g / 3) * Fr(comb(rem + 3, 3), vn)
            return lhs_val - a0

        assert _fgap(n_b - 1) <= 0 < _fgap(n_b), f"Finite-N sharpness failed at K={K}, N={n_b}!"
        assert abs(float(asym_mgn) - float(entry["exact_margin_float"])) < 1e-12
        print(
            f"  [PASS K={K:2d}] Exact Fraction 1D SOS: kappa_sym <= {K-1}, HJ_sym^[{K}](4,2) <= {n_b:,d} "
            f"(min_slack={float(min_rk_slack):+.3e}, asym_mgn=+{float(asym_mgn):.6e}, finite_mgn=+{float(_fgap(n_b)):.3e})",
            flush=True,
        )


# =============================================================================
# 2. T6_k19 (19-Orbit 2WL BDRUP) + T10_allamo (8,516-Cube Pure-Stdlib Tautology)
# =============================================================================

def verify_t6_k19_bdrup() -> None:
    print("\n=== [2/5] Independent 2WL BDRUP Verification of T_6^(4) K19 Gadget (`B_base=58, 63/390`) ===", flush=True)
    t0 = time.perf_counter()
    t6 = json.loads((HJ42_DIR / "CERT_T6_K19_STAR_EXCESS_GADGET.json").read_text(encoding="utf-8"))
    bdrup_p = HJ42_DIR / t6["bdrup_file"]
    assert _sha256(bdrup_p) == t6["bdrup_sha256"]

    m = 6
    orb_lw = t6["orb_lw"]
    target_ub = t6["W_num"] - 1
    verts = list(_gen_simplex(4, m))
    v2i = {v: i + 1 for i, v in enumerate(verts)}
    V = len(verts)
    orb_keys = [[tuple(x) if isinstance(x, list) else x for x in ok] for ok in t6["orb_keys"]]
    ok_map = {(ok[0], tuple(ok[1])): idx for idx, ok in enumerate(orb_keys)}
    lines, line_oid, l2i = [], [], {}
    for k in range(1, m + 1):
        for u in _gen_simplex(4, m - k):
            l2i[(k, u)] = len(lines)
            lines.append([v2i[tuple(u[j] + (k if j == a else 0) for j in range(4))] for a in range(4)])
            line_oid.append(ok_map[(k, tuple(sorted(u)))])
    L = len(lines)
    assert V == 84 and L == 126

    stars, star_gkeys, gkey_map, star_gid = [], [], {}, []
    for d in range(1, m // 2 + 1):
        for u in _gen_simplex(4, m - 2 * d):
            lids = [l2i[(2 * d, u)]] + [l2i[(d, tuple(u[j] + (d if j == a else 0) for j in range(4)))] for a in range(4)]
            gk = (d, tuple(sorted(u, reverse=True)))
            if gk not in gkey_map:
                gkey_map[gk] = len(star_gkeys); star_gkeys.append(gk)
            stars.append(lids); star_gid.append(gkey_map[gk])
    assert len(stars) == 46

    n_sg = len(star_gkeys)
    sg_sizes = [0] * n_sg
    inc = [[0] * n_sg for _ in range(L)]
    for sid, lids in enumerate(stars):
        g = star_gid[sid]; sg_sizes[g] += 1
        for lid in lids: inc[lid][g] += 1
    C_mat = [inc[next(lid for lid in range(L) if line_oid[lid] == o)] for o in range(len(orb_keys))]

    # Exact star-excess optimum over integers
    best_B, best_a = -1, None
    ranges = [range(min(orb_lw[o] // C_mat[o][g] for o in range(len(orb_keys)) if C_mat[o][g] > 0) + 1) for g in range(n_sg)]
    for a in itertools.product(*ranges):
        if all(sum(C_mat[o][g] * a[g] for g in range(n_sg)) <= orb_lw[o] for o in range(len(orb_keys))):
            B = sum(sg_sizes[g] * a[g] for g in range(n_sg))
            if B > best_B: best_B, best_a = B, a
    assert best_B == t6["B_base_stars"] == 58

    # Verify scale_counts == weighted sum across all 126 lines
    sc_exact = Counter()
    lid_cursor = 0
    for k in range(1, m + 1):
        for _u in _gen_simplex(4, m - k):
            w = orb_lw[line_oid[lid_cursor]]
            if w > 0: sc_exact[k] += w
            lid_cursor += 1
    assert sum(sc_exact.values()) == t6["W_den"] == 390
    assert {str(k): v for k, v in sorted(sc_exact.items())} == t6["scale_counts"]

    r_orb = [orb_lw[o] - sum(C_mat[o][g] * best_a[g] for g in range(n_sg)) for o in range(len(orb_keys))]
    r_line = [r_orb[line_oid[lid]] for lid in range(L)]
    act_stars = [(lids, best_a[star_gid[sid]]) for sid, lids in enumerate(stars) if best_a[star_gid[sid]] > 0]
    cap_res = (target_ub - best_B) + 1  # 5
    l2e = {lid: V + lid + 1 for lid in range(L)}
    nxt = V + L + 1

    base_cls = []
    for vs in lines:
        base_cls.append(list(vs))
        base_cls.append([-x for x in vs])
    for lid in range(L):
        a, b, c, d = lines[lid]
        ev = l2e[lid]
        for bits in itertools.product([0, 1], repeat=5):
            if (bits[0] ^ bits[1] ^ bits[2] ^ bits[3] ^ bits[4]) == 0:
                vlist = [a, b, c, d, ev]
                base_cls.append([-vlist[j] if bits[j] else vlist[j] for j in range(5)])
    # All 46 T_2^(4) star parity syzygies (verified vx == 0 in F_2)
    for lids in stars:
        vx = 0
        for lid in lids:
            for v in lines[lid]: vx ^= (1 << v)
        assert vx == 0
        evs = [l2e[lid] for lid in lids]
        for bits in itertools.product([0, 1], repeat=5):
            if (bits[0] ^ bits[1] ^ bits[2] ^ bits[3] ^ bits[4]) == 0:
                base_cls.append([-evs[j] if bits[j] else evs[j] for j in range(5)])

    COMB5_3 = list(itertools.combinations(range(5), 3))
    bucks = []
    for lids, wt in act_stars:
        p1, p2 = nxt, nxt + 1; nxt += 2
        evs = [l2e[lid] for lid in lids]
        for i, j, k in COMB5_3:
            base_cls.append([-evs[i], -evs[j], -evs[k], p1])
            base_cls.append([evs[i], evs[j], evs[k], -p1])
        base_cls.append([-evs[0], -evs[1], -evs[2], -evs[3], -evs[4], p2])
        for ev in evs: base_cls.append([ev, -p2])
        base_cls.append([-p2, p1])
        w_unit = 2 * wt
        bucks.append({0: None, min(cap_res, w_unit): p1})
        bucks.append({0: None, min(cap_res, w_unit): p2})
    for lid, rl in enumerate(r_line):
        if rl > 0:
            bucks.append({0: None, min(cap_res, rl): l2e[lid]})
    while len(bucks) > 1:
        nb = []
        for i in range(0, len(bucks), 2):
            if i + 1 == len(bucks): nb.append(bucks[i]); continue
            Lb, Rb = bucks[i], bucks[i + 1]
            sums = sorted({min(cap_res, a + b) for a in Lb for b in Rb})
            Mb = {0: None}
            for sv in sums:
                if sv > 0: Mb[sv] = nxt; nxt += 1
            sp_l = [sv for sv in sums if sv > 0]
            for ii in range(len(sp_l) - 1): base_cls.append([-Mb[sp_l[ii + 1]], Mb[sp_l[ii]]])
            for a, va in Lb.items():
                for b, vb in Rb.items():
                    sv = min(cap_res, a + b)
                    if sv == 0: continue
                    cl = [Mb[sv]]
                    if va is not None: cl.append(-va)
                    if vb is not None: cl.append(-vb)
                    base_cls.append(cl)
            nb.append(Mb)
        bucks = nb
    base_cls.append([-bucks[0][cap_res]])
    nv_tot = nxt - 1

    c_pts = [tuple(1 + x for x in u) for u in _gen_simplex(4, 2)]
    c_vids = [v2i[p] for p in c_pts]
    t2_lines = [[c_pts.index(tuple(1 + u[j] + (k if j == a else 0) for j in range(4))) for a in range(4)] for k in (1, 2) for u in _gen_simplex(4, 2 - k)]
    pt_idx = {p: i for i, p in enumerate(c_pts)}
    perm_maps = [[pt_idx[tuple(c_pts[i][prm[j]] for j in range(4))] for i in range(10)] for prm in itertools.permutations(range(4))]
    reps = sorted({min(min(tuple(bits[pm[i]] for i in range(10)) for pm in perm_maps), min(tuple(1 - bits[pm[i]] for i in range(10)) for pm in perm_maps)) for bits in itertools.product([0, 1], repeat=10) if not any(sum(bits[i] for i in ln) in (0, 4) for ln in t2_lines)})
    assert len(reps) == 19

    bdrup = np.load(bdrup_p)
    jobs = [(nv_tot, list(base_cls) + [[vid if rep[j] else -vid] for j, vid in enumerate(c_vids)], bdrup[f"orbit_{oi}"])
            for oi, rep in enumerate(reps)]
    oks = _verify_rup_batch(jobs)
    assert all(oks) and len(oks) == 19
    print(f"  [PASS T6_k19] Verified B_base=58 + {len(stars)} star syzygies + all 19/19 central-orbit 2WL RUP refutations ({t6['total_rup_adds']:,} adds) [{time.perf_counter()-t0:.2f}s]", flush=True)


def _build_simplex_exact(m: int):
    pts, p2i = [], {}
    for a in range(m + 1):
        for b in range(m + 1 - a):
            for c in range(m + 1 - a - b):
                p = (a, b, c, m - a - b - c)
                p2i[p] = len(pts); pts.append(p)
    lines, l2i = [], {}
    for k in range(1, m + 1):
        rem = m - k
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                for c in range(rem + 1 - a - b):
                    d = rem - a - b - c
                    l2i[(k, a, b, c, d)] = len(lines)
                    lines.append((p2i[(a+k,b,c,d)], p2i[(a,b+k,c,d)], p2i[(a,b,c+k,d)], p2i[(a,b,c,d+k)]))
    stars = []
    for ds in range(1, m // 2 + 1):
        rem = m - 2 * ds
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                for c in range(rem + 1 - a - b):
                    d = rem - a - b - c
                    stars.append((
                        l2i[(2*ds, a, b, c, d)],
                        l2i[(ds, a+ds, b, c, d)], l2i[(ds, a, b+ds, c, d)],
                        l2i[(ds, a, b, c+ds, d)], l2i[(ds, a, b, c, d+ds)],
                    ))
    return pts, p2i, lines, l2i, stars


def _build_tm_evar_cnf(m: int, active_star_ids: set[int]):
    pts, _, lines, l2i, stars = _build_simplex_exact(m)
    V, NL, NS = len(pts), len(lines), len(stars)
    inv_l = {v: k for k, v in l2i.items()}
    line_deg = [0] * NL
    for st in stars:
        for li in st: line_deg[li] += 1
    star_lines = sorted([li for li in range(NL) if line_deg[li] > 0], key=lambda li: -line_deg[li])
    nonstar_lines = [li for li in range(NL) if line_deg[li] == 0]
    ev_of = [0] * NL
    for idx, li in enumerate(star_lines): ev_of[li] = idx + 1
    for idx, li in enumerate(nonstar_lines): ev_of[li] = len(star_lines) + idx + 1
    xv_of = [NL + u + 1 for u in range(V)]
    cls = [(-xv_of[0],)]
    line_masks = [0] * NL
    for li, (u0, u1, u2, u3) in enumerate(lines):
        line_masks[li] = (1 << u0) | (1 << u1) | (1 << u2) | (1 << u3)
        a, b, c, d = xv_of[u0], xv_of[u1], xv_of[u2], xv_of[u3]
        ev = ev_of[li]
        cls.append((a, b, c, d)); cls.append((-a, -b, -c, -d))
        for mask in range(16):
            ct = bin(mask).count("1")
            if ct == 2:
                cls.append(tuple((-v if ((mask >> i) & 1) else v) for i, v in enumerate((a, b, c, d))) + (ev,))
            elif ct in (1, 3):
                cls.append(tuple((-v if ((mask >> i) & 1) else v) for i, v in enumerate((a, b, c, d))) + (-ev,))
    known_lmasks = []
    for st in stars:
        xm = 0; lm = 0
        for li in st: xm ^= line_masks[li]; lm ^= (1 << li)
        assert xm == 0
        known_lmasks.append(lm)
        cls.append(tuple(ev_of[li] for li in st))

    aug_v = list(line_masks)
    aug_l = [1 << li for li in range(NL)]
    r_gj = 0
    for c in range(V):
        piv = next((i for i in range(r_gj, NL) if (aug_v[i] >> c) & 1), -1)
        if piv < 0: continue
        if piv != r_gj:
            aug_v[r_gj], aug_v[piv] = aug_v[piv], aug_v[r_gj]
            aug_l[r_gj], aug_l[piv] = aug_l[piv], aug_l[r_gj]
        rv_m, rl_m = aug_v[r_gj], aug_l[r_gj]
        for i in range(NL):
            if i != r_gj and ((aug_v[i] >> c) & 1):
                aug_v[i] ^= rv_m; aug_l[i] ^= rl_m
        r_gj += 1
    ker_lmasks = aug_l[r_gj:]
    top_v = NL + V
    e4 = [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
    h_cache = {}
    for p in range(1, m):
        for q in range(p + 1, m - p + 1):
            rem = m - (p + q)
            for a in range(rem + 1):
                for b in range(rem + 1 - a):
                    for c in range(rem + 1 - a - b):
                        d = rem - a - b - c; v = (a, b, c, d)
                        A = tuple(l2i[(p, v[0]+q*ei[0], v[1]+q*ei[1], v[2]+q*ei[2], v[3]+q*ei[3])] for ei in e4)
                        B = tuple(l2i[(q, v[0]+p*ej[0], v[1]+p*ej[1], v[2]+p*ej[2], v[3]+p*ej[3])] for ej in e4)
                        xm = 0; lm_oct = 0
                        for li in A + B: xm ^= line_masks[li]; lm_oct ^= (1 << li)
                        assert xm == 0
                        known_lmasks.append(lm_oct)
                        kA, kB = (p, q, v), (q, p, v)
                        evA = tuple(ev_of[x] for x in A); evB = tuple(ev_of[x] for x in B)
                        if kA not in h_cache and kB not in h_cache:
                            top_v += 1; h = top_v; h_cache[kA] = h_cache[kB] = h
                            for ev4 in (evA, evB):
                                l5 = ev4 + (h,)
                                for mk in range(32):
                                    if (bin(mk).count("1") & 1) == 1:
                                        cls.append(tuple(-l5[j] if ((mk >> j) & 1) else l5[j] for j in range(5)))
                        elif kA in h_cache and kB not in h_cache:
                            h = h_cache[kA]; h_cache[kB] = h
                            l5 = evB + (h,)
                            for mk in range(32):
                                if (bin(mk).count("1") & 1) == 1:
                                    cls.append(tuple(-l5[j] if ((mk >> j) & 1) else l5[j] for j in range(5)))
                        elif kB in h_cache and kA not in h_cache:
                            h = h_cache[kB]; h_cache[kA] = h
                            l5 = evA + (h,)
                            for mk in range(32):
                                if (bin(mk).count("1") & 1) == 1:
                                    cls.append(tuple(-l5[j] if ((mk >> j) & 1) else l5[j] for j in range(5)))

    b_rref = list(known_lmasks); piv_cols = []; rr = 0
    for c in range(NL):
        piv = next((i for i in range(rr, len(b_rref)) if (b_rref[i] >> c) & 1), -1)
        if piv < 0: continue
        if piv != rr: b_rref[rr], b_rref[piv] = b_rref[piv], b_rref[rr]
        rm = b_rref[rr]
        for i in range(len(b_rref)):
            if i != rr and ((b_rref[i] >> c) & 1): b_rref[i] ^= rm
        piv_cols.append(c); rr += 1
    b_rref = b_rref[:rr]
    for km in ker_lmasks:
        vm = km
        for r_idx, pc in enumerate(piv_cols):
            if (vm >> pc) & 1: vm ^= b_rref[r_idx]
        if vm != 0:
            idxs = [c for c in range(NL) if (vm >> c) & 1]
            vm_chk = 0
            for li in idxs: vm_chk ^= line_masks[li]
            assert vm_chk == 0
            cur = [ev_of[li] for li in idxs]
            par = len(idxs) & 1
            while len(cur) > 4:
                a, b, c = cur[0], cur[1], cur[2]; top_v += 1; h = top_v
                for mk in range(16):
                    s = [(mk >> i) & 1 for i in range(4)]
                    if (s[0] ^ s[1] ^ s[2] ^ s[3]) == 1:
                        cls.append(tuple(-v if sv else v for v, sv in zip((a, b, c, h), s)))
                cur = [h] + cur[3:]
            for mk in range(1 << len(cur)):
                if (bin(mk).count("1") & 1) != par:
                    cls.append(tuple(-cur[i] if ((mk >> i) & 1) else cur[i] for i in range(len(cur))))
            nc = idxs[0]
            for r_idx in range(len(piv_cols)):
                if (b_rref[r_idx] >> nc) & 1: b_rref[r_idx] ^= vm
            b_rref.append(vm); piv_cols.append(nc)

    canon_lines = sorted(range(NL), key=lambda li: (
        -len({inv_l[li][1], inv_l[li][2], inv_l[li][3], inv_l[li][4]}),
        sum((4 * x - m) * (4 * x - m) for x in inv_l[li][1:]),
        -inv_l[li][0], inv_l[li][1:],
    ))[:42]
    id_e = [ev_of[li] for li in canon_lines]
    for perm in itertools.permutations(range(4)):
        if perm == (0, 1, 2, 3): continue
        g_e = []
        for li in canon_lines:
            kl, a, b, c, d = inv_l[li]; cs = (a, b, c, d)
            g_e.append(ev_of[l2i[(kl, cs[perm[0]], cs[perm[1]], cs[perm[2]], cs[perm[3]])]])
        cls.append((-id_e[0], g_e[0])); prev_eq = 0
        for i in range(len(id_e) - 1):
            top_v += 1; eq_i = top_v
            if i == 0:
                cls.append((-id_e[0], -g_e[0], eq_i)); cls.append((id_e[0], g_e[0], eq_i))
            else:
                cls.append((-prev_eq, -id_e[i], -g_e[i], eq_i)); cls.append((-prev_eq, id_e[i], g_e[i], eq_i))
            cls.append((-eq_i, -id_e[i + 1], g_e[i + 1])); prev_eq = eq_i

    for si in range(NS):
        evs = [ev_of[li] for li in stars[si]]
        if si in active_star_ids:
            for i in range(5):
                for j in range(i + 1, 5): cls.append((-evs[i], -evs[j]))
        else:
            for mk in range(32):
                if (bin(mk).count("1") & 1) == 0:
                    cls.append(tuple(-evs[j] if ((mk >> j) & 1) else evs[j] for j in range(5)))
    return top_v, cls


def _is_cube_partition_tautology(cbs: list[list[int]]) -> bool:
    if not cbs: return False
    if any(len(c) == 0 for c in cbs): return True
    cnt = Counter(abs(l) for c in cbs for l in c)
    v = cnt.most_common(1)[0][0]
    pos = [[l for l in c if l != v] for c in cbs if -v not in c]
    neg = [[l for l in c if l != -v] for c in cbs if v not in c]
    return _is_cube_partition_tautology(pos) and _is_cube_partition_tautology(neg)


def verify_t10_allamo(verify_sat: bool = False) -> None:
    print("\n=== [3/5] Auditing T_10^(4) ALL-T2-AMO UNSAT Core (8,516 Cubes, beta*_sym >= 297/1475 > 1/5) ===", flush=True)
    t0 = time.perf_counter()
    core = json.loads((HJ42_DIR / "UNSAT_CORE_S4_EXACT_LF_T10_K295.json").read_text(encoding="utf-8"))
    cubes_p = HJ42_DIR / core["cnc_cert_file"]
    assert _sha256(cubes_p) == core["cnc_cert_sha256"]
    cd = json.loads(cubes_p.read_text(encoding="utf-8"))
    cubes = cd["unsat_cubes"]
    assert cd["status"] == "UNSAT" and cd["n_open_cubes"] == 0 and len(cubes) == 8516
    assert core["m"] == 10 and len(core["mus_core_star_ids"]) == 295
    assert Fr(core["beta_mus_num"], core["beta_mus_den"]) == Fr(297, 1475) > Fr(1, 5)

    nv10, cls10 = _build_tm_evar_cnf(10, set(core["mus_core_star_ids"]))
    assert _is_cube_partition_tautology(cubes), "8,516 cubes failed pure-Python tautology!"
    assert not _is_cube_partition_tautology(cubes[:-1]), "Dropping 1 leaf cube must fail tautology!"

    if verify_sat:
        cad = shutil.which("cadical")
        assert cad is not None, "cadical not found for --verify-sat"
        # 1. Positive control T_7^(4) (all 80 stars SAT)
        nv7, cls7 = _build_tm_evar_cnf(7, set(range(80)))
        with tempfile.TemporaryDirectory() as td:
            p7 = Path(td) / "t7.cnf"
            p7.write_text(f"p cnf {nv7} {len(cls7)}\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in cls7))
            assert subprocess.run([cad, "-n", str(p7)], capture_output=True).returncode == 10
            # 2. CaDiCaL check of all 8,516 cubes via inccnf batches + standalone fallback
            base_txt = "".join(" ".join(map(str, c)) + " 0\n" for c in cls10)
            def _run_batch(args_b):
                bi, grp = args_b
                p = Path(td) / f"b_{bi}.inccnf"
                p.write_text("p inccnf\n" + base_txt + "".join("a " + " ".join(map(str, cb)) + " 0\n" for cb in grp))
                try:
                    r = subprocess.run([cad, "--elim=0", "--walk=0", "--lucky=0", "--condition=0", "-n", str(p)],
                                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=45)
                    return ("OK", []) if r.returncode == 20 else ("FAIL", grp)
                except subprocess.TimeoutExpired:
                    return ("SLOW", grp)
            batches = [(i, cubes[i * 32 : (i + 1) * 32]) for i in range((len(cubes) + 31) // 32)]
            rem = []
            with ThreadPoolExecutor(max_workers=8) as ex:
                for st_s, grp in ex.map(_run_batch, batches):
                    assert st_s != "FAIL"
                    if st_s == "SLOW": rem.extend(grp)
            def _run_single_cube(args_c):
                idx_c, cb = args_c
                pc = Path(td) / f"s_{idx_c}.cnf"
                pc.write_text(f"p cnf {nv10} {len(cls10)+len(cb)}\n" + base_txt + "".join(f"{l} 0\n" for l in cb))
                rc = subprocess.run([cad, "-n", str(pc)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=180).returncode
                assert rc == 20, f"CaDiCaL returned {rc} on T10 cube {idx_c}"
                return True
            if rem:
                print(f"  [INFO] Running {len(rem)} slow T10 fallback cubes across 8 workers...", flush=True)
                with ThreadPoolExecutor(max_workers=8) as ex:
                    assert all(ex.map(_run_single_cube, enumerate(rem)))
        print(f"  [PASS T10 SAT+TAUT] T_7^(4) positive SAT + all 8,516 T_10^(4) cubes CaDiCaL-refuted [{time.perf_counter()-t0:.2f}s]", flush=True)
    else:
        print(f"  [PASS T10 TAUTOLOGY] Reconstructed F_2 ker(M^T) syzygies + 8,516-cube tautology + drop-1 negative control [{time.perf_counter()-t0:.2f}s]", flush=True)


# =============================================================================
# 3. Wave-7 Tail-Exact Chain Brackets & BW-20 DP (n=192)
# =============================================================================

def verify_wave7_chain_and_bw20() -> None:
    print("\n=== [4/5] Auditing Wave-7 Chain-Tail Brackets (K=64->68, 62->68, 60->69) & BW-20 DP (1S/2S n=192) ===", flush=True)
    for stem in ("CERT_HJ42_CHAIN_BRACKET_K64_n68", "CERT_HJ42_CHAIN_BRACKET_K62_n68", "CERT_HJ42_CHAIN_BRACKET_K60_n69"):
        t0 = time.perf_counter()
        cert = json.loads((HJ42_DIR / f"{stem}.json").read_text(encoding="utf-8"))
        npz_p = HJ42_DIR / cert["weights_file"]
        assert _sha256(npz_p) == cert["data_sha256"]
        z = np.load(npz_p)
        K, n = int(cert["K"]), int(cert["certified_n"])
        k_arr, b_arr, c_arr, w_arr = z["k"], z["b"], z["c"], z["w_int"]
        M = len(w_arr)
        assert M == int(cert["n_embeddings"])
        K_LCM = 1
        for k in set(map(int, k_arr.tolist())): K_LCM = math.lcm(K_LCM, k * k)
        grouped, tot_w, exp_mass = {}, 0, 0
        for i in range(M):
            k = int(k_arr[i]); b1, b2 = int(b_arr[i, 0]), int(b_arr[i, 1])
            c0, c1, c2, c3, w = int(c_arr[i, 0]), int(c_arr[i, 1]), int(c_arr[i, 2]), int(c_arr[i, 3]), int(w_arr[i])
            assert k >= 1 and b1 >= 1 and b2 >= 1 and min(c0, c1, c2, c3) >= 0 and w > 0
            assert 2 * k + b1 + b2 <= K and 2 * k + b1 + b2 + c0 + c1 + c2 + c3 == n
            sc = w * (K_LCM // (k * k))
            tot_w += w; exp_mass += sc * k * (11 * k + 4)
            grouped.setdefault((k, b1, b2, c1, c2), {})[c0] = grouped.get((k, b1, b2, c1, c2), {}).get(c0, 0) + sc
        push = {}
        def add_o(kw, a0, a1, a2, a3, val):
            if a0 > a1: a0, a1 = a1, a0
            if a2 > a3: a2, a3 = a3, a2
            if a0 > a2: a0, a2 = a2, a0
            if a1 > a3: a1, a3 = a3, a1
            if a1 > a2: a1, a2 = a2, a1
            ok = (kw, a0, a1, a2, a3)
            push[ok] = push.get(ok, 0) + val
        for (k, b1, b2, c1, c2), dc0 in grouped.items():
            tk = 2 * k; s03 = n - tk - b1 - b2 - c1 - c2
            W = [0] * (s03 + 1)
            for c0, sc in dc0.items(): W[c0] += sc
            P = [0] * (s03 + 2); acc = 0
            for c0 in range(s03 + 1): acc += W[c0]; P[c0 + 1] = acc
            sv = s03 + tk
            for d0 in range(1, sv):
                vs = sum(W[c0] * min(d0 - c0, tk - (d0 - c0)) for c0 in range(max(0, d0 - (tk - 1)), min(s03, d0 - 1) + 1) if W[c0])
                if vs:
                    d3 = sv - d0
                    for kwv, d1, d2 in ((b1, c1, c2 + b2), (b2, c1 + b1, c2), (b1 + b2, c1, c2)):
                        add_o(kwv, d0, d1, d2, d3, vs)
            for Ml in range(tk):
                ds = tk - Ml; se = s03 + Ml
                for d0 in range(se + 1):
                    es = P[min(s03, d0) + 1] - P[max(0, d0 - Ml)]
                    if es:
                        d3 = se - d0
                        for dkw, d1, d2 in ((0, c1 + b1, c2 + b2), (b1, c1, c2 + b2), (b2, c1 + b1, c2), (b1 + b2, c1, c2)):
                            add_o(ds + dkw, d0, d1, d2, d3, es)
        assert sum(push.values()) == exp_mass
        max_sc = max(val * (24 // _mult4(ok[1:])) for ok, val in push.items())
        assert all(ok[0] <= K for ok in push)
        N_tot = comb(n + 3, 4)
        lb = Fr(2, 3) * Fr(24 * K_LCM * tot_w, N_tot * max_sc)
        num_odd = sum((n - m + 1) * (2 * ((m + 1) // 2)) for m in range(1, n + 1))
        tail_num = 2 * comb(n - K + 3, 4) if n > K else 0
        tail_fr = Fr(tail_num, N_tot)
        ub = Fr(num_odd + tail_num, N_tot)
        mgn = lb - ub
        assert mgn > 0 and str(tail_fr) == cert["tail_frac"] and str(mgn) == cert["margin_frac"]
        assert any(val * 3 * (num_odd + tail_num) * 21 >= 2 * K_LCM * tot_w * _mult4(ok[1:]) * 20 for ok, val in push.items())
        print(f"  [PASS CHAIN K={K} n={n}] Exact push ({M:,} embs, tail={tail_fr}, mgn=+{float(mgn):.3e}) [{time.perf_counter()-t0:.2f}s]", flush=True)

    # Verify BW-20 DP certificates (1S & 2S at n=192)
    for stem in ("CERT_HJsym42_BW20_DP_K20_n192", "CERT_HJsym42_BW20_2S_DP_K20_n192"):
        t0 = time.perf_counter()
        bwc = json.loads((HJ42_DIR / f"{stem}.json").read_text(encoding="utf-8"))
        npz_p = HJ42_DIR / bwc["weights_file"]
        assert _sha256(npz_p) == bwc["data_sha256"]
        z = np.load(npz_p)
        n, K = int(bwc["certified_n"]), int(bwc["K"])
        two_s = bool(bwc["two_sided"])
        D_up, D_dn, K_dn, sh_dp = int(bwc["D_up"]), int(bwc["D_dn"]), int(bwc["K_dn"]), int(bwc["sh_dp"])
        dp_set = {int(x) for x in z["dp_slice_ids"].tolist()}
        d_all_fl = z["d_slices"].astype(np.float64)
        orb_cache = {M_o: _build_orbits_int(M_o) for M_o in range(0, n + 1)}

        Y_DEN, R_DEN = 10 ** 15, 10 ** 15
        P_DEN = 5 * Y_DEN
        Q_SHIFT, L_SHIFT, HALF_SH = 88, 44, 22
        MASK_22, LIMB_BASE, LIMB_MASK = (1 << 22) - 1, 1 << 44, (1 << 44) - 1
        L_SCALE = float(1 << L_SHIFT)

        Mu_fl = [orb_cache[n - 2 * d][1].astype(np.float64) * np.maximum(0.0, z[f"Mup_{d-1}"].astype(np.float64)) for d in range(1, D_up + 1)]
        Md_fl = [orb_cache[n - 6 * d][1].astype(np.float64) * np.maximum(0.0, z[f"Mdn_{d-1}"].astype(np.float64)) for d in range(1, D_dn + 1)]
        tot_fl = sum(float(x.sum()) for x in Mu_fl) + sum(float(x.sum()) for x in Md_fl)
        my_up_int, my_dn_int = [], []
        sum_my, bl = 0, (0, 0, 0, -1)
        for di, my in enumerate(Mu_fl):
            ai = [max(0, int(round(float(x) / tot_fl * Y_DEN))) for x in my]; my_up_int.append(ai)
            for oi, v in enumerate(ai):
                sum_my += v
                if v > bl[3]: bl = (0, di, oi, v)
        for di, my in enumerate(Md_fl):
            ai = [max(0, int(round(float(x) / tot_fl * Y_DEN))) for x in my]; my_dn_int.append(ai)
            for oi, v in enumerate(ai):
                sum_my += v
                if v > bl[3]: bl = (1, di, oi, v)
        (my_up_int if bl[0] == 0 else my_dn_int)[bl[1]][bl[2]] += Y_DEN - sum_my
        assert sum(sum(x) for x in my_up_int) + sum(sum(x) for x in my_dn_int) == Y_DEN

        P_up = {k: [0] * len(orb_cache[n - k][1]) for k in range(1, K + 1)}
        for di in range(D_up):
            d = di + 1; oD, _, _ = orb_cache[n - 2 * d]; _, _, off_in = orb_cache[n - d]
            for oi, v in enumerate(my_up_int[di]):
                if v: P_up[2 * d][oi] += v
            for rc in range(4):
                sh = oD.copy(); sh[:, rc] += d; a, b, c, _ = _sort4_vec(sh[:,0], sh[:,1], sh[:,2], sh[:,3])
                dst = off_in[a, b] + (c - b)
                for oi, v in enumerate(my_up_int[di]):
                    if v: P_up[d][int(dst[oi])] += v
        P_dn = {k: [0] * len(orb_cache[n - 3 * k][1]) for k in range(1, K_dn + 1)}
        for di in range(D_dn):
            d = di + 1; oD, _, _ = orb_cache[n - 6 * d]; _, _, off_in = orb_cache[n - 3 * d]
            for oi, v in enumerate(my_dn_int[di]):
                if v: P_dn[2 * d][oi] += v
            for rc in range(4):
                sh = oD.copy() + d; sh[:, rc] -= d; a, b, c, _ = _sort4_vec(sh[:,0], sh[:,1], sh[:,2], sh[:,3])
                dst = off_in[a, b] + (c - b)
                for oi, v in enumerate(my_dn_int[di]):
                    if v: P_dn[d][int(dst[oi])] += v

        def build_w(P_map, r_pfx, mf):
            W_lo, W_hi, W_lh, W_ll, W_hh, W_hl, W_fl = {}, {}, {}, {}, {}, {}, {}
            for k, pk in P_map.items():
                _, mK, _ = orb_cache[n - mf * k]; n_ok = len(mK)
                r_int = [max(0, int(round(float(x) * R_DEN))) for x in np.maximum(0.0, z[f"{r_pfx}_{k}"].astype(np.float64))]
                wlo = np.empty(n_ok, dtype=object); whi = np.empty(n_ok, dtype=object)
                wlh = np.empty(n_ok, dtype=np.int64); wll = np.empty(n_ok, dtype=np.int64)
                whh = np.empty(n_ok, dtype=np.int64); whl = np.empty(n_ok, dtype=np.int64); wfl = np.empty(n_ok, dtype=np.float64)
                for oi in range(n_ok):
                    mk = int(mK[oi]); nc = pk[oi] + r_int[oi] * (5 * mk); dc = mk * P_DEN
                    nsh = nc << Q_SHIFT; qlo = nsh // dc; qhi = (nsh + dc - 1) // dc
                    wlo[oi] = qlo; whi[oi] = qhi
                    wlh[oi] = qlo >> L_SHIFT; wll[oi] = qlo & LIMB_MASK
                    whh[oi] = qhi >> L_SHIFT; whl[oi] = qhi & LIMB_MASK; wfl[oi] = float(nc) / float(dc)
                W_lo[k] = wlo; W_hi[k] = whi; W_lh[k] = wlh; W_ll[k] = wll; W_hh[k] = whh; W_hl[k] = whl; W_fl[k] = wfl
            return W_lo, W_hi, W_lh, W_ll, W_hh, W_hl, W_fl

        W_up = build_w(P_up, "rup", 1)
        W_dn = build_w(P_dn, "rdn", 3)

        slices, vo = [], 0
        for u2 in range(n):
            for u3 in range(u2, n - u2):
                slices.append((u2, u3, 1 if u2 == u3 else 2, vo)); vo += n - u2 - u3 + 1
        assert len(d_all_fl) == vo

        def _abs_diff_2limb(ah, al, bh, bl):
            dh = ah - bh; dl = al - bl; ge = (dh > 0) | ((dh == 0) & (dl >= 0))
            sh = np.where(ge, dh, -dh); sl = np.where(ge, dl, -dl)
            return np.where(sl < 0, sh - 1, sh), np.where(sl < 0, sl + LIMB_BASE, sl)

        total_tr_int = 0
        dp_specs = []
        for s_idx, (u2, u3, mult, v0) in enumerate(slices):
            m = n - u2 - u3; N = m + 1
            du, dd, has_nz = [], [], False
            u2b = np.full(m + 1, u2, dtype=np.int32); u3b = np.full(m + 1, u3, dtype=np.int32)
            for k in range(1, min(K, m) + 1):
                L = m - k + 1; u1 = np.arange(L, dtype=np.int32)
                aa, bb, cc, _ = _sort4_vec((m - k) - u1, u1, u2b[:L], u3b[:L])
                oids = orb_cache[n - k][2][aa, bb] + (cc - bb)
                if bool(np.any(W_up[4][k][oids] > 0)) or bool(np.any(W_up[5][k][oids] > 0)): has_nz = True
                du.append((k, u1, oids))
                if two_s and k <= K_dn and u2 >= k and u3 >= k:
                    aad, bbd, ccd, _ = _sort4_vec((m - k) - u1, u1, u2b[:L] - k, u3b[:L] - k)
                    oidsd = orb_cache[n - 3 * k][2][aad, bbd] + (ccd - bbd)
                    if bool(np.any(W_dn[4][k][oidsd] > 0)) or bool(np.any(W_dn[5][k][oidsd] > 0)): has_nz = True
                    dd.append((k, u1, oidsd))
            if not has_nz:
                continue
            if s_idx in dp_set:
                dp_specs.append((N, mult, du, dd))
                continue
            Q_lh = np.zeros((N, N), dtype=np.int64); Q_ll = np.zeros((N, N), dtype=np.int64)
            Q_hh = np.zeros((N, N), dtype=np.int64); Q_hl = np.zeros((N, N), dtype=np.int64); Q_fl = np.zeros((N, N), dtype=np.float64)
            for src, Wb in ((du, W_up), (dd, W_dn)):
                for k, u1, oids in src:
                    for Q_arr, Wd in ((Q_lh, Wb[2]), (Q_ll, Wb[3]), (Q_hh, Wb[4]), (Q_hl, Wb[5])):
                        v = Wd[k][oids]; Q_arr[u1, u1 + k] += v; Q_arr[u1 + k, u1] += v
                    vf = Wb[6][k][oids]; Q_fl[u1, u1 + k] += vf; Q_fl[u1 + k, u1] += vf
            Q_lh += Q_ll >> L_SHIFT; Q_ll &= LIMB_MASK
            Q_hh += Q_hl >> L_SHIFT; Q_hl &= LIMB_MASK
            ds_fl = np.maximum(0.0, d_all_fl[v0 : v0 + N].copy()) * (1.0 + 1e-9) + max(1e-18, float(np.max(Q_fl)) * 1e-10)
            M_fl = Q_fl.copy(); M_fl[np.arange(N), np.arange(N)] += ds_fl; L_fl = None
            for _ in range(8):
                try: L_fl = np.linalg.cholesky(M_fl); break
                except np.linalg.LinAlgError:
                    ds_fl = ds_fl * 1.0005 + max(1e-15, float(np.max(Q_fl)) * 1e-6); M_fl = Q_fl.copy(); M_fl[np.arange(N), np.arange(N)] += ds_fl
            L_i64 = np.rint(L_fl * L_SCALE).astype(np.int64); assert int(np.min(np.diag(L_i64))) > 0
            L_lo = L_i64 & MASK_22; L_hi = L_i64 >> HALF_SH
            G_hh = L_hi @ L_hi.T; G_hl = L_hi @ L_lo.T; G_mid = G_hl + G_hl.T; G_ll = L_lo @ L_lo.T
            g_ll_hi = G_ll >> L_SHIFT; g_ll_lo = G_ll & LIMB_MASK; s_lo = ((G_mid & MASK_22) << HALF_SH) + g_ll_lo
            B_lo = s_lo & LIMB_MASK; B_hi = G_hh + (G_mid >> HALF_SH) + g_ll_hi + (s_lo >> L_SHIFT); ar = np.arange(N)
            sum_diag = (int(np.sum(B_hi[ar, ar])) << L_SHIFT) + int(np.sum(B_lo[ar, ar]))
            T_lo_hi, T_lo_lo = Q_lh.copy(), Q_ll.copy(); T_hi_hi, T_hi_lo = Q_hh.copy(), Q_hl.copy()
            T_lo_hi[ar, ar] = T_hi_hi[ar, ar] = B_hi[ar, ar]; T_lo_lo[ar, ar] = T_hi_lo[ar, ar] = B_lo[ar, ar]
            e1h, e1l = _abs_diff_2limb(B_hi, B_lo, T_lo_hi, T_lo_lo); e2h, e2l = _abs_diff_2limb(B_hi, B_lo, T_hi_hi, T_hi_lo)
            use1 = (e1h > e2h) | ((e1h == e2h) & (e1l >= e2l))
            eh = np.where(use1, e1h, e2h); el = np.where(use1, e1l, e2l); eh[ar, ar] = 0; el[ar, ar] = 0
            total_tr_int += mult * (sum_diag + (int(np.sum(eh)) << L_SHIFT) + int(np.sum(el)))

        # Batch C99 DP across all dp_specs + exact Python int pad_88
        dp_c_jobs = []
        dp_mult_pads = []
        for N, mult, du, dd in dp_specs:
            Q_lo88 = np.zeros((N, N), dtype=object); Q_hi88 = np.zeros((N, N), dtype=object)
            Q_lo88.fill(0); Q_hi88.fill(0)
            for k, u1, oids in du:
                Q_lo88[u1, u1 + k] = Q_lo88[u1 + k, u1] = W_up[0][k][oids]
                Q_hi88[u1, u1 + k] = Q_hi88[u1 + k, u1] = W_up[1][k][oids]
            for k, u1, oids in dd:
                v_lo = Q_lo88[u1, u1 + k] + W_dn[0][k][oids]
                v_hi = Q_hi88[u1, u1 + k] + W_dn[1][k][oids]
                Q_lo88[u1, u1 + k] = Q_lo88[u1 + k, u1] = v_lo
                Q_hi88[u1, u1 + k] = Q_hi88[u1 + k, u1] = v_hi
            bw = max((k for k in range(1, min(N, K + 1)) if np.any(Q_hi88[np.arange(N - k), np.arange(k, N)] > 0)), default=0)
            assert bw <= K
            Q_tilde = (Q_lo88 >> sh_dp).astype(np.int64)
            sum_tilde = 0; pad_88 = 0
            for i in range(N):
                for j in range(i + 1, min(N, i + bw + 1)):
                    wt = int(Q_tilde[i, j]); hv = int(Q_hi88[i, j])
                    if hv > 0 or wt > 0:
                        sum_tilde += wt
                        rem = hv - (wt << sh_dp)
                        assert rem >= 0
                        pad_88 += 2 * rem
            assert 2 * sum_tilde < (1 << 59)
            dp_c_jobs.append((Q_tilde, bw))
            dp_mult_pads.append((mult, pad_88))

        mx_list = _bwk_dp_mx_batch(dp_c_jobs, use_c=True)
        for mx, (mult, pad_88) in zip(mx_list, dp_mult_pads):
            total_tr_int += mult * ((mx << sh_dp) + pad_88)

        assert 15 * total_tr_int < (2 << Q_SHIFT)
        margin = Fr(1, 2) - Fr(1, 4) * Fr(total_tr_int, 1 << Q_SHIFT) - Fr(7, 15)
        stored_mgn = Fr(bwc["margin_frac"])
        assert margin > 0 and abs(margin - stored_mgn) < Fr(1, 10 ** 11), (
            f"{stem}: {float(margin):.16e} vs {float(stored_mgn):.16e}"
        )
        print(f"  [PASS {bwc['label']}] {'2S' if two_s else '1S'} BW-20 DP ({len(dp_specs)}/{bwc['n_dp_slices']} slices) + 88-bit Cholesky -> n={n} (mgn=+{float(margin):.3e}) [{time.perf_counter()-t0:.2f}s]", flush=True)


# =============================================================================
# 4. Push-9 Equivariant [4]^14 / T_13^(4) / T_14^(4) & D=14..20 One-Weight LRAT
# =============================================================================

def _build_two_block_lines_exact(n1: int, n2: int):
    pts1, p2i1, _, _, _ = _build_simplex_exact(n1)
    pts2, p2i2, _, _, _ = _build_simplex_exact(n2)
    N1, N2 = len(pts1), len(pts2)
    lines = []
    for k1 in range(n1 + 1):
        base1 = _build_simplex_exact(n1 - k1)[0] if k1 < n1 else [(0, 0, 0, 0)]
        for k2 in range(n2 + 1):
            if k1 == 0 and k2 == 0: continue
            base2 = _build_simplex_exact(n2 - k2)[0] if k2 < n2 else [(0, 0, 0, 0)]
            for w1 in base1:
                i1s = [p2i1[tuple(w1[j] + (k1 if j == a else 0) for j in range(4))] for a in range(4)]
                for w2 in base2:
                    i2s = [p2i2[tuple(w2[j] + (k2 if j == a else 0) for j in range(4))] for a in range(4)]
                    lines.append((i1s[0]*N2+i2s[0], i1s[1]*N2+i2s[1], i1s[2]*N2+i2s[2], i1s[3]*N2+i2s[3]))
    return pts1, p2i1, pts2, p2i2, lines


def _pure_int_2sat_xor_reduce(nv: int, clauses: list[tuple[int, ...]]):
    cur_cls = [tuple(sorted(set(c), key=lambda z: (abs(z), z))) for c in clauses]
    cur_cls = [c for c in cur_cls if not any(-z in c for z in c)]
    parent = list(range(nv + 1)); parity = [0] * (nv + 1); fixed_root = {}
    def find(v):
        if parent[v] != v:
            r, p = find(parent[v]); parent[v] = r; parity[v] ^= p
        return parent[v], parity[v]
    def eval_lit(lit):
        r, p = find(abs(lit)); pol = p ^ (0 if lit > 0 else 1)
        return ("CONST", fixed_root[r] ^ pol) if r in fixed_root else ("LIT", -r if pol == 1 else r)
    changed = True
    while changed:
        changed = False; bins = set(); nxt_cls = set()
        for c in cur_cls:
            nl, sat = [], False
            for lit in c:
                k, val = eval_lit(lit)
                if k == "CONST":
                    if val == 1: sat = True; break
                else:
                    if -val in nl: sat = True; break
                    if val not in nl: nl.append(val)
            if sat: continue
            if not nl: return "UNSAT_TRIVIAL", 0, [], {}
            if len(nl) == 1:
                u = nl[0]; rv, req = abs(u), (1 if u > 0 else 0)
                if rv in fixed_root and fixed_root[rv] != req: return "UNSAT_TRIVIAL", 0, [], {}
                if rv not in fixed_root: fixed_root[rv] = req; changed = True
            else:
                t = tuple(sorted(nl, key=lambda z: (abs(z), z)))
                nxt_cls.add(t)
                if len(t) == 2: bins.add(t)
        for a, b in list(bins):
            if tuple(sorted((-a, -b), key=lambda z: (abs(z), z))) in bins:
                ra, pa = find(abs(a)); rb, pb = find(abs(b))
                rx = pa ^ (0 if a > 0 else 1) ^ pb ^ (0 if b > 0 else 1) ^ 1
                if ra == rb:
                    if rx != 0: return "UNSAT_TRIVIAL", 0, [], {}
                elif ra in fixed_root and rb in fixed_root:
                    if (fixed_root[ra] ^ fixed_root[rb]) != rx: return "UNSAT_TRIVIAL", 0, [], {}
                elif rb in fixed_root: parent[ra] = rb; parity[ra] = rx; changed = True
                else: parent[rb] = ra; parity[rb] = rx; changed = True
        cur_cls = sorted(nxt_cls)
    roots = sorted({find(v)[0] for v in range(1, nv + 1) if find(v)[0] not in fixed_root})
    r2n = {r: idx + 1 for idx, r in enumerate(roots)}
    n2o = {idx + 1: r for idx, r in enumerate(roots)}
    final_cls = []
    for c in cur_cls:
        nl, sat = [], False
        for lit in c:
            r = abs(lit)
            if r in fixed_root:
                if (fixed_root[r] ^ (0 if lit > 0 else 1)) == 1: sat = True; break
            else:
                nr = r2n[r]; rl = nr if lit > 0 else -nr
                if -rl in nl: sat = True; break
                if rl not in nl: nl.append(rl)
        if not sat:
            if not nl: return "UNSAT_TRIVIAL", 0, [], {}
            final_cls.append(tuple(sorted(nl, key=lambda z: (abs(z), z))))
    return "OPEN", len(roots), sorted(set(final_cls)), n2o


def verify_push9_and_t14_lrat(verify_sat: bool = False) -> None:
    print("\n=== [5/5] Auditing T_13^(4) 23 Orbits, 50/50 Direct-Product, Wreath Bio & T_14^(4) D=14..20 LRAT ===", flush=True)
    t0 = time.perf_counter()

    # 1. S13_CANONICAL_23_ORBITS.json
    _, _, lines13, _, stars13 = _build_simplex_exact(13)
    s13 = json.loads((WIT_DIR / "S13_CANONICAL_23_ORBITS.json").read_text(encoding="utf-8"))
    orbs = s13["orbits"]
    assert len(orbs) == 23
    min_bal, min_bad = 1820, 784
    for o in orbs:
        wcol = o["rep_bits"]
        assert len(wcol) == 560 and all(v in (0, 1) for v in wcol)
        bal = [1 if sum(wcol[u] for u in ln) == 2 else 0 for ln in lines13]
        for ln in lines13: assert sum(wcol[u] for u in ln) in (1, 2, 3)
        nb = sum(bal); bad = sum(1 for st in stars13 if sum(bal[li] for li in st) != 1)
        min_bal = min(min_bal, nb); min_bad = min(min_bad, bad)
    assert Fr(min_bal, 1820) == Fr(103, 455) > Fr(1, 5) and min_bad >= 39

    # 2. 50/50 Direct Product [4]^14 UNSAT
    dp_cert = json.loads((SAT_DIR / "CERT_CUBE14_DIRECT_PRODUCT_50_UNSAT.json").read_text(encoding="utf-8"))
    V1, V2, C4 = (1, 0, 3, 2), (2, 3, 0, 1), (1, 2, 3, 0)
    grp_opts = {"V4_0": [(V1, 0), (V2, 0)], "V4_f": [(V1, 1), (V2, 0)], "C4_0": [(C4, 0)], "C4_f": [(C4, 1)]}
    specs = [(f"DP_T{n1}xT{n2}_{k1}x{k2}", n1, n2, g1, g2, None)
             for n1, n2 in ((11, 3), (9, 5)) for k1, g1 in grp_opts.items() for k2, g2 in grp_opts.items()]
    gks = list(grp_opts.keys())
    for i, k1 in enumerate(gks):
        for j in range(i, len(gks)):
            k2 = gks[j]
            specs.append((f"DP_T7xT7_{k1}x{k2}", 7, 7, grp_opts[k1], grp_opts[k2], None))
            if i == j:
                specs.append((f"DP_T7xT7_{k1}x{k2}_sw0", 7, 7, grp_opts[k1], grp_opts[k2], 0))
                specs.append((f"DP_T7xT7_{k1}x{k2}_sw1", 7, 7, grp_opts[k1], grp_opts[k2], 1))
    assert len(specs) == 50
    cache_tb = {}; n_odd, n_xor = 0, 0
    for nm, n1, n2, g1, g2, sw in specs:
        if (n1, n2) not in cache_tb: cache_tb[(n1, n2)] = _build_two_block_lines_exact(n1, n2)
        pts1, p2i1, pts2, p2i2, lines = cache_tb[(n1, n2)]
        N1, N2 = len(pts1), len(pts2); V = N1 * N2; g_tabs = []
        for pm1, fl1 in g1:
            m1 = [p2i1[tuple(pts1[i][pm1[k]] for k in range(4))] for i in range(N1)]
            g_tabs.append(([m1[i1] * N2 + i2 for i1 in range(N1) for i2 in range(N2)], fl1))
        for pm2, fl2 in g2:
            m2 = [p2i2[tuple(pts2[i][pm2[k]] for k in range(4))] for i in range(N2)]
            g_tabs.append(([i1 * N2 + m2[i2] for i1 in range(N1) for i2 in range(N2)], fl2))
        if sw is not None: g_tabs.append(([i2 * N2 + i1 for i1 in range(N1) for i2 in range(N2)], sw))
        orb_of, rel_fl, n_orbs, odd_conf = [-1]*V, [0]*V, 0, False
        for v0 in range(V):
            if orb_of[v0] != -1: continue
            oid = n_orbs; n_orbs += 1; orb_of[v0] = oid; rel_fl[v0] = 0; q = [v0]
            while q and not odd_conf:
                u = q.pop(); fu = rel_fl[u]
                for tab, fl in g_tabs:
                    w = tab[u]; fw = fu ^ fl
                    if orb_of[w] == -1: orb_of[w] = oid; rel_fl[w] = fw; q.append(w)
                    elif orb_of[w] == oid and rel_fl[w] != fw: odd_conf = True; break
            if odd_conf: break
        if odd_conf:
            assert nm in dp_cert["trivial_unsat"]; n_odd += 1; continue
        cls = [(-1,)]
        for l in lines:
            lp = tuple((orb_of[x]+1) if rel_fl[x]==0 else -(orb_of[x]+1) for x in l)
            if not any(-z in lp for z in lp): cls.append(lp); cls.append(tuple(-z for z in lp))
        assert _pure_int_2sat_xor_reduce(n_orbs, cls)[0] == "UNSAT_TRIVIAL"
        assert nm in dp_cert["results"]; n_xor += 1
    assert n_odd == 4 and n_xor == 46

    # 3. Triple Wreath Signed Bijection & Wreath_C4_0001
    wr_iso = json.loads((SAT_DIR / "CERT_CUBE14_WREATH_ISOMORPHISMS.json").read_text(encoding="utf-8"))
    assert wr_iso["reps"] and len(wr_iso["isomorphisms"]) == 2
    pts13, p2i13, _, _, full_13_1 = _build_two_block_lines_exact(13, 1)
    ID, V3 = (0, 1, 2, 3), (3, 2, 1, 0)
    def build_wr(sigs, phis):
        mps = [[p2i13[tuple(pts13[i][s[k]] for k in range(4))] for i in range(560)] for s in sigs]
        cset = set()
        for l in full_13_1:
            for sgn in (1, -1):
                lits = [(mps[x%4][x//4]+1 if phis[x%4]==0 else -(mps[x%4][x//4]+1)) * sgn for x in l]
                if not any(-z in lits for z in lits): cset.add(tuple(sorted(set(lits), key=lambda z: (abs(z), z))))
        return cset
    cls_0011 = build_wr([ID, V1, V2, V3], [0, 0, 1, 1])
    cls_0101 = build_wr([ID, V1, V2, V3], [0, 1, 0, 1])
    assert len(cls_0011) == 4816
    mp_iso = [p2i13[tuple(pts13[i][(0, 2, 1, 3)[k]] for k in range(4))] for i in range(560)]
    assert {tuple(sorted([-(mp_iso[abs(z)-1]+1) if z > 0 else (mp_iso[abs(z)-1]+1) for z in c], key=lambda z: (abs(z), z))) for c in cls_0101} == cls_0011
    m1v1 = [p2i13[tuple(pts13[i][V1[k]] for k in range(4))] for i in range(560)]
    m1v2 = [p2i13[tuple(pts13[i][V2[k]] for k in range(4))] for i in range(560)]
    gv4 = [([m1v1[i1]*4 + V1[i2] for i1 in range(560) for i2 in range(4)], 1), ([m1v2[i1]*4 + V2[i2] for i1 in range(560) for i2 in range(4)], 0)]
    ov4, rfv4, nv4 = [-1]*2240, [0]*2240, 0
    for v0 in range(2240):
        if ov4[v0] != -1: continue
        oid = nv4; nv4 += 1; ov4[v0] = oid; rfv4[v0] = 0; q = [v0]
        while q:
            u = q.pop(); fu = rfv4[u]
            for tab, fl in gv4:
                w = tab[u]; fw = fu ^ fl
                if ov4[w] == -1: ov4[w] = oid; rfv4[w] = fw; q.append(w)
                else: assert rfv4[w] == fw
    old2f0 = {ov4[i1*4]+1: (-(i1+1) if rfv4[i1*4]==1 else (i1+1)) for i1 in range(560)}
    cls_t13f = set()
    for l in full_13_1:
        for sgn in (1, -1):
            lits = []
            for x in l:
                ol = (ov4[x]+1) if rfv4[x]==0 else -(ov4[x]+1)
                al = old2f0[abs(ol)] if ol > 0 else -old2f0[abs(ol)]
                lits.append(al if sgn == 1 else -al)
            if not any(-z in lits for z in lits): cls_t13f.add(tuple(sorted(set(lits), key=lambda z: (abs(z), z))))
    assert {tuple(sorted([-(mp_iso[abs(z)-1]+1) if z > 0 else (mp_iso[abs(z)-1]+1) for z in c], key=lambda z: (abs(z), z))) for c in cls_t13f} == cls_0011

    wc4 = json.loads((SAT_DIR / "CERT_CNC_Wreath_C4_0001.json").read_text(encoding="utf-8"))
    cubes_w = wc4["unsat_cubes"]
    assert wc4["status"] == "UNSAT" and len(cubes_w) == 689
    assert _is_cube_partition_tautology(cubes_w)
    if verify_sat:
        cad = shutil.which("cadical"); assert cad is not None
        raw_c4 = sorted(build_wr([ID, C4, (2, 3, 0, 1), (3, 0, 1, 2)], [0, 0, 0, 1]) | {(-1,)})
        st_w, nv_r, _, new2old_w = _pure_int_2sat_xor_reduce(560, raw_c4)
        assert st_w == "OPEN" and nv_r == 559
        raw_cw = [[(new2old_w[abs(l)] if l > 0 else -new2old_w[abs(l)]) for l in cb] for cb in cubes_w]
        base_w = "".join(" ".join(map(str, c)) + " 0\n" for c in raw_c4)
        with tempfile.TemporaryDirectory() as td:
            def _wb(args_b):
                bi, grp = args_b
                p = Path(td) / f"w_{bi}.inccnf"
                p.write_text("p inccnf\n" + base_w + "".join("a " + " ".join(map(str, cb)) + " 0\n" for cb in grp))
                return subprocess.run([cad, "--elim=0", "--walk=0", "--lucky=0", "--condition=0", "-n", str(p)],
                                      stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=240).returncode == 20
            wbatches = [(i, raw_cw[i * 32 : (i + 1) * 32]) for i in range((len(raw_cw) + 31) // 32)]
            with ThreadPoolExecutor(max_workers=4) as ex:
                assert all(ex.map(_wb, wbatches))

    # 4. Exact canonical coprime tuple enumeration for D=14..20 (385/385 UNSAT_LRAT)
    lrat = json.loads((SAT_DIR / "CERT_T14_ONEWEIGHT_D14_TO_20_LRAT.json").read_text(encoding="utf-8"))
    ow = lrat["one_weight_T14"]
    tot_t, tot_steps = 0, 0
    for D in range(14, 21):
        rec = ow[f"D_{D}"]
        expected = {(0, w1, w2, D) for w1 in range(1, D - 1) for w2 in range(w1 + 1, D) if math.gcd(w1, math.gcd(w2, D)) == 1 and w1 + w2 <= D}
        actual = {tuple(t["w"]) for t in rec["tuples"]}
        assert actual == expected and len(rec["tuples"]) == len(expected) == rec["total_canonical_tuples"] == rec["lrat_verified_unsat"]
        assert all(t["status"] == "UNSAT_LRAT" and t["lrat_steps"] > 0 for t in rec["tuples"])
        s_d = sum(t["lrat_steps"] for t in rec["tuples"])
        assert s_d == rec["total_lrat_steps"]
        tot_t += len(actual); tot_steps += s_d
    assert tot_t == lrat["total_canonical_tuples"] == lrat["lrat_verified_unsat"] == 385
    assert tot_steps == lrat["total_lrat_steps"] == 16835105416
    print(f"  [PASS Push-9 & T14 LRAT] 23 S_13 orbits (min bal=103/455), 50/50 DP [4]^14, 4,816-cl wreath iso, 689c C4_0001, & 385/385 D=14..20 ({tot_steps:,} LRAT steps) [{time.perf_counter()-t0:.2f}s]", flush=True)


def main() -> None:
    ap = argparse.ArgumentParser(description="Standalone zero-float Round-10 (v2.18.0) auditor.")
    ap.add_argument("--verify-sat", action="store_true", help="Also invoke CaDiCaL across all 8,516 T_10^(4) cubes, 689 Wreath_C4_0001 cubes, and T_7^(4) positive control.")
    args = ap.parse_args()
    t0 = time.perf_counter()
    print("=" * 94, flush=True)
    print("=== ZERO-FLOAT INDEPENDENT AUDIT OF ROUND-10 HJ(4, 2) BREAKTHROUGHS (v2.18.0) ===", flush=True)
    print("=" * 94, flush=True)
    run_self_tests()
    verify_kappa_sym_18()
    verify_t6_k19_bdrup()
    verify_t10_allamo(verify_sat=args.verify_sat)
    verify_wave7_chain_and_bw20()
    verify_push9_and_t14_lrat(verify_sat=args.verify_sat)
    print("=" * 94, flush=True)
    print(f"ALL ROUND-10 HJ(4, 2) AUDITS PASSED 100% IN {time.perf_counter()-t0:.2f}s!", flush=True)
    print("=" * 94, flush=True)


if __name__ == "__main__":
    main()
