#!/usr/bin/env python3
"""
fast_c99_block_and_rabung.py --
  Native C99 (-O3 via Lean's clang.exe + ctypes) search driver for Step 4:
    (A) First-ever h = 6 sextic power-residue polychromatic blocks (t = 11..18, q == 1 mod 6)
        valid for EVERY m(0) in Z_6 (Lemma 4.3).
    (B) Non-symmetric h = 5 quintic (t = 13..18), h = 4 quartic (t = 16..18), and
        general-weight h = 3 cubic (t = 11..18) blocks beating all prior records.
    (C) Generalized Rabung upgrades on curve dips (8,2), (9,2), (12,2), (14,2) and r in {3,4}:
        - Breakout-weighted 1-swap tabu (`search_rabung_tabu`) for p <= 35,000;
        - Double-buffered 64-bit bitset prefix + early-exit completion (`search_rabung_r_prefix`) for p >= 100,000.

Author: Younes Mouhib (Independent Researcher, ysmouhib@gmail.com)
"""
from __future__ import annotations

import ctypes
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

import numpy as np

REPO = Path(__file__).resolve().parents[2]
CLANG = (
    shutil.which("clang")
    or shutil.which("gcc")
    or str(
        Path.home()
        / ".elan"
        / "toolchains"
        / "leanprover--lean4---v4.35.0"
        / "bin"
        / ("clang.exe" if os.name == "nt" else "clang")
    )
)
C_SRC = Path(__file__).resolve().parent / "c99_search_kernels.c"
SCRATCH = Path(tempfile.gettempdir()) / "hj_c99_build"
DLL_PATH = SCRATCH / ("c99_search_kernels.dll" if os.name == "nt" else "c99_search_kernels.so")
OUT_JSON = SCRATCH / "c99_search_discoveries.json"


def load_lib() -> ctypes.CDLL:
    SCRATCH.mkdir(parents=True, exist_ok=True)
    if not DLL_PATH.exists() or C_SRC.stat().st_mtime > DLL_PATH.stat().st_mtime:
        flags = ["-O3", "-fno-builtin", "-shared"]
        if os.name == "nt" and "clang" in Path(CLANG).name.lower():
            flags.append("-nostdlib")
        subprocess.run(
            [str(CLANG)] + flags + [str(C_SRC), "-o", str(DLL_PATH)],
            check=True,
        )
    lib = ctypes.CDLL(str(DLL_PATH))
    c_i32_p = ctypes.POINTER(ctypes.c_int32)
    c_u8_p = ctypes.POINTER(ctypes.c_uint8)
    c_u64_p = ctypes.POINTER(ctypes.c_uint64)

    lib.search_pr_block.restype = ctypes.c_int32
    lib.search_pr_block.argtypes = [
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        c_u8_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_uint64,
        c_i32_p, c_i32_p, c_i32_p, c_i32_p, c_i32_p, c_u8_p, c_u8_p, c_i32_p,
    ]
    lib.search_rabung_r_prefix.restype = ctypes.c_int32
    lib.search_rabung_r_prefix.argtypes = [
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        c_u8_p, c_u64_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_uint64,
        c_i32_p, c_u64_p, c_u64_p, c_i32_p, c_i32_p, ctypes.c_int32, c_i32_p,
    ]
    lib.search_rabung_tabu.restype = ctypes.c_int32
    lib.search_rabung_tabu.argtypes = [
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        c_u8_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_uint64,
        c_i32_p, c_i32_p, c_i32_p, c_i32_p, c_i32_p, c_u8_p, c_u8_p, c_i32_p,
    ]
    return lib


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def prime_factors(n: int) -> list[int]:
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out.append(n)
    return out


def primroot(p: int) -> int:
    fs = prime_factors(p - 1)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fs):
            return g
    raise ValueError(p)


def build_chi(p: int, m: int, g: int) -> np.ndarray:
    chi = np.full(p, 255, dtype=np.uint8)
    x = 1
    for i in range(p - 1):
        chi[x] = i % m
        x = (x * g) % p
    return chi


def python_verify_pr_block(q: int, h: int, g: int, S: list[int]) -> bool:
    assert len(S) == len(set(S)) and all(0 <= s < q for s in S)
    chi = build_chi(q, h, g)
    y = np.arange(q, dtype=np.int64)
    v = (y[:, None] + np.array(S, dtype=np.int64)[None, :]) % q
    full = (1 << h) - 1
    for z0 in range(h):
        col = np.where(v != 0, chi[v], z0)
        masks = np.bitwise_or.reduce(1 << col, axis=1)
        if np.any(masks != full):
            return False
    return True


def python_verify_rabung(p: int, r: int, g: int, S: list[int], chi: np.ndarray) -> dict:
    assert len(S) == len(set(S)) and len({s % 2 for s in S}) == 2
    y = np.arange(p, dtype=np.int64)
    v = (y[:, None] + np.array(S, dtype=np.int64)[None, :]) % p
    col = np.where(v != 0, chi[v], 255)
    bad = 0
    for c in range(r):
        bad += int(np.sum(np.all((col == 255) | (col == c), axis=1)))
    assert bad == 0, f"Rabung verification failed {(r, p)}: bad={bad}"
    chi_bytes = bytes([48 + int(chi[x]) for x in range(1, p)])
    hsh = hashlib.sha256(b"0" + chi_bytes + b"1" + chi_bytes).hexdigest()
    return {
        "t": len(S), "r": r, "p": p, "g": g, "S": S,
        "HJ": p + 1, "kappa_ow": p - 1, "R_bad": 0,
        "R_translates_checked": p, "palette_sha256": hsh,
        "source": "Step 4 C99 breakout-tabu / bitset-prefix search (Younes Mouhib)",
    }


def try_pr_prime(lib: ctypes.CDLL, q: int, h: int, t: int, restarts: int = 6, max_iters: int = 9000, cand_k: int = 96, sym_mode: str = "auto"):
    g = primroot(q)
    chi = build_chi(q, h, g)
    S_out = np.zeros(t, dtype=np.int32)
    in_S = np.zeros(q, dtype=np.int32)
    cnt = np.zeros(q * h, dtype=np.int32)
    weight = np.zeros(q, dtype=np.int32)
    tabu = np.zeros(q, dtype=np.int32)
    miss_mask = np.zeros(q, dtype=np.uint8)
    no_rem_mask = np.zeros(q, dtype=np.uint8)
    bad_list = np.zeros(q, dtype=np.int32)

    modes = [0]
    if sym_mode == "both" and (h % 2 == 0) and ((q - 1) // 2) % h != 0:
        modes = [1, 0]
    elif sym_mode == "auto" and h == 6 and q % 12 == 7:
        modes = [1, 0]

    for sym in modes:
        for r_i in range(restarts):
            seed = (q * 1000003 + t * 9176 + h * 131 + sym * 17 + r_i * 7919) | 1
            best_bad = lib.search_pr_block(
                q, h, t, sym,
                chi.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
                max_iters, cand_k, ctypes.c_uint64(seed),
                S_out.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                in_S.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                cnt.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                weight.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                tabu.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                miss_mask.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
                no_rem_mask.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
                bad_list.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            )
            if best_bad == 0:
                S = sorted(int(x) for x in S_out.tolist())
                assert python_verify_pr_block(q, h, g, S)
                return {"t": t, "h": h, "q": q, "g": g, "S": S, "sym": sym}
    return None


def try_rabung_tabu(lib: ctypes.CDLL, p: int, r: int, t: int, restarts: int = 6, max_iters: int = 12000, cand_k: int = 128):
    g = primroot(p)
    chi = build_chi(p, r, g)
    S_out = np.zeros(t, dtype=np.int32)
    in_S = np.zeros(p, dtype=np.int32)
    cnt = np.zeros(p * r, dtype=np.int32)
    weight = np.zeros(p, dtype=np.int32)
    tabu = np.zeros(p, dtype=np.int32)
    bad_flag = np.zeros(p, dtype=np.uint8)
    no_rem_state = np.zeros(p, dtype=np.uint8)
    bad_list = np.zeros(p, dtype=np.int32)

    for r_i in range(restarts):
        seed = (p * 1000003 + t * 887 + r * 37 + r_i * 7919) | 1
        best_bad = lib.search_rabung_tabu(
            p, r, t,
            chi.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            max_iters, cand_k, ctypes.c_uint64(seed),
            S_out.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            in_S.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            cnt.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            weight.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            tabu.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            bad_flag.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            no_rem_state.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            bad_list.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
        )
        if best_bad == 0:
            S = sorted(int(x) for x in S_out.tolist())
            return python_verify_rabung(p, r, g, S, chi)
    return None


def try_rabung_prefix(lib: ctypes.CDLL, p: int, r: int, t: int, trials: int = 350, cand_k: int = 24, max_penult: int = 4000, max_final_bad: int = 22):
    g = primroot(p)
    chi = build_chi(p, r, g)
    nwords = (p + 63) // 64
    m_stride = 2 * nwords + 2
    M_dbl = np.zeros((r, m_stride), dtype=np.uint64)
    xs = np.arange(p, dtype=np.int64)
    for c in range(r):
        idx_c = np.flatnonzero((xs == 0) | (chi == c))
        all_pos = np.concatenate([idx_c, idx_c + p])
        np.bitwise_or.at(M_dbl[c], all_pos >> 6, np.uint64(1) << (all_pos & 63).astype(np.uint64))

    surv_cap = max(8192, p // 4)
    S_out = np.zeros(t, dtype=np.int32)
    I_cur = np.zeros((r, nwords), dtype=np.uint64)
    I_next = np.zeros(max(r * nwords, 512), dtype=np.uint64)
    surv = np.zeros((r, surv_cap), dtype=np.int32)
    surv_n = np.zeros(r, dtype=np.int32)
    min_rem = ctypes.c_int32(p)

    ok = lib.search_rabung_r_prefix(
        p, r, t, nwords, m_stride,
        chi.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
        M_dbl.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
        trials, cand_k, max_penult, max_final_bad,
        ctypes.c_uint64((p * 1000003 + t * 193 + r * 31) | 1),
        S_out.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
        I_cur.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
        I_next.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
        surv.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
        surv_n.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
        surv_cap,
        ctypes.byref(min_rem),
    )
    if ok == 1:
        S = sorted(int(x) for x in S_out.tolist())
        return python_verify_rabung(p, r, g, S, chi)
    return None


def search_frontier(primes: list[int], finder_fn, budget_s: float = 10.0):
    """Adaptive ascending + exponential-backoff binary search within strict wall-clock cap."""
    t_start = time.perf_counter()
    if not primes:
        return None
    best = None
    # Probe multiples of step to bracket quickly
    lo_ok = -1
    step = max(1, len(primes) // 8)
    idx = 0
    while idx < len(primes) and (time.perf_counter() - t_start < budget_s * 0.7):
        res = finder_fn(primes[idx])
        if res is not None:
            best = res
            lo_ok = idx
            idx += step
        else:
            break
    hi_fail = min(len(primes) - 1, (lo_ok + step) if lo_ok >= 0 else step - 1)
    # Binary search / descend on [lo_ok + 1 .. hi_fail]
    lo = lo_ok + 1
    hi = hi_fail
    while lo <= hi and (time.perf_counter() - t_start < budget_s):
        mid = (lo + hi) // 2
        res = finder_fn(primes[mid])
        if res is not None:
            best = res
            lo = mid + 1
        else:
            hi = mid - 1
    return best


def flush_save(discoveries: dict) -> None:
    OUT_JSON.write_text(json.dumps(discoveries, indent=2) + "\n", encoding="utf-8", newline="\n")


def main() -> None:
    t0 = time.perf_counter()
    lib = load_lib()
    discoveries = {"h6_blocks": [], "h5_blocks": [], "h4_blocks": [], "h3_blocks": [], "rabung": []}

    print("=== [A] FIRST-EVER h=6 SEXTIC BLOCKS (t=11..18) ===", flush=True)
    for t, q_old, q_cap in [(11, 11, 120), (12, 13, 150), (13, 13, 180), (14, 19, 250), (15, 19, 320), (16, 43, 420), (17, 43, 550), (18, 43, 750)]:
        primes = [q for q in range(q_old + 6, q_cap + 1, 6) if is_prime(q)]
        res = search_frontier(primes, lambda q: try_pr_prime(lib, q, 6, t, restarts=8, max_iters=14000, cand_k=96, sym_mode="both"), budget_s=10.0)
        if res:
            print(f"  [NEW h=6] t={t:2d}, q={res['q']:4d} (was <= {q_old}), g={res['g']}, sym={res['sym']}", flush=True)
            discoveries["h6_blocks"].append(res)
            flush_save(discoveries)

    print("\n=== [B1] NON-SYMMETRIC h=5 QUINTIC BLOCKS (t=13..18) ===", flush=True)
    for t, q_old, q_cap in [(13, 71, 220), (14, 71, 320), (15, 71, 450), (16, 131, 650), (17, 151, 900), (18, 241, 1300)]:
        primes = [q for q in range(q_old + 5, q_cap + 1, 5) if is_prime(q)]
        res = search_frontier(primes, lambda q: try_pr_prime(lib, q, 5, t, restarts=8, max_iters=14000, cand_k=112, sym_mode="none"), budget_s=10.0)
        if res:
            print(f"  [NEW h=5] t={t:2d}, q={res['q']:4d} (was {q_old}), g={res['g']}", flush=True)
            discoveries["h5_blocks"].append(res)
            flush_save(discoveries)

    print("\n=== [B2] GENERAL-WEIGHT h=4 QUARTIC BLOCKS (t=16..18) ===", flush=True)
    for t, q_old, q_cap in [(16, 1301, 2200), (17, 1301, 3000), (18, 1301, 4200)]:
        primes = [q for q in range(q_old + 4, q_cap + 1, 4) if is_prime(q)]
        res = search_frontier(primes, lambda q: try_pr_prime(lib, q, 4, t, restarts=6, max_iters=9000, cand_k=128, sym_mode="none"), budget_s=10.0)
        if res:
            print(f"  [NEW h=4] t={t:2d}, q={res['q']:4d} (was Kim {q_old}), g={res['g']}", flush=True)
            discoveries["h4_blocks"].append(res)
            flush_save(discoveries)

    print("\n=== [B3] GENERAL-WEIGHT h=3 CUBIC BLOCKS (t=11..18) ===", flush=True)
    h3_spec = [
        (11, 1087, 1900), (12, 1087, 2900), (13, 1567, 4500), (14, 2551, 6800),
        (15, 4201, 10000), (16, 6949, 14000), (17, 6949, 18000), (18, 17791, 26000),
    ]
    for t, q_old, q_cap in h3_spec:
        primes = [q for q in range(q_old + 6, q_cap + 1, 3) if is_prime(q)]
        res = search_frontier(primes, lambda q: try_pr_prime(lib, q, 3, t, restarts=5, max_iters=6000, cand_k=140, sym_mode="none"), budget_s=10.0)
        if res:
            print(f"  [NEW h=3] t={t:2d}, q={res['q']:5d} (was Kim {q_old}), g={res['g']}", flush=True)
            discoveries["h3_blocks"].append(res)
            flush_save(discoveries)

    print("\n=== [C] GENERALIZED RABUNG UPGRADES (CURVE DIPS) ===", flush=True)
    # Tabu targets (p <= 35,000)
    for t, r, p_old, p_hi in [(8, 2, 4001, 5600), (9, 2, 9109, 13000), (5, 3, 1291, 2100), (7, 3, 22621, 28000), (5, 4, 7417, 9600)]:
        primes = [p for p in range(p_old + 1, p_hi + 1) if (p - 1) % r == 0 and is_prime(p)]
        res = search_frontier(primes, lambda p: try_rabung_tabu(lib, p, r, t, restarts=6, max_iters=12000, cand_k=140), budget_s=12.0)
        if res:
            print(f"  [NEW RABUNG] (t={t}, r={r}) p={res['p']:,d} (was {p_old:,d}) => HJ >= {res['HJ']:,d}", flush=True)
            discoveries["rabung"].append(res)
            flush_save(discoveries)
        else:
            print(f"  [KEEP] (t={t}, r={r}) stayed at p={p_old:,d}", flush=True)

    # Bitset-prefix targets (p >= 100,000)
    for t, r, p_old, p_lo, p_hi, tr, mp, mfb in [
        (12, 2, 99991, 105000, 175000, 500, 6000, 22),
        (14, 2, 448169, 480000, 780000, 250, 3000, 24),
    ]:
        primes = [p for p in range(p_lo + 1, p_hi + 1) if (p - 1) % r == 0 and is_prime(p)]
        res = search_frontier(primes, lambda p: try_rabung_prefix(lib, p, r, t, trials=tr, cand_k=24, max_penult=mp, max_final_bad=mfb), budget_s=12.0)
        if res:
            print(f"  [NEW RABUNG] (t={t}, r={r}) p={res['p']:,d} (was {p_old:,d}) => HJ >= {res['HJ']:,d}", flush=True)
            discoveries["rabung"].append(res)
            flush_save(discoveries)
        else:
            print(f"  [KEEP] (t={t}, r={r}) stayed at p={p_old:,d}", flush=True)

    flush_save(discoveries)
    print(f"\nSearch completed cleanly in {time.perf_counter() - t0:.1f}s -> {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
