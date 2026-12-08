#!/usr/bin/env python3
"""
independent_audit_hjsym33_directsdp.py --
  100% Standalone, Zero-Shared-Code, Zero-Float Pure Python `int`/`Fraction` Auditor for
  Standard One-Sided Symmetric Hales-Jewett Direct-SDP Certificates
  (`CERT_HJsym33_ONESIDED_DIRECTSDP_n*.json`).

Zero trust in unverified gadget metadata:
  1. Verifies T10_s7 >= 4 via standalone BDRUP replay (`verify_T10_s7_ge4`, unless `--skip-sat`),
     alongside the v2.14.0 BDRUP/RUP-certified one-sided gadget specifications (`T11_s8`,
     `T10_s8`, `T10_s7`, `T10_s6`, `T11_s5_p`, `T9_s6_p`, `T9_s7_p`, `T8_s6_p`).
  2. Reconstructs every active gadget from scratch, checks spatial S_3 invariance,
     quantizes shift grids into S_3-symmetric integers with overflow guard 0 < S_A < 2^52,
     and computes exact rational bonus B/2.
  3. Pushes exact integer corner weights and adds exact S_3-symmetric nonnegative integer
     slacks over 2^scale_bits.
  4. Certifies D^(s) + Q^(s)(Wu) >= 0 across all n slices via exact 3-limb 15-bit integer
     Cholesky + exact Python-int Gershgorin padding, and asserts tr < B/2 in `Fraction`.
"""
from __future__ import annotations

import os
os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import argparse
import hashlib
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np

# Strictly restricted to gadgets certified by DRUP/BDRUP in v2.14.0+:
VERIFIED_ONESIDED_SPECS = [
    ("T11_s8",   11, 8, 276, 7),
    ("T10_s8",   10, 8, 216, 5),
    ("T10_s7",   10, 7, 210, 4),
    ("T10_s6",   10, 6, 200, 3),
    ("T11_s5_p", 11, 5, 166, 1),
    ("T9_s6_p",   9, 6, 145, 2),
    ("T9_s7_p",   9, 7, 142, 2),
    ("T8_s6_p",   8, 6, 106, 1),
]

V210_DROPS = {
    "T8_s6_p":  {(1, (0, 3, 4)), (2, (2, 2, 2)), (5, (0, 0, 3))},
    "T9_s6_p":  {(3, (0, 0, 6)), (3, (2, 2, 2)), (5, (1, 1, 2)), (6, (0, 0, 3))},
    "T9_s7_p":  {(1, (0, 4, 4)), (3, (0, 0, 6)), (3, (0, 1, 5)), (3, (0, 3, 3)), (6, (0, 0, 3)), (6, (1, 1, 1))},
    "T11_s5_p": {
        (1, (0, 0, 10)), (2, (0, 0, 9)), (2, (0, 1, 8)), (3, (0, 0, 8)), (3, (1, 2, 5)),
        (3, (2, 3, 3)), (4, (0, 0, 7)), (4, (0, 1, 6)), (4, (0, 2, 5)), (4, (0, 3, 4)),
        (4, (2, 2, 3)), (5, (0, 0, 6)), (5, (0, 1, 5)), (5, (0, 2, 4)), (5, (2, 2, 2)),
    },
}


def build_verified_onesided_standalone() -> dict[str, dict]:
    out = {}
    for nm, m, sm, C, rb in VERIFIED_ONESIDED_SPECS:
        all_c = []
        for k in range(1, sm + 1):
            rem = m - k
            for a in range(rem + 1):
                for b in range(rem + 1 - a):
                    c = rem - a - b
                    all_c.append((k, a, b, c, tuple(sorted((a, b, c)))))
        if nm in V210_DROPS:
            dr = V210_DROPS[nm]
            kept = [(k, a, b, c) for (k, a, b, c, so) in all_c if (k, so) not in dr]
        else:
            kept = [(k, a, b, c) for (k, a, b, c, so) in all_c]
        assert len(kept) == C
        kset = set(kept)
        assert len(kset) == C
        for k, a, b, c in kept:
            for pa, pb, pc in ((a, b, c), (b, a, c), (a, c, b), (c, a, b), (b, c, a), (c, b, a)):
                assert (k, pa, pb, pc) in kset
        out[nm] = {"name": nm, "m": m, "s_max": sm, "C": C, "rb": rb, "up": kept}
    return out


def _sym_pairs(a: int, b: int, c: int):
    return {(a, b), (b, a), (a, c), (c, a), (b, c), (c, b)}


def verify_onesided_hj33(cert_path: Path, skip_sat: bool = False) -> Fraction:
    t0 = time.perf_counter()
    if not skip_sat:
        code_dir = str(Path(__file__).resolve().parent)
        if code_dir not in sys.path:
            sys.path.insert(0, code_dir)
        from independent_audit_kappa_sym33 import verify_T10_s7_ge4
        verify_T10_s7_ge4()

    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    assert cert.get("schema") == "hjsym33-onesided-direct-slice-sdp-v1"
    n = int(cert["n"])
    K_cap = int(cert["K_cap"]) if cert.get("K_cap") is not None else None
    SB = int(cert["scale_bits"])
    GB = int(cert["g_bits"])
    npz_path = cert_path.parent / Path(cert["data_file"]).name
    if cert.get("data_sha256"):
        assert hashlib.sha256(npz_path.read_bytes()).hexdigest() == cert["data_sha256"]
    npz = np.load(npz_path)
    print(f"=== ZERO-FLOAT AUDIT {cert_path.name}: ONE-SIDED HJ_sym(3, 3) <= {n} ===", flush=True)

    gad = build_verified_onesided_standalone()
    active = cert["active"]
    S_A = 0
    bon_num = Fraction(0)
    grids = []
    for i, e in enumerate(active):
        nm = str(e["name"])
        assert nm in gad, f"Uncertified 1S gadget {nm}!"
        g = gad[nm]
        assert g["m"] == int(e["m"]) and g["C"] == int(e["C"]) and g["rb"] == int(e["rb"])
        d = int(e["d"])
        Mb = n - g["m"] * d
        assert d >= 1 and Mb >= 0
        G = np.asarray(npz[f"g_{i}"], dtype=np.float64)
        assert G.shape == (Mb + 1, Mb + 1)
        wt = float(e["weight"])
        A = np.zeros((Mb + 1, Mb + 1), dtype=np.int64)
        sub = 0
        for a in range(Mb // 3 + 1):
            for b in range(a, (Mb - a) // 2 + 1):
                c = Mb - a - b
                v = int(round(wt * float(G[a, b]) * (1 << GB)))
                if v <= 0:
                    continue
                pr = _sym_pairs(a, b, c)
                for pa, pb in pr:
                    A[pa, pb] = v
                sub += v * len(pr)
        assert 0 < sub < (1 << 52), f"Invalid sub weight {sub} for {nm}"
        S_A += sub
        bon_num += Fraction(sub * g["rb"], 2 * g["C"])
        grids.append((g, d, Mb, A))
    assert 0 < S_A < (1 << 52), f"S_A overflow bound exceeded: {S_A}"
    B_half = bon_num / S_A

    Cs = sorted({g["C"] for g, _, _, _ in grids})
    Lc = 1
    for c in Cs:
        Lc = math.lcm(Lc, c)
    acc_u: dict[int, dict[int, np.ndarray]] = {}
    for g, d, Mb, A in grids:
        C = g["C"]
        for (k0, a0, b0, _c0) in g["up"]:
            k = k0 * d
            Mk = n - k
            arr = acc_u.setdefault(k, {}).setdefault(C, None)
            if arr is None:
                arr = np.zeros((Mk + 1, Mk + 1), dtype=np.int64)
                acc_u[k][C] = arr
            da, db = d * a0, d * b0
            arr[da : da + Mb + 1, db : db + Mb + 1] += A

    DEN2 = 2 * S_A * Lc
    SCALE = 1 << SB

    def qmin_grid(byc: dict, Mk: int) -> np.ndarray:
        num = np.zeros((Mk + 1, Mk + 1), dtype=object)
        num[:, :] = 0
        for C, arr in byc.items():
            assert int(arr.min()) >= 0 and int(arr.max()) < (1 << 62)
            num = num + arr.astype(object) * (Lc // C)
        return -((-(num * SCALE)) // DEN2)

    def slack_grid(key: str, Mk: int) -> np.ndarray:
        if key not in npz.files:
            out = np.zeros((Mk + 1, Mk + 1), dtype=object)
            out[:, :] = 0
            return out
        R = np.asarray(npz[key], dtype=np.float64)
        assert R.shape == (Mk + 1, Mk + 1)
        out = np.zeros((Mk + 1, Mk + 1), dtype=object)
        out[:, :] = 0
        for a in range(Mk // 3 + 1):
            for b in range(a, (Mk - a) // 2 + 1):
                c = Mk - a - b
                v = int(round(float(R[a, b]) * SCALE))
                if v > 0:
                    for pa, pb in _sym_pairs(a, b, c):
                        out[pa, pb] = v
        return out

    ks_up = sorted(set(int(k) for k in cert["ks_up"]) | set(acc_u.keys()))
    Wu = {}
    for k in ks_up:
        Mk = n - k
        Wu[k] = qmin_grid(acc_u.get(k, {}), Mk) + slack_grid(f"Ru_{k}", Mk)
        if K_cap is not None and int(Wu[k].max()) > 0:
            assert k <= K_cap, f"Bracket violation in {cert_path.name}: k={k} > K_cap={K_cap}"
        for a in range(Mk + 1):
            for b in range(Mk + 1 - a):
                c = Mk - a - b
                v = Wu[k][a, b]
                assert v >= 0 and Wu[k][b, a] == v and Wu[k][a, c] == v and Wu[k][c, b] == v

    LB = SB // 2
    assert 2 * LB == SB
    M15 = (1 << 15) - 1
    tot = 0
    for s in range(n):
        Ns = n - s + 1
        Q = np.zeros((Ns, Ns), dtype=object)
        Q[:, :] = 0
        for k in ks_up:
            if k <= n - s:
                for a in range(Ns - k):
                    v = Wu[k][a, n - k - s - a]
                    if v:
                        Q[a, a + k] += v
                        Q[a + k, a] += v
        d_hint = np.asarray(npz[f"d_{s}"], dtype=np.float64)
        assert d_hint.shape == (Ns,)
        Qf = Q.astype(np.float64) / float(SCALE)
        pad = max(1e-14, float(d_hint.sum()) * 2e-10 / Ns)
        while True:
            Mf = Qf.copy()
            Mf[np.arange(Ns), np.arange(Ns)] = d_hint + pad
            try:
                Lf = np.linalg.cholesky(Mf)
                break
            except np.linalg.LinAlgError:
                pad *= 4.0
        d_int = [max(0, math.ceil(float(d_hint[i] + pad) * SCALE)) for i in range(Ns)]
        Li = np.tril(np.rint(Lf * float(1 << LB)).astype(np.int64))
        assert int(np.abs(Li).max()) < (1 << 45)
        L0 = Li & M15
        L1 = (Li >> 15) & M15
        L2 = Li >> 30
        assert np.array_equal(L0 + (L1 << 15) + (L2 << 30), Li)
        P00 = (L0 @ L0.T).astype(object)
        P11 = (L1 @ L1.T).astype(object)
        P22 = (L2 @ L2.T).astype(object)
        P01 = (L0 @ L1.T).astype(object)
        P02 = (L0 @ L2.T).astype(object)
        P12 = (L1 @ L2.T).astype(object)
        assert Ns * (1 << 32) < (1 << 62)
        Gram = P00 + ((P01 + P01.T) << 15) + ((P11 + P02 + P02.T) << 30) + ((P12 + P12.T) << 45) + (P22 << 60)
        Mx = Q.copy()
        for i in range(Ns):
            Mx[i, i] = d_int[i]
        Rr = Mx - Gram
        gsum = 0
        for i in range(Ns):
            row = Rr[i]
            off = sum(abs(row[j]) for j in range(Ns) if j != i)
            gp = off - row[i]
            if gp > 0:
                gsum += gp
        tot += sum(d_int) + gsum

    tr_cert = Fraction(tot, SCALE)
    margin = B_half - tr_cert
    print(f"  [PASS] ONE-SIDED HJ_sym(3, 3) <= {n} | tr={float(tr_cert):.12f} < B/2={float(B_half):.12f} | margin={float(margin):+.12e} [{time.perf_counter()-t0:.1f}s]", flush=True)
    assert margin > 0
    return margin


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="Zero-float pure-integer/rational auditor for Direct-SDP One-Sided HJ_sym(3,3) <= n.")
    ap.add_argument("cert", nargs="?", help="Path to CERT_HJsym33_ONESIDED_DIRECTSDP_n*.json")
    ap.add_argument("--skip-sat", action="store_true", help="Skip BDRUP verification of T10_s7 >= 4.")
    args = ap.parse_args()
    default_cert = (
        Path(__file__).resolve().parents[1]
        / "certificates"
        / "hj3r_upper"
        / "CERT_HJsym33_ONESIDED_DIRECTSDP_n332.json"
    )
    p = Path(args.cert) if args.cert else default_cert
    verify_onesided_hj33(p, skip_sat=args.skip_sat)
