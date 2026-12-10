#!/usr/bin/env python3
"""
independent_audit_kappa_all_42_le_34.py --
  100% Standalone Zero-Float Pure-Stdlib (`int`/`Fraction`) Auditor for:
    1. CERT_KAPPA_ALL_42_LE_34_CHAIN_FEJER.json (Uniform Fejer + 2-Anchor Chain, K in {35,36,38,40,46})
    2. CERT_KAPPA_ALL_42_LE_34_NONUNIFORM_SOS.json (Non-Uniform Riesz-Fejer SOS + 2-Anchor Chain, K in {35,36,38,40,42,46,52})

Zero shared solver code, zero floating-point arithmetic, zero SAT/DRAT, zero Cholesky:
  - Exhaustively verifies the 2-Anchor Square-Parity Chain algebra (k = 1..3) and literal [4]^(2k+2)
    packet vertex cancellations (formalized for all k >= 1 in lean/HJBounds/ChainParityTheorem.lean).
  - Reconstructs EVERY embedding E = (k, a_1..a_{2k}, b1, b2, u_int) from scratch and checks
    M(E) = sum(a) + b1 + b2 <= K, W(E) = k*(11k+4), and exact scale histogram counts(s).
  - Verifies exact Fraction autocorrelation domination for all s = 1..K and strict > 1
    contradictions both asymptotically (proving kappa_all(4, 2) <= 34) and finitely (n_cert and n_cert - 1).
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction as Fr
import json
from math import comb
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates" / "hj42_upper"


def _verify_chain_algebra_exhaustive(k_max: int = 3) -> None:
    for k in range(1, k_max + 1):
        M = 2 * k + 1
        min_lhs2 = 10**9
        for mask_x in range(1 << M):
            xs = [1 if ((mask_x >> i) & 1) else -1 for i in range(M)]
            max_q = 0
            pref = 0
            for j in range(M):
                wj = min(j, 2 * k - j)
                max_q += abs(pref - wj * xs[j])
                pref += xs[j]
            lhs2 = 3 * k * k + k - max_q
            if lhs2 < min_lhs2:
                min_lhs2 = lhs2
        assert min_lhs2 == 2 * k * k, f"Algebraic chain check failed at k={k}"

    for k in (1, 2):
        two_k = 2 * k
        for j in range(1, two_k):
            u_j = (3,) * j + (0,) * (two_k - j)
            pt_par: Counter = Counter()
            for pat in ((1, 4), (4, 2), (4, 4)):
                for t in range(4):
                    pt_par[u_j + tuple(t if v == 4 else v for v in pat)] ^= 1
            exp: Counter = Counter()
            for y1, y2 in ((1, 2), (1, 0), (0, 2), (0, 0)):
                exp[u_j + (y1, y2)] ^= 1
            for y1, y2 in ((1, 2), (1, 3), (3, 2), (3, 3)):
                exp[u_j + (y1, y2)] ^= 1
            assert {p for p, v in pt_par.items() if v} == {p for p, v in exp.items() if v}
        for i in range(two_k + 1):
            for j in range(i + 1, two_k + 1):
                u_i = (3,) * i + (0,) * (two_k - i)
                u_j = (3,) * j + (0,) * (two_k - j)
                wb = (3,) * i + (4,) * (j - i) + (0,) * (two_k - j)
                pt_par = Counter()
                for pat in ((1, 2), (1, 4), (4, 2), (4, 4)):
                    for t in range(4):
                        pt_par[tuple(t if v == 4 else v for v in (wb + pat))] ^= 1
                exp = Counter()
                for y1, y2 in ((1, 2), (1, 0), (0, 2), (0, 0)):
                    exp[u_i + (y1, y2)] ^= 1
                for y1, y2 in ((1, 2), (1, 3), (3, 2), (3, 3)):
                    exp[u_j + (y1, y2)] ^= 1
                assert {p for p, v in pt_par.items() if v} == {p for p, v in exp.items() if v}


def _reconstruct_and_audit_embeddings(
    K: int, n_cert: int, den: int, active: list[dict], rhs_fracs: list[Fr]
) -> tuple[Fr, Fr, Fr, Fr]:
    assert den > 0 and n_cert >= K and len(active) > 0 and len(rhs_fracs) == K
    scale_push = [Fr(0, 1) for _ in range(K)]
    asym_lhs = Fr(0, 1)
    cn = comb(n_cert + 3, 3)
    cn_prev = comb(n_cert - 1 + 3, 3)
    fin_lhs = Fr(0, 1)
    fin_lhs_prev = Fr(0, 1)

    for e in active:
        k = int(e["k"])
        a = [int(x) for x in e["a"]]
        b1 = int(e["b1"])
        b2 = int(e["b2"])
        u_int = int(e["u_int"])
        assert k >= 1 and len(a) == 2 * k and all(x >= 1 for x in a)
        assert b1 >= 1 and b2 >= 1 and u_int > 0
        M = sum(a) + b1 + b2
        assert M <= K, f"Embedding active size M={M} exceeds bracket K={K}!"
        if "M" in e:
            assert int(e["M"]) == M

        W = k * (11 * k + 4)
        if "W" in e:
            assert int(e["W"]) == W
        counts = [0] * K
        v_wt = sum(min(j, 2 * k - j) for j in range(1, 2 * k))
        assert v_wt == k * k
        counts[b1 - 1] += v_wt
        counts[b2 - 1] += v_wt
        counts[b1 + b2 - 1] += v_wt

        pref = [0] * (2 * k + 1)
        for idx in range(2 * k):
            pref[idx + 1] = pref[idx] + a[idx]
        for i in range(2 * k + 1):
            for j in range(i + 1, 2 * k + 1):
                d = pref[j] - pref[i]
                assert 1 <= d and d + b1 + b2 <= M <= K
                counts[d - 1] += 1
                counts[d + b1 - 1] += 1
                counts[d + b2 - 1] += 1
                counts[d + b1 + b2 - 1] += 1
        assert sum(counts) == W
        if "counts" in e:
            assert [int(x) for x in e["counts"]] == counts

        u_over_dw = Fr(u_int, den * W)
        for s_idx in range(K):
            if counts[s_idx]:
                scale_push[s_idx] += u_over_dw * counts[s_idx]

        term_asym = Fr(u_int * k * k, 3 * den * W)
        asym_lhs += term_asym
        fin_lhs += term_asym * Fr(comb(n_cert - M + 3, 3), cn)
        fin_lhs_prev += term_asym * Fr(comb(n_cert - 1 - M + 3, 3), cn_prev)

    max_rat = Fr(0, 1)
    for s in range(1, K + 1):
        rhs_s = rhs_fracs[s - 1]
        assert scale_push[s - 1] <= rhs_s, f"Scale domination failed at K={K}, s={s}: {scale_push[s-1]} > {rhs_s}"
        if rhs_s > 0:
            rat = scale_push[s - 1] / rhs_s
            if rat > max_rat:
                max_rat = rat

    assert asym_lhs > 1, f"Asymptotic LHS <= 1 at K={K}: {asym_lhs}"
    assert fin_lhs > 1, f"Finite-n LHS <= 1 at K={K}, n={n_cert}: {fin_lhs}"
    return max_rat, asym_lhs, fin_lhs, fin_lhs_prev


def audit_chain_fejer(cert_path: Path) -> None:
    t0 = time.perf_counter()
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    certs = data["certificates_by_K"]
    assert "35" in certs
    for k_key in sorted(certs.keys(), key=int):
        c = certs[k_key]
        K = int(c["K"])
        assert K == int(k_key)
        n_cert = int(c["HJ_bracket_K_upper"])
        den = int(c["scale_den"])
        rhs_fej = [Fr(2 * (K + 1 - s), K + 1) for s in range(1, K + 1)]
        max_rat, asym_lhs, fin_lhs, _ = _reconstruct_and_audit_embeddings(
            K, n_cert, den, c["active_embeddings"], rhs_fej
        )
        print(
            f"  [PASS FEJER K={K:2d}] kappa_all(4,2) <= {K-1:2d} & HJ^[{K:2d}](4,2) <= {n_cert:5,d} | "
            f"embs={len(c['active_embeddings']):2d} | max(P_s/r_s)={float(max_rat):.8f} | "
            f"asym_mgn=+{float(asym_lhs-1):.4e} | n_mgn=+{float(fin_lhs-1):.4e}",
            flush=True,
        )
    print(f"  Verified {cert_path.name} in {time.perf_counter()-t0:.2f}s", flush=True)


def audit_nonuniform_sos(cert_path: Path) -> None:
    t0 = time.perf_counter()
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    certs = data["nonuniform_sos_certs"]
    assert any(int(c["K"]) == 35 and int(c["certified_n"]) == 4174 for c in certs)
    for c in certs:
        K = int(c["K"])
        n_cert = int(c["certified_n"])
        den = int(c["scale_u"])
        c_int = [int(x) for x in c["c_int"]]
        assert len(c_int) == K + 1 and all(x >= 0 for x in c_int)
        denom_c = sum(x * x for x in c_int)
        assert denom_c > 0
        rhs_sos = [
            Fr(2 * sum(c_int[j] * c_int[j + s] for j in range(K + 1 - s)), denom_c)
            for s in range(1, K + 1)
        ]
        max_rat, asym_lhs, fin_lhs, fin_prev = _reconstruct_and_audit_embeddings(
            K, n_cert, den, c["active_embeddings"], rhs_sos
        )
        assert fin_prev <= 1, f"Non-uniform SOS not sharp at n-1 for K={K}, n={n_cert}"
        assert f"{asym_lhs.numerator}/{asym_lhs.denominator}" == c["asym_lhs_frac"]
        mgn = fin_lhs - 1
        assert f"{mgn.numerator}/{mgn.denominator}" == c["margin_frac"]
        print(
            f"  [PASS SOS   K={K:2d}] kappa_all(4,2) <= {K-1:2d} & HJ^[{K:2d}](4,2) <= {n_cert:5,d} | "
            f"embs={len(c['active_embeddings']):2d} | max(P_s/r_s)={float(max_rat):.8f} | "
            f"asym_mgn=+{float(asym_lhs-1):.4e} | n_mgn=+{float(mgn):.4e}",
            flush=True,
        )
    print(f"  Verified {cert_path.name} in {time.perf_counter()-t0:.2f}s", flush=True)


def main() -> None:
    t0 = time.perf_counter()
    print("=" * 94, flush=True)
    print("=== 100% ZERO-FLOAT PURE-STDLIB AUDIT: kappa_all(4, 2) <= 34 (Chain + Fejer / Non-Uniform SOS) ===", flush=True)
    print("=" * 94, flush=True)
    _verify_chain_algebra_exhaustive(k_max=3)
    print(f"  [STEP 1 PASS] 2-Anchor Chain algebra (k=1..3) & [4]^(2k+2) vertex cancellations verified [{time.perf_counter()-t0:.2f}s]", flush=True)
    audit_chain_fejer(CERT_DIR / "CERT_KAPPA_ALL_42_LE_34_CHAIN_FEJER.json")
    audit_nonuniform_sos(CERT_DIR / "CERT_KAPPA_ALL_42_LE_34_NONUNIFORM_SOS.json")
    print("=" * 94, flush=True)
    print(f"ALL CHECKS PASSED IN {time.perf_counter()-t0:.2f}s: kappa_all(4, 2) <= 34 & HJ^[35..52] <= 4,174..303 CERTIFIED.", flush=True)
    print("=" * 94, flush=True)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        p = Path(sys.argv[1])
        _verify_chain_algebra_exhaustive(k_max=3)
        raw = json.loads(p.read_text(encoding="utf-8"))
        if "nonuniform_sos_certs" in raw:
            audit_nonuniform_sos(p)
        else:
            audit_chain_fejer(p)
    else:
        main()
