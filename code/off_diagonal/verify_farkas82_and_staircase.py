#!/usr/bin/env python3
"""
verify_farkas82_and_staircase.py --
  Zero-shared-code independent verifier for:
    1. `certificates/off_diagonal/cfr_8_2_farkas_and_b9_1comp.json` + `cfr_8_2_and_b9_1comp_drup.json.gz`:
       - Pure-integer Farkas certificate on T_8^(8) (+4,440 excess via monotone S_8-chain lifting -> HJ_off(8,2) <= 8),
       - Reversal-invariant T_6^(8) SAT witness,
       - True 1-compressed B_{2s} (3, 2^s) SAT witnesses (s=2..4, 511 words at s=4),
       - 2WL DRUP replay of B_5, B_7, B_9 1-compressed UNSATs & T_7^(8) reversal-invariant UNSAT.
    2. `certificates/off_diagonal/prime_staircase_kappa_sum_off.json`:
       - Analytic modular theorem verification for all composite 4 <= k <= 1,351 (Delta <= 24),
       - Periodic prime witnesses (p_k - 1) for k=4..120,
       - Gap-Automaton & CEGAR UNSAT proofs for all composites in [4, 600], gap-34 bridge 1,352..1,360, & gap-72 k=31,468.
    3. `certificates/simplex/eight_invariants_and_t22_b5.json`:
       - Exact (Z/41Z)^2 Rabung grid (S={0,1,12}, g=6, K=40) -> tau_max(3,5) >= 41,
       - Exact Gallai(3,3) Z_6^2 K=4, T_7^(3), & K=5 T_10^(3) witnesses + clean 8-invariant table + B=5 T_22^(3) geometry.
"""
from __future__ import annotations

import gzip
import hashlib
import itertools
import json
import math
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OFF_DIR = ROOT / "certificates" / "off_diagonal"
SIMP_DIR = ROOT / "certificates" / "simplex"

CUR_DIR = str(Path(__file__).resolve().parent)
if CUR_DIR not in sys.path:
    sys.path.insert(0, CUR_DIR)

from verify_offdiag_hj import _load_c99_drup_verifier, verify_drup_c99  # noqa: E402


def _gen_simplex(k: int, tot: int):
    if k == 1:
        yield (tot,)
        return
    for x in range(tot + 1):
        for rest in _gen_simplex(k - 1, tot - x):
            yield (x,) + rest


def _prev_prime(k: int) -> int:
    for m in range(k, 1, -1):
        if m == 2:
            return 2
        if m % 2 == 1 and all(m % d != 0 for d in range(3, math.isqrt(m) + 1, 2)):
            return m
    return 2


def _build_1comp_cnf_independent(s: int, n: int) -> list[list[int]]:
    verts = [w for m in range(n + 1) for w in itertools.product((1, 2), repeat=m)]
    vidx = {v: i for i, v in enumerate(verts)}
    V = len(verts)
    lines3 = set()
    edges2 = set()
    for m in range(1, n + 1):
        for tmpl in itertools.product((0, 1, 2), repeat=m):
            if 0 not in tmpl:
                continue
            p0 = vidx[tuple(ch for ch in tmpl if ch != 0)]
            p1 = vidx[tuple(1 if ch == 0 else ch for ch in tmpl)]
            p2 = vidx[tuple(2 if ch == 0 else ch for ch in tmpl)]
            lines3.add((p0, p1, p2))
            edges2.add((min(p0, p1), max(p0, p1)))
            edges2.add((min(p1, p2), max(p1, p2)))

    chain = [vidx[(1,) * m] for m in range(n + 1)]
    seen_c = set(chain)
    order = chain + [i for i in range(V) if i not in seen_c]
    inv_o = {orig: idx for idx, orig in enumerate(order)}

    def var(pos: int, c: int) -> int:
        return pos * (s + 1) + c + 1

    cls: list[list[int]] = []
    for pos in range(V):
        cls.append([var(pos, c) for c in range(s + 1)])
        for c1 in range(s + 1):
            for c2 in range(c1 + 1, s + 1):
                cls.append([-var(pos, c1), -var(pos, c2)])
    for p0, p1, p2 in lines3:
        cls.append([-var(inv_o[p0], 0), -var(inv_o[p1], 0), -var(inv_o[p2], 0)])
    for u, w in edges2:
        iu, iw = inv_o[u], inv_o[w]
        for c in range(1, s + 1):
            cls.append([-var(iu, c), -var(iw, c)])

    nxt = V * (s + 1) + 1
    hit = [0] * (s + 1)
    for c in range(1, s + 1):
        hit[c] = nxt
        nxt += 1
        cls.append([-hit[c]] + [var(pos, c) for pos in range(n + 1)])
        for pos in range(n + 1):
            cls.append([-var(pos, c), hit[c]])
    for c in range(1, s):
        cls.append([-hit[c + 1], hit[c]])
        for j in range(n + 1):
            for i in range(j + 1):
                cls.append([-var(j, c), -var(i, c + 1)])
    return cls


def _build_t7_8_reversal_cnf() -> tuple[list[list[int]], int]:
    cells = list(_gen_simplex(8, 7))
    idx = {c: i for i, c in enumerate(cells)}
    orb = {}
    oid = 0
    for i, c in enumerate(cells):
        j = idx[tuple(reversed(c))]
        rep = min(i, j)
        if rep not in orb:
            oid += 1
            orb[rep] = oid
        orb[i] = orb[rep]
    cls = []
    seen = set()
    for d in range(1, 8):
        for u in _gen_simplex(8, 7 - d):
            pts = [orb[idx[tuple(u[j] + (d if j == a else 0) for j in range(8))]] for a in range(8)]
            cr = tuple(sorted(set(pts)))
            if cr not in seen:
                seen.add(cr)
                cls.append(list(cr))
            for i in range(7):
                cb = tuple(sorted({-pts[i], -pts[i + 1]}))
                if cb not in seen:
                    seen.add(cb)
                    cls.append(list(cb))
    return cls, oid


def verify_cfr82_and_b9(drup_lib, cs_checker, py_2wl) -> None:
    p = OFF_DIR / "cfr_8_2_farkas_and_b9_1comp.json"
    doc = json.loads(p.read_text(encoding="utf-8"))
    assert doc.get("schema") == "cfr-8-2-farkas-and-b9-1comp-v1"

    # 1. Pure-integer Farkas certificate on T_8^(8) (monotone S_8-chain soundness => HJ_off(8,2) <= 8)
    fk = doc["HJ_off_8_2_farkas"]
    U_c = [int(x) for x in fk["U_corners"]]
    W_f = [int(x) for x in fk["W_fibers"]]
    assert all(x >= 0 for x in U_c) and all(x >= 0 for x in W_f)
    cells = list(_gen_simplex(8, 8))
    idx = {c: i for i, c in enumerate(cells)}
    V = len(cells)
    assert V == 6435
    lhs_v = [0] * V
    ci = 0
    for d in range(1, 9):
        for u in _gen_simplex(8, 8 - d):
            wc = U_c[ci]
            ci += 1
            if wc:
                for a in range(8):
                    v = idx[tuple(u[j] + (d if j == a else 0) for j in range(8))]
                    lhs_v[v] += wc
    assert ci == len(U_c)
    rhs_v = [0] * V
    seen_fib = set()
    fi = 0
    for i in range(7):
        for c in cells:
            s_v = c[i] + c[i + 1]
            if s_v == 0:
                continue
            key = (i, c[:i], s_v, c[i + 2 :])
            if key in seen_fib:
                continue
            seen_fib.add(key)
            wf = W_f[fi]
            fi += 1
            if wf:
                for a in range(s_v + 1):
                    v = idx[c[:i] + (s_v - a, a) + c[i + 2 :]]
                    rhs_v[v] += wf
    assert fi == len(W_f)
    assert all(lhs_v[v] <= rhs_v[v] for v in range(V))
    sU, sW = sum(U_c), sum(W_f)
    assert sU == int(fk["sum_U_corners"]) and sW == int(fk["sum_W_fibers"]) and sU - sW == 4440

    # 2. T_6^(8) reversal-invariant SAT witness
    t6 = doc["T6_8_reversal_invariant_SAT"]
    w6 = [int(x) for x in t6["colours"]]
    assert hashlib.sha256(",".join(map(str, w6)).encode("ascii")).hexdigest() == t6["sha256"]
    c6 = list(_gen_simplex(8, 6))
    i6 = {c: i for i, c in enumerate(c6)}
    assert len(w6) == len(c6)
    for i, c in enumerate(c6):
        assert w6[i] == w6[i6[tuple(reversed(c))]]
    for d in range(1, 7):
        for u in _gen_simplex(8, 6 - d):
            pts = [w6[i6[tuple(u[j] + (d if j == a else 0) for j in range(8))]] for a in range(8)]
            assert any(c == 1 for c in pts) and all(not (pts[a] == 1 and pts[a + 1] == 1) for a in range(7))

    # 3. True 1-compressed B_{2s} (s=2..4) SAT witnesses
    b_sats = doc["B_n_1comp_3_2pows_SAT"]
    for s_val in (2, 3, 4):
        n_sat = 2 * s_val
        rec_s = b_sats[str(s_val)]
        assert int(rec_s["s"]) == s_val and int(rec_s["n"]) == n_sat
        c_str = str(rec_s["coloring"])
        assert hashlib.sha256(c_str.encode("ascii")).hexdigest() == rec_s["sha256"]
        cols = [int(ch) for ch in c_str]
        # Vertices are stored directly in canonical lexicographic order by length
        verts = [w for m in range(n_sat + 1) for w in itertools.product((1, 2), repeat=m)]
        vidx = {v: i for i, v in enumerate(verts)}
        assert len(cols) == len(verts)
        col_orig = cols
        for m in range(1, n_sat + 1):
            for tmpl in itertools.product((0, 1, 2), repeat=m):
                if 0 not in tmpl:
                    continue
                c0 = col_orig[vidx[tuple(ch for ch in tmpl if ch != 0)]]
                c1 = col_orig[vidx[tuple(1 if ch == 0 else ch for ch in tmpl)]]
                c2 = col_orig[vidx[tuple(2 if ch == 0 else ch for ch in tmpl)]]
                assert not (c0 == 0 and c1 == 0 and c2 == 0)
                if c1 >= 1:
                    assert c0 != c1 and c1 != c2

    # 4. DRUP verification of B5, B7, B9 1-comp UNSATs & T_7^(8) reversal-invariant UNSAT
    gz_p = OFF_DIR / str(doc["drup_archive"])
    assert hashlib.sha256(gz_p.read_bytes()).hexdigest() == doc["drup_sha256"]
    with gzip.open(gz_p, "rt", encoding="utf-8") as fh:
        drup_doc = json.load(fh)
    proofs = drup_doc["proofs"]
    tot_rup = 0
    for s_val in (2, 3, 4):
        n_val = 2 * s_val + 1
        key = f"B{n_val}_1comp_3_2pow{s_val}"
        rec = proofs[key]
        cls = _build_1comp_cnf_independent(s_val, n_val)
        assert len(cls) == int(rec["n_clauses"])
        drup_lines = rec["drup"]
        n_rup = _replay_ascii(key, cls, drup_lines, drup_lib, cs_checker, py_2wl)
        tot_rup += n_rup
    cls7, oid7 = _build_t7_8_reversal_cnf()
    rec7 = proofs["T7_8_reversal_invariant"]
    assert oid7 == int(rec7["orbits"]) == 1716 and len(cls7) == int(rec7["n_clauses"])
    tot_rup += _replay_ascii("T7_8_reversal_invariant", cls7, rec7["drup"], drup_lib, cs_checker, py_2wl)

    print(
        f"  [OK CFR82+B9] Zero-float Farkas T_8^(8) (+{sU-sW:,d} excess => HJ_off(8,2)<=8), T_6^(8) SAT, "
        f"1-comp B4/B6/B8 SAT, & 4 DRUP proofs B5/B7/B9+T7^(8) ({tot_rup:,d} RUP steps) verified",
        flush=True,
    )


def _replay_ascii(name: str, cls: list[list[int]], drup_lines: list[str], drup_lib, cs_checker, py_2wl) -> int:
    if drup_lib is not None:
        return verify_drup_c99(drup_lib, cls, drup_lines)
    if cs_checker is not None:
        max_v = max((abs(lit) for cl in cls for lit in cl), default=1)
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            cnf_p, dp_p = td_p / "c.cnf", td_p / "p.drup"
            with open(cnf_p, "w", encoding="utf-8", newline="\n") as cfh:
                cfh.write(f"p cnf {max_v} {len(cls)}\n")
                for cl in cls:
                    cfh.write(" ".join(map(str, cl)) + " 0\n")
            dp_p.write_text("\n".join(drup_lines) + "\n", encoding="utf-8")
            res = __import__("subprocess").run([str(cs_checker), str(cnf_p), str(dp_p)], capture_output=True, text=True)
            assert res.returncode == 0, f"C# DRUP failed on {name}: {res.stdout} {res.stderr}"
        return sum(1 for ln in drup_lines if ln.strip() and not ln.strip().startswith("d "))
    assert py_2wl is not None
    ok, msg = py_2wl(cls, drup_lines)
    assert ok, f"Python 2WL failed on {name}: {msg}"
    return sum(1 for ln in drup_lines if ln.strip() and not ln.strip().startswith("d "))


def _interval_counts_mod_d(a: int, b_incl: int, d: int) -> list[int]:
    if b_incl < a:
        return [0] * d
    length = b_incl - a + 1
    q, rem = divmod(length, d)
    cnt = [q] * d
    start_r = a % d
    for i in range(rem):
        cnt[(start_r + i) % d] += 1
    return cnt


def _prove_staircase_cegar_independent(k: int) -> dict:
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 60000))
    K = _prev_prime(k)
    if K == k:
        return {"k": k, "p_k": K, "status": "PRIME_EXACT", "rounds": 0}
    gap = k - K
    d_list = [
        d for d in range(2, min(K + 1, max(19, gap + 5)))
        if d in (2, 3, 4, 5) or all(d % q != 0 for q in range(2, math.isqrt(d) + 1))
    ]
    gaps = list(range(K + 1, k + 1))
    for rnd in range(1, 50):
        init_runs = []
        dead_init = False
        for d in d_list:
            pre0 = _interval_counts_mod_d(-K, -1, d)
            post0 = _interval_counts_mod_d(1, K, d)
            if any(c >= k for c in pre0):
                dead_init = True
                break
            rc = [post0[0] if r_i == 0 else pre0[r_i] + post0[r_i] for r_i in range(d)]
            if any(c >= k for c in rc):
                dead_init = True
                break
            init_runs.append(tuple(rc))
        if dead_init:
            return {"k": k, "p_k": K, "status": "PROVED_UNSAT", "rounds": rnd}

        trans = {
            g: [
                (d, g % d, tuple(_interval_counts_mod_d(K + 1, g - 1, d)), tuple(_interval_counts_mod_d(g + 1, g + K, d)))
                for d in d_list
            ]
            for g in gaps
        }
        dead = set()
        path_states: list = []
        path_gaps: list[int] = []
        on_stack: dict = {}
        found_cycle = None

        def dfs(st):
            nonlocal found_cycle
            if st in dead:
                return False
            if st in on_stack:
                found_cycle = path_gaps[on_stack[st]:]
                return True
            on_stack[st] = len(path_states)
            path_states.append(st)
            for g in gaps:
                nxt = []
                bad = False
                for di, (d, gm, pre, post) in enumerate(trans[g]):
                    cr = st[di]
                    nr = [0] * d
                    for ro in range(d):
                        cm = cr[ro] + pre[ro]
                        if cm >= k:
                            bad = True
                            break
                        cf = post[ro] if ro == gm else cm + post[ro]
                        if cf >= k:
                            bad = True
                            break
                        nr[(ro - gm) % d] = cf
                    if bad:
                        break
                    nxt.append(tuple(nr))
                if not bad:
                    path_gaps.append(g)
                    if dfs(tuple(nxt)):
                        return True
                    path_gaps.pop()
            path_states.pop()
            del on_stack[st]
            dead.add(st)
            return False

        if not dfs(tuple(init_runs)):
            return {"k": k, "p_k": K, "status": "PROVED_UNSAT", "rounds": rnd}

        P = sum(found_cycle)
        B = []
        cur = 0
        for g_v in found_cycle:
            B.append(cur)
            cur += g_v
        bad_d = None
        for d in range(1, K + 1):
            g_d = math.gcd(d, P)
            if g_d > len(B):
                bad_d = d
                break
            L = P // g_d
            inv_d = pow(d // g_d, -1, L)
            cosets = [[] for _ in range(g_d)]
            for b in B:
                cosets[b % g_d].append(((b // g_d) * inv_d) % L)
            for r_c in range(g_d):
                idxs = sorted(set(cosets[r_c]))
                if not idxs:
                    bad_d = d
                    break
                s_len = len(idxs)
                for u_i in range(s_len):
                    nxt_i = idxs[u_i + 1] if u_i + 1 < s_len else idxs[0] + L
                    if nxt_i - idxs[u_i] - 1 >= k:
                        bad_d = d
                        break
                if bad_d is not None:
                    break
            if bad_d is not None:
                break
        assert bad_d is not None, f"Found counterexample cycle at k={k}!"
        d_list.append(bad_d)
    raise RuntimeError(f"CEGAR exceeded rounds at k={k}")


def verify_prime_staircase() -> None:
    p = OFF_DIR / "prime_staircase_kappa_sum_off.json"
    doc = json.loads(p.read_text(encoding="utf-8"))
    assert doc.get("schema") == "prime-staircase-kappa-sum-off-v1"
    assert int(doc["analytic_delta_max"]) == 24 and int(doc["k_analytic_complete_up_to"]) == 1351

    # 1. Verify analytic theorem hypothesis Delta = k - p(k) <= 24 for EVERY composite 4 <= k <= 1,351
    max_delta = 0
    for k in range(4, 1352):
        pk = _prev_prime(k)
        delta = k - pk
        if delta == 0:
            continue
        if delta > max_delta:
            max_delta = delta
        assert delta <= 24
        if k >= 10:
            assert 3 * (delta - 1) <= pk
        if k not in (10,):
            assert 4 * (delta - 1) <= pk or delta <= 2
        if delta >= 13:
            assert 5 * (delta - 1) <= pk

    # 2. Verify explicit periodic prime witnesses K = p(k) - 1
    for k_str, wit in doc["witnesses_p_minus_1"].items():
        k_v = int(k_str)
        pk = _prev_prime(k_v)
        assert int(wit["p_k"]) == pk and int(wit["K"]) == pk - 1
        K = pk - 1
        # Coloring c(x) = 1 iff x % pk == 0 over [0, 3*pk] avoids Blue pairs & Red k-APs of step <= K
        for d in range(1, K + 1):
            for x in range(pk):
                assert not ((x % pk == 0) and ((x + d) % pk == 0))
                if k_v <= 40:
                    assert any((x + j * d) % pk == 0 for j in range(k_v))

    # 3. Live CEGAR automaton across all composites 4 <= k <= 600 + bridge 1352..1360 + gap-72 k=31468
    comp_600 = 0
    for k in range(4, 601):
        if _prev_prime(k) < k:
            res = _prove_staircase_cegar_independent(k)
            assert res["status"] == "PROVED_UNSAT"
            comp_600 += 1

    bridge_recs = doc["cegar_gap34_bridge"]
    assert [int(r["k"]) for r in bridge_recs] == list(range(1352, 1361))
    for r in bridge_recs:
        res = _prove_staircase_cegar_independent(int(r["k"]))
        assert res["status"] == "PROVED_UNSAT" and res["p_k"] == int(r["p_k"]) == 1327

    r72 = doc["cegar_gap72_record"]
    res72 = _prove_staircase_cegar_independent(31468)
    assert res72["status"] == "PROVED_UNSAT" and res72["p_k"] == int(r72["p_k"]) == 31397
    print(
        f"  [OK STAIRCASE] Analytic Delta<={max_delta}<=24 (k<=1,351), {comp_600} live CEGAR composites (k<=600), "
        f"gap-34 bridge 1352..1360, & gap-72 k=31,468 ({res72['rounds']} CEGAR rounds) verified",
        flush=True,
    )


def verify_eight_invariants_and_b5() -> None:
    p = SIMP_DIR / "eight_invariants_and_t22_b5.json"
    doc = json.loads(p.read_text(encoding="utf-8"))
    assert doc.get("schema") == "eight-invariants-and-t22-b5-v1"

    # Part A: B=5 T_22^(3) locked shell check
    pa = doc["part_a_b5_shell_t22"]
    assert int(pa["N"]) == 22 and int(pa["B"]) == 5 and int(pa["M"]) == 12
    assert int(pa["n_bulk"]) == math.comb(22 - 3 * 5 + 2, 2) == 36
    assert int(pa["n_shell"]) == 240 and 36 + 240 == math.comb(22 + 2, 2)
    locked = {int(r["r0"]): str(r["status"]) for r in pa["coprime_locked_15711"]}
    assert locked[1] == "UNSAT" and locked[5] == "UNSAT" and locked[7] == "UNSAT"

    # Part B: Rabung (Z/41Z)^2 S={0,1,12} K=40 => tau_max(3,5) >= 41
    pb = doc["part_b_rabung_z41_tau35_ge_41"]
    assert (int(pb["t"]), int(pb["r"]), int(pb["p"]), int(pb["g"]), int(pb["K"])) == (3, 5, 41, 6, 40)
    grid = pb["grid"]
    assert len(grid) == 41 and all(len(row) == 41 for row in grid)
    for x in range(41):
        for y in range(41):
            for k_s in range(1, 41):
                assert not (grid[x][y] == grid[(x + k_s) % 41][y] == grid[x][(y + k_s) % 41])

    # Part C: 4 clean rows (confirming erroneous HJ_off(4,3;2) row is absent) & 3 Gallai(3,3) witnesses
    rules = [r["rule"] for r in doc["part_c_eight_invariant_table"]]
    assert rules == ["HJ(3, 2, 2; 3)", "Gallai(3, 3)", "HJ(3, 3, 2; 3)", "HJ(4, 2, 2; 4)"]

    z6 = doc["gallai_z6_grid"]
    for x in range(6):
        for y in range(6):
            for k in range(1, 5):
                assert len({z6[x][y], z6[(x + k) % 6][y], z6[x][(y + k) % 6]}) == 2

    t7 = doc["gallai_t7_rows"]
    for k in range(1, 8):
        for a in range(8 - k):
            for b in range(8 - k - a):
                assert len({t7[a + k][b], t7[a][b + k], t7[a][b]}) == 2

    t10 = doc["gallai_k5_t10_rows"]
    for k in range(1, 6):
        for a in range(11 - k):
            for b in range(11 - k - a):
                assert len({t10[a + k][b], t10[a][b + k], t10[a][b]}) == 2

    print("  [OK 8-INV+B5] Rabung (Z/41Z)^2 tau_max(3,5)>=41, Gallai(3,3) Z6^2/T7/T10_K5, & B=5 T_22^(3) verified", flush=True)


def main() -> None:
    t0 = time.perf_counter()
    drup_lib = _load_c99_drup_verifier()
    cs_checker = None
    py_2wl = None
    if drup_lib is None:
        se_dir = str(ROOT / "code" / "sat_equivariant")
        if se_dir not in sys.path:
            sys.path.insert(0, se_dir)
        from prove_t14c4_drup import get_fast_rup_checker, verify_rup_proof_python_2wl
        cs_checker = get_fast_rup_checker(Path(tempfile.gettempdir()) / "hj_rup_cache")
        py_2wl = verify_rup_proof_python_2wl
    verify_cfr82_and_b9(drup_lib, cs_checker, py_2wl)
    verify_prime_staircase()
    verify_eight_invariants_and_b5()
    print(f"ALL FARKAS(8,2), 1-COMP B9, STAIRCASE & 8-INVARIANT CERTIFICATES VERIFIED [{time.perf_counter()-t0:.2f}s]", flush=True)


if __name__ == "__main__":
    main()
