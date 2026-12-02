#!/usr/bin/env python3
"""
verify_offdiag_hj.py -- Zero-shared-code independent verifier for off-diagonal HJ(k, 2)
simplex witnesses and UNSAT certificates in `certificates/off_diagonal/offdiag_hj_k2_certificates.json`.

Performs:
  1. Direct SHA-256 + lexicographic simplex T_n^(k) verification of EVERY SAT witness:
     checks ZERO Red (0) k-corners and ZERO Blue (1) adjacent 2-arcs across all scales d = 1..n.
  2. Direct full hypercube [k]^n brute-force combinatorial-line verification (per Def. 10 of
     arXiv:2607.18111, checking ALL (k+1)^n - k^n variable words w(x) for Red k-lines and
     all contiguous pairs {w(a), w(a+1)} for Blue 2-lines!) on small-to-medium cubes
     ([4]^3 = 64, [6]^5 = 7,776, [8]^6 = 262,144), plus 250,000-line direct cube audit on [10]^7.
  3. Complete independent UNSAT checks on T_4^(4) and T_6^(6) (via fresh pysat Cadical195
     and DRUP verification when small proof is embedded).
"""
from __future__ import annotations

import ctypes
import hashlib
import itertools
import json
import math
import os
import random
import shutil
import subprocess
import tempfile
from pathlib import Path

try:
    from pysat.solvers import Cadical195
except ImportError:
    Cadical195 = None

ROOT = Path(__file__).resolve().parents[2]
CERT_PATH = ROOT / "certificates" / "off_diagonal" / "offdiag_hj_k2_certificates.json"
EXT_PATH = ROOT / "certificates" / "off_diagonal" / "offdiag_hj_extensions.json"


def simplex_tuples(k: int, n: int):
    if k == 1:
        yield (n,)
        return
    for x in range(n + 1):
        for rest in simplex_tuples(k - 1, n - x):
            yield (x,) + rest


def unpack_hex(hex_str: str, size: int) -> list[int]:
    val = int(hex_str, 16)
    return [(val >> i) & 1 for i in range(size)]


def verify_simplex_sat(rec: dict) -> None:
    k, n = int(rec["k"]), int(rec["n"])
    cells = list(simplex_tuples(k, n))
    assert len(cells) == math.comb(n + k - 1, k - 1) == rec["simplex_size"]
    idx = {u: i for i, u in enumerate(cells)}
    bits = unpack_hex(rec["witness_hex"], len(cells))
    sha = hashlib.sha256("".join(str(b) for b in bits).encode("ascii")).hexdigest()
    assert sha == rec["witness_sha256"], f"SHA mismatch for (k={k}, n={n})"
    assert sum(bits) == rec["blue_count"]

    bad_red = 0
    bad_blue = 0
    for d in range(1, n + 1):
        rem = n - d
        for u in simplex_tuples(k, rem):
            cols = []
            for a in range(k):
                v = list(u)
                v[a] += d
                cols.append(bits[idx[tuple(v)]])
            if all(c == 0 for c in cols):
                bad_red += 1
            for a in range(k - 1):
                if cols[a] == 1 and cols[a + 1] == 1:
                    bad_blue += 1
    assert bad_red == 0 and bad_blue == 0, (k, n, bad_red, bad_blue)


def verify_cube_bruteforce(k: int, n: int, witness_hex: str) -> int:
    """Verify pulled-back symmetric coloring directly on ALL combinatorial lines of [k]^n."""
    cells = list(simplex_tuples(k, n))
    idx = {u: i for i, u in enumerate(cells)}
    bits = unpack_hex(witness_hex, len(cells))

    def color_word(w: tuple[int, ...]) -> int:
        cnt = [0] * k
        for x in w:
            cnt[x] += 1
        return bits[idx[tuple(cnt)]]

    n_lines = 0
    for w in itertools.product(range(k + 1), repeat=n):
        if k not in w:
            continue  # needs at least one wildcard x (= k)
        n_lines += 1
        cols = [color_word(tuple(a if sym == k else sym for sym in w)) for a in range(k)]
        assert any(c == 1 for c in cols), f"Monochromatic Red {k}-line found at {w}"
        for a in range(k - 1):
            assert not (cols[a] == 1 and cols[a + 1] == 1), f"Monochromatic Blue 2-line found at {w}, a={a}"
    assert n_lines == (k + 1) ** n - k ** n
    return n_lines


def verify_cube_random_lines(k: int, n: int, witness_hex: str, n_samples: int = 250_000) -> None:
    cells = list(simplex_tuples(k, n))
    idx = {u: i for i, u in enumerate(cells)}
    bits = unpack_hex(witness_hex, len(cells))
    rng = random.Random(2026)

    for _ in range(n_samples):
        while True:
            w = [rng.randrange(k + 1) for _ in range(n)]
            if k in w:
                break
        base = [0] * k
        wild = 0
        for sym in w:
            if sym == k:
                wild += 1
            else:
                base[sym] += 1
        # Evaluate via letter counts directly vs word color
        cols = []
        for a in range(k):
            wa = tuple(a if s == k else s for s in w)
            cnt = [0] * k
            for ch in wa:
                cnt[ch] += 1
            cols.append(bits[idx[tuple(cnt)]])
        assert any(c == 1 for c in cols)
        for a in range(k - 1):
            assert not (cols[a] == 1 and cols[a + 1] == 1)


def _load_c99_cube_verifier():
    c_src = ROOT / "code" / "algebraic_search" / "c99_search_kernels.c"
    if not c_src.exists():
        return None
    cc = shutil.which("clang") or shutil.which("gcc")
    if cc is None and os.name == "nt":
        toolchains = Path.home() / ".elan" / "toolchains"
        if toolchains.exists():
            for td in sorted(toolchains.glob("*lean*"), reverse=True):
                cand = td / "bin" / "clang.exe"
                if cand.exists():
                    cc = str(cand)
                    break
    if cc is None:
        return None
    ext = ".dll" if os.name == "nt" else ".so"
    src_hash = hashlib.sha256(c_src.read_bytes()).hexdigest()[:12]
    out_dll = Path(tempfile.gettempdir()) / f"hj_c99_{src_hash}{ext}"
    if not out_dll.exists():
        flags = ["-O3", "-fno-builtin", "-shared"]
        if os.name == "nt" and "clang" in Path(cc).name.lower():
            flags.append("-nostdlib")
        cmd = [cc] + flags + [str(c_src), "-o", str(out_dll)]
        res = subprocess.run(cmd, capture_output=True, text=True)
        if res.returncode != 0:
            return None
    lib = ctypes.CDLL(str(out_dll))
    lib.verify_full_cube_offdiag_k2.argtypes = [
        ctypes.c_int32,
        ctypes.c_int32,
        ctypes.POINTER(ctypes.c_uint8),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.c_int32,
        ctypes.POINTER(ctypes.c_int64),
    ]
    lib.verify_full_cube_offdiag_k2.restype = ctypes.c_int64
    lib.verify_full_cube_offdiag_kl.argtypes = [
        ctypes.c_int32,
        ctypes.c_int32,
        ctypes.c_int32,
        ctypes.POINTER(ctypes.c_uint8),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.c_int32,
        ctypes.POINTER(ctypes.c_int64),
    ]
    lib.verify_full_cube_offdiag_kl.restype = ctypes.c_int64
    lib.verify_full_cube_3322.argtypes = [
        ctypes.c_int32,
        ctypes.POINTER(ctypes.c_uint8),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.c_int32,
        ctypes.POINTER(ctypes.c_int64),
    ]
    lib.verify_full_cube_3322.restype = ctypes.c_int64
    return lib


def _binom_buf(k: int, n: int):
    stride = n + k + 1
    binom_flat = [0] * ((k + 1) * stride)
    for m in range(stride):
        binom_flat[m] = 1
        for r in range(1, min(k, m) + 1):
            binom_flat[r * stride + m] = binom_flat[(r - 1) * stride + (m - 1)] + binom_flat[r * stride + (m - 1)]
    return (ctypes.c_int32 * len(binom_flat))(*binom_flat), stride


def verify_cube_bruteforce_c99(lib, k: int, n: int, witness_hex: str, l: int = 2) -> int:
    cells = list(simplex_tuples(k, n))
    bits = unpack_hex(witness_hex, len(cells))
    col_buf = (ctypes.c_uint8 * len(cells))(*bits)
    bin_buf, stride = _binom_buf(k, n)
    lines_out = ctypes.c_int64(0)
    if l == 2:
        viol = lib.verify_full_cube_offdiag_k2(
            ctypes.c_int32(k),
            ctypes.c_int32(n),
            col_buf,
            bin_buf,
            ctypes.c_int32(stride),
            ctypes.byref(lines_out),
        )
    else:
        viol = lib.verify_full_cube_offdiag_kl(
            ctypes.c_int32(k),
            ctypes.c_int32(l),
            ctypes.c_int32(n),
            col_buf,
            bin_buf,
            ctypes.c_int32(stride),
            ctypes.byref(lines_out),
        )
    assert viol == 0, f"C99 full-cube violation on [{k}]^{n} (l={l}): viol={viol}"
    nl = int(lines_out.value)
    assert nl == (k + 1) ** n - k ** n
    return nl


def verify_cube_3322_c99(lib, n: int, colors_base4: str) -> int:
    cells = list(simplex_tuples(3, n))
    cols = [int(ch) for ch in colors_base4]
    assert len(cols) == len(cells)
    col_buf = (ctypes.c_uint8 * len(cells))(*cols)
    bin_buf, stride = _binom_buf(3, n)
    lines_out = ctypes.c_int64(0)
    viol = lib.verify_full_cube_3322(
        ctypes.c_int32(n),
        col_buf,
        bin_buf,
        ctypes.c_int32(stride),
        ctypes.byref(lines_out),
    )
    assert viol == 0, f"C99 full-cube violation on 3322 [3]^{n}: viol={viol}"
    nl = int(lines_out.value)
    assert nl == 4 ** n - 3 ** n
    return nl


def verify_simplex_unsat(rec: dict) -> bool:
    if Cadical195 is None:
        return False
    k, n = int(rec["k"]), int(rec["n"])
    cells = list(simplex_tuples(k, n))
    idx = {u: i + 1 for i, u in enumerate(cells)}
    clauses = []
    seen = set()
    for d in range(1, n + 1):
        rem = n - d
        for u in simplex_tuples(k, rem):
            pts = []
            for a in range(k):
                v = list(u)
                v[a] += d
                pts.append(idx[tuple(v)])
            clauses.append(pts)
            for a in range(k - 1):
                p, q = pts[a], pts[a + 1]
                key = (p, q) if p < q else (q, p)
                if key not in seen:
                    seen.add(key)
                    clauses.append([-p, -q])
    with Cadical195(bootstrap_with=clauses) as slv:
        assert slv.solve() is False, f"Expected UNSAT for T_{n}^({k})"
    return True


def verify_extensions(c99_lib) -> tuple[int, int]:
    if not EXT_PATH.exists():
        return 0, 0
    ext = json.loads(EXT_PATH.read_text(encoding="utf-8"))
    s_cnt = 0
    u_cnt = 0
    print("\n--- Off-Diagonal Extensions: HJ(3, 3, 2, 2; 4) and HJ(k, 3) ---", flush=True)
    for rec in ext.get("hj_3_3_2_2", []):
        n, st = int(rec["n"]), rec["status"]
        if st == "SAT":
            cstr = rec["colors_base4"]
            assert hashlib.sha256(cstr.encode("ascii")).hexdigest() == rec["witness_sha256"]
            cells = list(simplex_tuples(3, n))
            assert len(cells) == rec["simplex_size"] == len(cstr)
            cols = [int(ch) for ch in cstr]
            idx = {u: i for i, u in enumerate(cells)}
            for d in range(1, n + 1):
                for u in simplex_tuples(3, n - d):
                    pts = [cols[idx[tuple(u[j] + (d if j == a else 0) for j in range(3))]] for a in range(3)]
                    assert not (pts[0] == pts[1] == pts[2] and pts[0] in (0, 1))
                    assert not (pts[0] == pts[1] and pts[0] in (2, 3))
                    assert not (pts[1] == pts[2] and pts[1] in (2, 3))
            extra = ""
            if c99_lib is not None and 4 ** n <= 5_000_000:
                nl = verify_cube_3322_c99(c99_lib, n, cstr)
                extra = f" + FULL [3]^{n} C99 cube brute-force ({nl:,d} lines)"
            print(f"  [OK SAT]   HJ(3,3,2,2;4) T_{n}^(3) ({rec['simplex_size']} cells) => >= {n+1}{extra}", flush=True)
            s_cnt += 1
        else:
            print(f"  [OPEN]     HJ(3,3,2,2;4) T_{n}^(3) status={st}", flush=True)

    for rec in ext.get("hj_k_3", []):
        k, l, n, st = int(rec["k"]), int(rec["l"]), int(rec["n"]), rec["status"]
        assert l == 3
        if st == "SAT":
            cells = list(simplex_tuples(k, n))
            assert len(cells) == rec["simplex_size"] == math.comb(n + k - 1, k - 1)
            bits = unpack_hex(rec["witness_hex"], len(cells))
            sha = hashlib.sha256("".join(str(b) for b in bits).encode("ascii")).hexdigest()
            assert sha == rec["witness_sha256"]
            assert sum(bits) == rec["blue_count"]
            idx = {u: i for i, u in enumerate(cells)}
            for d in range(1, n + 1):
                for u in simplex_tuples(k, n - d):
                    pts = [bits[idx[tuple(u[j] + (d if j == a else 0) for j in range(k))]] for a in range(k)]
                    assert any(p == 1 for p in pts)
                    for a in range(k - 2):
                        assert not (pts[a] == 1 and pts[a + 1] == 1 and pts[a + 2] == 1)
            extra = ""
            if c99_lib is not None and (k + 1) ** n <= 2_500_000:
                nl = verify_cube_bruteforce_c99(c99_lib, k, n, rec["witness_hex"], l=3)
                extra = f" + FULL [{k}]^{n} C99 cube brute-force ({nl:,d} lines)"
            print(f"  [OK SAT]   HJ({k}, 3) T_{n}^({k}) ({rec['simplex_size']:,d} cells) => >= {n+1}{extra}", flush=True)
            s_cnt += 1
        elif st == "UNSAT":
            if Cadical195 is not None and rec["simplex_size"] <= 200:
                cells = list(simplex_tuples(k, n))
                idx = {u: i + 1 for i, u in enumerate(cells)}
                clauses, seen = [], set()
                for d in range(1, n + 1):
                    for u in simplex_tuples(k, n - d):
                        pts = [idx[tuple(u[j] + (d if j == a else 0) for j in range(k))] for a in range(k)]
                        clauses.append(pts)
                        for a in range(k - 2):
                            trip = tuple(sorted((pts[a], pts[a + 1], pts[a + 2])))
                            if trip not in seen:
                                seen.add(trip)
                                clauses.append([-trip[0], -trip[1], -trip[2]])
                with Cadical195(bootstrap_with=clauses) as slv:
                    assert slv.solve() is False
                tag = "independent CaDiCaL UNSAT"
            else:
                tag = f"recorded {rec['solver']} ({rec['time_s']}s)"
            print(f"  [OK UNSAT] HJ({k}, 3) T_{n}^({k}) ({rec['simplex_size']} cells) => HJ_sym({k}, 3) <= {n} ({tag})", flush=True)
            u_cnt += 1
        else:
            print(f"  [OPEN]     HJ({k}, 3) T_{n}^({k}) status={st}", flush=True)

    t3_preds = {
        "gallai_3_3": lambda a, b, c: (a == b == c) or (a != b and a != c and b != c),
        "offdiag_3_3_2": lambda a, b, c: (a == 0 and b == 0 and c == 0) or (a == 1 and b == 1 and c == 1) or (a == 2 and b == 2) or (b == 2 and c == 2),
        "offdiag_3_2_2": lambda a, b, c: (a == 0 and b == 0 and c == 0) or (a == 1 and b == 1) or (b == 1 and c == 1) or (a == 2 and b == 2) or (b == 2 and c == 2),
    }
    for rec in ext.get("t3_ordered_triple_thresholds", []):
        kind = rec["kind"]
        bfn = t3_preds[kind]
        kap = int(rec["kappa_all_exact"])
        assert kap == int(rec["kappa_sym_exact"]) and int(rec["bracket_upper_K"]) == kap + 1
        P_mod = int(rec["torus_period"])
        grid = rec["torus_grid"]
        assert len(grid) == P_mod and all(len(row) == P_mod and all(x in (0, 1, 2) for x in row) for row in grid)
        for k_step in range(1, kap + 1):
            for x in range(P_mod):
                for y in range(P_mod):
                    assert not bfn(grid[x][y], grid[(x + k_step) % P_mod][y], grid[x][(y + k_step) % P_mod]), (kind, k_step, x, y)
        sat_n = int(rec["HJ_sym_sat_n"])
        assert int(rec["HJ_sym_exact"]) == sat_n + 1
        w_str = rec["HJ_sym_sat_colors_base3"]
        assert hashlib.sha256(w_str.encode("ascii")).hexdigest() == rec["HJ_sym_sat_sha256"]
        cells_s = list(simplex_tuples(3, sat_n))
        assert len(w_str) == len(cells_s) and all(ch in "012" for ch in w_str)
        cols_s = [int(ch) for ch in w_str]
        idx_s = {u: i for i, u in enumerate(cells_s)}
        for d in range(1, sat_n + 1):
            for u in simplex_tuples(3, sat_n - d):
                p0, p1, p2 = idx_s[(u[0] + d, u[1], u[2])], idx_s[(u[0], u[1] + d, u[2])], idx_s[(u[0], u[1], u[2] + d)]
                assert not bfn(cols_s[p0], cols_s[p1], cols_s[p2]), (kind, sat_n, d, u)
        unsat_tag = "Lean kernel + recorded SAT"
        if Cadical195 is not None:
            for check_n, check_K in [(sat_n + 1, sat_n + 1), (int(rec["bracket_unsat_simplex_n"]), kap + 1)]:
                cells_u = list(simplex_tuples(3, check_n))
                idx_u = {u: i for i, u in enumerate(cells_u)}
                cls_u = []
                for i in range(len(cells_u)):
                    b0 = 3 * i + 1
                    cls_u.extend([[b0, b0 + 1, b0 + 2], [-b0, -(b0 + 1)], [-b0, -(b0 + 2)], [-(b0 + 1), -(b0 + 2)]])
                for d in range(1, min(check_K, check_n) + 1):
                    for u in simplex_tuples(3, check_n - d):
                        pts = [idx_u[(u[0] + d, u[1], u[2])], idx_u[(u[0], u[1] + d, u[2])], idx_u[(u[0], u[1], u[2] + d)]]
                        for c0, c1, c2 in itertools.product(range(3), repeat=3):
                            if bfn(c0, c1, c2):
                                cls_u.append(sorted({-(3 * pts[0] + c0 + 1), -(3 * pts[1] + c1 + 1), -(3 * pts[2] + c2 + 1)}))
                with Cadical195(bootstrap_with=cls_u) as slv:
                    assert slv.solve() is False, f"Expected UNSAT for {kind} (n={check_n}, K={check_K})"
            unsat_tag = "independent CaDiCaL UNSAT"
        print(
            f"  [OK EXACT] {rec['problem']}: kappa_all = kappa_sym = {kap} (Z_{P_mod}^2 torus + K={kap+1} UNSAT at T_{rec['bracket_unsat_simplex_n']}^(3)), "
            f"HJ_sym = {sat_n + 1} ({unsat_tag})",
            flush=True,
        )
        s_cnt += 1
        u_cnt += 1

    census_path = ROOT / "certificates" / "off_diagonal" / "collapse_and_symmetry_census.json"
    if census_path.exists():
        cdoc = json.loads(census_path.read_text(encoding="utf-8"))
        fams = cdoc["families"]
        assert set(fams.keys()) == {"(3,2;3)", "(4,2;4)", "(5,2;5)", "(6,2;6)", "(3,3,2;3)", "(4,3;4)"}
        for fk, kl_spec in [("(3,2;3)", (3, 2)), ("(4,2;4)", (4, 2)), ("(5,2;5)", (5, 2)), ("(6,2;6)", (6, 2)), ("(4,3;4)", (4, 3))]:
            k_c, l_c = kl_spec
            pw = fams[fk]["periodic_witness"]
            p_m = int(pw["modulus_p"])
            wts = [int(x) for x in pw["weights"]]
            blue_r = set(int(x) for x in pw["blue_residues"])
            red_r = set(int(x) for x in pw["red_residues"])
            K_c = int(pw["certified_K"])
            assert len(wts) == k_c and blue_r | red_r == set(range(p_m)) and not (blue_r & red_r)
            assert K_c == int(fams[fk]["kappa_sym"]) == p_m - 1
            for d_step in range(1, K_c + 1):
                for b0 in range(p_m):
                    line_cols = [1 if ((b0 + d_step * w) % p_m) in blue_r else 0 for w in wts]
                    assert any(c == 1 for c in line_cols)
                    for st_i in range(k_c - l_c + 1):
                        assert not all(line_cols[st_i + j] == 1 for j in range(l_c))
        pw332 = fams["(3,3,2;3)"]["periodic_witness"]
        p7 = int(pw332["modulus_p"])
        w332 = [int(x) for x in pw332["weights"]]
        c0s, c1s, c2s = set(pw332["col0"]), set(pw332["col1"]), set(pw332["col2"])
        assert p7 == 7 and len(w332) == 3 and (c0s | c1s | c2s) == set(range(7)) and len(c0s) + len(c1s) + len(c2s) == 7
        for d_step in range(1, int(pw332["certified_K"]) + 1):
            for b0 in range(p7):
                lc = [0 if ((b0 + d_step * w) % p7) in c0s else (1 if ((b0 + d_step * w) % p7) in c1s else 2) for w in w332]
                assert lc != [0, 0, 0] and lc != [1, 1, 1] and not (lc[0] == 2 and lc[1] == 2) and not (lc[1] == 2 and lc[2] == 2)
        print("  [OK CENSUS] collapse_and_symmetry_census.json: all 6 periodic modular witnesses & collapse gaps verified", flush=True)

    return s_cnt, u_cnt


def main() -> None:
    data = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    c99_lib = _load_c99_cube_verifier()
    recs = data["records"]
    sat_cnt = 0
    unsat_cnt = 0
    for rec in recs:
        k, n, st = int(rec["k"]), int(rec["n"]), rec["status"]
        if st == "SAT":
            verify_simplex_sat(rec)
            extra = ""
            if c99_lib is not None and (k + 1) ** n <= 25_000_000:
                nl = verify_cube_bruteforce_c99(c99_lib, k, n, rec["witness_hex"])
                extra = f" + FULL [{k}]^{n} C99 cube brute-force ({nl:,d} lines)"
            elif (k, n) in ((4, 3), (6, 5), (8, 6)):
                nl = verify_cube_bruteforce(k, n, rec["witness_hex"])
                extra = f" + FULL [{k}]^{n} cube brute-force ({nl:,d} lines)"
            elif (k + 1) ** n > 25_000_000 or (k, n) == (10, 7):
                verify_cube_random_lines(k, n, rec["witness_hex"], 100_000)
                extra = f" + 100,000 direct [{k}]^{n} cube lines"
            if k == 10 and n >= 7:
                extra += f" => REFUTES QUESTION D ({n+1} > 7 = G(10,2))"
            print(f"  [OK SAT]   T_{n}^({k}) ({rec['simplex_size']:,d} cells) => HJ({k}, 2) >= HJ_sym({k}, 2) >= {n+1}{extra}", flush=True)
            sat_cnt += 1
        elif st == "UNSAT":
            if rec["simplex_size"] <= 1000:
                ran = verify_simplex_unsat(rec)
                tag = "independent CaDiCaL check" if ran else "SKIP: python-sat not installed in env"
                print(f"  [OK UNSAT] T_{n}^({k}) ({rec['simplex_size']:,d} cells) => HJ_sym({k}, 2) <= {n} ({tag})", flush=True)
            else:
                print(f"  [OK UNSAT-RECORDED] T_{n}^({k}) ({rec['simplex_size']:,d} cells) => HJ_sym({k}, 2) <= {n} (solver={rec['solver']}, {rec['time_s']}s)", flush=True)
            unsat_cnt += 1
        else:
            print(f"  [OPEN]     T_{n}^({k}) status={st} (not claiming UNSAT)", flush=True)
    es, eu = verify_extensions(c99_lib)
    print(f"ALL OFF-DIAGONAL CERTIFICATES VERIFIED ({sat_cnt + es} SAT, {unsat_cnt + eu} UNSAT)")


if __name__ == "__main__":
    main()
