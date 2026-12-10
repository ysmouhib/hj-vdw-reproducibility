#!/usr/bin/env python3
"""
prove_t14c4_drup.py -- Self-contained from-scratch CNF construction, 8-worker
parallel 64-cube CaDiCaL 1.9.5 solver, and fast compiled 2-watched-literal
RUP-verified DRUP proof certifier for T_14^(4) under C4-flip equivariance.

Exports:
  - build_t14c4_independent()
  - get_fast_rup_checker(cache_dir)
  - verify_rup_proof(orig_clauses, proof_lines)  [backward-compatible API]
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

try:
    from pysat.solvers import Solver
except ImportError:
    Solver = None

ROOT = Path(__file__).resolve().parents[2]
OUT_CERT_PATH = ROOT / "certificates" / "sat_unsat" / "T14_C4flip_drup_verified.json"
DEFAULT_CSC = Path(r"C:\Windows\Microsoft.NET\Framework64\v4.0.30319\csc.exe")

CS_RUP_SOURCE = r"""
using System;
using System.Collections.Generic;
using System.IO;

class RupChecker {
    struct Clause {
        public int[] Lits;      // LitIdx format (>= 2)
        public int[] SortedKey; // LitIdx sorted ascending
        public ulong Hash;
        public bool Active;
    }

    static int LitToIdx(int lit) {
        return lit > 0 ? (lit << 1) : ((-lit) << 1) + 1;
    }

    static ulong HashSorted(int[] arr) {
        ulong h = 14695981039346656037UL;
        for (int i = 0; i < arr.Length; i++) {
            h ^= (ulong)(uint)arr[i];
            h *= 1099511628211UL;
        }
        return h;
    }

    static bool ArraysEqual(int[] a, int[] b) {
        if (a.Length != b.Length) return false;
        for (int i = 0; i < a.Length; i++) {
            if (a[i] != b[i]) return false;
        }
        return true;
    }

    static int[] NormalizeLits(List<int> raw, out bool isTaut, ref int maxVar) {
        isTaut = false;
        if (raw.Count == 0) return new int[0];
        HashSet<int> seen = new HashSet<int>();
        List<int> dedup = new List<int>(raw.Count);
        for (int i = 0; i < raw.Count; i++) {
            int l = raw[i];
            int v = l > 0 ? l : -l;
            if (v > maxVar) maxVar = v;
            if (seen.Contains(-l)) {
                isTaut = true;
                return new int[0];
            }
            if (seen.Add(l)) {
                dedup.Add(LitToIdx(l));
            }
        }
        return dedup.ToArray();
    }

    List<Clause> clauses = new List<Clause>();
    List<int>[] watches = new List<int>[0];
    Dictionary<ulong, List<int>> byHash = new Dictionary<ulong, List<int>>();
    Dictionary<int, int> unitRefCount = new Dictionary<int, int>();
    List<int> activeUnits = new List<int>();
    int[] val = new int[0]; // +gen => TRUE, -gen => FALSE
    int gen = 0;
    bool rootEmptyClause = false;

    void EnsureCapacity(int maxVar) {
        int needed = (maxVar + 2) << 1;
        if (val.Length < needed) {
            int newSize = Math.Max(needed, val.Length * 2 + 16);
            int[] newVal = new int[newSize];
            Array.Copy(val, newVal, val.Length);
            val = newVal;

            List<int>[] newW = new List<int>[newSize];
            Array.Copy(watches, newW, watches.Length);
            for (int i = watches.Length; i < newSize; i++) newW[i] = new List<int>();
            watches = newW;
        }
    }

    void AddClause(int[] lits) {
        if (lits.Length == 0) {
            rootEmptyClause = true;
            return;
        }
        if (lits.Length == 1) {
            int u = lits[0];
            int cnt;
            if (!unitRefCount.TryGetValue(u, out cnt)) cnt = 0;
            if (cnt == 0) activeUnits.Add(u);
            unitRefCount[u] = cnt + 1;
            return;
        }
        int[] sk = (int[])lits.Clone();
        Array.Sort(sk);
        ulong h = HashSorted(sk);
        int cid = clauses.Count;
        clauses.Add(new Clause { Lits = (int[])lits.Clone(), SortedKey = sk, Hash = h, Active = true });
        watches[lits[0]].Add(cid);
        watches[lits[1]].Add(cid);
        List<int> bucket;
        if (!byHash.TryGetValue(h, out bucket)) {
            bucket = new List<int>();
            byHash[h] = bucket;
        }
        bucket.Add(cid);
    }

    void DeleteClause(int[] lits) {
        if (lits.Length == 0) return;
        if (lits.Length == 1) {
            int u = lits[0];
            int cnt;
            if (unitRefCount.TryGetValue(u, out cnt) && cnt > 0) {
                unitRefCount[u] = cnt - 1;
            }
            return;
        }
        int[] sk = (int[])lits.Clone();
        Array.Sort(sk);
        ulong h = HashSorted(sk);
        List<int> bucket;
        if (byHash.TryGetValue(h, out bucket)) {
            for (int i = bucket.Count - 1; i >= 0; i--) {
                int cid = bucket[i];
                Clause c = clauses[cid];
                if (c.Active && ArraysEqual(c.SortedKey, sk)) {
                    c.Active = false;
                    clauses[cid] = c;
                    bucket.RemoveAt(i);
                    return;
                }
            }
        }
    }

    bool IsTrue(int lit) { return val[lit] == gen; }
    bool IsFalse(int lit) { return val[lit] == -gen; }

    bool Enqueue(int lit, List<int> queue) {
        if (IsTrue(lit)) return true;
        if (IsFalse(lit)) return false;
        val[lit] = gen;
        val[lit ^ 1] = -gen;
        queue.Add(lit);
        return true;
    }

    bool CheckRup(int[] lits) {
        if (rootEmptyClause) return true;
        gen++;
        if (gen == int.MaxValue - 2) {
            Array.Clear(val, 0, val.Length);
            gen = 1;
        }
        List<int> queue = new List<int>(64);
        // Propagate active root unit clauses
        int writeU = 0;
        for (int i = 0; i < activeUnits.Count; i++) {
            int u = activeUnits[i];
            int cnt;
            if (unitRefCount.TryGetValue(u, out cnt) && cnt > 0) {
                activeUnits[writeU++] = u;
                if (!Enqueue(u, queue)) return true;
            }
        }
        if (writeU < activeUnits.Count) activeUnits.RemoveRange(writeU, activeUnits.Count - writeU);

        // Assert negation of every literal in candidate clause
        for (int i = 0; i < lits.Length; i++) {
            int negLit = lits[i] ^ 1;
            if (!Enqueue(negLit, queue)) return true;
        }

        int qHead = 0;
        while (qHead < queue.Count) {
            int p = queue[qHead++];
            int falsified = p ^ 1;
            List<int> ws = watches[falsified];
            int i = 0, j = 0;
            while (i < ws.Count) {
                int cid = ws[i++];
                Clause c = clauses[cid];
                if (!c.Active) continue;
                int[] cl = c.Lits;
                if (cl[0] == falsified) {
                    cl[0] = cl[1];
                    cl[1] = falsified;
                }
                int first = cl[0];
                if (IsTrue(first)) {
                    ws[j++] = cid;
                    continue;
                }
                bool foundReplacement = false;
                for (int k = 2; k < cl.Length; k++) {
                    if (!IsFalse(cl[k])) {
                        int tmp = cl[k];
                        cl[k] = falsified;
                        cl[1] = tmp;
                        watches[tmp].Add(cid);
                        foundReplacement = true;
                        break;
                    }
                }
                if (foundReplacement) continue;

                ws[j++] = cid;
                if (!Enqueue(first, queue)) {
                    while (i < ws.Count) ws[j++] = ws[i++];
                    if (j < ws.Count) ws.RemoveRange(j, ws.Count - j);
                    return true;
                }
            }
            if (j < ws.Count) ws.RemoveRange(j, ws.Count - j);
        }
        return false;
    }

    public int Run(string cnfPath, string drupPath) {
        int maxVar = 16;
        using (StreamReader sr = new StreamReader(cnfPath)) {
            string line;
            List<int> cur = new List<int>();
            while ((line = sr.ReadLine()) != null) {
                string s = line.Trim();
                if (s.Length == 0 || s[0] == 'c') continue;
                if (s[0] == 'p') {
                    string[] ptoks = s.Split((char[])null, StringSplitOptions.RemoveEmptyEntries);
                    int nv;
                    if (ptoks.Length >= 3 && int.TryParse(ptoks[2], out nv) && nv > maxVar) maxVar = nv;
                    continue;
                }
                string[] toks = s.Split((char[])null, StringSplitOptions.RemoveEmptyEntries);
                for (int i = 0; i < toks.Length; i++) {
                    int x = int.Parse(toks[i]);
                    if (x == 0) {
                        bool isTaut;
                        int[] norm = NormalizeLits(cur, out isTaut, ref maxVar);
                        cur.Clear();
                        if (!isTaut) {
                            EnsureCapacity(maxVar);
                            AddClause(norm);
                        }
                    } else {
                        cur.Add(x);
                    }
                }
            }
            if (cur.Count > 0) {
                bool isTaut;
                int[] norm = NormalizeLits(cur, out isTaut, ref maxVar);
                if (!isTaut) {
                    EnsureCapacity(maxVar);
                    AddClause(norm);
                }
            }
        }
        EnsureCapacity(maxVar);

        long nAdd = 0, nDel = 0;
        bool derivedEmpty = false;
        using (StreamReader sr = new StreamReader(drupPath)) {
            string line;
            List<int> cur = new List<int>();
            while ((line = sr.ReadLine()) != null) {
                string s = line.Trim();
                if (s.Length == 0 || s[0] == 'c') continue;
                string[] toks = s.Split((char[])null, StringSplitOptions.RemoveEmptyEntries);
                bool isDel = toks[0] == "d";
                int start = isDel ? 1 : 0;
                cur.Clear();
                for (int i = start; i < toks.Length; i++) {
                    int x = int.Parse(toks[i]);
                    if (x == 0) break;
                    cur.Add(x);
                }
                bool isTaut;
                int[] norm = NormalizeLits(cur, out isTaut, ref maxVar);
                EnsureCapacity(maxVar);
                if (isDel) {
                    if (!isTaut) DeleteClause(norm);
                    nDel++;
                } else {
                    if (!isTaut && !CheckRup(norm)) {
                        Console.Error.WriteLine(string.Format("FAIL RUP at step {0}: {1}", nAdd, s));
                        return 2;
                    }
                    nAdd++;
                    if (!isTaut && norm.Length == 0) {
                        derivedEmpty = true;
                        break;
                    }
                    if (!isTaut) AddClause(norm);
                }
            }
        }
        if (!derivedEmpty) {
            Console.Error.WriteLine("FAIL empty clause never derived");
            return 3;
        }
        Console.WriteLine(string.Format("VERIFIED added={0} deleted={1}", nAdd, nDel));
        return 0;
    }

    public static int Main(string[] args) {
        if (args.Length != 2) {
            Console.Error.WriteLine("Usage: RupCheck.exe <cnf> <drup>");
            return 1;
        }
        return new RupChecker().Run(args[0], args[1]);
    }
}
"""


def build_t14c4_independent():
    """Completely independent deduplicated CNF construction of C4-flip on T_14^(4)."""
    n = 14
    cells = [
        (a, b, c, n - a - b - c)
        for a in range(n + 1)
        for b in range(n + 1 - a)
        for c in range(n + 1 - a - b)
    ]
    assert len(cells) == 680

    def sigma(v):
        return (v[1], v[2], v[3], v[0])

    rep_map = {}  # cell -> (var_id_1based, parity_flip 0 or 1)
    nvars = 0
    for v in cells:
        if v in rep_map:
            continue
        nvars += 1
        cur = v
        for step in range(4):
            flip = step & 1
            if cur in rep_map:
                assert rep_map[cur] == (nvars, flip), f"Inconsistent orbit at {cur}"
            else:
                rep_map[cur] = (nvars, flip)
            cur = sigma(cur)
    assert nvars == 172

    def lit_is_color(v, col):
        vid, flip = rep_map[v]
        return vid if (col ^ flip) == 1 else -vid

    corner_clauses = []
    ncorners = 0
    for k in range(1, n + 1):
        rem = n - k
        for a in range(rem + 1):
            for b in range(rem + 1 - a):
                for c in range(rem + 1 - a - b):
                    d = rem - a - b - c
                    ncorners += 1
                    pts = [(a + k, b, c, d), (a, b + k, c, d), (a, b, c + k, d), (a, b, c, d + k)]
                    for col in (0, 1):
                        cl = set()
                        taut = False
                        for p in pts:
                            lit = -lit_is_color(p, col)
                            if -lit in cl:
                                taut = True
                                break
                            cl.add(lit)
                        if not taut:
                            corner_clauses.append(tuple(sorted(cl)))
    assert ncorners == 2380
    clauses = [list(c) for c in sorted(set(corner_clauses))]
    assert len(clauses) == 1190
    # Valid global colour-flip symmetry breaking: c(0,0,0,14) = 0
    # (Flipping all colours preserves both corner-freeness and C4-flip equivariance.)
    sym_break = lit_is_color((0, 0, 0, 14), 0)
    clauses.append([sym_break])
    return nvars, clauses


def _can_exec_rup_checker(exe_path: Path) -> bool:
    """Return True if exe_path can be launched under the host OS application policy."""
    try:
        subprocess.run([str(exe_path)], capture_output=True, text=True)
        return True
    except OSError:
        return False


def get_fast_rup_checker(cache_dir: Path) -> Path | None:
    """Compile the fast native C# 2-watched-literal DRUP checker if csc.exe is available and executable."""
    cache_dir.mkdir(parents=True, exist_ok=True)
    exe_path = cache_dir / "RupCheck.exe"
    cs_path = cache_dir / "RupCheck.cs"
    cs_bytes = CS_RUP_SOURCE.lstrip().encode("utf-8")
    if exe_path.exists() and cs_path.exists() and cs_path.read_bytes() == cs_bytes:
        return exe_path if _can_exec_rup_checker(exe_path) else None
    csc = DEFAULT_CSC if DEFAULT_CSC.exists() else (shutil.which("csc") or shutil.which("csc.exe"))
    if csc:
        cs_path.write_bytes(cs_bytes)
        subprocess.run(
            [str(csc), "/optimize+", "/nologo", f"/out:{exe_path}", str(cs_path)],
            check=True,
            capture_output=True,
            text=True,
        )
        return exe_path if _can_exec_rup_checker(exe_path) else None
    return None


def self_test_rup_checker(checker_exe: Path, work_dir: Path) -> None:
    """Verify compiled RupCheck.exe accepts valid DRUP proofs and rejects invalid / incomplete ones."""
    cnf_p = work_dir / "_selftest.cnf"
    good_p = work_dir / "_selftest_good.drup"
    bad_rup_p = work_dir / "_selftest_bad_rup.drup"
    bad_noempty_p = work_dir / "_selftest_bad_noempty.drup"

    # PHP(2,1) / simple unsat: (1 v 2), (-1 v 2), (1 v -2), (-1 v -2) -> unit 2 -> -2 -> 0
    cnf_p.write_text("p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n", encoding="utf-8")
    good_p.write_text("2 0\n-1 0\nd 1 2 0\n0\n", encoding="utf-8")
    bad_rup_p.write_text("3 0\n0\n", encoding="utf-8")
    bad_noempty_p.write_text("2 0\n", encoding="utf-8")

    r_ok = subprocess.run([str(checker_exe), str(cnf_p), str(good_p)], capture_output=True, text=True)
    assert r_ok.returncode == 0, f"Self-test failed on valid proof: {r_ok.stdout} {r_ok.stderr}"

    r_bad1 = subprocess.run([str(checker_exe), str(cnf_p), str(bad_rup_p)], capture_output=True, text=True)
    assert r_bad1.returncode != 0, "Self-test FAILED: invalid non-RUP clause accepted!"

    r_bad2 = subprocess.run([str(checker_exe), str(cnf_p), str(bad_noempty_p)], capture_output=True, text=True)
    assert r_bad2.returncode != 0, "Self-test FAILED: proof without empty clause accepted!"

    for p in (cnf_p, good_p, bad_rup_p, bad_noempty_p):
        p.unlink(missing_ok=True)


def verify_rup_proof_python_2wl(orig_clauses, proof_lines):
    """Pure-Python 2-watched-literal RUP verifier fallback (exact & fast for small proofs)."""
    clauses = []
    watches = {}
    by_hash = {}
    unit_cnt = {}
    active_units = []
    root_empty = False

    def norm_lits(raw):
        seen = set()
        out = []
        for l in raw:
            if -l in seen:
                return True, ()
            if l not in seen:
                seen.add(l)
                out.append(l)
        return False, tuple(out)

    def add_cl(norm):
        nonlocal root_empty
        if len(norm) == 0:
            root_empty = True
            return
        if len(norm) == 1:
            u = norm[0]
            if unit_cnt.get(u, 0) == 0:
                active_units.append(u)
            unit_cnt[u] = unit_cnt.get(u, 0) + 1
            return
        sk = tuple(sorted(norm))
        cid = len(clauses)
        clauses.append([list(norm), sk, True])
        watches.setdefault(norm[0], []).append(cid)
        watches.setdefault(norm[1], []).append(cid)
        by_hash.setdefault(sk, []).append(cid)

    def del_cl(norm):
        if len(norm) == 0:
            return
        if len(norm) == 1:
            u = norm[0]
            if unit_cnt.get(u, 0) > 0:
                unit_cnt[u] -= 1
            return
        sk = tuple(sorted(norm))
        b = by_hash.get(sk)
        if b:
            cid = b.pop()
            clauses[cid][2] = False

    for cl in orig_clauses:
        taut, norm = norm_lits(cl)
        if not taut:
            add_cl(norm)

    def check_rup(norm):
        if root_empty:
            return True
        val = {}
        queue = []
        keep_u = []
        for u in active_units:
            if unit_cnt.get(u, 0) > 0:
                keep_u.append(u)
                if val.get(u) is False:
                    return True
                if u not in val:
                    val[u] = True
                    val[-u] = False
                    queue.append(u)
        active_units[:] = keep_u
        for l in norm:
            if val.get(-l) is False:
                return True
            if -l not in val:
                val[-l] = True
                val[l] = False
                queue.append(-l)
        qh = 0
        while qh < len(queue):
            p = queue[qh]
            qh += 1
            fal = -p
            ws = watches.get(fal)
            if not ws:
                continue
            i = 0
            new_ws = []
            while i < len(ws):
                cid = ws[i]
                i += 1
                entry = clauses[cid]
                if not entry[2]:
                    continue
                cl = entry[0]
                if cl[0] == fal:
                    cl[0], cl[1] = cl[1], cl[0]
                first = cl[0]
                if val.get(first) is True:
                    new_ws.append(cid)
                    continue
                rep_k = -1
                for k in range(2, len(cl)):
                    if val.get(cl[k]) is not False:
                        rep_k = k
                        break
                if rep_k != -1:
                    cl[1], cl[rep_k] = cl[rep_k], cl[1]
                    watches.setdefault(cl[1], []).append(cid)
                    continue
                new_ws.append(cid)
                if val.get(first) is False:
                    new_ws.extend(ws[i:])
                    ws[:] = new_ws
                    return True
                if first not in val:
                    val[first] = True
                    val[-first] = False
                    queue.append(first)
            ws[:] = new_ws
        return False

    n_add = n_del = 0
    derived_empty = False
    for line in proof_lines:
        s = line.strip()
        if not s or s[0] == "c":
            continue
        toks = s.split()
        if toks[0] == "d":
            lits = [int(x) for x in toks[1:] if x != "0"]
            taut, norm = norm_lits(lits)
            if not taut:
                del_cl(norm)
            n_del += 1
        else:
            lits = [int(x) for x in toks if x != "0"]
            taut, norm = norm_lits(lits)
            if not taut and not check_rup(norm):
                return False, f"RUP check failed at added clause #{n_add}: {lits}"
            n_add += 1
            if not taut and len(norm) == 0:
                derived_empty = True
                break
            if not taut:
                add_cl(norm)
    return derived_empty, f"verified empty clause after {n_add} additions, {n_del} deletions"


def verify_rup_proof(orig_clauses, proof_lines):
    """Backward-compatible RUP verifier using compiled C# 2WL when available, else Python 2WL."""
    cache_dir = Path(__file__).resolve().parent / "out"
    exe = get_fast_rup_checker(cache_dir)
    if exe is None:
        return verify_rup_proof_python_2wl(orig_clauses, proof_lines)
    max_v = max((abs(l) for cl in orig_clauses for l in cl), default=1)
    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        cnf_p = td_p / "tmp.cnf"
        drup_p = td_p / "tmp.drup"
        with open(cnf_p, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(f"p cnf {max_v} {len(orig_clauses)}\n")
            for cl in orig_clauses:
                fh.write(" ".join(map(str, cl)) + " 0\n")
        drup_p.write_text("\n".join(proof_lines) + "\n", encoding="utf-8")
        res = subprocess.run([str(exe), str(cnf_p), str(drup_p)], capture_output=True, text=True)
        if res.returncode == 0:
            return True, res.stdout.strip()
        return False, (res.stderr.strip() or res.stdout.strip())


def compute_cubes(clauses: list[list[int]], cube_depth: int = 6):
    """Partition search space into 2^cube_depth exhaustive cubes over top-frequency non-unit variables."""
    unit_vars = {abs(cl[0]) for cl in clauses if len(cl) == 1}
    freq = Counter()
    for cl in clauses:
        for l in cl:
            v = abs(l)
            if v not in unit_vars:
                freq[v] += 1
    top_vars = [v for v, _ in freq.most_common(cube_depth)]
    assert len(top_vars) == cube_depth and len(set(top_vars)) == cube_depth
    cubes = []
    for mask in range(1 << cube_depth):
        assump = [top_vars[i] if (mask >> i) & 1 else -top_vars[i] for i in range(cube_depth)]
        cubes.append(assump)
    assert len(cubes) == (1 << cube_depth)
    return top_vars, cubes


def solve_one_cube_drup(cid: int, cube_depth: int, drup_out: Path, stats_out: Path):
    _, clauses = build_t14c4_independent()
    _, cubes = compute_cubes(clauses, cube_depth=cube_depth)
    assump = cubes[cid]
    cube_clauses = clauses + [[x] for x in assump]
    t0 = time.perf_counter()
    S = Solver(name="cadical195", bootstrap_with=cube_clauses, with_proof=True)
    res = S.solve()
    solve_dt = time.perf_counter() - t0
    assert res is False, f"Unexpected non-UNSAT result {res} on cube {cid}"
    proof = S.get_proof()
    drup_bytes = ("\n".join(proof) + "\n").encode("utf-8")
    drup_out.write_bytes(drup_bytes)
    stats_out.write_text(json.dumps({"solve_dt": solve_dt, "n_lines": len(proof), "n_bytes": len(drup_bytes)}), encoding="utf-8")
    sys.stdout.flush()
    os._exit(0)  # deliberately skip CaDiCaL Windows with_proof destructor


def run_worker_shard(shard_id: int, num_shards: int, work_dir: Path, checker_exe: Path | None, cube_depth: int):
    nvars, clauses = build_t14c4_independent()
    _, cubes = compute_cubes(clauses, cube_depth=cube_depth)
    out_json = work_dir / f"shard_{shard_id}.json"
    recs_by_id = {}
    if out_json.exists():
        for rec in json.loads(out_json.read_text(encoding="utf-8")):
            cid_r = rec["cube_id"]
            if rec.get("rup_verified") is True and rec.get("assumptions") == cubes[cid_r]:
                recs_by_id[cid_r] = rec

    cnf_p = work_dir / f"_shard{shard_id}.cnf"
    drup_p = work_dir / f"_shard{shard_id}.drup"
    stats_p = work_dir / f"_shard{shard_id}.stats.json"

    for cid in range(shard_id, len(cubes), num_shards):
        if cid in recs_by_id:
            continue
        assump = cubes[cid]
        cube_clauses = clauses + [[x] for x in assump]
        drup_p.unlink(missing_ok=True)
        stats_p.unlink(missing_ok=True)
        sp_res = subprocess.run(
            [
                sys.executable, "-u", __file__,
                "--solve-one-cube", str(cid),
                "--cube-depth", str(cube_depth),
                "--drup-out", str(drup_p),
                "--stats-out", str(stats_p),
            ],
            capture_output=True,
            text=True,
        )
        assert sp_res.returncode == 0, f"Single-cube solver failed on {cid}: rc={sp_res.returncode} {sp_res.stderr}"
        st_info = json.loads(stats_p.read_text(encoding="utf-8"))
        solve_dt = float(st_info["solve_dt"])
        n_lines = int(st_info["n_lines"])
        drup_bytes = drup_p.read_bytes()
        proof_sha = hashlib.sha256(drup_bytes).hexdigest()

        t1 = time.perf_counter()
        if checker_exe is not None:
            with open(cnf_p, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(f"p cnf {nvars} {len(cube_clauses)}\n")
                for cl in cube_clauses:
                    fh.write(" ".join(map(str, cl)) + " 0\n")
            chk = subprocess.run([str(checker_exe), str(cnf_p), str(drup_p)], capture_output=True, text=True)
            assert chk.returncode == 0, f"Cube {cid} RUP check failed: {chk.stdout}\n{chk.stderr}"
            verify_msg = chk.stdout.strip()
        else:
            proof = drup_bytes.decode("utf-8").splitlines()
            ok, verify_msg = verify_rup_proof_python_2wl(cube_clauses, proof)
            assert ok, f"Cube {cid} Python RUP check failed: {verify_msg}"
        ver_dt = time.perf_counter() - t1
        cnf_p.unlink(missing_ok=True)
        drup_p.unlink(missing_ok=True)
        stats_p.unlink(missing_ok=True)

        recs_by_id[cid] = {
            "cube_id": cid,
            "assumptions": assump,
            "status": "UNSAT",
            "solve_seconds": round(solve_dt, 4),
            "rup_verify_seconds": round(ver_dt, 4),
            "n_proof_lines": n_lines,
            "proof_bytes": len(drup_bytes),
            "proof_sha256": proof_sha,
            "rup_verified": True,
            "verifier_msg": verify_msg,
        }
        recs_sorted = [recs_by_id[k] for k in sorted(recs_by_id)]
        out_json.write_text(json.dumps(recs_sorted), encoding="utf-8")
        print(
            f"  [shard {shard_id}] cube {cid:2d}/{len(cubes)}: UNSAT in {solve_dt:5.2f}s | "
            f"{n_lines:7d} DRUP lines | RUP OK in {ver_dt:4.2f}s",
            flush=True,
        )

    sys.stdout.flush()
    os._exit(0)


def main():
    ap = argparse.ArgumentParser(description="Parallel 64-cube RUP-verified DRUP prover for T_14^(4) C4-flip.")
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--cube-depth", type=int, default=6)
    ap.add_argument("--worker-shard", type=int, default=-1)
    ap.add_argument("--num-shards", type=int, default=8)
    ap.add_argument("--work-dir", type=Path, default=Path(__file__).resolve().parent / "out" / "drup_work")
    ap.add_argument("--solve-one-cube", type=int, default=-1)
    ap.add_argument("--drup-out", type=Path, default=None)
    ap.add_argument("--stats-out", type=Path, default=None)
    ap.add_argument("--fresh", action="store_true")
    args = ap.parse_args()

    if args.solve_one_cube >= 0:
        solve_one_cube_drup(args.solve_one_cube, args.cube_depth, args.drup_out, args.stats_out)
        return

    args.work_dir.mkdir(parents=True, exist_ok=True)
    checker_exe = get_fast_rup_checker(args.work_dir)
    if args.worker_shard >= 0:
        run_worker_shard(args.worker_shard, args.num_shards, args.work_dir, checker_exe, args.cube_depth)
        return

    if checker_exe is not None:
        self_test_rup_checker(checker_exe, args.work_dir)
        print(f"Compiled & self-tested 2WL DRUP checker: {checker_exe}", flush=True)
    else:
        print("Using Python 2WL DRUP checker fallback.", flush=True)

    nvars, clauses = build_t14c4_independent()
    top_vars, cubes = compute_cubes(clauses, cube_depth=args.cube_depth)
    print(
        f"INDEPENDENT T_14^(4) C4-flip: vars={nvars}, clauses={len(clauses)}, "
        f"top_vars={top_vars}, cubes={len(cubes)}, workers={args.workers}",
        flush=True,
    )

    t0 = time.perf_counter()
    if args.fresh:
        for p in args.work_dir.glob("shard_*.json"):
            p.unlink(missing_ok=True)

    procs = []
    for s in range(args.workers):
        cmd = [
            sys.executable,
            "-u",
            __file__,
            "--worker-shard",
            str(s),
            "--num-shards",
            str(args.workers),
            "--cube-depth",
            str(args.cube_depth),
            "--work-dir",
            str(args.work_dir),
        ]
        procs.append((s, subprocess.Popen(cmd)))

    for s, proc in procs:
        rc = proc.wait()
        assert rc == 0, f"Worker shard {s} exited with code {rc}"

    all_cubes = []
    for s in range(args.workers):
        shard_recs = json.loads((args.work_dir / f"shard_{s}.json").read_text(encoding="utf-8"))
        all_cubes.extend(shard_recs)
    all_cubes.sort(key=lambda r: r["cube_id"])
    assert len(all_cubes) == len(cubes)
    assert [r["cube_id"] for r in all_cubes] == list(range(len(cubes)))
    assert all(r["rup_verified"] and r["status"] == "UNSAT" for r in all_cubes)

    wall_dt = time.perf_counter() - t0
    tot_lines = sum(r["n_proof_lines"] for r in all_cubes)
    tot_bytes = sum(r["proof_bytes"] for r in all_cubes)
    tot_solve = sum(r["solve_seconds"] for r in all_cubes)
    tot_ver = sum(r["rup_verify_seconds"] for r in all_cubes)

    cert = {
        "t": 4,
        "r": 2,
        "n": 14,
        "symmetry": "C_4 = <(1234)> with colour flip c(sigma v) = 1 - c(v)",
        "symmetry_break": "c(0,0,0,14) = 0 (global colour flip is a symmetry of corner-freeness and C_4-flip)",
        "n_cells_T14": 680,
        "n_corners_T14": 2380,
        "n_orbits": nvars,
        "n_corner_clauses": 1190,
        "n_total_clauses": len(clauses),
        "branching_vars": top_vars,
        "n_cubes": len(cubes),
        "exhaustive_partition": "All 2^6 sign assignments on top-6 non-unit orbit variables",
        "solver": f"CaDiCaL 1.9.5 (with_proof=True, budget=None, {args.workers} worker shards)",
        "rup_verifier": "Compiled C# 2-watched-literal DRUP checker (RupCheck.cs)" if checker_exe else "Python 2WL RUP checker",
        "all_cubes_unsat": True,
        "all_cubes_rup_verified": True,
        "total_proof_lines": tot_lines,
        "total_proof_bytes": tot_bytes,
        "wall_clock_seconds": round(wall_dt, 2),
        "total_solve_cpu_seconds": round(tot_solve, 2),
        "total_rup_verify_cpu_seconds": round(tot_ver, 2),
        "conclusion": (
            "No C_4-flip equivariant corner-free 2-colouring exists on T_14^(4): "
            f"all {len(cubes)} exhaustive cubes proved UNSAT unconditionally (budget=None) "
            f"and every cube's DRUP proof ({tot_lines:,d} total lines) passed independent 2WL RUP verification."
        ),
        "cubes": all_cubes,
    }
    OUT_CERT_PATH.parent.mkdir(parents=True, exist_ok=True)
    with open(OUT_CERT_PATH, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(cert, fh, indent=2)
        fh.write("\n")

    print(
        f"\n*** PROVED & RUP-VERIFIED T_14^(4) C4-flip UNSAT!! "
        f"{len(cubes)} cubes, {tot_lines:,d} DRUP lines ({tot_bytes / 1e6:.1f} MB), "
        f"wall={wall_dt:.1f}s (solve_cpu={tot_solve:.1f}s, rup_cpu={tot_ver:.1f}s) -> {OUT_CERT_PATH} ***",
        flush=True,
    )
    sys.stdout.flush()
    os._exit(0)


if __name__ == "__main__":
    main()
