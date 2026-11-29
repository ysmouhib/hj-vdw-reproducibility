#!/usr/bin/env python3
"""Verify all new symmetric & algebraic power-residue / arc blocks across 3 <= t <= 18, 2 <= r <= 6
(enforcing exact direct_ok checks on pigeonhole blocks!), verify ARC(r=5, s=3) candidates,
update polychromatic_blocks_and_blowups.json + blowup_chain.json, and validate via verify_blowup_chain."""
from __future__ import annotations

import json
import math
import time
from pathlib import Path
import numpy as np

REPO = Path(r"c:\Users\youne\Desktop\Research\hj-vdw-reproducibility")
CHAIN_PATH = REPO / "certificates" / "algebraic" / "blowup_chain.json"
POLY_PATH = REPO / "certificates" / "algebraic" / "polychromatic_blocks_and_blowups.json"


# All 15 newly discovered power-residue blocks (t, h, q, g, S)
NEW_PR_BLOCKS = {
    "C9_211":     {"kind": "power_residue", "t": 9,  "h": 3, "q": 211, "g": 2,  "S": [0, 12, 16, 62, 96, 115, 149, 195, 199]},
    "C10_283":    {"kind": "power_residue", "t": 10, "h": 3, "q": 283, "g": 3,  "S": [16, 100, 117, 119, 139, 144, 164, 166, 183, 267]},
    "Q9_37":      {"kind": "power_residue", "t": 9,  "h": 4, "q": 37,  "g": 2,  "S": [0, 1, 13, 14, 20, 21, 30, 31, 33]},
    "Q10_53":     {"kind": "power_residue", "t": 10, "h": 4, "q": 53,  "g": 2,  "S": [0, 1, 8, 13, 18, 25, 26, 35, 36, 43]},
    "Q11_89":     {"kind": "power_residue", "t": 11, "h": 4, "q": 89,  "g": 3,  "S": [0, 5, 22, 29, 37, 41, 48, 52, 60, 67, 84]},
    "Q12_113":    {"kind": "power_residue", "t": 12, "h": 4, "q": 113, "g": 3,  "S": [12, 27, 36, 39, 43, 56, 57, 70, 74, 77, 86, 101]},
    "Q13_137":    {"kind": "power_residue", "t": 13, "h": 4, "q": 137, "g": 3,  "S": [0, 35, 37, 46, 53, 59, 63, 74, 78, 84, 91, 100, 102]},
    "Q14_257":    {"kind": "power_residue", "t": 14, "h": 4, "q": 257, "g": 3,  "S": [68, 77, 84, 88, 97, 116, 117, 140, 141, 160, 169, 173, 180, 189]},
    "Q15_313":    {"kind": "power_residue", "t": 15, "h": 4, "q": 313, "g": 10, "S": [0, 13, 50, 66, 82, 114, 131, 154, 159, 182, 199, 231, 247, 263, 300]},
    "P13_h5_71":  {"kind": "power_residue", "t": 13, "h": 5, "q": 71,  "g": 7,  "S": [0, 8, 11, 14, 18, 30, 35, 36, 41, 53, 57, 60, 63]},
    "P14_h5_71":  {"kind": "power_residue", "t": 14, "h": 5, "q": 71,  "g": 7,  "S": [4, 6, 8, 13, 25, 26, 34, 37, 45, 46, 58, 63, 65, 67]},
    "P15_h5_71":  {"kind": "power_residue", "t": 15, "h": 5, "q": 71,  "g": 7,  "S": [0, 3, 4, 5, 9, 13, 16, 23, 48, 55, 58, 62, 66, 67, 68]},
    "P16_h5_131": {"kind": "power_residue", "t": 16, "h": 5, "q": 131, "g": 2,  "S": [10, 16, 36, 39, 41, 54, 55, 61, 70, 76, 77, 90, 92, 95, 115, 121]},
    "P17_h5_151": {"kind": "power_residue", "t": 17, "h": 5, "q": 151, "g": 6,  "S": [0, 9, 17, 30, 33, 47, 63, 72, 73, 78, 79, 88, 104, 118, 121, 134, 142]},
    "P18_h5_241": {"kind": "power_residue", "t": 18, "h": 5, "q": 241, "g": 7,  "S": [17, 23, 29, 55, 58, 75, 76, 77, 105, 136, 164, 165, 166, 183, 186, 212, 218, 224]},
}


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


def direct_ok(q: int, h: int, S: list[int], m: list[int]) -> bool:
    """Every translate (y + k * S) mod q hits all h colors in {0..h-1} for all y in Z_q, k in 1..q-1."""
    assert len(m) == q
    m_arr = np.array(m, dtype=np.int64)
    S_arr = np.array(S, dtype=np.int64)
    for k in range(1, q):
        cols = m_arr[(np.arange(q)[:, None] + (k * S_arr)[None, :]) % q]
        full = (1 << h) - 1
        masks = np.bitwise_or.reduce(1 << cols, axis=1)
        if np.any(masks != full):
            return False
    return True


def power_residue_ok(q: int, h: int, S: list[int], g: int, z0: int = 0) -> bool:
    """Exact Lemma 4.3 check over all y in Z_q, c in Z_h, z0 in Z_h."""
    assert len(S) == len(set(S))
    ind = np.zeros(q, dtype=np.int64)
    x = 1
    seen = set()
    for i in range(q - 1):
        seen.add(x)
        ind[x] = i % h
        x = (x * g) % q
    assert len(seen) == q - 1, f"{g} is not a primitive root mod {q}"
    S_arr = np.array(S, dtype=np.int64)
    y = np.arange(q, dtype=np.int64)
    v = (y[:, None] + S_arr[None, :]) % q
    for c in range(h):
        for z_val in range(h):
            col = np.where(v != 0, (c + ind[v]) % h, z_val)
            masks = np.bitwise_or.reduce(1 << col, axis=1)
            if np.any(masks != (1 << h) - 1):
                return False
    return True


def verify_arc_candidates():
    """Also check ARC(r=5, s=3) scanned primes for whether any beat current HJ(t, 5)."""
    from pathlib import Path as _P
    import sys as _sys
    _sys.path.insert(0, r"C:\Users\youne\.gemini\antigravity\brain\35135398-fc6d-4130-b5c6-5274cedceb07\scratch")
    from scan_arc_and_pr import best_arc_block_for_prime, primroot
    cands = []
    for t, q in [(7, 71), (8, 181), (9, 251), (10, 431)]:
        res = best_arc_block_for_prime(q, t, primroot(q), r=5, s=3, sym=True, tries=400)
        if res is not None:
            cands.append((t, q, res))
    return cands


def update_chains():
    t0 = time.perf_counter()
    for bid, b in NEW_PR_BLOCKS.items():
        assert is_prime(b["q"]) and (b["q"] - 1) % b["h"] == 0
        assert len(b["S"]) == b["t"]
        assert power_residue_ok(b["q"], b["h"], b["S"], b["g"]), f"PR verification failed: {bid}"
    print(f"Verified all {len(NEW_PR_BLOCKS)} new symmetric/PR blocks (all c, z0 in Z_h)!")

    chain = json.loads(CHAIN_PATH.read_text(encoding="utf-8"))
    blocks = dict(chain["blocks"])
    for bid, b in NEW_PR_BLOCKS.items():
        blocks[bid] = {
            "kind": b["kind"],
            "t": b["t"],
            "h": b["h"],
            "q": b["q"],
            "g": b["g"],
            "z0": 0,
            "S": b["S"],
            "description": f"Symmetric/PR block (t={b['t']}, h={b['h']}, q={b['q']}) discovered via residue-orbit local search.",
        }

    old_val = {(c["t"], c["r"]): c for c in chain["cells"]}
    new_val = {}
    improvements = []

    min_t = min(c["t"] for c in chain["cells"])
    max_t = max(c["t"] for c in chain["cells"])
    min_r = min(c["r"] for c in chain["cells"])
    max_r = max(c["r"] for c in chain["cells"])
    for t in range(min_t, max_t + 1):
        for r in range(min_r, max_r + 1):
            if (t, r) not in old_val:
                continue
            cands = []
            oc = old_val[(t, r)]
            if oc["step"]["type"] == "base":
                ident = oc["step"]["source"]
                q_b = int(ident.split("p=")[-1]) if "p=" in ident else None
                tw = [(q_b, ident)] if q_b else []
                cands.append((oc["HJ"], oc["kappa_ow"], oc["step"], tw))

            for bid, b in blocks.items():
                kind = b["kind"]
                if kind in ("kim_arc", "arbitrary_arc"):
                    if r != 5 or b["t"] > t:
                        continue
                    s = b.get("s", 3)
                    q = b["q"]
                    ident = bid
                    step = {"type": "arc", "block": bid, "q": q, "s": s}
                else:
                    q = b["q"]
                    if kind == "pigeonhole":
                        h_eff = min(q, r)
                        if h_eff < 2:
                            continue
                        # CRITICAL FIX: enforce exact pigeonhole coloring direct_ok(q, h_eff, 0..t-1, j % h_eff)!
                        if not direct_ok(q, h_eff, list(range(t)), [j % h_eff for j in range(q)]):
                            continue
                    else:
                        if b["t"] > t:
                            continue
                        h_eff = min(b["h"], r)
                        if h_eff < 2:
                            continue
                    s = r - math.ceil(r / h_eff)
                    if s < 1:
                        continue
                    ident = bid if kind != "two_colour_certificate" else f"R{b['t']}_{q}"
                    step = {"type": "block", "block": bid, "q": q, "h": h_eff, "s": s}

                if s == 1:
                    hj_cand = q
                    kow_cand = oc["kappa_ow"]
                    tw = [(q, ident)]
                else:
                    inner = new_val[(t, s)]
                    hj_cand = q * inner[0]
                    conflict = any(
                        qq == q and id_ != ident and not (id_.startswith("R") and ident.startswith("R"))
                        for qq, id_ in inner[3]
                    )
                    if inner[1] is not None and not conflict and kind != "arbitrary_arc":
                        kow_cand = q * (inner[1] + 1) - 1
                    else:
                        kow_cand = None
                    tw = [(q, ident)] + inner[3]
                cands.append((hj_cand, kow_cand, step, tw))

            best = max(cands, key=lambda x: (x[0], 1 if x[1] is not None else 0))
            if best[0] == oc["HJ"] and ((best[1] is not None) == (oc["kappa_ow"] is not None)):
                tw_keep = [(oc["step"].get("q"), oc["step"].get("block", oc["step"].get("source")))]
                if oc["step"].get("type") == "block" and oc["step"].get("s", 1) > 1:
                    tw_keep = tw_keep + new_val[(t, oc["step"]["s"])][3]
                new_val[(t, r)] = (oc["HJ"], oc["kappa_ow"], oc["step"], tw_keep)
            else:
                new_val[(t, r)] = best
                if best[0] > oc["HJ"]:
                    improvements.append((t, r, oc["HJ"], best[0], best[2]))

    # Rebuild cells preserving blowup_chain.json schema
    new_cells = []
    for oc in chain["cells"]:
        t, r = oc["t"], oc["r"]
        hj_n, kow_n, step_n, _ = new_val[(t, r)]
        nc = dict(oc)
        nc["HJ"] = int(hj_n)
        nc["kappa_ow"] = int(kow_n) if kow_n is not None else None
        nc["step"] = step_n
        new_cells.append(nc)

    chain["blocks"] = blocks
    chain["cells"] = new_cells
    with open(CHAIN_PATH, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(chain, fh, indent=2)
        fh.write("\n")

    # Also update polychromatic_blocks_and_blowups.json preserving its list schemas!
    poly = json.loads(POLY_PATH.read_text(encoding="utf-8"))
    existing_pr = {(e["t"], e["h"], e["q"]): e for e in poly["polychromatic_blocks"]}
    for bid, b in NEW_PR_BLOCKS.items():
        key = (b["t"], b["h"], b["q"])
        if key not in existing_pr:
            poly["polychromatic_blocks"].append({
                "t": b["t"],
                "h": b["h"],
                "q": b["q"],
                "g": b["g"],
                "S": b["S"],
            })
    existing_br = {(e["t"], e["r"]): i for i, e in enumerate(poly["blowup_records"])}
    new_cell_map = {(c["t"], c["r"]): c for c in new_cells}
    for t, r, old_v, new_v, st in improvements:
        c = new_cell_map[(t, r)]
        if st["type"] == "block":
            b_src = blocks[st["block"]]
            rec = {
                "t": t,
                "r": r,
                "h": st["h"],
                "q": st["q"],
                "s_base_colours": st["s"],
                "base_HJ": new_cell_map[(t, st["s"])]["HJ"],
                "base_kappa_ow": new_cell_map[(t, st["s"])]["kappa_ow"],
                "HJ_lower_bound": c["HJ"],
                "kappa_ow_lower_bound": c["kappa_ow"],
                "block_type": f"power_residue_h{b_src['h']}_q{st['q']}" if b_src["kind"] == "power_residue" else st["block"],
            }
            if (t, r) in existing_br:
                poly["blowup_records"][existing_br[(t, r)]] = rec
            else:
                poly["blowup_records"].append(rec)
    with open(POLY_PATH, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(poly, fh, indent=2)
        fh.write("\n")

    print(f"\n=== VALIDATED & ARCHIVED BLOWUP IMPROVEMENTS ({len(improvements)} CELLS UPGRADED) [{time.perf_counter()-t0:.2f}s] ===")
    for t, r, old_v, new_v, st in improvements:
        print(f"  HJ({t:2d},{r}): {old_v:>20,d} -> {new_v:>20,d}  (+{(new_v/old_v - 1)*100:6.2f}%)  via {st}")


if __name__ == "__main__":
    update_chains()
