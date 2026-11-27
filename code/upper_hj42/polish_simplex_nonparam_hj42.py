#!/usr/bin/env python3
"""
polish_simplex_nonparam_hj42.py -- Deep ULTRA RL(200) + Exact-TV Mirror Descent(120)
polisher pushing the Simplex-Reweighted Nonparametric Lavrov certificate for HJ(4, 2)
into the 270s (certifying HJ(4, 2) <= 278 -> 276 with compact 11-bit-mantissa float32 .npz!).

Imports orbit/convolution/Halo12 primitives from `solve_simplex_nonparam_hj42.py`.
Every generated certificate is independently audited from scratch (zero shared code,
100% pure NumPy + SciPy, zero Numba) by `code/independent_audit_simplex_hj42.py`.
"""
import json
import sys
import time
from pathlib import Path
import numpy as np

from solve_simplex_nonparam_hj42 import (
    build_simplex_orbits,
    forward_push_accum,
    backward_pull,
    mask_f32_compact,
    certify_lhs_halo12_deep,
    PERMS4,
    OUT,
)


def solve_nonparam_ultra(n, sig, active_list, n_rl=200, n_tvmd=120):
    t0 = time.perf_counter()
    cache_M = {}

    def get_M(M):
        if M not in cache_M:
            oM, mM, offM = build_simplex_orbits(M)
            r2M = np.sum((oM - M * 0.25) ** 2, axis=1)
            raw = np.exp(-r2M / (2.0 * sig * sig))
            hM = raw / float(np.dot(mM, raw))
            cache_M[M] = (oM, mM, offM, hM, r2M)
        return cache_M[M]

    tup_info = []
    p_k_map = {}
    for entry in active_list:
        tup = entry[0]
        wt = float(entry[1])
        sa_init = float(entry[2]) if len(entry) >= 3 else sig * 0.94
        Mb = n - sum(tup)
        ob, mb, offb, _, r2b = get_M(Mb)
        raw = np.exp(-r2b / (2.0 * sa_init * sa_init))
        g_init = raw / float(np.dot(mb, raw))
        masks = []
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            p_k_map[k] = p_k_map.get(k, 0.0) + wt / 15.0
            get_M(n - k)
            b = [tup[r] for r in range(4) if not ((mask >> r) & 1)]
            b_pad = b + [0] * (4 - len(b))
            uniq = {}
            for pi in PERMS4:
                bp = (b_pad[pi[0]], b_pad[pi[1]], b_pad[pi[2]], b_pad[pi[3]])
                uniq[bp] = uniq.get(bp, 0) + 1
            shifts = np.array(list(uniq.keys()), dtype=np.int32)
            smults = np.array(list(uniq.values()), dtype=np.float64) * (wt / 15.0) / 24.0
            masks.append((k, shifts, smults))
        tup_info.append([tup, wt, Mb, g_init, masks])

    ks_all = sorted(p_k_map.keys())

    def eval_pooled():
        mu_by_k = {k: np.zeros(cache_M[n - k][0].shape[0], dtype=np.float64) for k in ks_all}
        for tup, wt, Mb, g, masks in tup_info:
            off_b = cache_M[Mb][2]
            for k, shifts, smults in masks:
                forward_push_accum(cache_M[n - k][0], off_b, g, shifts, smults, mu_by_k[k])
        E_tv = 0.0
        for k in ks_all:
            pk = p_k_map[k]
            oM, mM, _, hM, _ = cache_M[n - k]
            diff = pk * hM - mu_by_k[k]
            pos = diff > 0.0
            E_tv += float(np.dot(mM[pos], diff[pos]))
        return E_tv, mu_by_k

    tv_init, mu_by_k = eval_pooled()
    best_tv = tv_init
    best_gs = [ti[3].copy() for ti in tup_info]

    for it in range(n_rl):
        sig_by_k = {}
        for k in ks_all:
            pk = p_k_map[k]
            hM = cache_M[n - k][3]
            sig_by_k[k] = (pk * hM) / np.maximum(mu_by_k[k], 1e-300)
        for ti in tup_info:
            tup, wt, Mb, g, masks = ti
            ob, mb, _, _, _ = cache_M[Mb]
            acc = np.zeros(ob.shape[0], dtype=np.float64)
            for k, shifts, smults in masks:
                acc += backward_pull(ob, cache_M[n - k][2], sig_by_k[k], shifts, smults / wt)
            g_new = g * acc
            g_new /= float(np.dot(mb, g_new))
            ti[3] = g_new
        tv_cur, mu_by_k = eval_pooled()
        if tv_cur < best_tv:
            best_tv = tv_cur
            best_gs = [ti[3].copy() for ti in tup_info]
        if it in (49, 99, 149, n_rl - 1):
            print(f"    RL {it+1:3d}/{n_rl} [{time.perf_counter()-t0:5.1f}s]: "
                  f"TV/6={best_tv/6:.6f} (gain={tv_init/best_tv:.2f}x)", flush=True)

    tv_rl = best_tv
    for idx_t, ti in enumerate(tup_info):
        ti[3] = best_gs[idx_t].copy()
    _, mu_by_k = eval_pooled()

    eta = 0.05
    for _ in range(n_tvmd):
        sig_by_k = {}
        for k in ks_all:
            pk = p_k_map[k]
            hM = cache_M[n - k][3]
            sig_by_k[k] = np.where(pk * hM > mu_by_k[k], 1.0, -1.0)
        cand_gs = []
        for idx_t, ti in enumerate(tup_info):
            tup, wt, Mb, g, masks = ti
            ob, mb, _, _, _ = cache_M[Mb]
            acc = np.zeros(ob.shape[0], dtype=np.float64)
            for k, shifts, smults in masks:
                acc += backward_pull(ob, cache_M[n - k][2], sig_by_k[k], shifts, smults / wt)
            g_new = g * np.exp(eta * acc)
            g_new /= float(np.dot(mb, g_new))
            cand_gs.append(g_new)
            ti[3] = g_new
        tv_cur, mu_by_k = eval_pooled()
        if tv_cur < best_tv:
            best_tv = tv_cur
            best_gs = [g.copy() for g in cand_gs]
        else:
            eta *= 0.65
            for idx_t, ti in enumerate(tup_info):
                ti[3] = best_gs[idx_t].copy()
            _, mu_by_k = eval_pooled()
            if eta < 2e-4:
                break

    gs_compact = [mask_f32_compact(g, keep_mantissa_bits=11) for g in best_gs]
    for idx_t, ti in enumerate(tup_info):
        mb = cache_M[ti[2]][1]
        g64 = gs_compact[idx_t].astype(np.float64)
        g64 /= float(np.dot(mb, g64))
        ti[3] = g64
    tv_compact, _ = eval_pooled()
    print(f"  [ULTRA RL+TVMD n={n} sig={sig:.2f}] [{time.perf_counter()-t0:.1f}s]: "
          f"INIT={tv_init/6:.6f} -> RL({n_rl})={tv_rl/6:.6f} -> TVMD={best_tv/6:.6f} -> "
          f"compact11={tv_compact/6:.6f} (GAIN={tv_init/tv_compact:.2f}x!)", flush=True)
    return best_tv, tv_compact, gs_compact


def run_one(n_try, sig, KR, tv, act_init):
    print(f"\n--- Target HJ(4, 2) <= {n_try} (ULTRA RL200+TVMD120, sig={sig:.2f}) ---", flush=True)
    lhs_lo, lamq, c_ms, c_ws, t_ch = certify_lhs_halo12_deep(n_try, sig, tv)
    print(f"  [LHS n={n_try}] (chol={t_ch:.1f}s): LHS={lhs_lo:.7f} "
          f"(Lam/4={lamq:.7f}, budget TV/6 < {lhs_lo - 44.0/90.0:.6f})", flush=True)
    _, tv_c11, gs_c11 = solve_nonparam_ultra(n_try, sig, act_init, n_rl=200, n_tvmd=120)
    rhs = 44.0 / 90.0 + tv_c11 / 6.0
    mrg = lhs_lo - rhs
    print(f"  [RESULT n={n_try}]: LHS={lhs_lo:.7f} | RHS={rhs:.7f} (TV/6={tv_c11/6:.6f}) | "
          f"MARGIN={mrg:+.7f} {'*** CERTIFIED ***' if mrg > 0 else 'FAIL'}", flush=True)
    if mrg > 0:
        npz_name = f"CERT_HJ42_NONPARAM_n{n_try}_g.npz"
        np.savez_compressed(OUT / npz_name, **{f"g_{i}": g for i, g in enumerate(gs_c11)})
        cert = {
            "method": "simplex_gaussian_nonparam_exact_tv",
            "halo_basis": 12,
            "n": n_try,
            "sig": sig,
            "K_R": KR,
            "active": [[t, float(w)] for t, w, _ in act_init],
            "g_npz": npz_name,
            "t_vec": tv.tolist(),
            "coarse_ms": c_ms.tolist(),
            "coarse_ws": c_ws.tolist(),
            "lhs_lower": lhs_lo,
            "rhs_upper": rhs,
            "exact_pooled_tv_over_6": tv_c11 / 6.0,
            "margin": mrg,
        }
        (OUT / f"CERT_HJ42_NONPARAM_n{n_try}.json").write_text(json.dumps(cert))
        sz_mb = (OUT / npz_name).stat().st_size / (1024 * 1024)
        print(f"  [SAVED] CERT_HJ42_NONPARAM_n{n_try}.json + {npz_name} ({sz_mb:.2f} MB)!", flush=True)
    return mrg


if __name__ == "__main__":
    base_path = Path(sys.argv[1]) if len(sys.argv) >= 2 else (
        Path(__file__).resolve().parent.parent / "certificates" / "hj42_upper" / "CERT_HJ42_NONPARAM_n276.json"
    )
    n_target = int(sys.argv[2]) if len(sys.argv) >= 3 else 276
    base = json.loads(base_path.read_text(encoding="utf-8"))
    sig = float(base["sig"])
    KR = int(base["K_R"])
    tv = np.array(base["t_vec"], dtype=np.float64)
    act_init = [[t, float(w), sig * 0.94] for t, w in base["active"]]
    run_one(n_target, sig, KR, tv, act_init)
