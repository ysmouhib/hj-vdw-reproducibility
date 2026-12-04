#!/usr/bin/env python3
"""
solve_classic_sub134_dsir_sdp.py --
  Wall-Law Simplex-Reweighted + 20% Mean-Matched Dual Subgradient Iterative Reweighting (DSIR)
  Cutting-Plane LP + Exact Per-Slice Diagonal SDP + Fast 8-Thread nogil Numba Nonparametric RL/TVMD
  for Classic Unrestricted HJ(4, 2) below 134 (n = 132, 131), plus Unrestricted Bracket Upper Bounds
  HJ^[K](4, 2) for K in {100, 85, 70}.

Author: Younes Mouhib (ysmouhib@gmail.com)
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import sys
import time
from pathlib import Path

from numba import njit
import numpy as np

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from solve_simplex_nonparam_hj42 import (  # noqa: E402
    PERMS4,
    backward_pull,
    build_simplex_orbits,
    forward_push_accum,
    mask_f32_compact,
)
from solve_classic_dirichlet_sdp import (  # noqa: E402
    build_tuples_and_tv_est,
    certify_lhs_exact_sdp_product,
    save_product_sdp_cert,
    solve_poolcap_cp_safe,
    solve_poolcap_fourier_lp_safe,
)
from solve_classic_shifted_dirichlet_sdp import compute_exact_sig_proxy  # noqa: E402

ROOT = HERE.parents[1]
CERT_DIR = ROOT / "certificates" / "hj42_upper"
THETA = 44.0 / 90.0


def make_shifted_dirichlet_profile(n: int, alpha: float, delta: float) -> np.ndarray:
    u = np.arange(n + 1, dtype=np.float64)
    return np.power((u + delta) / (n + delta), alpha)


@njit(nogil=True)
def _push_k_chunk(
    k_ids,
    orbsM_flat,
    orbsM_starts,
    orbsM_lens,
    offb_flat,
    offb_starts,
    offb_cols,
    g_flat,
    g_starts,
    sh_flat,
    sm_flat,
    kj_ti,
    kj_shs,
    kj_shn,
    kj_starts,
    kj_lens,
    mu_flat,
    mu_starts,
):
    for c_i in range(len(k_ids)):
        ki = k_ids[c_i]
        o_s = orbsM_starts[ki]
        nM = orbsM_lens[ki]
        m_s = mu_starts[ki]
        j_s = kj_starts[ki]
        j_n = kj_lens[ki]
        for i in range(m_s, m_s + nM):
            mu_flat[i] = 0.0
        for j_i in range(j_s, j_s + j_n):
            ti = kj_ti[j_i]
            off_s = offb_starts[ti]
            off_c = offb_cols[ti]
            gs = g_starts[ti]
            sh_s = kj_shs[j_i]
            sh_n = kj_shn[j_i]
            for i in range(nM):
                p0 = orbsM_flat[o_s + 4 * i]
                p1 = orbsM_flat[o_s + 4 * i + 1]
                p2 = orbsM_flat[o_s + 4 * i + 2]
                p3 = orbsM_flat[o_s + 4 * i + 3]
                acc = 0.0
                for s_i in range(sh_s, sh_s + sh_n):
                    u0 = p0 - sh_flat[4 * s_i]
                    if u0 < 0:
                        continue
                    u1 = p1 - sh_flat[4 * s_i + 1]
                    if u1 < 0:
                        continue
                    u2 = p2 - sh_flat[4 * s_i + 2]
                    if u2 < 0:
                        continue
                    u3 = p3 - sh_flat[4 * s_i + 3]
                    if u3 < 0:
                        continue
                    if u0 > u1:
                        u0, u1 = u1, u0
                    if u2 > u3:
                        u2, u3 = u3, u2
                    if u0 > u2:
                        u0, u2 = u2, u0
                    if u1 > u3:
                        u1, u3 = u3, u1
                    if u1 > u2:
                        u1, u2 = u2, u1
                    bid = offb_flat[off_s + u0 * off_c + u1] + (u2 - u1)
                    acc += sm_flat[s_i] * g_flat[gs + bid]
                mu_flat[m_s + i] += acc


@njit(nogil=True)
def _pull_tup_chunk(
    t_ids,
    orbsb_flat,
    orbsb_starts,
    orbsb_lens,
    g_starts,
    offM_flat,
    offM_starts,
    offM_cols,
    sig_flat,
    sig_starts,
    sh_flat,
    sm_div_flat,
    tj_ki,
    tj_shs,
    tj_shn,
    tj_starts,
    tj_lens,
    acc_flat,
):
    for c_i in range(len(t_ids)):
        ti = t_ids[c_i]
        ob_s = orbsb_starts[ti]
        n_b = orbsb_lens[ti]
        gs = g_starts[ti]
        j_s = tj_starts[ti]
        j_n = tj_lens[ti]
        for i in range(n_b):
            y0 = orbsb_flat[ob_s + 4 * i]
            y1 = orbsb_flat[ob_s + 4 * i + 1]
            y2 = orbsb_flat[ob_s + 4 * i + 2]
            y3 = orbsb_flat[ob_s + 4 * i + 3]
            acc = 0.0
            for j_i in range(j_s, j_s + j_n):
                ki = tj_ki[j_i]
                off_s = offM_starts[ki]
                off_c = offM_cols[ki]
                sg_s = sig_starts[ki]
                sh_s = tj_shs[j_i]
                sh_n = tj_shn[j_i]
                for s_i in range(sh_s, sh_s + sh_n):
                    u0 = y0 + sh_flat[4 * s_i]
                    u1 = y1 + sh_flat[4 * s_i + 1]
                    u2 = y2 + sh_flat[4 * s_i + 2]
                    u3 = y3 + sh_flat[4 * s_i + 3]
                    if u0 > u1:
                        u0, u1 = u1, u0
                    if u2 > u3:
                        u2, u3 = u3, u2
                    if u0 > u2:
                        u0, u2 = u2, u0
                    if u1 > u3:
                        u1, u3 = u3, u1
                    if u1 > u2:
                        u1, u2 = u2, u1
                    oid = offM_flat[off_s + u0 * off_c + u1] + (u2 - u1)
                    acc += sm_div_flat[s_i] * sig_flat[sg_s + oid]
            acc_flat[gs + i] = acc


def solve_nonparam_fast8(n: int, f_prof: np.ndarray, active_list, n_rl: int = 280, n_tvmd: int = 240, n_threads: int = 8):
    """Exact 8-thread nogil Numba RL + adaptive TVMD matching solve_nonparam_clean."""
    t_np0 = time.perf_counter()
    cache_M = {}

    def get_M(M: int):
        if M not in cache_M:
            oM, mM, offM = build_simplex_orbits(M)
            raw = f_prof[oM[:, 0]] * f_prof[oM[:, 1]] * f_prof[oM[:, 2]] * f_prof[oM[:, 3]]
            hM = raw / float(np.dot(mM, raw))
            cache_M[M] = (oM, mM, offM, hM)
        return cache_M[M]

    nt = len(active_list)
    p_k_map: dict[int, float] = {}
    tup_masks = []
    for entry in active_list:
        tup = entry[0]
        wt = float(entry[1])
        Mb = n - sum(tup)
        get_M(Mb)
        masks = []
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            p_k_map[k] = p_k_map.get(k, 0.0) + wt / 15.0
            get_M(n - k)
            b = ([tup[r] for r in range(4) if not ((mask >> r) & 1)] + [0] * 4)[:4]
            uniq = {}
            for pi in PERMS4:
                bp = (b[pi[0]], b[pi[1]], b[pi[2]], b[pi[3]])
                uniq[bp] = uniq.get(bp, 0) + 1
            sh = np.array(list(uniq.keys()), dtype=np.int32)
            sm = np.array(list(uniq.values()), dtype=np.float64) * (wt / 15.0) / 24.0
            masks.append((k, sh, sm))
        tup_masks.append((tup, wt, Mb, masks))

    ks_all = sorted(p_k_map.keys())
    n_k = len(ks_all)
    k_to_idx = {k: i for i, k in enumerate(ks_all)}

    # Flatten target slices (by k)
    orbsM_parts, offM_parts, mu_parts = [], [], []
    orbsM_starts = np.zeros(n_k, dtype=np.int64)
    orbsM_lens = np.zeros(n_k, dtype=np.int64)
    offM_starts = np.zeros(n_k, dtype=np.int64)
    offM_cols = np.zeros(n_k, dtype=np.int64)
    mu_starts = np.zeros(n_k, dtype=np.int64)
    mM_list, target_list = [], []
    cur_om = cur_offm = cur_mu = 0
    for ki, k in enumerate(ks_all):
        oM, mM, offM, hM = cache_M[n - k]
        nM = oM.shape[0]
        orbsM_starts[ki] = cur_om
        orbsM_lens[ki] = nM
        mu_starts[ki] = cur_mu
        orbsM_parts.append(np.ascontiguousarray(oM, dtype=np.int32).ravel())
        cur_om += 4 * nM
        cur_mu += nM
        offM_starts[ki] = cur_offm
        offM_cols[ki] = offM.shape[1]
        r_off = np.ascontiguousarray(offM, dtype=np.int32).ravel()
        offM_parts.append(r_off)
        cur_offm += len(r_off)
        mM_list.append(mM)
        target_list.append(p_k_map[k] * hM)

    orbsM_flat = np.concatenate(orbsM_parts)
    offM_flat = np.concatenate(offM_parts)
    mu_flat = np.zeros(cur_mu, dtype=np.float64)
    sig_flat = np.zeros(cur_mu, dtype=np.float64)

    # Flatten tuple spaces (by ti)
    orbsb_parts, offb_parts, g_init_parts = [], [], []
    orbsb_starts = np.zeros(nt, dtype=np.int64)
    orbsb_lens = np.zeros(nt, dtype=np.int64)
    offb_starts = np.zeros(nt, dtype=np.int64)
    offb_cols = np.zeros(nt, dtype=np.int64)
    g_starts = np.zeros(nt, dtype=np.int64)
    mb_list = []
    sh_parts, sm_parts, sm_div_parts = [], [], []
    by_ki: list[list[tuple[int, int, int]]] = [[] for _ in range(n_k)]
    by_ti: list[list[tuple[int, int, int]]] = [[] for _ in range(nt)]
    cur_ob = cur_offb = cur_g = cur_sh = 0
    for ti, (_, wt, Mb, masks) in enumerate(tup_masks):
        ob, mb, offb, hMb = cache_M[Mb]
        n_b = ob.shape[0]
        orbsb_starts[ti] = cur_ob
        orbsb_lens[ti] = n_b
        g_starts[ti] = cur_g
        orbsb_parts.append(np.ascontiguousarray(ob, dtype=np.int32).ravel())
        cur_ob += 4 * n_b
        cur_g += n_b
        offb_starts[ti] = cur_offb
        offb_cols[ti] = offb.shape[1]
        r_ob = np.ascontiguousarray(offb, dtype=np.int32).ravel()
        offb_parts.append(r_ob)
        cur_offb += len(r_ob)
        g_init_parts.append(hMb.copy())
        mb_list.append(mb)
        for k, sh, sm in masks:
            ki = k_to_idx[k]
            sh_n = sh.shape[0]
            sh_parts.append(np.ascontiguousarray(sh, dtype=np.int32).ravel())
            sm_parts.append(np.ascontiguousarray(sm, dtype=np.float64))
            sm_div_parts.append(np.ascontiguousarray(sm / wt, dtype=np.float64))
            by_ki[ki].append((ti, cur_sh, sh_n))
            by_ti[ti].append((ki, cur_sh, sh_n))
            cur_sh += sh_n

    orbsb_flat = np.concatenate(orbsb_parts)
    offb_flat = np.concatenate(offb_parts)
    g_flat = np.concatenate(g_init_parts)
    best_g_flat = g_flat.copy()
    cand_g_flat = np.empty_like(g_flat)
    acc_flat = np.empty_like(g_flat)
    sh_flat = np.concatenate(sh_parts)
    sm_flat = np.concatenate(sm_parts)
    sm_div_flat = np.concatenate(sm_div_parts)

    # Flatten job tables
    kj_ti, kj_shs, kj_shn = [], [], []
    kj_starts = np.zeros(n_k, dtype=np.int64)
    kj_lens = np.zeros(n_k, dtype=np.int64)
    k_costs = np.zeros(n_k, dtype=np.int64)
    cur_kj = 0
    for ki in range(n_k):
        lst = by_ki[ki]
        kj_starts[ki] = cur_kj
        kj_lens[ki] = len(lst)
        sh_tot = 0
        for ti_j, sh_s, sh_n in lst:
            kj_ti.append(ti_j)
            kj_shs.append(sh_s)
            kj_shn.append(sh_n)
            sh_tot += sh_n
        k_costs[ki] = int(orbsM_lens[ki]) * sh_tot
        cur_kj += len(lst)
    kj_ti_arr = np.array(kj_ti, dtype=np.int64)
    kj_shs_arr = np.array(kj_shs, dtype=np.int64)
    kj_shn_arr = np.array(kj_shn, dtype=np.int64)

    tj_ki, tj_shs, tj_shn = [], [], []
    tj_starts = np.zeros(nt, dtype=np.int64)
    tj_lens = np.zeros(nt, dtype=np.int64)
    t_costs = np.zeros(nt, dtype=np.int64)
    cur_tj = 0
    for ti in range(nt):
        lst = by_ti[ti]
        tj_starts[ti] = cur_tj
        tj_lens[ti] = len(lst)
        sh_tot = 0
        for ki_j, sh_s, sh_n in lst:
            tj_ki.append(ki_j)
            tj_shs.append(sh_s)
            tj_shn.append(sh_n)
            sh_tot += sh_n
        t_costs[ti] = int(orbsb_lens[ti]) * sh_tot
        cur_tj += len(lst)
    tj_ki_arr = np.array(tj_ki, dtype=np.int64)
    tj_shs_arr = np.array(tj_shs, dtype=np.int64)
    tj_shn_arr = np.array(tj_shn, dtype=np.int64)

    def make_chunks(costs):
        order = sorted(range(len(costs)), key=lambda idx: int(costs[idx]), reverse=True)
        loads = [0] * n_threads
        buckets = [[] for _ in range(n_threads)]
        for idx in order:
            bi = min(range(n_threads), key=lambda b: loads[b])
            loads[bi] += int(costs[idx])
            buckets[bi].append(idx)
        return [np.array(b, dtype=np.int64) for b in buckets if b]

    k_chunks = make_chunks(k_costs)
    t_chunks = make_chunks(t_costs)
    pool = ThreadPoolExecutor(max_workers=n_threads)

    def eval_pooled(cur_g_flat):
        def run_kc(kc):
            _push_k_chunk(
                kc, orbsM_flat, orbsM_starts, orbsM_lens,
                offb_flat, offb_starts, offb_cols, cur_g_flat, g_starts,
                sh_flat, sm_flat, kj_ti_arr, kj_shs_arr, kj_shn_arr, kj_starts, kj_lens,
                mu_flat, mu_starts,
            )
        list(pool.map(run_kc, k_chunks))
        E_tv = 0.0
        for ki in range(n_k):
            m_s = mu_starts[ki]
            nM = orbsM_lens[ki]
            diff = target_list[ki] - mu_flat[m_s : m_s + nM]
            pos = diff > 0.0
            if np.any(pos):
                E_tv += float(np.dot(mM_list[ki][pos], diff[pos]))
        return E_tv

    def run_pull():
        def run_tc(tc):
            _pull_tup_chunk(
                tc, orbsb_flat, orbsb_starts, orbsb_lens, g_starts,
                offM_flat, offM_starts, offM_cols, sig_flat, mu_starts,
                sh_flat, sm_div_flat, tj_ki_arr, tj_shs_arr, tj_shn_arr, tj_starts, tj_lens,
                acc_flat,
            )
        list(pool.map(run_tc, t_chunks))

    # Warmup JIT cleanly on 1 call
    tv_init = eval_pooled(g_flat)
    best_tv = tv_init

    for it in range(n_rl):
        for ki in range(n_k):
            m_s = mu_starts[ki]
            nM = orbsM_lens[ki]
            np.divide(target_list[ki], np.maximum(mu_flat[m_s : m_s + nM], 1e-300), out=sig_flat[m_s : m_s + nM])
        run_pull()
        for ti in range(nt):
            gs = g_starts[ti]
            nb = orbsb_lens[ti]
            g_new = g_flat[gs : gs + nb] * acc_flat[gs : gs + nb]
            g_new /= float(np.dot(mb_list[ti], g_new))
            g_flat[gs : gs + nb] = g_new
        tv_cur = eval_pooled(g_flat)
        if tv_cur < best_tv:
            best_tv = tv_cur
            best_g_flat[:] = g_flat
        if (it + 1) % 60 == 0 or it == n_rl - 1:
            print(f"    [Fast8T] RL {it+1}/{n_rl} TV/6={best_tv/6:.6f} [{time.perf_counter()-t_np0:.1f}s]", flush=True)

    g_flat[:] = best_g_flat
    eval_pooled(g_flat)
    eta = 0.08
    for it in range(n_tvmd):
        for ki in range(n_k):
            m_s = mu_starts[ki]
            nM = orbsM_lens[ki]
            sig_flat[m_s : m_s + nM] = np.where(target_list[ki] > mu_flat[m_s : m_s + nM], 1.0, -1.0)
        run_pull()
        for ti in range(nt):
            gs = g_starts[ti]
            nb = orbsb_lens[ti]
            g_new = g_flat[gs : gs + nb] * np.exp(eta * acc_flat[gs : gs + nb])
            g_new /= float(np.dot(mb_list[ti], g_new))
            cand_g_flat[gs : gs + nb] = g_new
        tv_cur = eval_pooled(cand_g_flat)
        if tv_cur < best_tv:
            best_tv = tv_cur
            best_g_flat[:] = cand_g_flat
            g_flat[:] = cand_g_flat
            eta = min(0.12, eta * 1.03)
        else:
            eta *= 0.65
            g_flat[:] = best_g_flat
            eval_pooled(g_flat)
            if eta < 1.5e-4:
                break
        if (it + 1) % 60 == 0 or it == n_tvmd - 1:
            print(f"    [Fast8T] TVMD {it+1}/{n_tvmd} TV/6={best_tv/6:.6f} eta={eta:.4f} [{time.perf_counter()-t_np0:.1f}s]", flush=True)

    gs_compact = []
    for ti in range(nt):
        gs = g_starts[ti]
        nb = orbsb_lens[ti]
        gc = mask_f32_compact(best_g_flat[gs : gs + nb], keep_mantissa_bits=11)
        gs_compact.append(gc)
        g64 = gc.astype(np.float64)
        g64 /= float(np.dot(mb_list[ti], g64))
        g_flat[gs : gs + nb] = g64
    tv_compact = eval_pooled(g_flat)
    pool.shutdown(wait=True)
    return best_tv, tv_compact, gs_compact


def fast_init_tv6(n: int, f_prof: np.ndarray, active_list) -> float:
    cache = {}

    def get_M(M: int):
        if M not in cache:
            oM, mM, offM = build_simplex_orbits(M)
            raw = f_prof[oM[:, 0]] * f_prof[oM[:, 1]] * f_prof[oM[:, 2]] * f_prof[oM[:, 3]]
            hM = raw / float(np.dot(mM, raw))
            cache[M] = (oM, mM, offM, hM)
        return cache[M]

    p_k: dict[int, float] = {}
    mu: dict[int, np.ndarray] = {}
    for tup, wt_f in active_list:
        wt = float(wt_f)
        Mb = n - sum(tup)
        _, _, offb, gb = get_M(Mb)
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            p_k[k] = p_k.get(k, 0.0) + wt / 15.0
            oM, _, _, _ = get_M(n - k)
            if k not in mu:
                mu[k] = np.zeros(oM.shape[0], dtype=np.float64)
            b = ([tup[r] for r in range(4) if not ((mask >> r) & 1)] + [0] * 4)[:4]
            uniq = {}
            for pi in PERMS4:
                bp = (b[pi[0]], b[pi[1]], b[pi[2]], b[pi[3]])
                uniq[bp] = uniq.get(bp, 0) + 1
            shifts = np.array(list(uniq.keys()), dtype=np.int32)
            smults = np.array(list(uniq.values()), dtype=np.float64) * (wt / 15.0) / 24.0
            forward_push_accum(oM, offb, gb, shifts, smults, mu[k])

    etv = 0.0
    for k, pk in p_k.items():
        _, mM, _, hM = get_M(n - k)
        diff = pk * hM - mu[k]
        pos = diff > 0.0
        if np.any(pos):
            etv += float(np.dot(mM[pos], diff[pos]))
    return etv / 6.0


def compute_exact_3d_subgradient(n: int, f_prof: np.ndarray, active_list, gs_compact: list[np.ndarray]):
    cache = {}

    def get_M(M: int):
        if M not in cache:
            oM, mM, offM = build_simplex_orbits(M)
            raw = f_prof[oM[:, 0]] * f_prof[oM[:, 1]] * f_prof[oM[:, 2]] * f_prof[oM[:, 3]]
            hM = raw / float(np.dot(mM, raw))
            cache[M] = (oM, mM, offM, hM)
        return cache[M]

    p_k: dict[int, float] = {}
    tup_data = []
    for idx_t, (tup, wt_f) in enumerate(active_list):
        wt = float(wt_f)
        Mb = n - sum(tup)
        _, mb, _, _ = get_M(Mb)
        g = gs_compact[idx_t].astype(np.float64)
        g = g / float(np.dot(mb, g))
        masks = []
        for mask in range(1, 16):
            k = sum(tup[r] for r in range(4) if (mask >> r) & 1)
            p_k[k] = p_k.get(k, 0.0) + wt / 15.0
            get_M(n - k)
            b = ([tup[r] for r in range(4) if not ((mask >> r) & 1)] + [0] * 4)[:4]
            uniq = {}
            for pi in PERMS4:
                bp = (b[pi[0]], b[pi[1]], b[pi[2]], b[pi[3]])
                uniq[bp] = uniq.get(bp, 0) + 1
            shifts = np.array(list(uniq.keys()), dtype=np.int32)
            smults = np.array(list(uniq.values()), dtype=np.float64) * (wt / 15.0) / 24.0
            masks.append((k, shifts, smults))
        tup_data.append((tuple(tup), wt, Mb, g, masks))

    ks = sorted(p_k.keys())
    mu = {k: np.zeros(cache[n - k][0].shape[0], dtype=np.float64) for k in ks}
    for _, _, Mb, g, masks in tup_data:
        offb = cache[Mb][2]
        for k, shifts, smults in masks:
            forward_push_accum(cache[n - k][0], offb, g, shifts, smults, mu[k])

    sig_pos = {}
    h_pos_mass = {}
    E_tv = 0.0
    for k in ks:
        _, mM, _, hM = cache[n - k]
        diff = p_k[k] * hM - mu[k]
        ind = (diff > 0.0).astype(np.float64)
        sig_pos[k] = ind
        h_pos_mass[k] = float(np.dot(mM * ind, hM))
        E_tv += float(np.dot(mM[diff > 0], diff[diff > 0]))

    subg = {}
    hom_check = 0.0
    for tup, wt, Mb, g, masks in tup_data:
        ob, mb, _, _ = cache[Mb]
        val = 0.0
        for k, shifts, smults in masks:
            pull = backward_pull(ob, cache[n - k][2], sig_pos[k], shifts, smults / wt)
            push_mass = float(np.dot(mb * g, pull))
            val += (h_pos_mass[k] / 15.0) - push_mass
        sg_j = val / 6.0
        subg[tup] = sg_j
        hom_check += wt * sg_j

    hom_err = abs(hom_check - E_tv / 6.0)
    assert hom_err < 1e-9, f"Euler 1-homogeneity violated: err={hom_err:.3e}"
    return E_tv / 6.0, subg, hom_err


def save_classic_bracket_cert(
    out_dir: Path,
    n: int,
    K_R: int,
    kind_label: str,
    f_prof: np.ndarray,
    act_list,
    t_vec: np.ndarray,
    d_vecs: dict,
    gs_c11: list[np.ndarray],
    lhs_a: float,
    rhs_a: float,
    tv_c11: float,
    eps_a: float,
) -> Path:
    out_dir.mkdir(parents=True, exist_ok=True)
    npz_name = f"CERT_HJ42_CLASSIC_BRACKET_K{K_R}_n{n}_g.npz"
    save_dict = {f"g_{i}": g for i, g in enumerate(gs_c11)}
    for m, (dv, _) in d_vecs.items():
        save_dict[f"d_{m}"] = dv.astype(np.float64)
    np.savez_compressed(out_dir / npz_name, **save_dict)
    cert = {
        "method": "simplex_product_nonparam_exact_sdp",
        "kind": kind_label,
        "author": "Younes Mouhib",
        "n": n,
        "K_R": K_R,
        "bracket_bound": True,
        "f_profile": f_prof.tolist(),
        "active": [[t, float(w)] for t, w in act_list],
        "g_npz": npz_name,
        "t_vec": t_vec.tolist(),
        "slice_lams": {str(m): lam_m for m, (_, lam_m) in d_vecs.items()},
        "lhs_lower": lhs_a,
        "rhs_upper": rhs_a,
        "exact_pooled_tv_over_6": tv_c11 / 6.0,
        "margin": lhs_a - rhs_a,
        "gershgorin_pad": eps_a,
    }
    json_path = out_dir / f"CERT_HJ42_CLASSIC_BRACKET_K{K_R}_n{n}.json"
    json_path.write_bytes(json.dumps(cert).encode("utf-8"))
    return json_path


def run_wall_law_dsir(
    n: int,
    label: str,
    alpha: float,
    delta: float,
    K_tup: int,
    K_R: int,
    max_s: int,
    cap: float = 0.00072,
    n_cp_outer: int = 3,
    use_dsir: bool = True,
    n_rl: int = 280,
    n_tvmd: int = 240,
    out_dir: Path = CERT_DIR,
    save_cert: bool = True,
    is_bracket: bool = False,
):
    t0 = time.perf_counter()
    f_prof = make_shifted_dirichlet_profile(n, alpha, delta)
    sp = compute_exact_sig_proxy(n, f_prof)
    tuples, tv_est, P_sp, S2 = build_tuples_and_tv_est(
        n, f_prof, sp, K_tup=K_tup, K_R=K_R, max_single=max_s, tv_scale=0.075, wall_wt=0.048
    )
    act0, t0v = solve_poolcap_fourier_lp_safe(
        n, f_prof, sp, tuples, tv_est, P_sp, S2, K_R=K_R, c_damp=0.09, large_cap=cap, large_thresh=4
    )
    if act0 is None:
        return -1.0, None
    lhs0, _, _, dv0, _ = certify_lhs_exact_sdp_product(n, f_prof, t0v, stride=3, key_iters=75, neighbor_iters=20)
    best_lhs, best_act, best_t, best_dv = lhs0, act0, t0v, dv0
    act_c, dv_c = act0, dv0
    for rnd in range(n_cp_outer):
        act_r, t_r = solve_poolcap_cp_safe(
            n, f_prof, tuples, tv_est, P_sp, S2, dv_c, act_c, K_R=K_R,
            large_cap=cap, large_thresh=4, top_k_global=5000, per_sum_keep=50,
            max_sum_t=1.20, cp_rounds=11,
        )
        if act_r is None:
            break
        lhs_r, _, _, dv_r, _ = certify_lhs_exact_sdp_product(n, f_prof, t_r, stride=3, key_iters=85, neighbor_iters=25)
        print(f"    [CP r={rnd+1}] LHS={lhs_r:.7f} BUD={lhs_r - THETA:+.6f} act={len(act_r)}", flush=True)
        if lhs_r > best_lhs:
            best_lhs, best_act, best_t, best_dv = lhs_r, act_r, t_r, dv_r
        act_c, dv_c = act_r, dv_r

    bud0 = best_lhs - THETA
    itv0 = fast_init_tv6(n, f_prof, best_act)
    print(
        f"  [{label} @ n={n} KR={K_R} Kt={K_tup} ms={max_s}] BASE CP-SDP: LHS={best_lhs:.7f} "
        f"BUD={bud0:+.6f} INIT_TV/6={itv0:.5f} act={len(best_act)} [{time.perf_counter()-t0:.1f}s]",
        flush=True,
    )
    if bud0 < 0.00035:
        return bud0 - 0.001, None

    # Candidate 1: direct fast8 nonparametric polish on best_act (0% DSIR)
    _, tv_base_c11, gs_base = solve_nonparam_fast8(n, f_prof, best_act, n_rl=n_rl, n_tvmd=n_tvmd)
    rhs_base = THETA + tv_base_c11 / 6.0
    mgn_base = best_lhs - rhs_base
    print(
        f"  >>> [BASE {label} @ n={n} KR={K_R}] LHS={best_lhs:.7f} | RHS={rhs_base:.7f} "
        f"(TV/6={tv_base_c11/6:.6f}) | MGN={mgn_base:+.7f} <<<",
        flush=True,
    )

    cand_lhs, cand_act, cand_t, cand_tv, cand_gs, cand_mgn = (
        best_lhs, best_act, best_t, tv_base_c11, gs_base, mgn_base
    )

    # Candidate 2: Mean-matched 20% DSIR
    if use_dsir:
        _, subg, hom_err = compute_exact_3d_subgradient(n, f_prof, best_act, gs_base)
        tup_to_idx = {tup: j for j, tup in enumerate(tuples)}
        act_indices = [tup_to_idx[tup] for tup in subg if tup in tup_to_idx]
        mean_tv_act = float(np.mean(tv_est[act_indices]))
        s_pos = {tup: max(0.0, val) for tup, val in subg.items()}
        mean_s = max(1e-12, float(np.mean(list(s_pos.values()))))
        tv_dsir = tv_est.copy()
        for tup, sv in s_pos.items():
            j = tup_to_idx.get(tup)
            if j is not None:
                tv_dsir[j] = 0.80 * tv_est[j] + 0.20 * (sv * (mean_tv_act / mean_s))
        act_d, t_d = solve_poolcap_cp_safe(
            n, f_prof, tuples, tv_dsir, P_sp, S2, best_dv, best_act, K_R=K_R,
            large_cap=cap, large_thresh=4, top_k_global=5000, per_sum_keep=50,
            max_sum_t=1.20, cp_rounds=11,
        )
        if act_d is not None:
            lhs_d, _, _, _, _ = certify_lhs_exact_sdp_product(n, f_prof, t_d, stride=3, key_iters=85, neighbor_iters=25)
            bud_d = lhs_d - THETA
            print(f"    [20%-DSIR hom_err={hom_err:.2e}] LHS={lhs_d:.7f} BUD={bud_d:+.6f} act={len(act_d)}", flush=True)
            if bud_d >= 0.00048:
                _, tv_d_c11, gs_d = solve_nonparam_fast8(n, f_prof, act_d, n_rl=n_rl, n_tvmd=n_tvmd)
                rhs_d = THETA + tv_d_c11 / 6.0
                mgn_d = lhs_d - rhs_d
                print(
                    f"  >>> [DSIR {label} @ n={n} KR={K_R}] LHS={lhs_d:.7f} | RHS={rhs_d:.7f} "
                    f"(TV/6={tv_d_c11/6:.6f}) | MGN={mgn_d:+.7f} <<<",
                    flush=True,
                )
                if mgn_d > cand_mgn:
                    cand_lhs, cand_act, cand_t, cand_tv, cand_gs, cand_mgn = (
                        lhs_d, act_d, t_d, tv_d_c11, gs_d, mgn_d
                    )

    if save_cert and cand_mgn > 1e-6:
        lhs_a, _, eps_a, dv_a, _ = certify_lhs_exact_sdp_product(
            n, f_prof, cand_t, stride=2, key_iters=115, neighbor_iters=35, full_cholesky_audit=True
        )
        rhs_final = THETA + cand_tv / 6.0
        mgn_a = lhs_a - rhs_final
        if mgn_a > 1e-6:
            if is_bracket:
                p = save_classic_bracket_cert(
                    out_dir, n, len(cand_t), label, f_prof, cand_act, cand_t, dv_a, cand_gs, lhs_a, rhs_final, cand_tv, eps_a
                )
            else:
                p = save_product_sdp_cert(
                    out_dir, n, label, f_prof, len(cand_t), cand_act, cand_t, dv_a, cand_gs, lhs_a, rhs_final, cand_tv, eps_a
                )
            print(f"  *** SAVED CERTIFIED RECORD: {p} (MGN={mgn_a:+.8f}, Gersh={eps_a:.2e}) ***", flush=True)
            return mgn_a, p
        return mgn_a, None
    return cand_mgn, None


def main():
    ap = argparse.ArgumentParser(description="Push classic HJ(4,2) <= 132 -> 131 + bracket curve.")
    ap.add_argument("--skip-brackets", action="store_true", help="Skip K=100,85,70 unrestricted bracket search.")
    args = ap.parse_args()

    print("=== STAGE 1: CLASSIC UNRESTRICTED HJ(4, 2) <= 132 (DSIR + WALL-LAW + 8T NUMBA) ===", flush=True)
    m132, p132 = run_wall_law_dsir(
        132, "dsir_wl_d20_a2.02_Kt78_ms24", alpha=2.02, delta=20.0, K_tup=78, K_R=125, max_s=24
    )
    if m132 <= 1e-6 or p132 is None:
        print("  -> Trying backup alpha=2.05 at n=132 ...", flush=True)
        m132b, p132b = run_wall_law_dsir(
            132, "dsir_wl_d20_a2.05_Kt78_ms24", alpha=2.05, delta=20.0, K_tup=78, K_R=125, max_s=24
        )
        if m132b > m132:
            m132, p132 = m132b, p132b

    if m132 <= 1e-6 or p132 is None:
        print(f"FATAL/REPLAN: n=132 failed to certify across both a=2.02 and a=2.05 (mgn={m132:+.7f})", flush=True)
        sys.exit(2)

    best_n, best_path = 132, p132
    print("\n=== TESTING CLASSIC UNRESTRICTED HJ(4, 2) <= 131 ===", flush=True)
    m131, p131 = run_wall_law_dsir(
        131, "dsir_wl_d20_a1.99_Kt78_ms24", alpha=1.99, delta=20.0, K_tup=78, K_R=124, max_s=24
    )
    if m131 > 1e-6 and p131 is not None:
        best_n, best_path = 131, p131

    print(f"\n*** CLASSIC UNRESTRICTED BEST CERTIFIED BOUND: HJ(4, 2) <= {best_n} ({best_path}) ***", flush=True)

    if not args.skip_brackets:
        print("\n=== STAGE 2: UNRESTRICTED BRACKET UPPER BOUND CURVE HJ^[K](4, 2) ===", flush=True)
        bracket_specs = [
            (100, [140, 142, 144], 2.05),
            (85, [150, 152, 154, 156], 2.05),
            (70, [168, 170, 172, 174, 176], 2.05),
        ]
        for K_cap, n_grid, alpha in bracket_specs:
            found_p = None
            for n_try in n_grid:
                kt = min(K_cap, int(0.58 * n_try))
                ms = min(24, K_cap // 3)
                m, p = run_wall_law_dsir(
                    n_try,
                    f"classic_bracket_K{K_cap}_a{alpha:.2f}",
                    alpha=alpha,
                    delta=20.0,
                    K_tup=kt,
                    K_R=K_cap,
                    max_s=ms,
                    n_cp_outer=2,
                    use_dsir=False,
                    n_rl=180,
                    n_tvmd=140,
                    is_bracket=True,
                )
                if m > 1e-6 and p is not None:
                    found_p = p
                    break
            print(f"  [BRACKET K={K_cap}] best={found_p}", flush=True)


if __name__ == "__main__":
    main()
