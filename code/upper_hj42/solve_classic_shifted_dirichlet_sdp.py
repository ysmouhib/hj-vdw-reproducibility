#!/usr/bin/env python3
"""
solve_classic_shifted_dirichlet_sdp.py --
  Shifted-Dirichlet Gauge Target + Spacious Bridge-Pooling Cutting-Plane LP +
  Exact Per-Slice Diagonal SDP + Nonparametric S_4-Orbit RL/TVMD Solver
  for Unrestricted Classic HJ(4, 2) <= 138 (and HJ^[120](4, 2) <= 138).

Mathematical motivation for the shifted-Dirichlet gauge target
  f(u_0, u_1, u_2, u_3) = prod_{j=0}^3 ((u_j + delta) / (n / 4))^alpha  (delta > 0):
  An unshifted boundary weight f(u) = (u + 0.5)^alpha vanishes sharply on boundary
  faces u_j = 0, which induces boundary degeneracy in the embedded laws P_k near small
  coordinates and inflates E_TV. Shifting by delta = 20 (with alpha = 2.20 at n = 138)
  lifts boundary support cleanly while preserving multiplicative factorization across the
  4 coordinates and log-concavity, allowing a 1,418-tuple active bridge pool (max_s = 24,
  K_R = 120) to beat the 44/90 threshold with positive exact rational margin (+1.148e-4).

Author: Younes Mouhib (Independent Researcher, ysmouhib@gmail.com)
Reproduces `certificates/hj42_upper/CERT_HJ42_CLASSIC_SDP_n138.json` (+ `_g.npz`),
independently audited with zero floats by `code/independent_audit_hj42_zero_float.py`.
"""
from __future__ import annotations

import argparse
import math
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from solve_classic_dirichlet_sdp import (
    build_tuples_and_tv_est,
    certify_lhs_exact_sdp_product,
    make_f_profile,
    save_product_sdp_cert,
    solve_nonparam_clean,
    solve_poolcap_cp_safe,
    solve_poolcap_fourier_lp_safe,
)


def compute_exact_sig_proxy(n: int, f_prof: np.ndarray) -> float:
    """Exact 1D marginal standard deviation under prod_{j=0}^3 f(u_j) on T_n^(4)."""
    s2 = np.convolve(f_prof, f_prof)[: n + 1]
    s3 = np.convolve(s2, f_prof)[: n + 1]
    marg = f_prof * s3[::-1]
    marg /= float(np.sum(marg))
    u = np.arange(n + 1, dtype=np.float64)
    mean_u = float(np.dot(marg, u))
    var_u = float(np.dot(marg, (u - mean_u) ** 2))
    return math.sqrt(max(1.0, var_u))


def run_shifted_dirichlet_sdp(
    n: int,
    out_dir: Path,
    label: str = "x2_d20_a2.20",
    alpha: float = 2.20,
    delta: float = 20.0,
    k_tup: int | None = None,
    k_r: int | None = None,
    max_single: int = 24,
    c_damp: float = 0.09,
    tv_scale: float = 0.075,
    wall_wt: float = 0.048,
    large_cap: float = 0.00072,
    large_thresh: int = 4,
    top_k_global: int = 4400,
    per_sum_keep: int = 45,
    max_sum_t: float = 1.16,
    cp_rounds: int = 10,
    n_rl: int = 135,
    n_tvmd: int = 145,
) -> float:
    """Solve and certify unrestricted HJ(4, 2) <= n using the shifted-Dirichlet gauge."""
    t0 = time.perf_counter()
    f_prof = make_f_profile(n, "dirichlet", (alpha, delta))
    sig_proxy = compute_exact_sig_proxy(n, f_prof)
    k_tup = k_tup if k_tup is not None else min(84, max(76, int(0.57 * n)))
    k_r = k_r if k_r is not None else min(n - 15, max(118, int(0.87 * n)))

    tuples, tv_est, P_sp, S2 = build_tuples_and_tv_est(
        n,
        f_prof,
        sig_proxy,
        K_tup=k_tup,
        K_R=k_r,
        max_single=max_single,
        tv_scale=tv_scale,
        wall_wt=wall_wt,
    )
    act0, t0_vec = solve_poolcap_fourier_lp_safe(
        n,
        f_prof,
        sig_proxy,
        tuples,
        tv_est,
        P_sp,
        S2,
        K_R=k_r,
        c_damp=c_damp,
        large_cap=large_cap,
        large_thresh=large_thresh,
    )
    if act0 is None:
        return -1.0

    lhs0, _, _, dv0, _ = certify_lhs_exact_sdp_product(
        n, f_prof, t0_vec, stride=3, key_iters=75, neighbor_iters=20
    )
    best = (lhs0, act0, t0_vec, dv0)
    act_c, dv_c = act0, dv0
    for _ in (1, 2):
        act_r, t_r = solve_poolcap_cp_safe(
            n,
            f_prof,
            tuples,
            tv_est,
            P_sp,
            S2,
            dv_c,
            act_c,
            K_R=k_r,
            large_cap=large_cap,
            large_thresh=large_thresh,
            top_k_global=top_k_global,
            per_sum_keep=per_sum_keep,
            max_sum_t=max_sum_t,
            cp_rounds=cp_rounds,
        )
        if act_r is None:
            break
        lhs_r, _, _, dv_r, _ = certify_lhs_exact_sdp_product(
            n, f_prof, t_r, stride=3, key_iters=85, neighbor_iters=25
        )
        if lhs_r > best[0]:
            best = (lhs_r, act_r, t_r, dv_r)
        act_c, dv_c = act_r, dv_r

    lhs, act, t_vec, _ = best
    print(f"  [SDP done @ n={n}, act={len(act)}] LHS={lhs:.7f} [{time.perf_counter()-t0:.1f}s] -> running C99/RL+TVMD...", flush=True)
    _, tv_c11, gs_c11 = solve_nonparam_clean(n, f_prof, act, n_rl=n_rl, n_tvmd=n_tvmd)
    rhs = 44.0 / 90.0 + tv_c11 / 6.0
    mgn = lhs - rhs
    print(
        f"[{label} @ n={n}, Kt={k_tup}, KR={k_r}, ms={max_single}, act={len(act)}] "
        f"LHS={lhs:.7f} | RHS={rhs:.7f} (TV/6={tv_c11/6:.6f}) | MGN={mgn:+.7f} [{time.perf_counter()-t0:.1f}s]",
        flush=True,
    )
    if -0.00020 < mgn <= 1e-6 and (n_rl < 180 or n_tvmd < 190):
        _, tv_c11, gs_c11 = solve_nonparam_clean(n, f_prof, act, n_rl=185, n_tvmd=195)
        rhs = 44.0 / 90.0 + tv_c11 / 6.0
        mgn = lhs - rhs
        print(f"[DEEP {label} @ n={n}] LHS={lhs:.7f} | RHS={rhs:.7f} | MGN={mgn:+.7f}", flush=True)

    if mgn > 1e-6:
        lhs_a, _, eps_a, dv_a, _ = certify_lhs_exact_sdp_product(
            n, f_prof, t_vec, stride=2, key_iters=115, neighbor_iters=35, full_cholesky_audit=True
        )
        if lhs_a - rhs > 1e-6:
            p = save_product_sdp_cert(
                out_dir, n, label, f_prof, len(t_vec), act, t_vec, dv_a, gs_c11, lhs_a, rhs, tv_c11, eps_a
            )
            print(f"Saved certified classic HJ(4, 2) <= {n} to {p} (MGN={lhs_a - rhs:+.8f}, Gersh={eps_a:.2e})")
            return lhs_a - rhs
    return mgn


def main() -> None:
    ap = argparse.ArgumentParser(
        description="Shifted-Dirichlet gauge + spacious bridge-pooling SDP solver for HJ(4, 2) <= 138."
    )
    ap.add_argument("--n", type=int, default=138, help="Target dimension n to certify (default: 138).")
    ap.add_argument("--alpha", type=float, default=2.20, help="Dirichlet exponent alpha (default: 2.20).")
    ap.add_argument("--delta", type=float, default=20.0, help="Boundary shift delta > 0 (default: 20.0).")
    ap.add_argument("--k-tup", type=int, default=None, help="Tuple sum cap K_tup (default: 78 at n=138).")
    ap.add_argument("--k-r", type=int, default=None, help="Spectral range K_R (default: 120 at n=138).")
    ap.add_argument("--max-single", type=int, default=24, help="Max coordinate in 4-tuples (default: 24).")
    ap.add_argument("--large-cap", type=float, default=0.00072, help="Per-tuple mass cap for large tuples (default: 0.00072).")
    ap.add_argument("--max-sum-t", type=float, default=1.16, help="CP LP sum(t) bound (default: 1.16).")
    ap.add_argument("--cp-rounds", type=int, default=10, help="Cutting-plane LP rounds (default: 10).")
    ap.add_argument("--n-rl", type=int, default=135, help="Richardson-Lucy iterations (default: 135).")
    ap.add_argument("--n-tvmd", type=int, default=145, help="TVMD iterations (default: 145).")
    ap.add_argument("--out-dir", type=Path, default=Path("out_classic_shifted_sdp"), help="Output directory.")
    args = ap.parse_args()
    label = f"x2_d{args.delta:.0f}_a{args.alpha:.2f}"
    run_shifted_dirichlet_sdp(
        args.n,
        args.out_dir,
        label=label,
        alpha=args.alpha,
        delta=args.delta,
        k_tup=args.k_tup,
        k_r=args.k_r,
        max_single=args.max_single,
        large_cap=args.large_cap,
        max_sum_t=args.max_sum_t,
        cp_rounds=args.cp_rounds,
        n_rl=args.n_rl,
        n_tvmd=args.n_tvmd,
    )


if __name__ == "__main__":
    main()
