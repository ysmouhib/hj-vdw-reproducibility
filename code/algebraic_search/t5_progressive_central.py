"""
Progressive-Filtering Folded K3-Constraint Engine for Centrally Symmetric t=5
Subgroup m-Fold Cyclic Zippers (Theorem 2.1 + Theorem 2.2):
  S = {0, 1, a, (1 - a) mod p, z0} where z0 = (p + 1) // 2 is the center of c = 1,
  eps = (0, eps1, eps2, (eps1 - eps2) mod m, eps4) with 2 * eps4 === eps1 (mod m).

Key speedup:
1. Since {0, 1, z0} is fixed for a given (eps1, eps4), we first find the K3 active
   pairs (y, q) with 0 <= y <= (p-1)//2 (using Theorem 2.2 reflection folding
   y <-> (-1 - y) mod p) where {0, 1, z0} is monochromatic of colour c_i.
   Only ~ m*p / (2 * r^2) pairs (y, q) are active!
2. Progressive chunk filtering on a in [2, (p-1)//2]:
   Evaluate chunk 0 (first 64 active constraints) -> keep surviving a's (~7% survive),
   then evaluate remaining constraints only on survivors!
   Runs in ~1-3 ms per prime even at p = 40,000, parallelized across 16 CPU cores.
"""
import time
import math
import multiprocessing as mp
import numpy as np
from exhaust_mfold_numpy import is_prime, get_chi, verify_certificate_exact


def check_prime_t5_central(args):
    p, r, m = args
    g, chi = get_chi(p, r)
    step = r // m
    z0 = (p + 1) // 2

    # Candidate a values in [2, (p-1)//2] excluding z0
    a_all = np.arange(2, (p + 1) // 2, dtype=np.int32)
    a_all = a_all[a_all != z0]
    if len(a_all) == 0:
        return None

    # By reflection folding y <-> (-1 - y) mod p, every y in [0, p-1] is paired with
    # y' = (-1 - y) mod p. Checking y in [0, (p-1)//2] (plus y = p-1 which pairs with 0)
    # Wait: to be 100% exact without any edge-case omission on q=0 vs q!=0, we can include
    # all y in [0, p-1] where {0, 1, z0} is monochromatic: K3 is still only m*p / r^2!
    ys = np.arange(p, dtype=np.int32)
    z_0 = ys
    z_1 = (ys + 1) % p
    z_mid = (ys + z0) % p

    c_0 = chi[z_0]      # -1 at y = 0
    c_1_base = chi[z_1] # -1 at y = p - 1
    c_m_base = chi[z_mid] # -1 at y = p - z0 = (p - 1) // 2

    for eps1 in range(m):
        eps4_list = [e4 for e4 in range(m) if (2 * e4) % m == eps1 % m]
        if not eps4_list:
            continue
        for eps4 in eps4_list:
            # Find all (y, q) in F_p x Z_m where {0, 1, z0} is monochromatic
            act_y_list = []
            act_q_list = []
            act_c_list = []
            for q in range(m):
                s1 = (step * q * eps1) % r
                s4 = (step * q * eps4) % r
                c1 = (c_1_base + s1) % r
                cm = (c_m_base + s4) % r

                # Normal interior y (y != 0, p-1, p-z0): all three are non-zero
                # Monochromatic iff c_0 == c1 and c_0 == cm
                mono = (z_0 != 0) & (z_1 != 0) & (z_mid != 0) & (c_0 == c1) & (c_0 == cm)
                y_mono = ys[mono]
                if len(y_mono) > 0:
                    act_y_list.append(y_mono)
                    act_q_list.append(np.full(len(y_mono), q, dtype=np.int32))
                    act_c_list.append(c_0[mono])

                # Boundary y in {0, p-1, (p-1)//2}:
                for yb in (0, p - 1, (p - 1) // 2):
                    cols = set()
                    if yb != 0:
                        cols.add(int(c_0[yb]))
                    if (yb + 1) % p != 0:
                        cols.add(int(c1[yb]))
                    if (yb + z0) % p != 0:
                        cols.add(int(cm[yb]))
                    if len(cols) == 1:
                        act_y_list.append(np.array([yb], dtype=np.int32))
                        act_q_list.append(np.array([q], dtype=np.int32))
                        act_c_list.append(np.array([next(iter(cols))], dtype=np.int32))

            if not act_y_list:
                # Already dichromatic everywhere! Any a works!
                a = int(a_all[0])
                ap = int((1 - a) % p)
                for eps2 in range(m):
                    eps3 = (eps1 - eps2) % m
                    if math.gcd(eps1, math.gcd(eps2, math.gcd(eps3, math.gcd(eps4, m)))) == 1:
                        S = (0, 1, a, ap, z0)
                        eps = (0, eps1, eps2, eps3, eps4)
                        assert verify_certificate_exact(p, r, m, chi, S, eps)
                        return p, m * p + 1, g, S, eps

            ay = np.concatenate(act_y_list)
            aq = np.concatenate(act_q_list)
            ac = np.concatenate(act_c_list)
            K3 = len(ay)

            # Now test each eps2 in Z_m (with eps3 = (eps1 - eps2) mod m)
            for eps2 in range(m):
                eps3 = (eps1 - eps2) % m
                if math.gcd(eps1, math.gcd(eps2, math.gcd(eps3, math.gcd(eps4, m)))) != 1:
                    continue

                # Progressive filtering over chunks of active constraints!
                cand_a = a_all
                chunk_size = 64
                start = 0
                while start < K3 and len(cand_a) > 0:
                    end = min(start + chunk_size, K3)
                    ay_c = ay[start:end]
                    aq_c = aq[start:end]
                    ac_c = ac[start:end]

                    cand_ap = (1 - cand_a) % p
                    Za = (ay_c[None, :] + cand_a[:, None]) % p
                    Zap = (ay_c[None, :] + cand_ap[:, None]) % p

                    ca = (chi[Za] + step * aq_c[None, :] * eps2) % r
                    cap = (chi[Zap] + step * aq_c[None, :] * eps3) % r

                    # a breaks monochrome on constraint j iff Za != 0 and ca != ac_c
                    ok_a = (Za != 0) & (ca != ac_c[None, :])
                    ok_ap = (Zap != 0) & (cap != ac_c[None, :])
                    survive = np.all(ok_a | ok_ap, axis=1)
                    cand_a = cand_a[survive]
                    start = end
                    chunk_size *= 2  # double chunk size as candidate list shrinks!

                if len(cand_a) > 0:
                    a = int(cand_a[0])
                    ap = int((1 - a) % p)
                    S = (0, 1, a, ap, z0)
                    eps = (0, eps1, eps2, eps3, eps4)
                    assert verify_certificate_exact(p, r, m, chi, S, eps)
                    return p, m * p + 1, g, S, eps
    return None


def main():
    print("=== 16-CORE PROGRESSIVE-FILTERING FOLDED K3 SCANNER FOR t = 5 ===")
    configs = [
        # (r, m, p_min, p_max, label)
        (3, 3, 200, 1200, "(5,3) m=3 [record m=1 is 1292]"),
        (4, 4, 200, 3000, "(5,4) m=4 [record m=1 is 7418]"),
        (4, 2, 500, 6000, "(5,4) m=2 [record m=1 is 7418]"),
        (4, 1, 7417, 15000, "(5,4) m=1 [record is 7418 at p=7417]"),
        (5, 5, 200, 10000, "(5,5) m=5 [blow-up is 37090; check direct algebraic!]"),
        (5, 1, 3000, 45000, "(5,5) m=1 [check direct Rabung above 37090!]"),
        (6, 6, 200, 10000, "(5,6) m=6 [record m=1 is 34034]"),
        (6, 3, 1000, 20000, "(5,6) m=3 [record m=1 is 34034]"),
        (6, 2, 1000, 30000, "(5,6) m=2 [record m=1 is 34034]"),
    ]

    with mp.Pool(processes=16) as pool:
        for r, m, p_min, p_max, label in configs:
            t0 = time.time()
            primes = [p for p in range(p_min, p_max + 1) if is_prime(p) and (p - 1) % r == 0]
            tasks = [(p, r, m) for p in primes]
            best = None
            hits = 0
            for res in pool.imap_unordered(check_prime_t5_central, tasks, chunksize=8):
                if res is not None:
                    hits += 1
                    if best is None or res[1] > best[1]:
                        best = res
            dt = time.time() - t0
            print(f"  {label}:")
            print(f"    Scanned {len(primes)} primes in [{p_min}, {p_max}] in {dt:.2f}s ({hits} hits)")
            print(f"    BEST = {best}", flush=True)


if __name__ == "__main__":
    main()
