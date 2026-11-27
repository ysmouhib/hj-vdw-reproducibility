"""
Fast NumPy K-bit Active-Constraint Scanner for t = 5:
1. Exhaustive search over ALL 5-sets {0, 1, a, b, c} for (t=5, r=2, m=2) on primes p >= 43.
2. The 4-Symmetric-Core + Free-Breaker Method for t = 5:
   S = {0, 1, a, (1 - a) mod p, b} with centrally symmetric 4-core {0, 1, a, 1-a}
   and asymmetric 5th breaker b in F_p, evaluated in O(p^2) bitwise operations via NumPy!
"""
import time
import math
import numpy as np
from exhaust_mfold_numpy import is_prime, get_chi, verify_certificate_exact


def build_bitmasks_for_eps1(p, r, m, chi, eps1):
    step = r // m
    xs = np.arange(2, p, dtype=np.int32)
    num_x = len(xs)

    active_y = []
    active_q = []
    active_c = []
    for y in range(p):
        z0 = y
        z1 = (y + 1) % p
        for q in range(m):
            if z0 == 0:
                c0 = (int(chi[z1]) + step * q * eps1) % r
                active_y.append(y)
                active_q.append(q)
                active_c.append(c0)
            elif z1 == 0:
                c0 = int(chi[z0])
                active_y.append(y)
                active_q.append(q)
                active_c.append(c0)
            else:
                c0 = int(chi[z0])
                c1 = (int(chi[z1]) + step * q * eps1) % r
                if c0 == c1:
                    active_y.append(y)
                    active_q.append(q)
                    active_c.append(c0)

    K = len(active_y)
    W = (K + 63) // 64
    ay = np.array(active_y, dtype=np.int32)
    aq = np.array(active_q, dtype=np.int32)
    ac = np.array(active_c, dtype=np.int32)

    Z = (ay[None, :] + xs[:, None]) % p
    chi_Z = chi[Z]

    B = np.zeros((m, num_x, W), dtype=np.uint64)
    for e in range(m):
        shifted = (chi_Z + step * aq[None, :] * e) % r
        fail = (Z == 0) | (shifted == ac[None, :])
        for w in range(W):
            start = w * 64
            end = min(start + 64, K)
            chunk = fail[:, start:end].astype(np.uint64)
            shifts = np.arange(end - start, dtype=np.uint64)
            B[e, :, w] = np.bitwise_or.reduce(chunk << shifts[None, :], axis=1)
    return xs, K, W, B


def search_t5_sym4core(p, r, m):
    """
    Searches 5-sets S = {0, 1, a, (1-a) mod p, b} with centrally symmetric 4-core
    {0, 1, a, 1-a} (2 <= a <= (p-1)//2) and free 5th element b in {2, ..., p-1}.
    Core slopes: (0, eps1, eps2, (eps1 - eps2) mod m), plus 5th slope eps4 in Z_m.
    """
    g, chi = get_chi(p, r)
    for eps1 in range(m):
        xs, K, W, B = build_bitmasks_for_eps1(p, r, m, chi, eps1)
        # Build 4-core bitmasks for each a in [2, (p-1)//2]:
        # index of a in xs is a - 2; index of (1 - a) % p in xs is ((1 - a) % p) - 2
        a_vals = np.arange(2, (p + 1) // 2, dtype=np.int32)
        if len(a_vals) == 0:
            continue
        a_Prime_vals = (1 - a_vals) % p
        valid_mask = a_vals < a_Prime_vals
        a_vals = a_vals[valid_mask]
        a_Prime_vals = a_Prime_vals[valid_mask]
        idx_a = a_vals - 2
        idx_ap = a_Prime_vals - 2

        for eps2 in range(m):
            eps3 = (eps1 - eps2) % m
            # Bitmask of active constraints where the 4-core {0, 1, a, 1-a} FAILS:
            # shape (len(a_vals), W)
            core_fail = B[eps2, idx_a, :] & B[eps3, idx_ap, :]

            for eps4 in range(m):
                if math.gcd(eps1, math.gcd(eps2, math.gcd(eps3, math.gcd(eps4, m)))) != 1:
                    continue
                # We need some a_idx and some b_idx in xs such that:
                # core_fail[a_idx, w] & B[eps4, b_idx, w] == 0 for all w in range(W)
                w0_ok = (core_fail[:, 0][:, None] & B[eps4, :, 0][None, :]) == 0
                if W > 1:
                    w0_ok &= ((core_fail[:, 1][:, None] & B[eps4, :, 1][None, :]) == 0)
                cand_a_i, cand_b_i = np.where(w0_ok)
                if len(cand_a_i) == 0:
                    continue
                if W > 2:
                    rem = (core_fail[cand_a_i, 2:] & B[eps4, cand_b_i, 2:]) == 0
                    ok = np.all(rem, axis=1)
                    if not np.any(ok):
                        continue
                    valid_indices = np.where(ok)[0]
                else:
                    valid_indices = np.arange(len(cand_a_i))

                for idx in valid_indices:
                    a = int(a_vals[cand_a_i[idx]])
                    ap = int(a_Prime_vals[cand_a_i[idx]])
                    b = int(xs[cand_b_i[idx]])
                    if b == a or b == ap:
                        continue
                    S = (0, 1, a, ap, b)
                    eps = (0, eps1, eps2, eps3, eps4)
                    assert verify_certificate_exact(p, r, m, chi, S, eps)
                    return g, S, eps
    return None


def search_t5_exhaustive(p, r, m):
    """
    Exhaustive search over ALL 5-subsets S = {0, 1, a, b, c} subset F_p (2 <= a < b < c < p)
    for (t=5, r=2, m=2).
    """
    g, chi = get_chi(p, r)
    for eps1 in range(m):
        xs, K, W, B = build_bitmasks_for_eps1(p, r, m, chi, eps1)
        num_x = len(xs)
        for eps2 in range(m):
            for eps3 in range(eps2, m):
                for eps4 in range(eps3, m):
                    if math.gcd(eps1, math.gcd(eps2, math.gcd(eps3, math.gcd(eps4, m)))) != 1:
                        continue
                    for i in range(num_x):
                        b_i = B[eps2, i, :]
                        j_start = i + 1 if eps2 == eps3 else 0
                        # Vectorized pair (j, k) with i fixed:
                        # First compute pair_fail[j, :] = b_i & B[eps3, j, :]
                        pair_fail = b_i[None, :] & B[eps3, j_start:, :]
                        w0_ok = (pair_fail[:, 0][:, None] & B[eps4, :, 0][None, :]) == 0
                        if W > 1:
                            w0_ok &= ((pair_fail[:, 1][:, None] & B[eps4, :, 1][None, :]) == 0)
                        cand_j, cand_k = np.where(w0_ok)
                        if len(cand_j) == 0:
                            continue
                        if W > 2:
                            rem = (pair_fail[cand_j, 2:] & B[eps4, cand_k, 2:]) == 0
                            ok = np.all(rem, axis=1)
                            if not np.any(ok):
                                continue
                            valid_indices = np.where(ok)[0]
                        else:
                            valid_indices = np.arange(len(cand_j))
                        for idx in valid_indices:
                            a = int(xs[i])
                            b = int(xs[j_start + cand_j[idx]])
                            c = int(xs[cand_k[idx]])
                            if len({0, 1, a, b, c}) < 5:
                                continue
                            S = (0, 1, a, b, c)
                            eps = (0, eps1, eps2, eps3, eps4)
                            assert verify_certificate_exact(p, r, m, chi, S, eps)
                            return g, S, eps
    return None


def main():
    print("=== t=5 SYMMETRIC-4-CORE + BREAKER & EXHAUSTIVE m-FOLD ZIPPER SEARCH ===")

    # 1. (t=5, r=2, m=2): current best HJ(5,2) >= 84 (m=1, p=83).
    # Test primes p >= 37 with m=2: 2p+1 >= 87 for p >= 43!
    print("\n--- Testing (t=5, r=2, m=2) via 4-sym-core + breaker AND exhaustive for p in [37, 83] ---")
    t0 = time.time()
    best_5_2_m2 = None
    for p in range(37, 84):
        if is_prime(p):
            res = search_t5_sym4core(p, 2, 2)
            mode = "sym4core"
            if res is None and p <= 61:
                res = search_t5_exhaustive(p, 2, 2)
                mode = "exhaustive"
            if res is not None:
                g, S, eps = res
                best_5_2_m2 = (p, 2 * p + 1, g, S, eps)
                print(f"  [HIT m=2 ({mode})] p={p} -> HJ(5,2) >= {2*p+1}: g={g}, S={S}, eps={eps} ({time.time()-t0:.2f}s)", flush=True)
            else:
                print(f"  [UNSAT m=2 ({mode})] p={p} ({time.time()-t0:.2f}s)", flush=True)
    print("Best (5,2,m=2):", best_5_2_m2)

    # 2. (t=5, r=3, m=3): current best HJ(5,3) >= 1292 (m=1, p=1291).
    # Test primes p === 1 (mod 3) via 4-sym-core + breaker for p in [400, 900]:
    print("\n--- Testing (t=5, r=3, m=3) via 4-sym-core + breaker for p === 1 (mod 3) in [200, 800] ---")
    t0 = time.time()
    best_5_3_m3 = None
    for p in range(211, 800):
        if is_prime(p) and (p - 1) % 3 == 0:
            res = search_t5_sym4core(p, 3, 3)
            if res is not None:
                g, S, eps = res
                best_5_3_m3 = (p, 3 * p + 1, g, S, eps)
                print(f"  [HIT m=3] p={p} -> HJ(5,3) >= {3*p+1}: g={g}, S={S}, eps={eps} ({time.time()-t0:.2f}s)", flush=True)
    print("Best (5,3,m=3):", best_5_3_m3)

    # 3. (t=5, r=5, m=1 and m=5) via 4-sym-core + breaker:
    # Even if Decoupled Blow-up gives HJ(5,5) >= 37090, what is the best DIRECT algebraic certificate for (5,5)?
    print("\n--- Testing (t=5, r=5, m=1) via 4-sym-core + breaker for primes p === 1 (mod 5) in [3000, 20000] ---")
    t0 = time.time()
    best_5_5_m1 = None
    primes_5 = [p for p in range(3001, 20000) if is_prime(p) and (p - 1) % 5 == 0]
    for p in reversed(primes_5):
        res = search_t5_sym4core(p, 5, 1)
        if res is not None:
            g, S, eps = res
            best_5_5_m1 = (p, p + 1, g, S, eps)
            print(f"  [DIRECT ALGEBRAIC HIT (5,5,m=1)] p={p} -> HJ(5,5) >= {p+1}: g={g}, S={S} ({time.time()-t0:.2f}s)", flush=True)
            break
    print("Best direct algebraic (5,5,m=1):", best_5_5_m1)


if __name__ == "__main__":
    main()
