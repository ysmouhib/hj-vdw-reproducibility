"""
Exhaustive NumPy-vectorized K-bit active-constraint search for Subgroup m-Fold
Cyclic Zippers (Theorem 2.1) across ALL t-sets S = {0, 1, a, b} (not restricted
to centrally symmetric sets) for t=4, r in {2,3,4,5,6}, all divisors m | r (m >= 2),
plus t=5 fast active-constraint search.
"""
import time
import math
import numpy as np


def is_prime(n):
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def primitive_root(p):
    phi = p - 1
    factors = []
    n = phi
    d = 2
    while d * d <= n:
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        factors.append(n)
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in factors):
            return g
    return None


def get_chi(p, r):
    g = primitive_root(p)
    chi = np.full(p, -1, dtype=np.int32)
    val = 1
    for k in range(p - 1):
        chi[val] = k % r
        val = (val * g) % p
    return g, chi


def verify_certificate_exact(p, r, m, chi, S, eps):
    """Exact definition check of Condition (Z_{p,r}^{(m)}) for all y in F_p, q in Z_m."""
    step = r // m
    for y in range(p):
        for q in range(m):
            colors = set()
            for a, e in zip(S, eps):
                z = (y + a) % p
                if z != 0:
                    colors.add((int(chi[z]) + step * q * e) % r)
            if len(colors) < 2:
                return False
    return True


def exhaustive_t4_prime(p, r, m):
    """
    Exhaustively searches ALL 4-subsets S = {0, 1, a, b} subset F_p (2 <= a < b < p)
    and ALL slope tuples eps = (0, eps1, eps2, eps3) in {0} x Z_m^3 with gcd(eps, m) = 1.
    Uses the K-bit active-constraint reduction:
    Only pairs (y, q) where {0, 1} is monochromatic of some color c_i are active!
    For fixed eps1 in Z_m, {0, 1, a, b} with (0, eps1, eps2, eps3) is valid iff
    (B[eps2][a] & B[eps3][b]) == 0 across all K active bits.
    """
    g, chi = get_chi(p, r)
    step = r // m
    xs = np.arange(2, p, dtype=np.int32)
    num_x = len(xs)

    for eps1 in range(m):
        # Find all active pairs (y, q) where {0, 1} is monochromatic of color c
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

        # Z matrix of shape (num_x, K): (y_i + x) % p
        Z = (ay[None, :] + xs[:, None]) % p
        chi_Z = chi[Z]  # -1 where Z == 0

        # Build bitmasks B of shape (m, num_x, W) of uint64
        # Bit i is 1 iff x FAILS to break monochrome on active constraint i:
        # i.e. Z == 0 OR (chi_Z + step * aq * e) % r == ac
        B = np.zeros((m, num_x, W), dtype=np.uint64)
        for e in range(m):
            shifted = (chi_Z + step * aq[None, :] * e) % r
            fail = (Z == 0) | (shifted == ac[None, :])  # shape (num_x, K) bool
            # Pack bits into uint64 words
            for w in range(W):
                start = w * 64
                end = min(start + 64, K)
                chunk = fail[:, start:end].astype(np.uint64)
                shifts = np.arange(end - start, dtype=np.uint64)
                B[e, :, w] = np.bitwise_or.reduce(chunk << shifts[None, :], axis=1)

        # Now test all pairs (eps2, eps3) in Z_m^2 such that gcd(eps1, eps2, eps3, m) == 1
        for eps2 in range(m):
            for eps3 in range(m):
                g_all = math.gcd(eps1, math.gcd(eps2, math.gcd(eps3, m)))
                if g_all != 1:
                    continue
                # Vectorized word-0 filter
                w0_overlap = (B[eps2, :, 0][:, None] & B[eps3, :, 0][None, :]) == 0
                # Enforce a < b (or if eps2 == eps3, strictly upper triangle)
                if eps2 == eps3:
                    w0_overlap = np.triu(w0_overlap, k=1)
                else:
                    np.fill_diagonal(w0_overlap, False)

                if W > 1:
                    w0_overlap &= ((B[eps2, :, 1][:, None] & B[eps3, :, 1][None, :]) == 0)

                cand_i, cand_j = np.where(w0_overlap)
                if len(cand_i) == 0:
                    continue

                if W > 2:
                    rem = (B[eps2, cand_i, 2:] & B[eps3, cand_j, 2:]) == 0
                    ok = np.all(rem, axis=1)
                    if not np.any(ok):
                        continue
                    idx = np.where(ok)[0][0]
                    a = int(xs[cand_i[idx]])
                    b = int(xs[cand_j[idx]])
                else:
                    a = int(xs[cand_i[0]])
                    b = int(xs[cand_j[0]])

                S = (0, 1, a, b)
                eps = (0, eps1, eps2, eps3)
                assert verify_certificate_exact(p, r, m, chi, S, eps), "Verification failed!"
                return g, S, eps
    return None


def main():
    print("=== EXHAUSTIVE (ALL 4-SETS, NON-SYMMETRIC INCLUDED) m-FOLD ZIPPER SEARCH ===")
    # 1. (t=4, r=3, m=3): current best HJ(4,3) >= 164 (m=1, p=163).
    # For m=3 to beat 164, we need 3p+1 > 164 => p >= 61 (p = 1 mod 3).
    print("\n--- Testing (t=4, r=3, m=3) for primes p === 1 (mod 3) ---")
    t0 = time.time()
    best_4_3 = None
    for p in range(13, 120):
        if is_prime(p) and (p - 1) % 3 == 0:
            res = exhaustive_t4_prime(p, 3, 3)
            if res is not None:
                g, S, eps = res
                best_4_3 = (p, 3 * p + 1, g, S, eps)
                print(f"  [HIT] p={p} -> HJ(4,3) >= {3*p+1}: g={g}, S={S}, eps={eps} ({time.time()-t0:.2f}s)")
            else:
                print(f"  [UNSAT] p={p} (exhaustive over all 4-sets, {time.time()-t0:.2f}s)")
    print("Best (4,3,m=3):", best_4_3)

    # 2. (t=4, r=4, m=2 and m=4): current best HJ(4,4) >= 762 (m=1, p=761).
    print("\n--- Testing (t=4, r=4, m=4) for primes p === 1 (mod 4) ---")
    t0 = time.time()
    best_4_4_m4 = None
    for p in range(41, 260):
        if is_prime(p) and (p - 1) % 4 == 0:
            res = exhaustive_t4_prime(p, 4, 4)
            if res is not None:
                g, S, eps = res
                best_4_4_m4 = (p, 4 * p + 1, g, S, eps)
                print(f"  [HIT m=4] p={p} -> HJ(4,4) >= {4*p+1}: g={g}, S={S}, eps={eps} ({time.time()-t0:.2f}s)")
    print("Best (4,4,m=4):", best_4_4_m4)

    print("\n--- Testing (t=4, r=4, m=2) for primes p === 1 (mod 4) in [181, 450] ---")
    t0 = time.time()
    best_4_4_m2 = None
    for p in range(181, 450):
        if is_prime(p) and (p - 1) % 4 == 0:
            res = exhaustive_t4_prime(p, 4, 2)
            if res is not None:
                g, S, eps = res
                best_4_4_m2 = (p, 2 * p + 1, g, S, eps)
                print(f"  [HIT m=2] p={p} -> HJ(4,4) >= {2*p+1}: g={g}, S={S}, eps={eps} ({time.time()-t0:.2f}s)")
    print("Best (4,4,m=2):", best_4_4_m2)

    # 3. (t=4, r=5, m=5): we found p=311 (HJ(4,5) >= 1556) via central symmetry!
    # Check if any prime p > 311 with p === 1 (mod 5) has a NON-centrally-symmetric solution!
    print("\n--- Testing (t=4, r=5, m=5) for primes p === 1 (mod 5) in [311, 525] ---")
    t0 = time.time()
    best_4_5_m5 = None
    for p in range(311, 525):
        if is_prime(p) and (p - 1) % 5 == 0:
            res = exhaustive_t4_prime(p, 5, 5)
            if res is not None:
                g, S, eps = res
                best_4_5_m5 = (p, 5 * p + 1, g, S, eps)
                print(f"  [HIT m=5] p={p} -> HJ(4,5) >= {5*p+1}: g={g}, S={S}, eps={eps} ({time.time()-t0:.2f}s)")
            else:
                print(f"  [UNSAT m=5] p={p} ({time.time()-t0:.2f}s)")
    print("Best (4,5,m=5):", best_4_5_m5)


if __name__ == "__main__":
    main()
