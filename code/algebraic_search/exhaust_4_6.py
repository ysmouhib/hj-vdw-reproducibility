"""
Exhaustive (all 4-sets, non-centrally-symmetric included) search for (t=4, r=6)
across divisors m in {6, 3, 2} above the central-symmetry maxima:
  m=6: central max p=487 (2923) -> test p in [487, 850]
  m=3: central max p=1279 (3838) -> test p in [1279, 1650]
  m=2: central max p=1747 (3495) -> test p in [1747, 2150]
"""
import time
from exhaust_mfold_numpy import is_prime, exhaustive_t4_prime


def main():
    print("=== EXHAUSTIVE ALL-4-SETS SEARCH FOR (t=4, r=6) ===")

    print("\n--- Testing (t=4, r=6, m=6) for primes p === 1 (mod 6) in [487, 800] ---")
    t0 = time.time()
    best_m6 = None
    for p in range(487, 800):
        if is_prime(p) and (p - 1) % 6 == 0:
            res = exhaustive_t4_prime(p, 6, 6)
            if res is not None:
                g, S, eps = res
                best_m6 = (p, 6 * p + 1, g, S, eps)
                print(f"  [HIT m=6] p={p} -> HJ(4,6) >= {6*p+1}: g={g}, S={S}, eps={eps} ({time.time()-t0:.2f}s)", flush=True)
    print("Best (4,6,m=6):", best_m6)

    print("\n--- Testing (t=4, r=6, m=3) for primes p === 1 (mod 6) in [1279, 1600] ---")
    t0 = time.time()
    best_m3 = None
    for p in range(1279, 1600):
        if is_prime(p) and (p - 1) % 6 == 0:
            res = exhaustive_t4_prime(p, 6, 3)
            if res is not None:
                g, S, eps = res
                best_m3 = (p, 3 * p + 1, g, S, eps)
                print(f"  [HIT m=3] p={p} -> HJ(4,6) >= {3*p+1}: g={g}, S={S}, eps={eps} ({time.time()-t0:.2f}s)", flush=True)
            else:
                print(f"  [UNSAT m=3] p={p} ({time.time()-t0:.2f}s)", flush=True)
    print("Best (4,6,m=3):", best_m3)


if __name__ == "__main__":
    main()
