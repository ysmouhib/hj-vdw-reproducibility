#!/usr/bin/env python3
"""Independent check of a simplex-reweighted Lavrov certificate for HJ(4,2) <= n.

Written from the mathematics, without reusing code from the repository auditor.

Inequality to verify (no line-free 2-colouring of [4]^n exists if it holds):
    1/2 - LOSS - (sum t - 1)/2  >  44/90 + E_TV/6,
where
  p_k   = sum_a c_a #{S != 0 : a_S = k} / 15                (step distribution of the tuples)
  t_k  >= p_k                                               (kernel weights of the certificate)
  h_M   = discrete Gaussian on T_M (width sig, centre M/4), the target
  mu_k  = (1/p_k) sum_{a,S: a_S=k} (c_a/15) avg_pi g_a(u - b_{a,S,pi})  (pooled embedded law)
  E_TV  = sum_k sum_u max(0, p_k h_{n-k}(u) - p_k mu_k(u))
  LOSS  = sum_m max(0, ...) slice losses: for each m the quadratic form on {+-1}^{m+1} with
          W_{i,i+k} = t_k * sum_{u2+u3=n-m} h_{n-k}(i, m-k-i, u2, u3),
          bounded below by  sum_{i<j} W_ij (1+x_i x_j)/2 >= half(W) - tr(D)/4  whenever D + W is PSD
          (D diagonal), and by 0.
PSD certificates: Cholesky of D + W in float64, residual computed in long double and added to D.
"""
import itertools, json, math, sys, time
from pathlib import Path
import numpy as np

def orbits(M):
    """Sorted 4-tuples u0<=u1<=u2<=u3 with sum M, in lexicographic order, with multiplicities."""
    parts = []
    for u0 in range(M // 4 + 1):
        for u1 in range(u0, (M - u0) // 3 + 1):
            hi = (M - u0 - u1) // 2
            if hi < u1: continue
            u2 = np.arange(u1, hi + 1, dtype=np.int32)
            blk = np.empty((len(u2), 4), dtype=np.int32)
            blk[:, 0] = u0; blk[:, 1] = u1; blk[:, 2] = u2; blk[:, 3] = M - u0 - u1 - u2
            parts.append(blk)
    O = np.concatenate(parts)
    pattern = (O[:, 0] == O[:, 1]).astype(int) + 2 * (O[:, 1] == O[:, 2]) + 4 * (O[:, 2] == O[:, 3])
    # number of distinct rearrangements for the equality pattern (e01, e12, e23)
    table = np.array([24, 12, 12, 4, 12, 6, 4, 1], dtype=np.float64)
    mult = table[pattern]
    assert int(mult.sum()) == math.comb(M + 3, 3)
    return O, mult

class Orb:
    def __init__(self, M):
        self.M = M
        self.O, self.mult = orbits(M)
        self.lut = -np.ones((M // 4 + 1, M // 3 + 1, M // 2 + 1), dtype=np.int32)
        self.lut[self.O[:, 0], self.O[:, 1], self.O[:, 2]] = np.arange(len(self.O))
    def index(self, Y):
        """Y: (N,4) nonnegative with row sums M (unsorted). Returns orbit indices."""
        Ys = np.sort(Y, axis=1)
        idx = self.lut[Ys[:, 0], Ys[:, 1], Ys[:, 2]]
        assert np.all(idx >= 0)
        return idx

def gaussian_on(orb, sig):
    M = orb.M
    q = np.sum((orb.O - M / 4.0) ** 2, axis=1)
    v = np.exp(-q / (2 * sig * sig))
    return v / np.dot(orb.mult, v)


def sdp_diagonal(W, deg, rank=8, iters=400, tol=1e-10, seed=1):
    """Near-optimal diagonal D with D + W PSD (dual of the max-cut SDP), by the mixing method."""
    N = W.shape[0]; rng = np.random.default_rng(seed)
    V = rng.standard_normal((N, rank)); V /= np.linalg.norm(V, axis=1, keepdims=True)
    prev = None
    for it in range(iters):
        for i in range(N):
            g = W[i] @ V; ng = np.linalg.norm(g)
            if ng > 0: V[i] = -g / ng
        val = float(np.sum(W * (V @ V.T)))
        if prev is not None and abs(val - prev) <= tol * abs(prev): break
        prev = val
    return np.linalg.norm(W @ V, axis=1)

def _chol_ok(A):
    try:
        np.linalg.cholesky(A); return True
    except np.linalg.LinAlgError:
        return False

def certify_psd(W, dtil, deg):
    """Smallest repair of the diagonal dtil (two one-parameter families) making W + diag PSD."""
    best = None
    for fam in ('scale', 'deg'):
        f = (lambda x: dtil * (1 + x)) if fam == 'scale' else (lambda x: dtil + x * deg)
        lo, hi = 0.0, 1e-6
        while not _chol_ok(W + np.diag(f(hi))):
            hi *= 2
            if hi > 1e6: break
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if _chol_ok(W + np.diag(f(mid))): hi = mid
            else: lo = mid
        d = f(hi)
        if best is None or d.sum() < best.sum(): best = d
    return np.linalg.cholesky(W + np.diag(best)), best

def main(path, npz_override=None):
    t0 = time.time()
    C = json.load(open(path))
    n, sig, KR = int(C['n']), float(C['sig']), int(C['K_R'])
    act = [(tuple(int(x) for x in e[0]), float(e[1])) for e in C['active']]
    t = np.array(C['t_vec'], dtype=np.float64)
    method = C['method']
    print("certificate", path, "method", method, "n", n, "sig", sig, "K_R", KR, "tuples", len(act))
    # ---- weights
    assert all(len(a) == 4 and min(a) >= 1 and sum(a) <= n for a, _ in act)
    assert all(c > 0 for _, c in act)
    csum = math.fsum(c for _, c in act)
    assert abs(csum - 1) < 1e-12, csum
    masks = [S for k in range(1, 5) for S in itertools.combinations(range(4), k)]
    p = np.zeros(KR + 1)
    for a, c in act:
        for S in masks:
            k = sum(a[r] for r in S)
            assert k <= KR
            p[k] += c / 15.0
    dom = t - p[1:]
    assert dom.min() >= -1e-15, dom.min()
    R = float(t.sum() - 1.0)
    print("sum c = %.15f; min(t - p) = %.3e; R = sum t - 1 = %.10f" % (csum, dom.min(), R))
    # ---- backgrounds
    orbcache = {}
    def ORB(M):
        if M not in orbcache: orbcache[M] = Orb(M)
        return orbcache[M]
    G = []
    if method == 'simplex_gaussian_exact_tv':
        for a, c in act: G.append(gaussian_on(ORB(n - sum(a)), sig))
    elif method == 'simplex_gaussian_nonparam_exact_tv':
        npz = np.load(npz_override or (Path(path).parent / C['g_npz']), allow_pickle=False)
        for i, (a, c) in enumerate(act):
            g = np.asarray(npz['g_%d' % i], dtype=np.float64)
            o = ORB(n - sum(a))
            assert g.shape == (len(o.O),) and np.all(np.isfinite(g)) and g.min() >= 0
            G.append(g / np.dot(o.mult, g))
    else:
        raise SystemExit("method not handled: " + method)
    # ---- pooled embedded laws  P_k(u) = p_k mu_k(u), processed one k at a time
    jobs = {}
    for ti, (a, c) in enumerate(act):
        for S in masks:
            k = sum(a[r] for r in S)
            base = [a[r] for r in range(4) if r not in S] + [0] * len(S)
            for pi in itertools.permutations(range(4)):
                b = tuple(base[pi[j]] for j in range(4))
                jobs.setdefault(k, {}).setdefault(b, {})
                jobs[k][b][ti] = jobs[k][b].get(ti, 0.0) + (c / 15.0) / 24.0
    E = 0.0; worst_mass = 0.0
    for k in sorted(jobs):
        M = n - k
        o = Orb(M)
        acc = np.zeros(len(o.O))
        for b, per in jobs[k].items():
            Y = o.O - np.array(b, dtype=np.int32)
            ok = np.all(Y >= 0, axis=1)
            Mb = M - sum(b)
            ix = ORB(Mb).index(Y[ok])
            for ti, w in per.items():
                assert n - sum(act[ti][0]) == Mb
                acc[ok] += w * G[ti][ix]
        h = gaussian_on(o, sig)
        worst_mass = max(worst_mass, abs(np.dot(o.mult, acc) - p[k]))
        d = p[k] * h - acc
        E += float(np.dot(o.mult[d > 0], d[d > 0]))
        del o, acc
    print("E_TV = %.15f  (E_TV/6 = %.15f), worst |mass(P_k) - p_k| = %.2e  [%.0fs]" % (E, E / 6, worst_mass, time.time() - t0))
    rhs = 44.0 / 90.0 + E / 6.0
    # ---- slice matrices by direct summation of h over (u2,u3), checked against the factorised form
    Z = {}
    for k in range(1, KR + 1):
        if t[k - 1] > 0:
            O_, mult_ = orbits(n - k)
            q = np.sum((O_ - (n - k) / 4.0) ** 2, axis=1)
            Z[n - k] = float(np.dot(mult_, np.exp(-q / (2 * sig * sig))))
    ks = [k for k in range(1, KR + 1) if t[k - 1] > 0]
    loss = 0.0; half_total = 0.0; used = 0; pad_total = 0.0
    for m in range(1, n + 1):
        N = m + 1
        W = np.zeros((N, N))
        u2 = np.arange(n - m + 1, dtype=np.float64); u3 = (n - m) - u2
        for k in ks:
            if k > m: continue
            M = n - k; c4 = M / 4.0
            i = np.arange(m - k + 1, dtype=np.float64); j = (m - k) - i
            # sum over u2 of exp(-[(i-c)^2+(j-c)^2+(u2-c)^2+(u3-c)^2]/(2 sig^2)) / Z_M
            A = np.exp(-((i - c4) ** 2 + (j - c4) ** 2) / (2 * sig * sig))
            Bsum = float(np.sum(np.exp(-((u2 - c4) ** 2 + (u3 - c4) ** 2) / (2 * sig * sig))))
            w = t[k - 1] * A * Bsum / Z[M]
            ii = np.arange(m - k + 1)
            W[ii, ii + k] = w; W[ii + k, ii] = w
        half = 0.5 * W.sum() / 2.0          # sum_{i<j} W_ij / 2
        half_total += half
        if half < 1e-300: continue
        deg = W.sum(axis=1)
        nzr = deg > 0
        if not np.all(nzr):     # drop isolated chain positions (rows of zeros) - they do not affect x^T W x
            keep = np.nonzero(nzr)[0]; W = W[np.ix_(keep, keep)]; deg = deg[keep]; N = len(keep)
        dvec = sdp_diagonal(W, deg)
        L, dfin = certify_psd(W, dvec, deg)
        A_ = W + np.diag(dfin)
        Ll = L.astype(np.longdouble); Al = A_.astype(np.longdouble)
        Eres = Ll @ Ll.T - Al
        eps = float(np.max(np.sum(np.abs(Eres), axis=1)))
        eps += 10 * N * float(np.finfo(np.longdouble).eps) * float(np.max((np.abs(Ll) @ np.abs(Ll).T).sum(axis=1)))
        trD = float(dfin.sum()) + N * eps                # D = diag(dfin) + eps*I makes D + W PSD
        sl = half - trD / 4.0
        pad_total += N * eps / 4.0
        if sl > 0:
            loss += half - sl; used += 1
        else:
            loss += half
    lhs = 0.5 * float(t.sum()) - loss - 0.5 * R
    assert abs(half_total - 0.5 * t.sum()) < 1e-10, (half_total, 0.5 * t.sum())
    print("slices with positive bound: %d/%d; total mass check |sum half - sum(t)/2| = %.2e" % (used, n, abs(half_total - 0.5 * t.sum())))
    print("LHS_lower = %.12f (rounding pads %.2e)   RHS_upper = %.12f" % (lhs, pad_total, rhs))
    print("MARGIN = %+.3e   =>  %s   [%.0fs]" % (lhs - rhs, "HJ(4,2) <= %d CONFIRMED" % n if lhs - rhs > 1e-9 else "NOT CONFIRMED", time.time() - t0))
    return lhs, rhs

if __name__ == '__main__':
    main(sys.argv[1])
