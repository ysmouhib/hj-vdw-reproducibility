#!/usr/bin/env python3
"""Independent check of the simplex-reweighted certificates for HJ(4,2) <= n and HJ_sym(4,2) <= n.

Written from the mathematics, without reusing code from the repository auditors.

Inequality to verify (no line-free 2-colouring exists if it holds):
    Lambda - R/2  >  theta + E_TV/6,
with theta = 44/90 (Lavrov's 15 lines of [4]^4; colourings of [4]^n) or theta = 7/15 (the five
corners of a copy u + d T_2 of the 10-point simplex; symmetric colourings, i.e. colourings of T_n).

Lavrov certificates ('active' tuples a with weights c_a):
  p_k   = sum_a c_a #{S != 0 : a_S = k} / 15
  P_k   = sum_{a,S: a_S=k} (c_a/15) avg_pi g_a(u - b_{a,S,pi})          (pooled embedded law)
Symmetric certificates (dilation weights c_1..c_D, laws g_d on T_{n-2d}):
  p_k   = (4/5) c_k + (1/5) c_{k/2}
  P_k(v)= (c_k/5) sum_r 1[v_r >= k] g_k(v - k e_r) + (c_{k/2}/5) g_{k/2}(v)
Both:
  t_k  >= p_k (kernel weights), R = sum t - 1,
  h_M   = the target on T_M: the discrete Gaussian of width sig and centre M/4, or the product
          prod_j f(u_j) / Z_M for a profile f given in the certificate,
  E_TV  = sum_k sum_u max(0, p_k h_{n-k}(u) - P_k(u)),
  Lambda= sum_m max(0, half(W_m) - tr(D_m)/4), where W_m is the slice matrix
          W_{i,i+k} = t_k * sum_{u2+u3=n-m} h_{n-k}(i, m-k-i, u2, u3) and D_m + W_m is PSD.
PSD certificates: our own diagonals (mixing method for the max-cut dual), Cholesky of D + W in
float64, residual computed in long double and added to D.

Usage: python3 code/review/audit_hj42_independent.py CERT.json [G.npz]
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

def product_on(orb, f):
    v = np.prod(f[orb.O], axis=1)
    return v / np.dot(orb.mult, v)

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

LAVROV = ('simplex_gaussian_exact_tv', 'simplex_gaussian_nonparam_exact_tv',
          'simplex_product_nonparam_exact_sdp', 'simplex_gaussian_chevalley10_exact_tv')
SYMMETRIC = ('symmetric_T2_dirichlet_finite_sdp_exactLP', 'symmetric_T2_finite_sdp_cp_exactLP')

def lavrov_laws(C, n, KR, method, path, npz_path, ORB, sig):
    """p_k and a function k -> P_k on the orbits of T_{n-k} (Lavrov's random copies of [4]^4)."""
    act = [(tuple(int(x) for x in e[0]), float(e[1])) for e in C['active']]
    print("  tuples", len(act))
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
    G = []
    if method == 'simplex_gaussian_exact_tv':
        for a, c in act: G.append(gaussian_on(ORB(n - sum(a)), sig))
    elif method in ('simplex_gaussian_nonparam_exact_tv', 'simplex_product_nonparam_exact_sdp'):
        npz = np.load(npz_path or (Path(path).parent / C['g_npz']), allow_pickle=False)
        for i, (a, c) in enumerate(act):
            g = np.asarray(npz['g_%d' % i], dtype=np.float64)
            o = ORB(n - sum(a))
            assert g.shape == (len(o.O),) and np.all(np.isfinite(g)) and g.min() >= 0
            G.append(g / np.dot(o.mult, g))
    else:   # 'simplex_gaussian_chevalley10_exact_tv'
        t1, t2 = max(2.0, 0.15 * sig), max(5.0, 0.40 * sig)
        for (a, c), e in zip(act, C['active']):
            theta = np.array([float(v) for v in e[2]], dtype=np.float64)
            assert theta.shape == (10,) and np.all(np.isfinite(theta))
            o = ORB(n - sum(a)); M = o.M
            x = (o.O - M / 4.0) / sig
            p2, p3, p4 = (x ** 2).sum(1), (x ** 3).sum(1), (x ** 4).sum(1)
            w1, w2 = np.exp(-o.O / t1).sum(1), np.exp(-o.O / t2).sum(1)
            F = np.column_stack([p2, p3, p4, p2 * p2, p2 * p3, p2 * p4, p3 * p3, p2 ** 3, w1, w2])
            lp = F @ theta; lp -= lp.max()
            g = np.exp(lp)
            G.append(g / np.dot(o.mult, g))
    jobs = {}
    for ti, (a, c) in enumerate(act):
        for S in masks:
            k = sum(a[r] for r in S)
            base = [a[r] for r in range(4) if r not in S] + [0] * len(S)
            for pi in itertools.permutations(range(4)):
                b = tuple(base[pi[j]] for j in range(4))
                jobs.setdefault(k, {}).setdefault(b, {})
                jobs[k][b][ti] = jobs[k][b].get(ti, 0.0) + (c / 15.0) / 24.0
    def P(k, o):
        acc = np.zeros(len(o.O))
        for b, per in jobs.get(k, {}).items():
            Y = o.O - np.array(b, dtype=np.int32)
            ok = np.all(Y >= 0, axis=1)
            Mb = o.M - sum(b)
            ix = ORB(Mb).index(Y[ok])
            for ti, w in per.items():
                assert n - sum(act[ti][0]) == Mb
                acc[ok] += w * G[ti][ix]
        return acc
    return p, sorted(jobs), P

def symmetric_laws(C, n, KR, path, npz_path, ORB):
    """p_k and k -> P_k for the five corners of the copies u + d T_2 (u ~ g_d on T_{n-2d})."""
    D = int(C['D']); c = [float(x) for x in C['c']]
    assert len(c) == D and min(c) >= 0 and abs(math.fsum(c) - 1) < 1e-12 and 2 * D <= min(KR, n)
    print("  dilations d = 1..%d, %d with c_d > 0" % (D, sum(1 for x in c if x > 0)))
    p = np.zeros(KR + 1)
    for d in range(1, D + 1):
        p[d] += 0.8 * c[d - 1]; p[2 * d] += 0.2 * c[d - 1]
    npz = np.load(npz_path or Path(path).with_name(Path(path).stem + '_g.npz'), allow_pickle=False)
    G = {}
    for d in range(1, D + 1):
        if c[d - 1] == 0: continue
        g = np.asarray(npz['g_%d' % d], dtype=np.float64)
        o = ORB(n - 2 * d)
        assert g.shape == (len(o.O),) and np.all(np.isfinite(g)) and g.min() >= 0
        mass = float(np.dot(o.mult, g))
        assert abs(mass - 1) < 1e-6, (d, mass)
        G[d] = g / mass
    def P(k, o):
        acc = np.zeros(len(o.O))
        if k <= D and c[k - 1] > 0:
            for r in range(4):
                ok = o.O[:, r] >= k
                Y = o.O[ok].copy(); Y[:, r] -= k
                acc[ok] += (c[k - 1] / 5.0) * G[k][ORB(n - 2 * k).index(Y)]
        if k % 2 == 0 and k // 2 <= D and c[k // 2 - 1] > 0:
            assert o.M == n - k
            acc += (c[k // 2 - 1] / 5.0) * G[k // 2]
        return acc
    ks = sorted(set(d for d in range(1, D + 1) if c[d - 1] > 0) | set(2 * d for d in range(1, D + 1) if c[d - 1] > 0))
    return p, ks, P

def main(path, npz_path=None):
    t0 = time.time()
    C = json.load(open(path, encoding='utf-8'))
    n, KR = int(C['n']), int(C['K_R'])
    method = C['method']
    product = 'f_profile' in C
    if product:
        f = np.array([float(v) for v in C['f_profile']], dtype=np.float64)
        assert f.shape == (n + 1,) and np.all(np.isfinite(f)) and f.min() > 0
        sig = float('nan')
        target = lambda orb: product_on(orb, f)
    else:
        sig = float(C['sig'])
        target = lambda orb: gaussian_on(orb, sig)
    t = np.array(C['t_vec'], dtype=np.float64)
    assert t.shape == (KR,) and t.min() >= 0
    print("certificate", path, "method", method, "n", n, ("product target" if product else "sig %s" % sig),
          "K_R", KR, flush=True)
    orbcache = {}
    def ORB(M):
        if M not in orbcache: orbcache[M] = Orb(M)
        return orbcache[M]
    if method in LAVROV:
        theta, claim = 44.0 / 90.0, "HJ(4,2) <= %d" % n
        p, ks_tv, P = lavrov_laws(C, n, KR, method, path, npz_path, ORB, sig)
    elif method in SYMMETRIC:
        theta = 7.0 / 15.0
        claim = ("HJ_sym^[%d](4,2) <= %d" % (KR, n)) if KR < n else ("HJ_sym(4,2) <= %d" % n)
        p, ks_tv, P = symmetric_laws(C, n, KR, path, npz_path, ORB)
    else:
        raise SystemExit("method not handled: " + method)
    dom = t - p[1:]
    assert dom.min() >= -1e-15, dom.min()
    assert abs(p.sum() - 1) < 1e-12
    R = float(t.sum() - 1.0)
    print("sum p = %.15f; min(t - p) = %.3e; R = sum t - 1 = %.10f" % (p.sum(), dom.min(), R))
    # ---- pooled laws P_k and the total variation, one k at a time
    E = 0.0; worst_mass = 0.0
    for k in ks_tv:
        o = Orb(n - k)
        acc = P(k, o)
        h = target(o)
        worst_mass = max(worst_mass, abs(np.dot(o.mult, acc) - p[k]))
        d = p[k] * h - acc
        E += float(np.dot(o.mult[d > 0], d[d > 0]))
        del o, acc
        if k % 10 == 0:
            print('  ... k = %d done, E_TV so far %.12f  [%.0fs]' % (k, E, time.time() - t0), flush=True)
    print("E_TV = %.15f  (E_TV/6 = %.15f), worst |mass(P_k) - p_k| = %.2e  [%.0fs]" % (E, E / 6, worst_mass, time.time() - t0))
    rhs = theta + E / 6.0
    # ---- slice matrices by direct summation of h over (u2,u3), checked against the factorised form
    Z = {}
    for k in range(1, KR + 1):
        if t[k - 1] > 0:
            O_, mult_ = orbits(n - k)
            if product:
                Z[n - k] = float(np.dot(mult_, np.prod(f[O_], axis=1)))
            else:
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
            if product:
                A = f[i.astype(int)] * f[j.astype(int)]
                Bsum = float(np.sum(f[u2.astype(int)] * f[u3.astype(int)]))
            else:
                A = np.exp(-((i - c4) ** 2 + (j - c4) ** 2) / (2 * sig * sig))
                Bsum = float(np.sum(np.exp(-((u2 - c4) ** 2 + (u3 - c4) ** 2) / (2 * sig * sig))))
            w = t[k - 1] * A * Bsum / Z[M]
            ii = np.arange(m - k + 1)
            W[ii, ii + k] = w; W[ii + k, ii] = w
        half = 0.5 * W.sum() / 2.0
        half_total += half
        if half < 1e-300: continue
        deg = W.sum(axis=1)
        nzr = deg > 0
        if not np.all(nzr):
            keep = np.nonzero(nzr)[0]; W = W[np.ix_(keep, keep)]; deg = deg[keep]; N = len(keep)
        dvec = sdp_diagonal(W, deg)
        L, dfin = certify_psd(W, dvec, deg)
        A_ = W + np.diag(dfin)
        Ll = L.astype(np.longdouble); Al = A_.astype(np.longdouble)
        Eres = Ll @ Ll.T - Al
        eps = float(np.max(np.sum(np.abs(Eres), axis=1)))
        eps += 10 * N * float(np.finfo(np.longdouble).eps) * float(np.max((np.abs(Ll) @ np.abs(Ll).T).sum(axis=1)))
        trD = float(dfin.sum()) + N * eps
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
    print("MARGIN = %+.3e   =>  %s   [%.0fs]" % (lhs - rhs, claim + " CONFIRMED" if lhs - rhs > 1e-9 else "NOT CONFIRMED", time.time() - t0))
    return lhs, rhs

if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else None)
