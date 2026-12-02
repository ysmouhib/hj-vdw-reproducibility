/*
 * c99_thm3_1d_mixing.c --
 *   Ultra-fast GIL-free C99 Riemannian Burer-Monteiro Mixing + Exact Danskin
 *   Gradient Kernel for Theorem III (Profile-Free Zero-TV (u2,u3)-Slice SDP
 *   for Unrestricted HJ(4, 2))!
 *
 * Compiles standalone with Clang -O3 -fno-builtin -shared -nostdlib.
 */
typedef int int32_t;
typedef unsigned long long uint64_t;
typedef unsigned long long size_t;
typedef unsigned long long uintptr_t;

int __stdcall _DllMainCRTStartup(void *h, unsigned int r, void *res) { (void)h; (void)r; (void)res; return 1; }
int __stdcall DllMainCRTStartup(void *h, unsigned int r, void *res) { (void)h; (void)r; (void)res; return 1; }

static inline double fast_sqrt(double x) {
    double y;
    __asm__("sqrtsd %1, %0" : "=x"(y) : "x"(x));
    return y;
}

/*
 * Single 1D slice BM mixing:
 *   Q is N x N symmetric (row-major).
 *   V is N x r (row-major, initialized with unit-norm rows).
 *   Runs `n_sweeps` Gauss-Seidel mixing sweeps.
 *   Outputs `d_out[i] = ||(Q V)_i||` and `*pval_out = -sum_i <V_i, (Q V)_i>`.
 */
__declspec(dllexport)
void bm_mix_1d_slice(
    int32_t N,
    int32_t r,
    int32_t n_sweeps,
    const double *Q,
    double *V,
    double *d_out,
    double *pval_out
) {
    double g[64];
    for (int32_t sw = 0; sw < n_sweeps; ++sw) {
        for (int32_t i = 0; i < N; ++i) {
            const double *qi = Q + (size_t)i * (size_t)N;
            for (int32_t c = 0; c < r; ++c) g[c] = 0.0;
            for (int32_t j = 0; j < N; ++j) {
                double qij = qi[j];
                if (qij == 0.0) continue;
                const double *vj = V + (size_t)j * (size_t)r;
                for (int32_t c = 0; c < r; ++c) {
                    g[c] += qij * vj[c];
                }
            }
            double ng2 = 0.0;
            for (int32_t c = 0; c < r; ++c) ng2 += g[c] * g[c];
            if (ng2 > 1e-36) {
                double inv = -1.0 / fast_sqrt(ng2);
                double *vi = V + (size_t)i * (size_t)r;
                for (int32_t c = 0; c < r; ++c) vi[c] = g[c] * inv;
            }
        }
    }
    double pval = 0.0;
    for (int32_t i = 0; i < N; ++i) {
        const double *qi = Q + (size_t)i * (size_t)N;
        for (int32_t c = 0; c < r; ++c) g[c] = 0.0;
        for (int32_t j = 0; j < N; ++j) {
            double qij = qi[j];
            if (qij == 0.0) continue;
            const double *vj = V + (size_t)j * (size_t)r;
            for (int32_t c = 0; c < r; ++c) {
                g[c] += qij * vj[c];
            }
        }
        double ng2 = 0.0;
        double dot = 0.0;
        const double *vi = V + (size_t)i * (size_t)r;
        for (int32_t c = 0; c < r; ++c) {
            ng2 += g[c] * g[c];
            dot += vi[c] * g[c];
        }
        d_out[i] = fast_sqrt(ng2);
        pval -= dot;
    }
    *pval_out = pval;
}

/*
 * Batch Theorem III slice runner (100% C99, GIL-free!):
 * For each slice s in [0, n_slices):
 *   u2 = slice_u2[s], u3 = slice_u3[s], mult = slice_mult[s], m = n - u2 - u3, N = m + 1.
 *   Assembles Q_s[u1, u1 + k] = P_ord[k][oid(sort4(m-k-u1, u1, u2, u3))] using ks_arr[0..n_ks-1].
 *   Runs `n_sweeps` warm-started BM mixing on V_all + v_off[s]*r.
 *   Stores d_out at d_all + v_off[s], pval at pvals_out[s].
 *   If `compute_grad != 0`, accumulates -2 * mult * <V[u1], V[u1+k]> into grad_P_ptrs[ki][oid]
 *   (caller uses per-thread private grad_P buffers to avoid atomics!).
 */
__declspec(dllexport)
void thm3_batch_mix_and_grad(
    int32_t n,
    int32_t r,
    int32_t n_sweeps,
    int32_t n_slices,
    const int32_t *slice_u2,
    const int32_t *slice_u3,
    const double *slice_mult,
    const int32_t *v_off,
    int32_t n_ks,
    const int32_t *ks_arr,
    const int32_t *offK_stride,
    const uint64_t *offK_ptrs,
    const uint64_t *P_ord_ptrs,
    double *V_all,
    double *d_all,
    double *pvals_out,
    int32_t compute_grad,
    const uint64_t *grad_P_ptrs,
    double *Q_scratch
) {
    for (int32_t s = 0; s < n_slices; ++s) {
        int32_t u2 = slice_u2[s];
        int32_t u3 = slice_u3[s];
        double mult = slice_mult[s];
        int32_t m = n - u2 - u3;
        int32_t N = m + 1;
        size_t NN = (size_t)N * (size_t)N;
        for (size_t z = 0; z < NN; ++z) Q_scratch[z] = 0.0;

        double s_edge = 0.0;
        for (int32_t ki = 0; ki < n_ks; ++ki) {
            int32_t k = ks_arr[ki];
            if (k > m) break;
            const int32_t *offK = (const int32_t *)(uintptr_t)offK_ptrs[ki];
            int32_t stK = offK_stride[ki];
            const double *pk = (const double *)(uintptr_t)P_ord_ptrs[ki];
            int32_t mk = m - k;
            for (int32_t u1 = 0; u1 <= mk; ++u1) {
                int32_t a = mk - u1;
                int32_t b = u1;
                int32_t c = u2;
                int32_t d = u3;
                int32_t t;
                if (a > b) { t = a; a = b; b = t; }
                if (c > d) { t = c; c = d; d = t; }
                if (a > c) { t = a; a = c; c = t; }
                if (b > d) { t = b; b = d; d = t; }
                if (b > c) { t = b; b = c; c = t; }
                int32_t oid = offK[a * stK + b] + (c - b);
                double w = pk[oid];
                if (w != 0.0) {
                    Q_scratch[(size_t)u1 * (size_t)N + (size_t)(u1 + k)] = w;
                    Q_scratch[(size_t)(u1 + k) * (size_t)N + (size_t)u1] = w;
                    s_edge += w;
                }
            }
        }

        double *Vs = V_all + (size_t)v_off[s] * (size_t)r;
        double *ds = d_all + (size_t)v_off[s];
        if (s_edge <= 1e-24) {
            for (int32_t i = 0; i < N; ++i) ds[i] = 0.0;
            pvals_out[s] = 0.0;
            continue;
        }

        double pval = 0.0;
        bm_mix_1d_slice(N, r, n_sweeps, Q_scratch, Vs, ds, &pval);
        pvals_out[s] = mult * pval;

        if (compute_grad) {
            double fac = -2.0 * mult;
            for (int32_t ki = 0; ki < n_ks; ++ki) {
                int32_t k = ks_arr[ki];
                if (k > m) break;
                const int32_t *offK = (const int32_t *)(uintptr_t)offK_ptrs[ki];
                int32_t stK = offK_stride[ki];
                double *gk = (double *)(uintptr_t)grad_P_ptrs[ki];
                int32_t mk = m - k;
                for (int32_t u1 = 0; u1 <= mk; ++u1) {
                    int32_t a = mk - u1;
                    int32_t b = u1;
                    int32_t c = u2;
                    int32_t d = u3;
                    int32_t t;
                    if (a > b) { t = a; a = b; b = t; }
                    if (c > d) { t = c; c = d; d = t; }
                    if (a > c) { t = a; a = c; c = t; }
                    if (b > d) { t = b; b = d; d = t; }
                    if (b > c) { t = b; b = c; c = t; }
                    int32_t oid = offK[a * stK + b] + (c - b);
                    const double *v0 = Vs + (size_t)u1 * (size_t)r;
                    const double *v1 = Vs + (size_t)(u1 + k) * (size_t)r;
                    double dot = 0.0;
                    for (int32_t ci = 0; ci < r; ++ci) dot += v0[ci] * v1[ci];
                    gk[oid] += fac * dot;
                }
            }
        }
    }
}
