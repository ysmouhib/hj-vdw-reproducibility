/*
 * round10_fast_kernels.c --
 *   Zero-dependency C99 exact integer acceleration kernels for independent_audit_round10_hj42.py:
 *     Mode 1 (`bwk_dp`): Exact int64_t treewidth BW-K DP maximizing -sum_{i<j} 2 * x_i * x_j * Q_tilde[i,j]
 *                        over x in {-1, +1}^N (bit-for-bit identical to Python int64 DP).
 *     Mode 2 (`rup`):    Exact 2-watched-literal (2WL) DRUP/BDRUP checker supporting clause additions
 *                        and exact clause deletions via literal-multiset hashing.
 *
 * Strictly zero floating-point arithmetic, zero third-party libraries.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int run_bwk_dp_mode(void) {
    int32_t num_jobs = 0;
    if (fread(&num_jobs, sizeof(int32_t), 1, stdin) != 1 || num_jobs < 0) {
        fprintf(stderr, "Invalid num_jobs\n");
        return 1;
    }

    int64_t *dp0 = NULL;
    int64_t *dp1 = NULL;
    size_t cap_states = 0;

    for (int32_t j = 0; j < num_jobs; j++) {
        int32_t hdr[2];
        if (fread(hdr, sizeof(int32_t), 2, stdin) != 2) {
            fprintf(stderr, "Unexpected EOF reading slice header\n");
            free(dp0); free(dp1);
            return 1;
        }
        int32_t N = hdr[0];
        int32_t bw = hdr[1];
        if (N <= 0 || bw < 0 || bw > 22) {
            fprintf(stderr, "Invalid slice dims N=%d bw=%d\n", N, bw);
            free(dp0); free(dp1);
            return 1;
        }
        if (bw == 0) {
            int64_t zero = 0;
            fwrite(&zero, sizeof(int64_t), 1, stdout);
            continue;
        }

        size_t q_stride = (size_t)bw + 1;
        int64_t *qrow = (int64_t *)calloc((size_t)N * q_stride, sizeof(int64_t));
        if (!qrow) { free(dp0); free(dp1); return 2; }
        /* Read Q_tilde[i, i + k] for i = 0..N-1, k = 1..min(bw, N-1-i) */
        for (int32_t i = 0; i < N; i++) {
            int32_t kmax = (N - 1 - i < bw) ? (N - 1 - i) : bw;
            if (kmax > 0) {
                if (fread(&qrow[(size_t)i * q_stride + 1], sizeof(int64_t), (size_t)kmax, stdin) != (size_t)kmax) {
                    fprintf(stderr, "Unexpected EOF reading Q_tilde\n");
                    free(qrow); free(dp0); free(dp1);
                    return 1;
                }
            }
        }

        size_t max_states = (size_t)1 << bw;
        if (max_states > cap_states) {
            free(dp0); free(dp1);
            dp0 = (int64_t *)malloc(max_states * sizeof(int64_t));
            dp1 = (int64_t *)malloc(max_states * sizeof(int64_t));
            if (!dp0 || !dp1) { free(qrow); free(dp0); free(dp1); return 2; }
            cap_states = max_states;
        }

        int32_t lim_init = (N < bw) ? N : bw;
        dp0[0] = 0;
        dp0[1] = 0;
        for (int32_t i = 1; i < lim_init; i++) {
            size_t m_prev = (size_t)1 << i;
            int64_t w_cache[24];
            for (int32_t k = 0; k < i; k++) {
                w_cache[k] = 2 * qrow[(size_t)k * q_stride + (size_t)(i - k)];
            }
            for (size_t s = 0; s < m_prev; s++) {
                int64_t c = 0;
                for (int32_t j2 = 0; j2 < i; j2++) {
                    int64_t w2 = w_cache[j2];
                    if (w2 != 0) {
                        c += ((s >> (i - 1 - j2)) & 1) ? w2 : -w2;
                    }
                }
                int64_t v = dp0[s];
                dp1[2 * s] = v + c;
                dp1[2 * s + 1] = v - c;
            }
            int64_t *tmp = dp0; dp0 = dp1; dp1 = tmp;
        }

        if (N > bw) {
            uint32_t b_lo = (uint32_t)((bw - 1 < 10) ? (bw - 1) : 10);
            uint32_t b_hi = (uint32_t)((bw - 1) - (int32_t)b_lo);
            size_t n_lo = (size_t)1 << b_lo;
            size_t n_hi = (size_t)1 << b_hi;
            size_t half = (size_t)1 << (bw - 1);
            int64_t *llo = (int64_t *)malloc(n_lo * sizeof(int64_t));
            int64_t *lhi = (int64_t *)malloc(n_hi * sizeof(int64_t));
            if (!llo || !lhi) { free(llo); free(lhi); free(qrow); free(dp0); free(dp1); return 2; }

            for (int32_t i = bw; i < N; i++) {
                for (size_t x = 0; x < n_lo; x++) {
                    int64_t s = 0;
                    for (uint32_t k = 0; k < b_lo; k++) {
                        int64_t w2 = 2 * qrow[(size_t)(i - 1 - (int32_t)k) * q_stride + (size_t)(1 + k)];
                        s += ((x >> k) & 1) ? w2 : -w2;
                    }
                    llo[x] = s;
                }
                for (size_t y = 0; y < n_hi; y++) {
                    int64_t s = 0;
                    for (uint32_t k = 0; k < b_hi; k++) {
                        int64_t w2 = 2 * qrow[(size_t)(i - 1 - (int32_t)b_lo - (int32_t)k) * q_stride + (size_t)(1 + b_lo + k)];
                        s += ((y >> k) & 1) ? w2 : -w2;
                    }
                    lhi[y] = s;
                }
                int64_t w_bw2 = 2 * qrow[(size_t)(i - bw) * q_stride + (size_t)bw];
                for (size_t y = 0; y < n_hi; y++) {
                    int64_t hi_v = lhi[y];
                    size_t base = y << b_lo;
                    for (size_t x = 0; x < n_lo; x++) {
                        size_t s_h = base + x;
                        int64_t d0 = dp0[s_h];
                        int64_t d1 = dp0[s_h + half];
                        int64_t c2 = hi_v + llo[x];
                        int64_t a0 = d0 - w_bw2;
                        int64_t b0 = d1 + w_bw2;
                        int64_t m0 = (a0 >= b0) ? a0 : b0;
                        int64_t a1 = d0 + w_bw2;
                        int64_t b1 = d1 - w_bw2;
                        int64_t m1 = (a1 >= b1) ? a1 : b1;
                        dp1[2 * s_h] = m0 + c2;
                        dp1[2 * s_h + 1] = m1 - c2;
                    }
                }
                int64_t *tmp = dp0; dp0 = dp1; dp1 = tmp;
            }
            free(llo);
            free(lhi);
        }

        size_t final_states = (size_t)1 << ((N <= bw) ? N : bw);
        int64_t mx = dp0[0];
        for (size_t s = 1; s < final_states; s++) {
            if (dp0[s] > mx) mx = dp0[s];
        }
        fwrite(&mx, sizeof(int64_t), 1, stdout);
        free(qrow);
    }

    free(dp0);
    free(dp1);
    fflush(stdout);
    return 0;
}

/* --- 2WL RUP checker --- */
typedef struct {
    int32_t *lits;
    int32_t len;
    uint8_t active;
    uint64_t hash;
    int32_t hash_next;
} ClauseRec;

typedef struct {
    int32_t *data;
    int32_t len;
    int32_t cap;
} IntVec;

static void iv_push(IntVec *v, int32_t x) {
    if (v->len == v->cap) {
        v->cap = v->cap ? (v->cap * 2) : 8;
        v->data = (int32_t *)realloc(v->data, (size_t)v->cap * sizeof(int32_t));
    }
    v->data[v->len++] = x;
}

static int cmp_lit(const void *a, const void *b) {
    int32_t x = *(const int32_t *)a;
    int32_t y = *(const int32_t *)b;
    return (x > y) - (x < y);
}

static uint64_t hash_sorted_lits(const int32_t *lits, int32_t len) {
    uint64_t h = 1469598103934665603ULL ^ (uint64_t)len;
    for (int32_t i = 0; i < len; i++) {
        uint64_t u = (uint64_t)(uint32_t)lits[i];
        h ^= u + 0x9e3779b97f4a7c15ULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static int run_rup_mode(void) {
    int32_t num_proofs = 0;
    if (fread(&num_proofs, sizeof(int32_t), 1, stdin) != 1 || num_proofs < 0) return 1;

    for (int32_t p_idx = 0; p_idx < num_proofs; p_idx++) {
        int32_t hdr[3]; /* nvars, n_init, n_steps */
        if (fread(hdr, sizeof(int32_t), 3, stdin) != 3) return 1;
        int32_t nvars = hdr[0];
        int32_t n_init = hdr[1];
        int32_t n_steps = hdr[2];
        int32_t tot_cls_cap = n_init + n_steps + 16;

        ClauseRec *cls = (ClauseRec *)calloc((size_t)tot_cls_cap, sizeof(ClauseRec));
        int32_t hmask = 1;
        while (hmask < tot_cls_cap * 2) hmask <<= 1;
        int32_t *htable = (int32_t *)malloc((size_t)hmask * sizeof(int32_t));
        memset(htable, -1, (size_t)hmask * sizeof(int32_t));
        hmask--;

        IntVec *watches = (IntVec *)calloc((size_t)(2 * nvars + 4), sizeof(IntVec));
        IntVec unit_cids = {NULL, 0, 0};
        int8_t *assign = (int8_t *)calloc((size_t)(nvars + 2), sizeof(int8_t));
        int32_t *trail = (int32_t *)malloc((size_t)(nvars + 4) * sizeof(int32_t));
        int32_t *scratch_s = (int32_t *)malloc((size_t)(nvars + 8) * sizeof(int32_t));

        #define WIDX(lit) (((lit) > 0) ? (2 * (lit)) : (2 * (-(lit)) + 1))

        int32_t n_cls = 0;
        int empty_seen = 0;
        int failed = 0;

        /* Temporary loader for clauses */
        for (int32_t ci = 0; ci < n_init; ci++) {
            int32_t clen = 0;
            if (fread(&clen, sizeof(int32_t), 1, stdin) != 1 || clen < 0 || clen > nvars + 4) { failed = 1; break; }
            int32_t *raw = (int32_t *)malloc((size_t)(clen > 0 ? clen : 1) * sizeof(int32_t));
            if (clen > 0 && fread(raw, sizeof(int32_t), (size_t)clen, stdin) != (size_t)clen) { free(raw); failed = 1; break; }
            qsort(raw, (size_t)clen, sizeof(int32_t), cmp_lit);
            int32_t ulen = 0, taut = 0;
            for (int32_t k = 0; k < clen; k++) {
                if (ulen > 0 && raw[k] == raw[ulen - 1]) continue;
                raw[ulen++] = raw[k];
            }
            for (int32_t k = 0; k < ulen; k++) {
                for (int32_t l = k + 1; l < ulen; l++) {
                    if (raw[k] == -raw[l]) { taut = 1; break; }
                }
                if (taut) break;
            }
            if (taut) { free(raw); continue; }
            int32_t cid = n_cls++;
            cls[cid].lits = raw;
            cls[cid].len = ulen;
            cls[cid].active = 1;
            cls[cid].hash = hash_sorted_lits(raw, ulen);
            uint32_t bkt = (uint32_t)(cls[cid].hash & (uint64_t)hmask);
            cls[cid].hash_next = htable[bkt];
            htable[bkt] = cid;
            if (ulen >= 1) iv_push(&watches[WIDX(raw[0])], cid);
            if (ulen >= 2) iv_push(&watches[WIDX(raw[1])], cid);
            if (ulen == 1) iv_push(&unit_cids, cid);
            if (ulen == 0) empty_seen = 1;
        }

        for (int32_t si = 0; si < n_steps && !failed; si++) {
            int32_t shdr[2]; /* op, len */
            if (fread(shdr, sizeof(int32_t), 2, stdin) != 2) { failed = 1; break; }
            int32_t op = shdr[0];
            int32_t clen = shdr[1];
            if (clen < 0 || clen > nvars + 4) { failed = 1; break; }
            int32_t *raw = (int32_t *)malloc((size_t)(clen > 0 ? clen : 1) * sizeof(int32_t));
            if (clen > 0 && fread(raw, sizeof(int32_t), (size_t)clen, stdin) != (size_t)clen) { free(raw); failed = 1; break; }
            if (empty_seen) { free(raw); continue; }

            qsort(raw, (size_t)clen, sizeof(int32_t), cmp_lit);
            int32_t ulen = 0, taut = 0;
            for (int32_t k = 0; k < clen; k++) {
                if (ulen > 0 && raw[k] == raw[ulen - 1]) continue;
                raw[ulen++] = raw[k];
            }
            for (int32_t k = 0; k < ulen; k++) {
                for (int32_t l = k + 1; l < ulen; l++) {
                    if (raw[k] == -raw[l]) { taut = 1; break; }
                }
                if (taut) break;
            }
            if (taut) { free(raw); continue; }

            if (op == 0) {
                uint64_t hv = hash_sorted_lits(raw, ulen);
                uint32_t bkt = (uint32_t)(hv & (uint64_t)hmask);
                for (int32_t cur = htable[bkt]; cur != -1; cur = cls[cur].hash_next) {
                    if (cls[cur].active && cls[cur].len == ulen && cls[cur].hash == hv) {
                        /* Check multiset equality (cls[cur].lits could be swapped by 2WL; compare counts/sorted via scratch_s) */
                        if (ulen == 0) { cls[cur].active = 0; break; }
                        memcpy(scratch_s, cls[cur].lits, (size_t)ulen * sizeof(int32_t));
                        qsort(scratch_s, (size_t)ulen, sizeof(int32_t), cmp_lit);
                        if (memcmp(scratch_s, raw, (size_t)ulen * sizeof(int32_t)) == 0) {
                            cls[cur].active = 0;
                            break;
                        }
                    }
                }
                free(raw);
                continue;
            }

            /* RUP check on raw[0..ulen-1] */
            int32_t tr_len = 0;
            int conflict = 0;
            for (int32_t ui = 0; ui < unit_cids.len; ui++) {
                int32_t ucid = unit_cids.data[ui];
                if (!cls[ucid].active) continue;
                int32_t lit = cls[ucid].lits[0];
                int32_t v = (lit > 0) ? lit : -lit;
                int8_t s = (lit > 0) ? 1 : -1;
                if (assign[v] == 0) {
                    assign[v] = s;
                    trail[tr_len++] = lit;
                } else if (assign[v] != s) {
                    conflict = 1; break;
                }
            }
            for (int32_t k = 0; k < ulen && !conflict; k++) {
                int32_t lit = -raw[k];
                int32_t v = (lit > 0) ? lit : -lit;
                int8_t s = (lit > 0) ? 1 : -1;
                if (assign[v] == 0) {
                    assign[v] = s;
                    trail[tr_len++] = lit;
                } else if (assign[v] != s) {
                    conflict = 1; break;
                }
            }
            int32_t qi = 0;
            while (qi < tr_len && !conflict) {
                int32_t false_lit = -trail[qi++];
                IntVec *wv = &watches[WIDX(false_lit)];
                int32_t wi = 0;
                while (wi < wv->len) {
                    int32_t cid = wv->data[wi];
                    ClauseRec *cr = &cls[cid];
                    if (!cr->active) {
                        wv->data[wi] = wv->data[--wv->len];
                        continue;
                    }
                    if (cr->len == 1) {
                        int32_t l0 = cr->lits[0];
                        int32_t v0 = (l0 > 0) ? l0 : -l0;
                        int8_t s0 = (l0 > 0) ? 1 : -1;
                        if (assign[v0] == -s0) { conflict = 1; break; }
                        wi++;
                        continue;
                    }
                    if (cr->lits[0] == false_lit) {
                        cr->lits[0] = cr->lits[1];
                        cr->lits[1] = false_lit;
                    }
                    int32_t first = cr->lits[0];
                    int32_t fv = (first > 0) ? first : -first;
                    int8_t fs = (first > 0) ? 1 : -1;
                    if (assign[fv] == fs) {
                        wi++;
                        continue;
                    }
                    int found_rep = 0;
                    for (int32_t k = 2; k < cr->len; k++) {
                        int32_t lk = cr->lits[k];
                        int32_t kv = (lk > 0) ? lk : -lk;
                        int8_t ks = (lk > 0) ? 1 : -1;
                        if (assign[kv] != -ks) {
                            cr->lits[1] = lk;
                            cr->lits[k] = false_lit;
                            iv_push(&watches[WIDX(lk)], cid);
                            wv->data[wi] = wv->data[--wv->len];
                            found_rep = 1;
                            break;
                        }
                    }
                    if (found_rep) continue;
                    if (assign[fv] == 0) {
                        assign[fv] = fs;
                        trail[tr_len++] = first;
                        wi++;
                    } else {
                        conflict = 1;
                        break;
                    }
                }
            }
            for (int32_t k = 0; k < tr_len; k++) {
                int32_t lit = trail[k];
                assign[(lit > 0) ? lit : -lit] = 0;
            }
            if (!conflict) {
                free(raw);
                failed = 1;
                break;
            }
            int32_t cid = n_cls++;
            cls[cid].lits = raw;
            cls[cid].len = ulen;
            cls[cid].active = 1;
            cls[cid].hash = hash_sorted_lits(raw, ulen);
            uint32_t bkt = (uint32_t)(cls[cid].hash & (uint64_t)hmask);
            cls[cid].hash_next = htable[bkt];
            htable[bkt] = cid;
            if (ulen >= 1) iv_push(&watches[WIDX(raw[0])], cid);
            if (ulen >= 2) iv_push(&watches[WIDX(raw[1])], cid);
            if (ulen == 1) iv_push(&unit_cids, cid);
            if (ulen == 0) empty_seen = 1;
        }

        int32_t ok_flag = (!failed && empty_seen) ? 1 : 0;
        fwrite(&ok_flag, sizeof(int32_t), 1, stdout);

        for (int32_t ci = 0; ci < n_cls; ci++) free(cls[ci].lits);
        free(cls);
        free(htable);
        for (int32_t wi = 0; wi < 2 * nvars + 4; wi++) free(watches[wi].data);
        free(watches);
        free(unit_cids.data);
        free(assign);
        free(trail);
        free(scratch_s);
        if (!ok_flag) return 1;
    }
    fflush(stdout);
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "Usage: %s <bwk_dp|rup>\n", argv[0]);
        return 1;
    }
#ifdef _WIN32
    /* Ensure binary mode on Windows if ever compiled natively */
    _setmode(_fileno(stdin), 0x8000);
    _setmode(_fileno(stdout), 0x8000);
#endif
    if (strcmp(argv[1], "bwk_dp") == 0) return run_bwk_dp_mode();
    if (strcmp(argv[1], "rup") == 0) return run_rup_mode();
    fprintf(stderr, "Unknown mode: %s\n", argv[1]);
    return 1;
}
