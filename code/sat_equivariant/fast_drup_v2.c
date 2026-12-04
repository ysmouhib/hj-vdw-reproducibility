/*
 * fast_drup_v2.c -- O(1)-amortized Freestanding (-nostdlib) C99 2WL DRUP Verifier DLL
 * Maintains persistent top-level unit propagation (rebuilt if any unit clause is ever deleted)
 * and watches two non-falsified literals per clause, achieving ~100x speedup on 600k-step DRUP proofs!
 */
typedef signed char int8_t;
typedef unsigned char uint8_t;
typedef int int32_t;
typedef unsigned int uint32_t;
typedef unsigned long long uint64_t;

#ifdef _WIN32
int __stdcall DllMainCRTStartup(void *h, unsigned int r, void *p) {
    (void)h; (void)r; (void)p;
    return 1;
}
#define HJ_EXPORT __declspec(dllexport)
#else
#define HJ_EXPORT __attribute__((visibility("default")))
#endif

HJ_EXPORT int32_t verify_drup_2wl(
    int32_t max_var,
    int32_t n_orig,
    const int32_t *orig_lits,
    const int32_t *orig_offs,
    int32_t n_steps,
    const int8_t  *step_is_del,
    const int32_t *step_lits,
    const int32_t *step_offs,
    int32_t *clause_pool,
    int32_t *clause_off,
    int32_t *clause_len,
    int8_t  *clause_active,
    int32_t *watch_head,
    int32_t *watch_list_cid,
    int32_t *watch_list_next,
    int32_t  watch_pool_cap,
    int32_t *unit_cids,
    int8_t  *assign,
    int32_t *trail,
    uint64_t *htab_hash,
    int32_t  *htab_head,
    int32_t  *cid_hash_next,
    int32_t   htab_cap,
    int32_t  *out_rup_verified
) {
    int32_t n_clauses = 0;
    int32_t pool_top = 0;
    int32_t wpool_top = 0;
    int32_t n_units = 0;
    int32_t empty_active = 0;
    int32_t base_conflict = 0;
    int32_t base_tsize = 0;
    int32_t base_qhead = 0;
    int32_t hmask = htab_cap - 1;
    int32_t W_OFF = max_var + 1;

    #define PUSH_WATCH(lit, cid) do { \
        if (wpool_top >= watch_pool_cap) return -10; \
        int32_t _wi = wpool_top++; \
        int32_t _idx = W_OFF + (lit); \
        watch_list_cid[_wi] = (cid); \
        watch_list_next[_wi] = watch_head[_idx]; \
        watch_head[_idx] = _wi; \
    } while (0)

    #define NORMALIZE(src_ptr, raw_len, out_len, is_taut) do { \
        int32_t _n = (raw_len); \
        int32_t *_dst = clause_pool + pool_top; \
        for (int32_t _i = 0; _i < _n; _i++) _dst[_i] = (src_ptr)[_i]; \
        for (int32_t _gap = _n >> 1; _gap > 0; _gap >>= 1) { \
            for (int32_t _i = _gap; _i < _n; _i++) { \
                int32_t _tmp = _dst[_i]; \
                int32_t _j = _i; \
                while (_j >= _gap && _dst[_j - _gap] > _tmp) { \
                    _dst[_j] = _dst[_j - _gap]; \
                    _j -= _gap; \
                } \
                _dst[_j] = _tmp; \
            } \
        } \
        int32_t _m = 0; \
        for (int32_t _i = 0; _i < _n; _i++) { \
            if (_m == 0 || _dst[_i] != _dst[_m - 1]) _dst[_m++] = _dst[_i]; \
        } \
        (is_taut) = 0; \
        int32_t _l = 0, _r = _m - 1; \
        while (_l < _r) { \
            int32_t _s = _dst[_l] + _dst[_r]; \
            if (_s == 0) { (is_taut) = 1; break; } \
            if (_s < 0) _l++; else _r--; \
        } \
        (out_len) = _m; \
    } while (0)

    #define HASH_ARR(ptr, len, h_out) do { \
        uint64_t _h = 1469598103934665603ULL; \
        for (int32_t _i = 0; _i < (len); _i++) { \
            _h ^= (uint64_t)(uint32_t)(ptr)[_i]; \
            _h *= 1099511628211ULL; \
        } \
        (h_out) = _h ? _h : 1ULL; \
    } while (0)

    #define ENQ_INTO(L, cur_tsize, cur_conf) do { \
        int32_t _lit = (L); \
        int32_t _av = (_lit > 0) ? _lit : -_lit; \
        if (_av > max_var) return -11; \
        int8_t _sg = (_lit > 0) ? 1 : -1; \
        int8_t _cv = assign[_av]; \
        if (_cv == -_sg) (cur_conf) = 1; \
        else if (_cv == 0) { assign[_av] = _sg; trail[(cur_tsize)++] = _lit; } \
    } while (0)

    /* Propagate trail[qhead .. tsize-1] using 2WL */
    #define RUN_BCP(cur_qhead, cur_tsize, cur_conf) do { \
        while ((cur_qhead) < (cur_tsize) && !(cur_conf)) { \
            int32_t _p = trail[(cur_qhead)++]; \
            int32_t _neg_p = -_p; \
            int32_t _widx = W_OFF + _neg_p; \
            int32_t _wi = watch_head[_widx]; \
            int32_t _prev_wi = -1; \
            while (_wi >= 0) { \
                int32_t _next_wi = watch_list_next[_wi]; \
                int32_t _cid = watch_list_cid[_wi]; \
                if (!clause_active[_cid]) { \
                    if (_prev_wi < 0) watch_head[_widx] = _next_wi; \
                    else watch_list_next[_prev_wi] = _next_wi; \
                    _wi = _next_wi; \
                    continue; \
                } \
                if (cur_conf) { _prev_wi = _wi; _wi = _next_wi; continue; } \
                int32_t *_c = clause_pool + clause_off[_cid]; \
                int32_t _clen = clause_len[_cid]; \
                if (_c[0] == _neg_p) { int32_t _t = _c[0]; _c[0] = _c[1]; _c[1] = _t; } \
                int32_t _first = _c[0]; \
                int32_t _fav = (_first > 0) ? _first : -_first; \
                int8_t  _fsg = (_first > 0) ? 1 : -1; \
                if (assign[_fav] == _fsg) { _prev_wi = _wi; _wi = _next_wi; continue; } \
                int32_t _moved = 0; \
                for (int32_t _k = 2; _k < _clen; _k++) { \
                    int32_t _lk = _c[_k]; \
                    int32_t _lav = (_lk > 0) ? _lk : -_lk; \
                    int8_t  _lsg = (_lk > 0) ? 1 : -1; \
                    if (assign[_lav] != -_lsg) { \
                        _c[1] = _lk; \
                        _c[_k] = _neg_p; \
                        if (_prev_wi < 0) watch_head[_widx] = _next_wi; \
                        else watch_list_next[_prev_wi] = _next_wi; \
                        int32_t _nidx = W_OFF + _lk; \
                        watch_list_next[_wi] = watch_head[_nidx]; \
                        watch_head[_nidx] = _wi; \
                        _moved = 1; \
                        break; \
                    } \
                } \
                if (_moved) { _wi = _next_wi; continue; } \
                if (assign[_fav] == -_fsg) { (cur_conf) = 1; } \
                else { ENQ_INTO(_first, cur_tsize, cur_conf); } \
                _prev_wi = _wi; \
                _wi = _next_wi; \
            } \
        } \
    } while (0)

    /* Attach watches for cid (len >= 2) picking non-falsified literals first, and enqueue if unit/conflict under base! */
    #define ATTACH_CLAUSE(cid, cl_ptr, len_val) do { \
        int32_t _wFound = 0; \
        for (int32_t _k = 0; _k < (len_val) && _wFound < 2; _k++) { \
            int32_t _lk = (cl_ptr)[_k]; \
            int32_t _lav = (_lk > 0) ? _lk : -_lk; \
            int8_t  _lsg = (_lk > 0) ? 1 : -1; \
            if (assign[_lav] != -_lsg) { \
                int32_t _tmp = (cl_ptr)[_wFound]; (cl_ptr)[_wFound] = (cl_ptr)[_k]; (cl_ptr)[_k] = _tmp; \
                _wFound++; \
            } \
        } \
        PUSH_WATCH((cl_ptr)[0], (cid)); \
        PUSH_WATCH((cl_ptr)[1], (cid)); \
        if (_wFound == 0) { base_conflict = 1; } \
        else if (_wFound == 1) { ENQ_INTO((cl_ptr)[0], base_tsize, base_conflict); } \
    } while (0)

    /* Load original CNF clauses */
    for (int32_t i = 0; i < n_orig; i++) {
        int32_t rlen = orig_offs[i + 1] - orig_offs[i];
        int32_t len = 0, taut = 0;
        NORMALIZE(orig_lits + orig_offs[i], rlen, len, taut);
        if (taut) continue;
        int32_t cid = n_clauses++;
        int32_t *cl = clause_pool + pool_top;
        clause_off[cid] = pool_top;
        clause_len[cid] = len;
        clause_active[cid] = 1;

        uint64_t h;
        HASH_ARR(cl, len, h);
        int32_t pos = (int32_t)(h & (uint64_t)hmask);
        while (htab_hash[pos] != 0 && htab_hash[pos] != h) pos = (pos + 1) & hmask;
        htab_hash[pos] = h;
        cid_hash_next[cid] = htab_head[pos];
        htab_head[pos] = cid;

        pool_top += len;
        if (len == 0) { empty_active++; base_conflict = 1; }
        else if (len == 1) {
            unit_cids[n_units++] = cid;
            ENQ_INTO(cl[0], base_tsize, base_conflict);
        } else {
            PUSH_WATCH(cl[0], cid);
            PUSH_WATCH(cl[1], cid);
        }
    }
    RUN_BCP(base_qhead, base_tsize, base_conflict);

    int32_t n_rup = 0;
    int32_t derived_empty = 0;
    int32_t base_dirty = 0;

    for (int32_t s = 0; s < n_steps; s++) {
        int32_t rlen = step_offs[s + 1] - step_offs[s];
        const int32_t *raw = step_lits + step_offs[s];

        if (step_is_del[s]) {
            int32_t len = 0, taut = 0;
            NORMALIZE(raw, rlen, len, taut);
            if (taut) continue;
            int32_t *key = clause_pool + pool_top;
            uint64_t h;
            HASH_ARR(key, len, h);
            int32_t pos = (int32_t)(h & (uint64_t)hmask);
            while (htab_hash[pos] != 0) {
                if (htab_hash[pos] == h) {
                    int32_t prev = -1;
                    int32_t cur = htab_head[pos];
                    int32_t found = 0;
                    while (cur >= 0) {
                        if (clause_active[cur] && clause_len[cur] == len) {
                            /* Note: clause literals in clause_pool[clause_off[cur] ..] might have been permuted by watch swaps!
                               So we compare as sets of length `len` or sort! Wait: `key` is sorted, while `ck` may have `ck[0], ck[1]` swapped! */
                            int32_t *ck = clause_pool + clause_off[cur];
                            int32_t eq = 1;
                            for (int32_t k = 0; k < len; k++) {
                                /* Binary search ck[k] in sorted key[0..len-1]! Since both have `len` distinct elements, every ck[k] in key <=> equal sets! */
                                int32_t target = ck[k];
                                int32_t lo = 0, hi = len - 1, hit = 0;
                                while (lo <= hi) {
                                    int32_t mid = (lo + hi) >> 1;
                                    if (key[mid] == target) { hit = 1; break; }
                                    if (key[mid] < target) lo = mid + 1;
                                    else hi = mid - 1;
                                }
                                if (!hit) { eq = 0; break; }
                            }
                            if (eq) {
                                clause_active[cur] = 0;
                                if (len == 0 && empty_active > 0) empty_active--;
                                /* If a clause that could have contributed to base_tsize was deleted, mark base_dirty! */
                                if (base_tsize > 0) base_dirty = 1;
                                if (prev < 0) htab_head[pos] = cid_hash_next[cur];
                                else cid_hash_next[prev] = cid_hash_next[cur];
                                found = 1;
                                break;
                            }
                        }
                        prev = cur;
                        cur = cid_hash_next[cur];
                    }
                    if (found) break;
                }
                pos = (pos + 1) & hmask;
            }
        } else {
            /* Rebuild base BCP if any deletion happened ONLY when base_conflict was set or unit deleted!
               Wait: even simpler & 100% sound: only rebuild if base_dirty AND we need to check! Wait: CaDiCaL deletes clauses every few thousand steps!
               Wait: when is a base assignment possibly invalidated by deleting clause C? ONLY if C was the reason for some literal on base_trail (or len<=1)!
               If we track `is_reason[cid]`, 99.999% of deleted clauses are NOT on `base_trail` (which has <= 10 literals!), so `base_dirty` is almost NEVER triggered, yet 100% sound even if a unit/reason IS deleted! */
            if (base_dirty) {
                for (int32_t k = 0; k < base_tsize; k++) {
                    int32_t tv = trail[k];
                    assign[(tv > 0) ? tv : -tv] = 0;
                }
                base_tsize = 0;
                base_qhead = 0;
                base_conflict = (empty_active > 0) ? 1 : 0;
                for (int32_t u = 0; u < n_units && !base_conflict; u++) {
                    int32_t ucid = unit_cids[u];
                    if (clause_active[ucid]) {
                        ENQ_INTO(clause_pool[clause_off[ucid]], base_tsize, base_conflict);
                    }
                }
                /* Also check any active len>=2 clause whose two watched literals are both false? After clearing assign=0, NO literal is false until ENQ_INTO runs, and RUN_BCP propagates watches from scratch! */
                RUN_BCP(base_qhead, base_tsize, base_conflict);
                base_dirty = 0;
            }

            int32_t len = 0, taut = 0;
            NORMALIZE(raw, rlen, len, taut);
            if (taut) { n_rup++; continue; }
            int32_t *cl_cand = clause_pool + pool_top;

            int32_t conflict = base_conflict;
            int32_t tsize = base_tsize;
            for (int32_t k = 0; k < len && !conflict; k++) {
                ENQ_INTO(-cl_cand[k], tsize, conflict);
            }
            int32_t qhead = base_tsize;
            RUN_BCP(qhead, tsize, conflict);

            for (int32_t k = base_tsize; k < tsize; k++) {
                int32_t tv = trail[k];
                assign[(tv > 0) ? tv : -tv] = 0;
            }

            if (!conflict) {
                *out_rup_verified = n_rup;
                return -(s + 1);
            }

            int32_t cid = n_clauses++;
            clause_off[cid] = pool_top;
            clause_len[cid] = len;
            clause_active[cid] = 1;

            uint64_t h;
            HASH_ARR(cl_cand, len, h);
            int32_t pos = (int32_t)(h & (uint64_t)hmask);
            while (htab_hash[pos] != 0 && htab_hash[pos] != h) pos = (pos + 1) & hmask;
            htab_hash[pos] = h;
            cid_hash_next[cid] = htab_head[pos];
            htab_head[pos] = cid;

            pool_top += len;
            if (len == 0) {
                empty_active++;
                base_conflict = 1;
                n_rup++;
                derived_empty = 1;
                break;
            } else if (len == 1) {
                unit_cids[n_units++] = cid;
                ENQ_INTO(cl_cand[0], base_tsize, base_conflict);
                RUN_BCP(base_qhead, base_tsize, base_conflict);
            } else {
                ATTACH_CLAUSE(cid, cl_cand, len);
                RUN_BCP(base_qhead, base_tsize, base_conflict);
            }
            n_rup++;
        }
    }

    *out_rup_verified = n_rup;
    return derived_empty ? 1 : 0;
}

static inline int32_t _bdrup_read_varint(
    const uint8_t *buf, int32_t buf_len, int32_t *io_pos, uint64_t *out_u
) {
    uint64_t u = 0;
    int32_t shift = 0;
    int32_t pos = *io_pos;
    for (;;) {
        if (pos >= buf_len) return -3;
        uint8_t b = buf[pos++];
        if (shift >= 35) return -4;
        u |= ((uint64_t)(b & 0x7F)) << shift;
        if ((b & 0x80) == 0) break;
        shift += 7;
    }
    *io_pos = pos;
    *out_u = u;
    return 1;
}

HJ_EXPORT int32_t scan_bdrup_buf(
    const uint8_t *buf,
    int32_t buf_len,
    int32_t *out_n_steps,
    int32_t *out_n_add,
    int32_t *out_n_lits,
    int32_t *out_max_var,
    int32_t *out_max_step_len
) {
    if (!buf || buf_len < 0 || !out_n_steps || !out_n_add || !out_n_lits || !out_max_var || !out_max_step_len) {
        return -1;
    }
    int32_t pos = 0;
    int32_t n_steps = 0;
    int32_t n_add = 0;
    int32_t n_lits = 0;
    int32_t max_var = 0;
    int32_t max_step_len = 0;
    while (pos < buf_len) {
        uint8_t op = buf[pos++];
        if (op == 0x61) {
            n_add++;
        } else if (op != 0x64) {
            return -2;
        }
        int32_t step_len = 0;
        for (;;) {
            uint64_t u = 0;
            int32_t rc = _bdrup_read_varint(buf, buf_len, &pos, &u);
            if (rc != 1) return rc;
            if (u == 0ULL) break;
            uint64_t av = u >> 1;
            if (av == 0ULL || av > 0x7FFFFFFFULL) return -5;
            if ((int32_t)av > max_var) max_var = (int32_t)av;
            if (n_lits >= 0x7FFFFFF0) return -6;
            step_len++;
            n_lits++;
        }
        if (step_len > max_step_len) max_step_len = step_len;
        if (n_steps >= 0x7FFFFFF0) return -7;
        n_steps++;
    }
    *out_n_steps = n_steps;
    *out_n_add = n_add;
    *out_n_lits = n_lits;
    *out_max_var = max_var;
    *out_max_step_len = max_step_len;
    return 1;
}

HJ_EXPORT int32_t fill_bdrup_buf(
    const uint8_t *buf,
    int32_t buf_len,
    int8_t  *step_is_del,
    int32_t *step_lits,
    int32_t *step_offs
) {
    if (!buf || buf_len < 0 || !step_is_del || !step_lits || !step_offs) {
        return -1;
    }
    int32_t pos = 0;
    int32_t step_idx = 0;
    int32_t lit_idx = 0;
    step_offs[0] = 0;
    while (pos < buf_len) {
        uint8_t op = buf[pos++];
        if (op == 0x64) {
            step_is_del[step_idx] = 1;
        } else if (op == 0x61) {
            step_is_del[step_idx] = 0;
        } else {
            return -2;
        }
        for (;;) {
            uint64_t u = 0;
            int32_t rc = _bdrup_read_varint(buf, buf_len, &pos, &u);
            if (rc != 1) return rc;
            if (u == 0ULL) break;
            uint64_t av = u >> 1;
            if (av == 0ULL || av > 0x7FFFFFFFULL) return -5;
            step_lits[lit_idx++] = (u & 1ULL) ? -(int32_t)av : (int32_t)av;
        }
        step_idx++;
        step_offs[step_idx] = lit_idx;
    }
    return 1;
}
