/*
 * c99_search_kernels.c -- Freestanding pure C99 search kernels (zero libc dependencies),
 * compiled via Lean 4's bundled clang.exe (-O3 -fno-builtin -shared -nostdlib) and called
 * through Python ctypes on caller-allocated NumPy buffers.
 *
 * Kernels:
 *   1. search_pr_block: Breakout-weighted 1-swap tabu search for Lemma 4.3 m(0)-invariant
 *      power-residue polychromatic blocks (h in {3..8}, sym=0 unconstrained or sym=1 paired).
 *   2. search_rabung_r_prefix: Word-parallel 64-bit bitset-prefix + exhaustive tail completion
 *      for Generalized Rabung sets (R) across arbitrary r >= 2, using double-buffered period
 *      bitsets M_c = {x in F_p : x == 0 or chi(x) == c}.
 *
 * Author: Younes Mouhib (Independent Researcher, ysmouhib@gmail.com)
 */

typedef signed char        i8;
typedef unsigned char      u8;
typedef int                i32;
typedef unsigned int       u32;
typedef long long          i64;
typedef unsigned long long u64;

int DllMainCRTStartup(void *hinst, unsigned reason, void *reserved) {
    (void)hinst;
    (void)reason;
    (void)reserved;
    return 1;
}

static inline u64 xorshift64(u64 *state) {
    u64 x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    return x;
}

/*
 * search_pr_block:
 *   q, h, t, sym: parameters (sym=1 enforces antipodal pairs s, q-s when q%12==7, h==6).
 *   chi:          u8[q], chi[0] = 255, chi[x] = ind_g(x) % h for 1 <= x < q.
 *   max_iters:    tabu/breakout steps.
 *   cand_k:       number of random add candidates per step (0 -> all non-S).
 *   S_out:        i32[t] initial/output set (caller-allocated).
 *   Scratch buffers (caller-allocated, all zero-initialized inside C):
 *     in_S:       i32[q]
 *     cnt:        i32[q * h]
 *     weight:     i32[q]
 *     tabu:       i32[q]
 *     miss_mask:  u8[q]    (cur missing bitmask per y)
 *     no_rem_mask:u8[q]    (missing bitmask after removing s_rem)
 *     bad_list:   i32[q]
 *   Returns min unweighted bad translate count observed (0 => exact Lemma 4.3 block in S_out!).
 */
__declspec(dllexport) i32 search_pr_block(
    i32 q,
    i32 h,
    i32 t,
    i32 sym,
    const u8 *chi,
    i32 max_iters,
    i32 cand_k,
    u64 seed,
    i32 *S_out,
    i32 *in_S,
    i32 *cnt,
    i32 *weight,
    i32 *tabu,
    u8 *miss_mask,
    u8 *no_rem_mask,
    i32 *bad_list
) {
    u64 rng = seed ? seed : 88172645463325252ULL;
    u32 full_mask = (1u << h) - 1u;

    for (i32 i = 0; i < q; ++i) {
        in_S[i] = 0;
        weight[i] = 1;
        tabu[i] = 0;
        for (i32 c = 0; c < h; ++c) cnt[i * h + c] = 0;
    }

    i32 cur_t = 0;
    if (sym) {
        if (t & 1) {
            S_out[cur_t++] = 0;
            in_S[0] = 1;
        }
        while (cur_t < t) {
            i32 x = (i32)(xorshift64(&rng) % (u64)(q - 1)) + 1;
            if (!in_S[x] && x != q - x && !in_S[q - x]) {
                S_out[cur_t++] = x;
                S_out[cur_t++] = q - x;
                in_S[x] = 1;
                in_S[q - x] = 1;
            }
        }
    } else {
        while (cur_t < t) {
            i32 x = (i32)(xorshift64(&rng) % (u64)q);
            if (!in_S[x]) {
                S_out[cur_t++] = x;
                in_S[x] = 1;
            }
        }
    }

    for (i32 j = 0; j < t; ++j) {
        i32 s = S_out[j];
        for (i32 y = 0; y < q; ++y) {
            i32 z = y + s;
            if (z >= q) z -= q;
            u8 c = chi[z];
            if (c < (u8)h) cnt[y * h + c] += 1;
        }
    }

    i32 best_bad = q + 1;
    i64 cur_wpen = 0;
    for (i32 y = 0; y < q; ++y) {
        u8 mm = 0;
        for (i32 c = 0; c < h; ++c) {
            if (cnt[y * h + c] == 0) mm |= (u8)(1u << c);
        }
        miss_mask[y] = mm;
        if (mm) cur_wpen += weight[y];
    }

    i32 no_imp = 0;
    i32 tabu_len = (q > 400) ? 14 : 8;

    for (i32 it = 0; it < max_iters; ++it) {
        i32 unwt_bad = 0;
        for (i32 y = 0; y < q; ++y) {
            if (miss_mask[y]) unwt_bad += 1;
        }
        if (unwt_bad < best_bad) {
            best_bad = unwt_bad;
            if (best_bad == 0) return 0;
        }

        /* Choose removal index in S (or pair if sym) */
        i32 rem_start = (sym && (t & 1)) ? 1 : 0;
        i32 n_choices = sym ? ((t - rem_start) / 2) : (t - rem_start);
        i32 best_idx = rem_start + 2 * (sym ? (i32)(xorshift64(&rng) % (u64)n_choices) : 0);
        if (!sym) best_idx = rem_start + (i32)(xorshift64(&rng) % (u64)n_choices);

        /* Also inspect 3 random removable slots and pick the least damaging removal */
        i64 best_rem_pen = (1LL << 60);
        for (i32 k = 0; k < 3; ++k) {
            i32 idx = rem_start + (sym ? 2 * (i32)(xorshift64(&rng) % (u64)n_choices)
                                       : (i32)(xorshift64(&rng) % (u64)n_choices));
            i32 s1 = S_out[idx];
            i32 s2 = sym ? S_out[idx + 1] : -1;
            i64 add_pen = 0;
            for (i32 y = 0; y < q; ++y) {
                if (miss_mask[y]) continue;
                i32 z1 = y + s1;
                if (z1 >= q) z1 -= q;
                u8 c1 = chi[z1];
                if (!sym) {
                    if (c1 < (u8)h && cnt[y * h + c1] == 1) add_pen += weight[y];
                } else {
                    i32 z2 = y + s2;
                    if (z2 >= q) z2 -= q;
                    u8 c2 = chi[z2];
                    if ((c1 < (u8)h && cnt[y * h + c1] == (1 + (c1 == c2))) ||
                        (c2 < (u8)h && cnt[y * h + c2] == (1 + (c1 == c2)))) {
                        add_pen += weight[y];
                    }
                }
            }
            if (add_pen < best_rem_pen) {
                best_rem_pen = add_pen;
                best_idx = idx;
            }
        }

        i32 s_rem1 = S_out[best_idx];
        i32 s_rem2 = sym ? S_out[best_idx + 1] : -1;

        /* Compute missing masks without s_rem1 (and s_rem2 if sym) */
        i32 n_bad_wo = 0;
        i64 base_pen = 0;
        for (i32 y = 0; y < q; ++y) {
            u8 mm = miss_mask[y];
            i32 z1 = y + s_rem1;
            if (z1 >= q) z1 -= q;
            u8 c1 = chi[z1];
            if (!sym) {
                if (c1 < (u8)h && cnt[y * h + c1] == 1) mm |= (u8)(1u << c1);
            } else {
                i32 z2 = y + s_rem2;
                if (z2 >= q) z2 -= q;
                u8 c2 = chi[z2];
                if (c1 == c2) {
                    if (c1 < (u8)h && cnt[y * h + c1] == 2) mm |= (u8)(1u << c1);
                } else {
                    if (c1 < (u8)h && cnt[y * h + c1] == 1) mm |= (u8)(1u << c1);
                    if (c2 < (u8)h && cnt[y * h + c2] == 1) mm |= (u8)(1u << c2);
                }
            }
            no_rem_mask[y] = mm;
            if (mm) {
                bad_list[n_bad_wo++] = y;
                base_pen += weight[y];
            }
        }

        i32 best_cand = -1;
        i64 best_gain = -(1LL << 60);
        i32 n_eval = (cand_k <= 0 || (q <= 600 && unwt_bad <= 3)) ? q : cand_k;
        i32 all_mode = (n_eval == q);

        for (i32 ci = 0; ci < n_eval; ++ci) {
            i32 x = all_mode ? ci : (i32)(xorshift64(&rng) % (u64)q);
            if (in_S[x]) continue;
            if (sym) {
                if (x == 0 || x > q / 2 || in_S[q - x]) continue;
            }
            if (tabu[x] > it && !all_mode) continue;

            i64 gain = 0;
            i32 x2 = sym ? (q - x) : -1;
            for (i32 bi = 0; bi < n_bad_wo; ++bi) {
                i32 y = bad_list[bi];
                u8 need = no_rem_mask[y];
                u8 hit = 0;
                i32 z1 = y + x;
                if (z1 >= q) z1 -= q;
                u8 c1 = chi[z1];
                if (c1 < (u8)h) hit |= (u8)(1u << c1);
                if (sym) {
                    i32 z2 = y + x2;
                    if (z2 >= q) z2 -= q;
                    u8 c2 = chi[z2];
                    if (c2 < (u8)h) hit |= (u8)(1u << c2);
                }
                if ((need & ~hit) == 0) gain += weight[y];
            }
            if (gain > best_gain) {
                best_gain = gain;
                best_cand = x;
                if (base_pen - gain == 0) break; /* zero weighted penalty -> exact solution! */
            }
        }

        if (best_cand < 0) {
            /* Fallback ignoring tabu */
            for (i32 ci = 0; ci < 64; ++ci) {
                i32 x = (i32)(xorshift64(&rng) % (u64)q);
                if (in_S[x]) continue;
                if (sym && (x == 0 || in_S[q - x])) continue;
                best_cand = x;
                best_gain = 0;
                break;
            }
        }
        if (best_cand < 0) continue;

        i64 new_pen = base_pen - best_gain;
        if (new_pen < cur_wpen) {
            no_imp = 0;
        } else {
            no_imp += 1;
        }
        cur_wpen = new_pen;

        /* Apply swap */
        in_S[s_rem1] = 0;
        tabu[s_rem1] = it + tabu_len;
        if (sym) {
            in_S[s_rem2] = 0;
            tabu[s_rem2] = it + tabu_len;
        }
        S_out[best_idx] = best_cand;
        in_S[best_cand] = 1;
        i32 c2_add = sym ? (q - best_cand) : -1;
        if (sym) {
            S_out[best_idx + 1] = c2_add;
            in_S[c2_add] = 1;
        }

        for (i32 y = 0; y < q; ++y) {
            i32 zr1 = y + s_rem1;
            if (zr1 >= q) zr1 -= q;
            u8 cr1 = chi[zr1];
            if (cr1 < (u8)h) cnt[y * h + cr1] -= 1;

            i32 za1 = y + best_cand;
            if (za1 >= q) za1 -= q;
            u8 ca1 = chi[za1];
            if (ca1 < (u8)h) cnt[y * h + ca1] += 1;

            if (sym) {
                i32 zr2 = y + s_rem2;
                if (zr2 >= q) zr2 -= q;
                u8 cr2 = chi[zr2];
                if (cr2 < (u8)h) cnt[y * h + cr2] -= 1;

                i32 za2 = y + c2_add;
                if (za2 >= q) za2 -= q;
                u8 ca2 = chi[za2];
                if (ca2 < (u8)h) cnt[y * h + ca2] += 1;
            }

            u8 mm = 0;
            for (i32 c = 0; c < h; ++c) {
                if (cnt[y * h + c] == 0) mm |= (u8)(1u << c);
            }
            miss_mask[y] = mm;
        }

        /* Breakout weights on plateau */
        if (no_imp >= 25) {
            no_imp = 0;
            cur_wpen = 0;
            for (i32 y = 0; y < q; ++y) {
                if (miss_mask[y]) weight[y] += 1;
                if (miss_mask[y]) cur_wpen += weight[y];
            }
        }
    }
    return best_bad;
}


/* Helper: double-buffered rotated intersection I_dst = I_src & rot(M_dbl, s) */
static i32 intersect_rot(
    i32 nwords,
    u64 last_mask,
    const u64 *I_src,
    const u64 *M_dbl,
    i32 s,
    u64 *I_dst
) {
    i32 w0 = s >> 6;
    i32 sh = s & 63;
    i64 pop = 0;
    if (sh == 0) {
        for (i32 j = 0; j < nwords; ++j) {
            u64 v = I_src[j] & M_dbl[w0 + j];
            if (j == nwords - 1) v &= last_mask;
            I_dst[j] = v;
            pop += __builtin_popcountll(v);
        }
    } else {
        i32 rsh = 64 - sh;
        for (i32 j = 0; j < nwords; ++j) {
            u64 mword = (M_dbl[w0 + j] >> sh) | (M_dbl[w0 + j + 1] << rsh);
            u64 v = I_src[j] & mword;
            if (j == nwords - 1) v &= last_mask;
            I_dst[j] = v;
            pop += __builtin_popcountll(v);
        }
    }
    return (i32)pop;
}

static i32 pop_rot_only(
    i32 nwords,
    u64 last_mask,
    const u64 *I_src,
    const u64 *M_dbl,
    i32 s
) {
    i32 w0 = s >> 6;
    i32 sh = s & 63;
    i64 pop = 0;
    if (sh == 0) {
        for (i32 j = 0; j < nwords; ++j) {
            u64 v = I_src[j] & M_dbl[w0 + j];
            if (j == nwords - 1) v &= last_mask;
            pop += __builtin_popcountll(v);
        }
    } else {
        i32 rsh = 64 - sh;
        for (i32 j = 0; j < nwords; ++j) {
            u64 mword = (M_dbl[w0 + j] >> sh) | (M_dbl[w0 + j + 1] << rsh);
            u64 v = I_src[j] & mword;
            if (j == nwords - 1) v &= last_mask;
            pop += __builtin_popcountll(v);
        }
    }
    return (i32)pop;
}

static i32 extract_bits(i32 nwords, const u64 *I_buf, i32 *out, i32 cap) {
    i32 n = 0;
    for (i32 j = 0; j < nwords; ++j) {
        u64 w = I_buf[j];
        while (w) {
            i32 b = __builtin_ctzll(w);
            if (n < cap) out[n++] = (j << 6) + b;
            w &= w - 1;
        }
    }
    return n;
}

/*
 * search_rabung_r_prefix:
 *   Finds a valid Generalized Rabung set S = {0, 1, s_2, ..., s_{t-1}} of size t >= 4
 *   modulo prime p for r colors (chi[x] in 0..r-1 for x >= 1, chi[0] = 255).
 *   M_dbl: flattened u64[r * (2 * nwords + 2)], where each block of stride m_stride = 2*nwords+2
 *          holds the double-buffered bitset of {x in F_p : x == 0 or chi[x] == c}.
 *   Work buffers allocated by Python:
 *     I_cur:  u64[r * nwords]
 *     I_next: u64[r * nwords]
 *     surv:   i32[r * surv_cap]
 *     surv_n: i32[r]
 *     cand_z_buf: i32[cand_k + 4]
 *   Returns 1 if found (stored in S_out[0..t-1]), 0 otherwise (best min_rem stored in min_rem_out).
 */
__declspec(dllexport) i32 search_rabung_r_prefix(
    i32 p,
    i32 r,
    i32 t,
    i32 nwords,
    i32 m_stride,
    const u8 *chi,
    const u64 *M_dbl,
    i32 max_trials,
    i32 cand_k,
    i32 max_penult_tests,
    i32 max_final_bad,
    u64 seed,
    i32 *S_out,
    u64 *I_cur,
    u64 *I_next,
    i32 *surv,
    i32 *surv_n,
    i32 surv_cap,
    i32 *min_rem_out
) {
    u64 rng = seed ? seed : 12345678987654321ULL;
    i32 rem_bits = p & 63;
    u64 last_mask = (rem_bits == 0) ? (~0ULL) : ((1ULL << rem_bits) - 1ULL);
    i32 min_rem = p;

    for (i32 tr = 0; tr < max_trials; ++tr) {
        S_out[0] = 0;
        S_out[1] = 1;
        for (i32 c = 0; c < r; ++c) {
            const u64 *Mc = M_dbl + (i64)c * m_stride;
            u64 *Ic = I_cur + (i64)c * nwords;
            for (i32 j = 0; j < nwords; ++j) Ic[j] = Mc[j];
            intersect_rot(nwords, last_mask, Ic, Mc, 1, Ic);
        }

        /* Step 1: Greedy prefix down to size t - 2 */
        for (i32 pos = 2; pos < t - 2; ++pos) {
            i32 best_z = -1;
            i32 best_sc = (1 << 30);
            for (i32 k = 0; k < cand_k; ++k) {
                i32 z;
                for (;;) {
                    z = (i32)(xorshift64(&rng) % (u64)(p - 2)) + 2;
                    i32 dup = 0;
                    for (i32 u = 0; u < pos; ++u) {
                        if (S_out[u] == z) { dup = 1; break; }
                    }
                    if (!dup) break;
                }
                i32 sc = 0;
                for (i32 c = 0; c < r; ++c) {
                    const u64 *Mc = M_dbl + (i64)c * m_stride;
                    const u64 *Ic = I_cur + (i64)c * nwords;
                    sc += pop_rot_only(nwords, last_mask, Ic, Mc, z);
                    if (sc >= best_sc) break;
                }
                if (sc < best_sc) {
                    best_sc = sc;
                    best_z = z;
                }
            }
            if (best_z < 0) break;
            S_out[pos] = best_z;
            for (i32 c = 0; c < r; ++c) {
                const u64 *Mc = M_dbl + (i64)c * m_stride;
                u64 *Ic = I_cur + (i64)c * nwords;
                intersect_rot(nwords, last_mask, Ic, Mc, best_z, Ic);
            }
        }

        i32 tot_rem = 0;
        for (i32 c = 0; c < r; ++c) {
            const u64 *Ic = I_cur + (i64)c * nwords;
            i32 pop = 0;
            for (i32 j = 0; j < nwords; ++j) pop += __builtin_popcountll(Ic[j]);
            tot_rem += pop;
        }
        if (tot_rem < min_rem) min_rem = tot_rem;
        if (tot_rem > r * surv_cap) continue;

        /* Extract sparse survivors for fast penultimate + final sweep */
        for (i32 c = 0; c < r; ++c) {
            const u64 *Ic = I_cur + (i64)c * nwords;
            surv_n[c] = extract_bits(nwords, Ic, surv + (i64)c * surv_cap, surv_cap);
        }

        /* Try penultimate z with fast early-exit on nb_tot > cap_nb */
        i32 cap_nb = (max_final_bad > 0 && max_final_bad <= 250) ? max_final_bad : 250;
        i32 scan_all = (max_penult_tests <= 0 || p - 2 <= max_penult_tests);
        i32 n_pen = scan_all ? (p - 2) : max_penult_tests;
        i32 z_base = scan_all ? 2 : (i32)(xorshift64(&rng) % (u64)p);
        for (i32 pi = 0; pi < n_pen; ++pi) {
            i32 z = scan_all ? (2 + pi) : (z_base + pi);
            if (!scan_all && z >= p) z -= p;
            if (z < 2) continue;
            i32 dup = 0;
            for (i32 u = 0; u < t - 2; ++u) {
                if (S_out[u] == z) { dup = 1; break; }
            }
            if (dup) continue;

            i32 bad_y_buf[260];
            i32 nb_tot = 0;
            i32 overflow = 0;
            for (i32 c = 0; c < r; ++c) {
                const i32 *sc = surv + (i64)c * surv_cap;
                i32 sn = surv_n[c];
                for (i32 si = 0; si < sn; ++si) {
                    i32 y = sc[si];
                    i32 yz = y + z;
                    if (yz >= p) yz -= p;
                    if (yz == 0 || chi[yz] == (u8)c) {
                        if (nb_tot >= cap_nb) { overflow = 1; break; }
                        bad_y_buf[nb_tot] = y;
                        I_next[nb_tot] = (u64)c;
                        nb_tot++;
                    }
                }
                if (overflow) break;
            }
            if (overflow) continue;
            if (nb_tot == 0) {
                /* Even better: t-1 elements already succeeded! Pick any valid t-th element. */
                for (i32 w = 2; w < p; ++w) {
                    i32 d2 = (w == z);
                    for (i32 u = 0; u < t - 2; ++u) if (S_out[u] == w) { d2 = 1; break; }
                    if (!d2) {
                        S_out[t - 2] = z;
                        S_out[t - 1] = w;
                        *min_rem_out = 0;
                        return 1;
                    }
                }
            }

            /* Quick scan over final element w = 2..p-1 */
            for (i32 w = 2; w < p; ++w) {
                i32 d2 = (w == z);
                for (i32 u = 0; u < t - 2; ++u) if (S_out[u] == w) { d2 = 1; break; }
                if (d2) continue;
                i32 ok = 1;
                for (i32 bi = 0; bi < nb_tot; ++bi) {
                    i32 yw = bad_y_buf[bi] + w;
                    if (yw >= p) yw -= p;
                    if (yw == 0 || chi[yw] == (u8)I_next[bi]) {
                        ok = 0;
                        break;
                    }
                }
                if (ok) {
                    S_out[t - 2] = z;
                    S_out[t - 1] = w;
                    *min_rem_out = 0;
                    return 1;
                }
            }
        }
    }
    *min_rem_out = min_rem;
    return 0;
}

/*
 * search_rabung_tabu:
 *   Breakout-weighted 1-swap tabu search for Generalized Rabung Condition (R)
 *   for ANY r >= 2 (fixes S[0] = 0, S[1] = 1 WLOG so parity {0, 1} is automatic).
 *   Translate y in F_p is valid iff >= 2 distinct nonzero colors appear in chi[(y + S) % p].
 *   no_rem_state[y] = 255 (already valid before add), 254 (empty, needs 2 elems),
 *                     or c in 0..r-1 (currently has ONLY color c -> fixed by any s_add with chi[(y+s)%p] != c, 255).
 *   Scratch buffers same sizing as search_pr_block (h -> r).
 */
__declspec(dllexport) i32 search_rabung_tabu(
    i32 p,
    i32 r,
    i32 t,
    const u8 *chi,
    i32 max_iters,
    i32 cand_k,
    u64 seed,
    i32 *S_out,
    i32 *in_S,
    i32 *cnt,
    i32 *weight,
    i32 *tabu,
    u8 *bad_flag,
    u8 *no_rem_state,
    i32 *bad_list
) {
    u64 rng = seed ? seed : 98765432101234567ULL;
    for (i32 i = 0; i < p; ++i) {
        in_S[i] = 0;
        weight[i] = 1;
        tabu[i] = 0;
        for (i32 c = 0; c < r; ++c) cnt[i * r + c] = 0;
    }

    S_out[0] = 0; S_out[1] = 1;
    in_S[0] = 1; in_S[1] = 1;
    i32 cur_t = 2;
    while (cur_t < t) {
        i32 x = (i32)(xorshift64(&rng) % (u64)(p - 2)) + 2;
        if (!in_S[x]) {
            S_out[cur_t++] = x;
            in_S[x] = 1;
        }
    }

    for (i32 j = 0; j < t; ++j) {
        i32 s = S_out[j];
        for (i32 y = 0; y < p; ++y) {
            i32 z = y + s;
            if (z >= p) z -= p;
            u8 c = chi[z];
            if (c < (u8)r) cnt[y * r + c] += 1;
        }
    }

    i32 best_bad = p + 1;
    i64 cur_wpen = 0;
    for (i32 y = 0; y < p; ++y) {
        u32 pm = 0;
        for (i32 c = 0; c < r; ++c) if (cnt[y * r + c] > 0) pm |= (1u << c);
        u8 bad = ((pm & (pm - 1u)) == 0) ? 1 : 0;
        bad_flag[y] = bad;
        if (bad) cur_wpen += weight[y];
    }

    i32 no_imp = 0;
    i32 tabu_len = (p > 2000) ? 16 : 9;

    for (i32 it = 0; it < max_iters; ++it) {
        i32 unwt_bad = 0;
        for (i32 y = 0; y < p; ++y) if (bad_flag[y]) unwt_bad += 1;
        if (unwt_bad < best_bad) {
            best_bad = unwt_bad;
            if (best_bad == 0) return 0;
        }

        /* Pick removable slot in 2..t-1 (best of 3 random slots) */
        i32 best_idx = 2 + (i32)(xorshift64(&rng) % (u64)(t - 2));
        i64 best_rem_pen = (1LL << 60);
        for (i32 k = 0; k < 3; ++k) {
            i32 idx = 2 + (i32)(xorshift64(&rng) % (u64)(t - 2));
            i32 s_r = S_out[idx];
            i64 add_pen = 0;
            for (i32 y = 0; y < p; ++y) {
                if (bad_flag[y]) continue;
                i32 z = y + s_r;
                if (z >= p) z -= p;
                u8 c_r = chi[z];
                if (c_r < (u8)r && cnt[y * r + c_r] == 1) {
                    /* Would remaining colors still have >= 2 distinct colors? */
                    i32 rem_c = 0;
                    for (i32 c = 0; c < r; ++c) {
                        i32 nv = cnt[y * r + c] - ((c == (i32)c_r) ? 1 : 0);
                        if (nv > 0) rem_c++;
                    }
                    if (rem_c < 2) add_pen += weight[y];
                }
            }
            if (add_pen < best_rem_pen) {
                best_rem_pen = add_pen;
                best_idx = idx;
            }
        }

        i32 s_rem = S_out[best_idx];
        i32 n_bad_wo = 0;
        i64 base_pen = 0;
        for (i32 y = 0; y < p; ++y) {
            i32 z = y + s_rem;
            if (z >= p) z -= p;
            u8 c_r = chi[z];
            u32 pm = 0;
            i32 only_c = 254;
            for (i32 c = 0; c < r; ++c) {
                i32 nv = cnt[y * r + c] - ((c == (i32)c_r) ? 1 : 0);
                if (nv > 0) { pm |= (1u << c); only_c = c; }
            }
            if ((pm & (pm - 1u)) != 0) {
                no_rem_state[y] = 255;
            } else {
                no_rem_state[y] = (pm == 0) ? 254 : (u8)only_c;
                bad_list[n_bad_wo++] = y;
                base_pen += weight[y];
            }
        }

        i32 best_cand = -1;
        i64 best_gain = -(1LL << 60);
        i32 n_eval = (cand_k <= 0 || (p <= 600 && unwt_bad <= 2)) ? p : cand_k;
        i32 all_mode = (n_eval == p);

        for (i32 ci = 0; ci < n_eval; ++ci) {
            i32 x = all_mode ? ci : ((i32)(xorshift64(&rng) % (u64)(p - 2)) + 2);
            if (in_S[x]) continue;
            if (tabu[x] > it && !all_mode) continue;
            i64 gain = 0;
            for (i32 bi = 0; bi < n_bad_wo; ++bi) {
                i32 y = bad_list[bi];
                u8 st = no_rem_state[y];
                if (st == 254) continue;
                i32 z = y + x;
                if (z >= p) z -= p;
                u8 cx = chi[z];
                if (cx < (u8)r && cx != st) gain += weight[y];
            }
            if (gain > best_gain) {
                best_gain = gain;
                best_cand = x;
                if (base_pen - gain == 0) break;
            }
        }
        if (best_cand < 0) {
            for (i32 ci = 0; ci < 64; ++ci) {
                i32 x = (i32)(xorshift64(&rng) % (u64)(p - 2)) + 2;
                if (!in_S[x]) { best_cand = x; best_gain = 0; break; }
            }
        }
        if (best_cand < 0) continue;

        i64 new_pen = base_pen - best_gain;
        if (new_pen < cur_wpen) no_imp = 0;
        else no_imp += 1;
        cur_wpen = new_pen;

        in_S[s_rem] = 0;
        tabu[s_rem] = it + tabu_len;
        S_out[best_idx] = best_cand;
        in_S[best_cand] = 1;

        for (i32 y = 0; y < p; ++y) {
            i32 zr = y + s_rem;
            if (zr >= p) zr -= p;
            u8 cr = chi[zr];
            if (cr < (u8)r) cnt[y * r + cr] -= 1;

            i32 za = y + best_cand;
            if (za >= p) za -= p;
            u8 ca = chi[za];
            if (ca < (u8)r) cnt[y * r + ca] += 1;

            u32 pm = 0;
            for (i32 c = 0; c < r; ++c) if (cnt[y * r + c] > 0) pm |= (1u << c);
            bad_flag[y] = ((pm & (pm - 1u)) == 0) ? 1 : 0;
        }
        if (no_imp >= 25) {
            no_imp = 0;
            cur_wpen = 0;
            for (i32 y = 0; y < p; ++y) {
                if (bad_flag[y]) { weight[y] += 1; cur_wpen += weight[y]; }
            }
        }
    }
    return best_bad;
}

/*
 * walksat_offdiag:
 *   Fast breakout WalkSAT on off-diagonal simplex CNF (0-indexed vars 0..n_vars-1):
 *     corner_pts: n_corners * k ints (must have >= 1 Blue (val=1) per k-corner).
 *     adj_pairs:  n_pairs * 2 ints   (at most 1 Blue (val=1) per adjacent pair).
 *   Caller allocates val[n_vars], corner_blues[n_corners], pair_blues[n_pairs],
 *   var_c_off[n_vars+1], var_c_idx[n_corners*k], var_p_off[n_vars+1], var_p_idx[n_pairs*2],
 *   bad_c[n_corners], bad_p[n_pairs], clause_wt[n_corners + n_pairs].
 *   Returns 0 if satisfying assignment stored in val[0..n_vars-1], else min unsatisfied clauses.
 */
__declspec(dllexport) i32 walksat_offdiag(
    i32 n_vars,
    i32 k,
    i32 n_corners,
    i32 n_pairs,
    const i32 *corner_pts,
    const i32 *adj_pairs,
    const i32 *var_c_off,
    const i32 *var_c_idx,
    const i32 *var_p_off,
    const i32 *var_p_idx,
    i32 max_flips,
    u64 seed,
    i32 *val,
    i32 *corner_blues,
    i32 *pair_blues,
    i32 *bad_c,
    i32 *bad_p,
    i32 *tabu
) {
    u64 rng = seed ? seed : 555551111199999ULL;
    for (i32 v = 0; v < n_vars; ++v) {
        val[v] = ((xorshift64(&rng) % (u64)k) == 0) ? 1 : 0;
        tabu[v] = 0;
    }
    for (i32 ci = 0; ci < n_corners; ++ci) {
        i32 s = 0;
        for (i32 a = 0; a < k; ++a) s += val[corner_pts[ci * k + a]];
        corner_blues[ci] = s;
    }
    for (i32 pi = 0; pi < n_pairs; ++pi) {
        pair_blues[pi] = val[adj_pairs[2 * pi]] + val[adj_pairs[2 * pi + 1]];
    }

    i32 best_unsat = n_corners + n_pairs;
    for (i32 fl = 0; fl < max_flips; ++fl) {
        i32 nbc = 0, nbp = 0;
        for (i32 ci = 0; ci < n_corners; ++ci) if (corner_blues[ci] == 0) bad_c[nbc++] = ci;
        for (i32 pi = 0; pi < n_pairs; ++pi) if (pair_blues[pi] == 2) bad_p[nbp++] = pi;
        i32 tot = nbc + nbp;
        if (tot < best_unsat) {
            best_unsat = tot;
            if (best_unsat == 0) return 0;
        }

        i32 flip_v = -1;
        /* Pick a broken clause; strongly prefer broken pairs first if present or uniform */
        i32 pick = (i32)(xorshift64(&rng) % (u64)tot);
        i32 cand_vars[32];
        i32 nc = 0;
        if (pick < nbc) {
            i32 ci = bad_c[pick];
            for (i32 a = 0; a < k && a < 32; ++a) cand_vars[nc++] = corner_pts[ci * k + a];
        } else {
            i32 pi = bad_p[pick - nbc];
            cand_vars[nc++] = adj_pairs[2 * pi];
            cand_vars[nc++] = adj_pairs[2 * pi + 1];
        }

        i32 best_delta = (1 << 30);
        i32 free_v = -1;
        for (i32 j = 0; j < nc; ++j) {
            i32 v = cand_vars[j];
            i32 dv = val[v] ? -1 : 1; /* delta in val[v] */
            i32 delta = 0;
            i32 cs = var_c_off[v], ce = var_c_off[v + 1];
            for (i32 p = cs; p < ce; ++p) {
                i32 cb = corner_blues[var_c_idx[p]];
                if (dv == 1 && cb == 0) delta -= 2;
                else if (dv == -1 && cb == 1) delta += 2;
            }
            i32 ps = var_p_off[v], pe = var_p_off[v + 1];
            for (i32 p = ps; p < pe; ++p) {
                i32 pb = pair_blues[var_p_idx[p]];
                if (dv == 1 && pb == 1) delta += 1;
                else if (dv == -1 && pb == 2) delta -= 1;
            }
            if (delta < best_delta && (tabu[v] <= fl || tot + delta < best_unsat)) {
                best_delta = delta;
                flip_v = v;
            }
            if (delta <= 0) free_v = v;
        }
        if (flip_v < 0 || ((xorshift64(&rng) & 7ULL) == 0 && free_v < 0)) {
            flip_v = cand_vars[(i32)(xorshift64(&rng) % (u64)nc)];
        }

        i32 dv = val[flip_v] ? -1 : 1;
        val[flip_v] ^= 1;
        tabu[flip_v] = fl + 3;
        for (i32 p = var_c_off[flip_v]; p < var_c_off[flip_v + 1]; ++p) {
            corner_blues[var_c_idx[p]] += dv;
        }
        for (i32 p = var_p_off[flip_v]; p < var_p_off[flip_v + 1]; ++p) {
            pair_blues[var_p_idx[p]] += dv;
        }
    }
    return best_unsat;
}

/*
 * simplex_rank_lex:
 *   Exact lexicographic index in T_n^(k) using precomputed Pascal table binom_tbl
 *   with stride = n + k + 1, where binom_tbl[r * stride + m] = C(m, r).
 *   Matches Python `simplex_tuples(k, n)` lexicographic order:
 *     for x in range(n + 1): recurse(k - 1, n - x).
 */
static inline i32 simplex_rank_lex(i32 k, i32 n, const i32 *cnt, const i32 *binom_tbl, i32 stride) {
    i32 idx = 0;
    i32 rem = n;
    for (i32 i = 0; i < k - 1; ++i) {
        i32 rp = k - i;
        i32 ci = cnt[i];
        if (ci > 0) {
            idx += binom_tbl[(rp - 1) * stride + (rem + rp - 1)]
                 - binom_tbl[(rp - 1) * stride + (rem - ci + rp - 1)];
        }
        rem -= ci;
    }
    return idx;
}

/*
 * verify_full_cube_offdiag_k2:
 *   Brute-force enumerates EVERY variable word w in {0..k}^n \ {0..k-1}^n (where symbol k is x),
 *   evaluates every point w(a) for a = 0..k-1 directly via raw word substitution and count vector
 *   mapping into T_n^(k), and checks:
 *     (i)  no Red k-line (all k points colored 0), and
 *     (ii) no Blue contiguous 2-line (w(a) and w(a+1) both colored 1).
 *   Supported for k <= 31, n <= 31.
 *   Returns total number of line violations (0 == 100% pass), or -1 on invalid bounds.
 *   Stores total combinatorial lines checked into *out_lines_checked.
 */
__declspec(dllexport) i64 verify_full_cube_offdiag_k2(
    i32 k,
    i32 n,
    const u8 *simplex_col,
    const i32 *binom_tbl,
    i32 stride,
    i64 *out_lines_checked
) {
    if (k < 2 || k > 31 || n < 1 || n > 31) return -1;
    i32 w[32];
    for (i32 i = 0; i < n; ++i) w[i] = 0;

    i64 lines_checked = 0;
    i64 violations = 0;
    while (1) {
        i32 wild = 0;
        for (i32 i = 0; i < n; ++i) {
            if (w[i] == k) wild += 1;
        }
        if (wild > 0) {
            lines_checked += 1;
            u8 cols[32];
            for (i32 a = 0; a < k; ++a) {
                i32 cnt[32];
                for (i32 j = 0; j < k; ++j) cnt[j] = 0;
                for (i32 i = 0; i < n; ++i) {
                    i32 ch = (w[i] == k) ? a : w[i];
                    cnt[ch] += 1;
                }
                i32 ridx = simplex_rank_lex(k, n, cnt, binom_tbl, stride);
                cols[a] = simplex_col[ridx];
            }
            i32 has_blue = 0;
            for (i32 a = 0; a < k; ++a) {
                if (cols[a] != 0) {
                    has_blue = 1;
                    break;
                }
            }
            if (!has_blue) violations += 1;
            for (i32 a = 0; a < k - 1; ++a) {
                if (cols[a] == 1 && cols[a + 1] == 1) violations += 1;
            }
        }
        /* Advance base-(k+1) odometer */
        i32 pos = n - 1;
        while (pos >= 0) {
            w[pos] += 1;
            if (w[pos] <= k) break;
            w[pos] = 0;
            pos -= 1;
        }
        if (pos < 0) break;
    }
    if (out_lines_checked) *out_lines_checked = lines_checked;
    return violations;
}

static inline i32 sort4_lookup(i32 a, i32 b, i32 c, i32 d, const i32 *off, i32 stride) {
    i32 t;
    if (a > b) { t = a; a = b; b = t; }
    if (c > d) { t = c; c = d; d = t; }
    if (a > c) { t = a; a = c; c = t; }
    if (b > d) { t = b; b = d; d = t; }
    if (b > c) { t = b; b = c; c = t; }
    return off[a * stride + b] + (c - b);
}

__declspec(dllexport) void simplex_forward_push_accum(
    i32 n_M,
    i32 n_s,
    i32 off_stride,
    const i32 *orbs_M,
    const i32 *off_b,
    const double *g_orb,
    const i32 *shifts,
    const double *shift_wts,
    double *mu_out
) {
    for (i32 i = 0; i < n_M; ++i) {
        i32 u0 = orbs_M[i * 4 + 0];
        i32 u1 = orbs_M[i * 4 + 1];
        i32 u2 = orbs_M[i * 4 + 2];
        i32 u3 = orbs_M[i * 4 + 3];
        double s_val = 0.0;
        for (i32 s = 0; s < n_s; ++s) {
            i32 y0 = u0 - shifts[s * 4 + 0];
            if (y0 < 0) continue;
            i32 y1 = u1 - shifts[s * 4 + 1];
            if (y1 < 0) continue;
            i32 y2 = u2 - shifts[s * 4 + 2];
            if (y2 < 0) continue;
            i32 y3 = u3 - shifts[s * 4 + 3];
            if (y3 < 0) continue;
            i32 oid = sort4_lookup(y0, y1, y2, y3, off_b, off_stride);
            s_val += shift_wts[s] * g_orb[oid];
        }
        mu_out[i] += s_val;
    }
}

__declspec(dllexport) void simplex_backward_pull(
    i32 n_b,
    i32 n_s,
    i32 off_stride,
    const i32 *orbs_b,
    const i32 *off_M,
    const double *signal_M,
    const i32 *shifts,
    const double *shift_wts,
    double *grad
) {
    for (i32 i = 0; i < n_b; ++i) {
        i32 y0 = orbs_b[i * 4 + 0];
        i32 y1 = orbs_b[i * 4 + 1];
        i32 y2 = orbs_b[i * 4 + 2];
        i32 y3 = orbs_b[i * 4 + 3];
        double acc = 0.0;
        for (i32 s = 0; s < n_s; ++s) {
            i32 u0 = y0 + shifts[s * 4 + 0];
            i32 u1 = y1 + shifts[s * 4 + 1];
            i32 u2 = y2 + shifts[s * 4 + 2];
            i32 u3 = y3 + shifts[s * 4 + 3];
            i32 oid = sort4_lookup(u0, u1, u2, u3, off_M, off_stride);
            acc += shift_wts[s] * signal_M[oid];
        }
        grad[i] = acc;
    }
}

__declspec(dllexport) void simplex_batch_forward(
    i32 n_jobs,
    const i32 *job_tup,
    const i32 *job_kidx,
    const i32 *job_sh_start,
    const i32 *job_sh_len,
    const i32 *orbsM_len,
    const i32 *offb_stride,
    const u64 *orbsM_ptrs,
    const u64 *offb_ptrs,
    const u64 *g_ptrs,
    const u64 *mu_ptrs,
    const i32 *all_shifts,
    const double *all_smults
) {
    for (i32 j = 0; j < n_jobs; ++j) {
        i32 ti = job_tup[j];
        i32 ki = job_kidx[j];
        i32 n_M = orbsM_len[ki];
        i32 stride = offb_stride[ti];
        const i32 *orbs_M = (const i32 *)(u64)orbsM_ptrs[ki];
        const i32 *off_b = (const i32 *)(u64)offb_ptrs[ti];
        const double *g_orb = (const double *)(u64)g_ptrs[ti];
        double *mu_out = (double *)(u64)mu_ptrs[ki];
        i32 sh0 = job_sh_start[j];
        i32 n_s = job_sh_len[j];
        const i32 *shifts = all_shifts + (i64)sh0 * 4;
        const double *swts = all_smults + sh0;
        for (i32 i = 0; i < n_M; ++i) {
            i32 u0 = orbs_M[i * 4 + 0];
            i32 u1 = orbs_M[i * 4 + 1];
            i32 u2 = orbs_M[i * 4 + 2];
            i32 u3 = orbs_M[i * 4 + 3];
            double s_val = 0.0;
            for (i32 s = 0; s < n_s; ++s) {
                i32 y0 = u0 - shifts[s * 4 + 0];
                if (y0 < 0) continue;
                i32 y1 = u1 - shifts[s * 4 + 1];
                if (y1 < 0) continue;
                i32 y2 = u2 - shifts[s * 4 + 2];
                if (y2 < 0) continue;
                i32 y3 = u3 - shifts[s * 4 + 3];
                if (y3 < 0) continue;
                i32 oid = sort4_lookup(y0, y1, y2, y3, off_b, stride);
                s_val += swts[s] * g_orb[oid];
            }
            mu_out[i] += s_val;
        }
    }
}

__declspec(dllexport) void simplex_batch_backward(
    i32 n_jobs,
    const i32 *job_tup,
    const i32 *job_kidx,
    const i32 *job_sh_start,
    const i32 *job_sh_len,
    const i32 *orbsb_len,
    const i32 *offM_stride,
    const u64 *orbsb_ptrs,
    const u64 *offM_ptrs,
    const u64 *sigM_ptrs,
    const u64 *acc_ptrs,
    const i32 *all_shifts,
    const double *all_smults_div_wt
) {
    for (i32 j = 0; j < n_jobs; ++j) {
        i32 ti = job_tup[j];
        i32 ki = job_kidx[j];
        i32 n_b = orbsb_len[ti];
        i32 stride = offM_stride[ki];
        const i32 *orbs_b = (const i32 *)(u64)orbsb_ptrs[ti];
        const i32 *off_M = (const i32 *)(u64)offM_ptrs[ki];
        const double *sig_M = (const double *)(u64)sigM_ptrs[ki];
        double *acc_out = (double *)(u64)acc_ptrs[ti];
        i32 sh0 = job_sh_start[j];
        i32 n_s = job_sh_len[j];
        const i32 *shifts = all_shifts + (i64)sh0 * 4;
        const double *swts = all_smults_div_wt + sh0;
        for (i32 i = 0; i < n_b; ++i) {
            i32 y0 = orbs_b[i * 4 + 0];
            i32 y1 = orbs_b[i * 4 + 1];
            i32 y2 = orbs_b[i * 4 + 2];
            i32 y3 = orbs_b[i * 4 + 3];
            double acc = 0.0;
            for (i32 s = 0; s < n_s; ++s) {
                i32 u0 = y0 + shifts[s * 4 + 0];
                i32 u1 = y1 + shifts[s * 4 + 1];
                i32 u2 = y2 + shifts[s * 4 + 2];
                i32 u3 = y3 + shifts[s * 4 + 3];
                i32 oid = sort4_lookup(u0, u1, u2, u3, off_M, stride);
                acc += swts[s] * sig_M[oid];
            }
            acc_out[i] += acc;
        }
    }
}

__declspec(dllexport) i64 verify_full_cube_offdiag_kl(
    i32 k,
    i32 l,
    i32 n,
    const u8 *simplex_col,
    const i32 *binom_tbl,
    i32 stride,
    i64 *out_lines_checked
) {
    if (k < 2 || k > 31 || l < 2 || l > k || n < 1 || n > 31) return -1;
    i32 w[32];
    for (i32 i = 0; i < n; ++i) w[i] = 0;
    i64 lines_checked = 0;
    i64 violations = 0;
    while (1) {
        i32 wild = 0;
        for (i32 i = 0; i < n; ++i) if (w[i] == k) wild += 1;
        if (wild > 0) {
            lines_checked += 1;
            u8 cols[32];
            for (i32 a = 0; a < k; ++a) {
                i32 cnt[32];
                for (i32 j = 0; j < k; ++j) cnt[j] = 0;
                for (i32 i = 0; i < n; ++i) cnt[(w[i] == k) ? a : w[i]] += 1;
                cols[a] = simplex_col[simplex_rank_lex(k, n, cnt, binom_tbl, stride)];
            }
            i32 has_blue = 0;
            for (i32 a = 0; a < k; ++a) { if (cols[a] != 0) { has_blue = 1; break; } }
            if (!has_blue) violations += 1;
            for (i32 a = 0; a <= k - l; ++a) {
                i32 all_blue = 1;
                for (i32 d = 0; d < l; ++d) { if (cols[a + d] != 1) { all_blue = 0; break; } }
                if (all_blue) violations += 1;
            }
        }
        i32 pos = n - 1;
        while (pos >= 0) {
            w[pos] += 1;
            if (w[pos] <= k) break;
            w[pos] = 0;
            pos -= 1;
        }
        if (pos < 0) break;
    }
    if (out_lines_checked) *out_lines_checked = lines_checked;
    return violations;
}

__declspec(dllexport) i64 verify_full_cube_3322(
    i32 n,
    const u8 *simplex_col,
    const i32 *binom_tbl,
    i32 stride,
    i64 *out_lines_checked
) {
    if (n < 1 || n > 31) return -1;
    i32 w[32];
    for (i32 i = 0; i < n; ++i) w[i] = 0;
    i64 lines_checked = 0;
    i64 violations = 0;
    while (1) {
        i32 wild = 0;
        for (i32 i = 0; i < n; ++i) if (w[i] == 3) wild += 1;
        if (wild > 0) {
            lines_checked += 1;
            u8 cols[3];
            for (i32 a = 0; a < 3; ++a) {
                i32 cnt[3] = {0, 0, 0};
                for (i32 i = 0; i < n; ++i) cnt[(w[i] == 3) ? a : w[i]] += 1;
                cols[a] = simplex_col[simplex_rank_lex(3, n, cnt, binom_tbl, stride)];
            }
            if ((cols[0] == 0 && cols[1] == 0 && cols[2] == 0) ||
                (cols[0] == 1 && cols[1] == 1 && cols[2] == 1)) {
                violations += 1;
            }
            if ((cols[0] == 2 && cols[1] == 2) || (cols[1] == 2 && cols[2] == 2) ||
                (cols[0] == 3 && cols[1] == 3) || (cols[1] == 3 && cols[2] == 3)) {
                violations += 1;
            }
        }
        i32 pos = n - 1;
        while (pos >= 0) {
            w[pos] += 1;
            if (w[pos] <= 3) break;
            w[pos] = 0;
            pos -= 1;
        }
        if (pos < 0) break;
    }
    if (out_lines_checked) *out_lines_checked = lines_checked;
    return violations;
}





