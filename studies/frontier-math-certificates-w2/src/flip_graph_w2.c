/* SPDX-License-Identifier: Apache-2.0
 *
 * Wave-2 Exact Bilinear Matrix-Multiplication Verifier (Z and F_2),
 * Mod-4 Hensel / Sign-Lift Dual Certificate Verifier, and High-Throughput
 * 128-Rank Bitwise GF(2) Flip-Graph Engine (up to 32 entries/matrix, R <= 128).
 *
 * Zero floating-point arithmetic in verification and flip-graph kernels.
 * Build: gcc -std=c11 -O2 -Wall -Wextra -Werror -o flip_graph_w2 flip_graph_w2.c
 */
#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXR 128
#define MAX_ENTRIES 32
#define POOL_CAP 32

/* ======================== 128-bit Bitset ======================== */

typedef struct {
    uint64_t lo;
    uint64_t hi;
} Mask128;

static inline Mask128 m128_zero(void) {
    Mask128 r = { 0ULL, 0ULL };
    return r;
}

static inline Mask128 m128_all(int R) {
    Mask128 r;
    if (R <= 0) {
        r.lo = 0ULL; r.hi = 0ULL;
    } else if (R < 64) {
        r.lo = (1ULL << R) - 1ULL; r.hi = 0ULL;
    } else if (R == 64) {
        r.lo = ~0ULL; r.hi = 0ULL;
    } else if (R < 128) {
        r.lo = ~0ULL; r.hi = (1ULL << (R - 64)) - 1ULL;
    } else {
        r.lo = ~0ULL; r.hi = ~0ULL;
    }
    return r;
}

static inline Mask128 m128_bit(int i) {
    Mask128 r;
    if (i < 64) { r.lo = 1ULL << i; r.hi = 0ULL; }
    else        { r.lo = 0ULL; r.hi = 1ULL << (i - 64); }
    return r;
}

static inline int m128_nonzero(Mask128 a) {
    return (a.lo | a.hi) != 0ULL;
}

static inline int m128_test(Mask128 a, int i) {
    if (i < 64) return (int)((a.lo >> i) & 1ULL);
    return (int)((a.hi >> (i - 64)) & 1ULL);
}

static inline Mask128 m128_or(Mask128 a, Mask128 b) {
    Mask128 r = { a.lo | b.lo, a.hi | b.hi };
    return r;
}

static inline Mask128 m128_xor(Mask128 a, Mask128 b) {
    Mask128 r = { a.lo ^ b.lo, a.hi ^ b.hi };
    return r;
}

static inline Mask128 m128_and(Mask128 a, Mask128 b) {
    Mask128 r = { a.lo & b.lo, a.hi & b.hi };
    return r;
}

static inline Mask128 m128_andnot(Mask128 a, Mask128 b) {
    Mask128 r = { a.lo & ~b.lo, a.hi & ~b.hi };
    return r;
}

static inline void m128_set(Mask128 *a, int i) {
    if (i < 64) a->lo |= (1ULL << i);
    else        a->hi |= (1ULL << (i - 64));
}

static inline void m128_clr(Mask128 *a, int i) {
    if (i < 64) a->lo &= ~(1ULL << i);
    else        a->hi &= ~(1ULL << (i - 64));
}

static inline int m128_popcount(Mask128 a) {
    return __builtin_popcountll(a.lo) + __builtin_popcountll(a.hi);
}

static inline int m128_pop_lsb(Mask128 *a) {
    if (a->lo) {
        int b = __builtin_ctzll(a->lo);
        a->lo &= a->lo - 1ULL;
        return b;
    }
    int b = __builtin_ctzll(a->hi);
    a->hi &= a->hi - 1ULL;
    return 64 + b;
}

static inline int m128_nth_bit(Mask128 a, int n) {
    int lo_cnt = __builtin_popcountll(a.lo);
    uint64_t w;
    int off;
    if (n < lo_cnt) {
        w = a.lo; off = 0;
    } else {
        w = a.hi; off = 64; n -= lo_cnt;
    }
    for (int t = 0; t < n; t++) w &= w - 1ULL;
    return off + __builtin_ctzll(w);
}

/* ======================== Scheme Representation ======================== */

typedef struct {
    int m, n, p;
    int R;
    uint32_t v[3][MAXR];
    Mask128 adj[3][MAXR];
    Mask128 has_adj[3];
} SchemeF2;

static uint64_t rng_s[2] = { 0x9e3779b97f4a7c15ULL, 0xd1b54a32d192ed03ULL };

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_seed(uint64_t seed) {
    rng_s[0] = splitmix64(&seed);
    rng_s[1] = splitmix64(&seed);
    if ((rng_s[0] | rng_s[1]) == 0ULL) rng_s[0] = 1ULL;
}

static inline uint64_t xorshift128p(void) {
    uint64_t x = rng_s[0], y = rng_s[1];
    rng_s[0] = y;
    x ^= x << 23;
    rng_s[1] = x ^ y ^ (x >> 17) ^ (y >> 26);
    return rng_s[1] + y;
}

static int scheme_nnz(const SchemeF2 *s) {
    int tot = 0;
    for (int r = 0; r < s->R; r++) {
        tot += __builtin_popcount(s->v[0][r])
             + __builtin_popcount(s->v[1][r])
             + __builtin_popcount(s->v[2][r]);
    }
    return tot;
}

static uint64_t scheme_hash(const SchemeF2 *s) {
    uint64_t h = (uint64_t)s->R * 0x9e3779b97f4a7c15ULL;
    for (int r = 0; r < s->R; r++) {
        uint64_t t = ((uint64_t)s->v[0][r] * 0x517cc1b727220a95ULL)
                   ^ ((uint64_t)s->v[1][r] * 0x9e3779b97f4a7c15ULL)
                   ^ ((uint64_t)s->v[2][r] * 0xbf58476d1ce4e5b9ULL);
        t ^= t >> 31;
        t *= 0x94d049bb133111ebULL;
        h ^= t; /* order-invariant XOR sum of hashed triples */
    }
    return h;
}

static void rebuild_adj(SchemeF2 *s) {
    int R = s->R;
    for (int mo = 0; mo < 3; mo++) {
        s->has_adj[mo] = m128_zero();
        for (int i = 0; i < R; i++) s->adj[mo][i] = m128_zero();
        for (int i = 0; i < R; i++) {
            uint32_t vi = s->v[mo][i];
            for (int j = i + 1; j < R; j++) {
                if (s->v[mo][j] == vi) {
                    m128_set(&s->adj[mo][i], j);
                    m128_set(&s->adj[mo][j], i);
                }
            }
            if (m128_nonzero(s->adj[mo][i])) m128_set(&s->has_adj[mo], i);
        }
    }
}

static inline void set_vec(SchemeF2 *s, int mo, int idx, uint32_t newval) {
    uint32_t oldval = s->v[mo][idx];
    if (oldval == newval) return;
    Mask128 bit = m128_bit(idx);
    Mask128 old_eq = s->adj[mo][idx];
    if (m128_nonzero(old_eq)) {
        Mask128 tmp = old_eq;
        while (m128_nonzero(tmp)) {
            int k = m128_pop_lsb(&tmp);
            s->adj[mo][k] = m128_andnot(s->adj[mo][k], bit);
            if (!m128_nonzero(s->adj[mo][k])) m128_clr(&s->has_adj[mo], k);
        }
        s->adj[mo][idx] = m128_zero();
        m128_clr(&s->has_adj[mo], idx);
    }
    s->v[mo][idx] = newval;
    Mask128 new_eq = m128_zero();
    int R = s->R;
    for (int k = 0; k < R; k++) {
        if (k != idx && s->v[mo][k] == newval) {
            m128_set(&new_eq, k);
            s->adj[mo][k] = m128_or(s->adj[mo][k], bit);
            m128_set(&s->has_adj[mo], k);
        }
    }
    s->adj[mo][idx] = new_eq;
    if (m128_nonzero(new_eq)) m128_set(&s->has_adj[mo], idx);
}

static void remove_term(SchemeF2 *s, int idx) {
    int last = s->R - 1;
    if (idx != last) {
        s->v[0][idx] = s->v[0][last];
        s->v[1][idx] = s->v[1][last];
        s->v[2][idx] = s->v[2][last];
    }
    s->R = last;
    rebuild_adj(s);
}

static int reduce_clique_on_mode(SchemeF2 *s, Mask128 clique, int dep_m, int oth_m) {
    uint32_t basis_vec[MAX_ENTRIES];
    Mask128 basis_comb[MAX_ENTRIES];
    int nb = 0;
    Mask128 tmp = clique;
    while (m128_nonzero(tmp)) {
        int r = m128_pop_lsb(&tmp);
        uint32_t vec = s->v[dep_m][r];
        Mask128 comb = m128_bit(r);
        for (int b = 0; b < nb; b++) {
            uint32_t msb = 1u << (31 - __builtin_clz(basis_vec[b]));
            if (vec & msb) {
                vec ^= basis_vec[b];
                comb = m128_xor(comb, basis_comb[b]);
            }
        }
        if (vec == 0u) {
            Mask128 others = m128_andnot(comb, m128_bit(r));
            uint32_t oth_p = s->v[oth_m][r];
            while (m128_nonzero(others)) {
                int q = m128_pop_lsb(&others);
                s->v[oth_m][q] ^= oth_p;
            }
            remove_term(s, r);
            return 1;
        }
        if (nb >= MAX_ENTRIES) return 0;
        int pos = nb;
        uint32_t new_msb = 1u << (31 - __builtin_clz(vec));
        while (pos > 0 && (1u << (31 - __builtin_clz(basis_vec[pos - 1]))) < new_msb) {
            basis_vec[pos] = basis_vec[pos - 1];
            basis_comb[pos] = basis_comb[pos - 1];
            pos--;
        }
        basis_vec[pos] = vec;
        basis_comb[pos] = comb;
        nb++;
    }
    return 0;
}

static int reduce_all_full(SchemeF2 *s, Mask128 touched_mask) {
    int reduced = 0;
    int full_scan = 0;
    for (;;) {
        int found = 0;
        for (int i = 0; i < s->R; i++) {
            if (s->v[0][i] == 0u || s->v[1][i] == 0u || s->v[2][i] == 0u) {
                remove_term(s, i);
                reduced = 1; found = 1; full_scan = 1;
                break;
            }
        }
        if (found) continue;
        for (int mo = 0; mo < 3 && !found; mo++) {
            int a = (mo + 1) % 3, b = (mo + 2) % 3;
            Mask128 cand = m128_and(s->has_adj[a], s->has_adj[b]);
            if (!full_scan) cand = m128_and(cand, touched_mask);
            while (m128_nonzero(cand)) {
                int i = m128_pop_lsb(&cand);
                Mask128 common = m128_and(s->adj[a][i], s->adj[b][i]);
                if (m128_nonzero(common)) {
                    int j = m128_pop_lsb(&common);
                    uint32_t x = s->v[mo][i] ^ s->v[mo][j];
                    if (x == 0u) {
                        int hi = i > j ? i : j, lo = i < j ? i : j;
                        remove_term(s, hi); remove_term(s, lo);
                    } else {
                        s->v[mo][i] = x; remove_term(s, j);
                    }
                    reduced = 1; found = 1; full_scan = 1;
                    break;
                }
            }
        }
        if (found) continue;
        for (int mo = 0; mo < 3 && !found; mo++) {
            Mask128 todo = s->has_adj[mo];
            if (!full_scan) todo = m128_and(todo, touched_mask);
            Mask128 seen = m128_zero();
            while (m128_nonzero(todo) && !found) {
                int i = m128_pop_lsb(&todo);
                Mask128 clique = m128_or(s->adj[mo][i], m128_bit(i));
                todo = m128_andnot(todo, clique);
                if (m128_test(seen, i)) continue;
                seen = m128_or(seen, clique);
                if (m128_popcount(clique) < 3) continue;
                int m1 = (mo + 1) % 3, m2 = (mo + 2) % 3;
                if (reduce_clique_on_mode(s, clique, m1, m2) ||
                    reduce_clique_on_mode(s, clique, m2, m1)) {
                    reduced = 1; found = 1; full_scan = 1;
                }
            }
        }
        if (!found) break;
    }
    return reduced;
}

static inline int try_dir_reducible(SchemeF2 *s, int mo, int m1, int m2, int i, int j) {
    uint32_t new_m1_i = s->v[m1][i] ^ s->v[m1][j];
    uint32_t new_m2_j = s->v[m2][j] ^ s->v[m2][i];
    if (new_m1_i == 0u || new_m2_j == 0u) {
        set_vec(s, m1, i, new_m1_i);
        set_vec(s, m2, j, new_m2_j);
        reduce_all_full(s, m128_all(s->R));
        return 1;
    }
    Mask128 chk_i = m128_or(s->adj[mo][i], m128_andnot(s->adj[m2][i], m128_bit(j)));
    while (m128_nonzero(chk_i)) {
        int k = m128_pop_lsb(&chk_i);
        if (s->v[m1][k] == new_m1_i) {
            set_vec(s, m1, i, new_m1_i);
            set_vec(s, m2, j, new_m2_j);
            reduce_all_full(s, m128_all(s->R));
            return 1;
        }
    }
    Mask128 chk_j = m128_or(s->adj[mo][j], m128_andnot(s->adj[m1][j], m128_bit(i)));
    while (m128_nonzero(chk_j)) {
        int k = m128_pop_lsb(&chk_j);
        if (s->v[m2][k] == new_m2_j) {
            set_vec(s, m1, i, new_m1_i);
            set_vec(s, m2, j, new_m2_j);
            reduce_all_full(s, m128_all(s->R));
            return 1;
        }
    }
    return 0;
}

static int check_reducible_neighbors(SchemeF2 *s, Mask128 dirty_mask) {
    dirty_mask = m128_and(dirty_mask, m128_all(s->R));
    for (int mo = 0; mo < 3; mo++) {
        int m1 = (mo + 1) % 3, m2 = (mo + 2) % 3;
        Mask128 outer = m128_and(s->has_adj[mo], dirty_mask);
        while (m128_nonzero(outer)) {
            int i = m128_pop_lsb(&outer);
            Mask128 peers = s->adj[mo][i];
            while (m128_nonzero(peers)) {
                int j = m128_pop_lsb(&peers);
                if (try_dir_reducible(s, mo, m1, m2, i, j)) return 1;
                if (try_dir_reducible(s, mo, m2, m1, i, j)) return 1;
            }
        }
    }
    return 0;
}

static int do_plus_transition(SchemeF2 *s, int max_rank) {
    if (s->R >= max_rank || s->R >= MAXR) return 0;
    int R = s->R;
    for (int tries = 0; tries < 96; tries++) {
        int i = (int)(xorshift128p() % (uint64_t)R);
        int j = (int)(xorshift128p() % (uint64_t)R);
        if (i == j) continue;
        if (s->v[0][i] == s->v[0][j] || s->v[1][i] == s->v[1][j] || s->v[2][i] == s->v[2][j])
            continue;
        static const int perms[6][3] = {
            {0,1,2}, {0,2,1}, {1,0,2}, {1,2,0}, {2,0,1}, {2,1,0}
        };
        int p = (int)(xorshift128p() % 6ULL);
        int a = perms[p][0], b = perms[p][1], c = perms[p][2];
        uint32_t Ai = s->v[a][i], Bi = s->v[b][i], Ci = s->v[c][i];
        uint32_t Aj = s->v[a][j], Bj = s->v[b][j], Cj = s->v[c][j];
        int k = s->R++;
        s->v[a][i] = Ai;      s->v[b][i] = Bi ^ Bj; s->v[c][i] = Ci;
        s->v[a][j] = Ai;      s->v[b][j] = Bj;      s->v[c][j] = Cj ^ Ci;
        s->v[a][k] = Aj ^ Ai; s->v[b][k] = Bj;      s->v[c][k] = Cj;
        rebuild_adj(s);
        return 1;
    }
    return 0;
}

/* Sample a flip move, optionally biasing toward lower Hamming weight */
static int adaptive_flip(SchemeF2 *s, int bias_pct, Mask128 *dirty_out) {
    int modes[3], nm = 0;
    for (int mo = 0; mo < 3; mo++) if (m128_nonzero(s->has_adj[mo])) modes[nm++] = mo;
    if (nm == 0) return 0;

    int best_m1 = 0, best_m2 = 0, best_i = 0, best_j = 0;
    uint32_t best_ni = 0, best_nj = 0;
    int best_delta = 1000000;
    int trials = ((int)(xorshift128p() % 100ULL) < bias_pct) ? 3 : 1;

    for (int tr = 0; tr < trials; tr++) {
        int mo = modes[xorshift128p() % (uint64_t)nm];
        Mask128 act = s->has_adj[mo];
        int cnt = m128_popcount(act);
        int i = m128_nth_bit(act, (int)(xorshift128p() % (uint64_t)cnt));
        Mask128 peers = s->adj[mo][i];
        int pcnt = m128_popcount(peers);
        int j = m128_nth_bit(peers, (int)(xorshift128p() % (uint64_t)pcnt));
        int dir = (int)(xorshift128p() & 1ULL);
        int m1 = dir ? (mo + 1) % 3 : (mo + 2) % 3;
        int m2 = dir ? (mo + 2) % 3 : (mo + 1) % 3;
        uint32_t old_i = s->v[m1][i], old_j = s->v[m2][j];
        uint32_t new_i = old_i ^ s->v[m1][j];
        uint32_t new_j = old_j ^ s->v[m2][i];
        int delta = (__builtin_popcount(new_i) + __builtin_popcount(new_j))
                  - (__builtin_popcount(old_i) + __builtin_popcount(old_j));
        if (delta < best_delta) {
            best_delta = delta;
            best_m1 = m1; best_m2 = m2;
            best_i = i; best_j = j;
            best_ni = new_i; best_nj = new_j;
        }
    }
    set_vec(s, best_m1, best_i, best_ni);
    set_vec(s, best_m2, best_j, best_nj);
    *dirty_out = m128_or(m128_bit(best_i), m128_bit(best_j));
    return 1;
}

/* Fast exact F_2 verification on 100% of m*n*n*p*m*p entries */
static int verify_f2_exact(const SchemeF2 *s) {
    int m = s->m, n = s->n, p = s->p, R = s->R;
    int errs = 0;
    for (int i = 0; i < m; i++) {
        for (int j = 0; j < n; j++) {
            uint32_t ubit = 1u << (i * n + j);
            for (int k = 0; k < n; k++) {
                for (int l = 0; l < p; l++) {
                    uint32_t vbit = 1u << (k * p + l);
                    uint32_t w_acc = 0u;
                    for (int r = 0; r < R; r++) {
                        if ((s->v[0][r] & ubit) && (s->v[1][r] & vbit))
                            w_acc ^= s->v[2][r];
                    }
                    uint32_t expected = (j == k) ? (1u << (i * p + l)) : 0u;
                    uint32_t diff = w_acc ^ expected;
                    if (diff) errs += __builtin_popcount(diff);
                }
            }
        }
    }
    return errs;
}

static int verify_z_exact(int m, int n, int p, int R,
                          const int64_t U[MAXR][MAX_ENTRIES],
                          const int64_t V[MAXR][MAX_ENTRIES],
                          const int64_t W[MAXR][MAX_ENTRIES]) {
    int errs = 0;
    for (int i = 0; i < m; i++)
    for (int j = 0; j < n; j++) {
        int aidx = i * n + j;
        for (int k = 0; k < n; k++)
        for (int l = 0; l < p; l++) {
            int bidx = k * p + l;
            for (int q = 0; q < m; q++)
            for (int t = 0; t < p; t++) {
                int cidx = q * p + t;
                int64_t acc = 0;
                for (int r = 0; r < R; r++)
                    acc += U[r][aidx] * V[r][bidx] * W[r][cidx];
                int64_t expected = (q == i && j == k && t == l) ? 1 : 0;
                if (acc != expected) errs++;
            }
        }
    }
    return errs;
}

/* Verify an exact F_2 dual obstruction certificate for mod-4 lifting:
 * mode = 0: unrestricted Z/4Z Hensel lift (all R*(mn+np+mp) entries free mod 4)
 * mode = 1: support-preserving {-1,0,+1} sign lift (only nonzero entries free mod 4)
 * Each triple index idx encodes (a, b, c) with idx = (a * np + b) * mp + c.
 */
static int verify_mod4_dual_cert(const SchemeF2 *s, int support_only,
                                 const uint32_t *triples, int n_triples) {
    int m = s->m, n = s->n, p = s->p, R = s->R;
    int mn = m * n, np = n * p, mp = m * p;
    int total_eqs = mn * np * mp;
    if (n_triples <= 0 || total_eqs <= 0) return 0;

    uint32_t par_u[MAXR], par_v[MAXR], par_w[MAXR];
    memset(par_u, 0, sizeof(par_u));
    memset(par_v, 0, sizeof(par_v));
    memset(par_w, 0, sizeof(par_w));
    int rhs_par = 0;

    for (int idx = 0; idx < n_triples; idx++) {
        uint32_t code = triples[idx];
        if (code >= (uint32_t)total_eqs) return 0;
        int c = (int)(code % (uint32_t)mp);
        uint32_t q = code / (uint32_t)mp;
        int b = (int)(q % (uint32_t)np);
        int a = (int)(q / (uint32_t)np);

        int i = a / n, j = a % n;
        int k = b / p, l = b % p;
        int qi = c / p, tl = c % p;
        int delta = (qi == i && j == k && tl == l) ? 1 : 0;

        uint32_t ubit = 1u << a;
        uint32_t vbit = 1u << b;
        uint32_t wbit = 1u << c;

        int cnt = 0;
        for (int r = 0; r < R; r++) {
            int hu = (s->v[0][r] & ubit) ? 1 : 0;
            int hv = (s->v[1][r] & vbit) ? 1 : 0;
            int hw = (s->v[2][r] & wbit) ? 1 : 0;
            if (hu && hv && hw) cnt++;
            if (support_only) {
                if (hu && hv && hw) {
                    par_u[r] ^= ubit;
                    par_v[r] ^= vbit;
                    par_w[r] ^= wbit;
                }
            } else {
                if (hv && hw) par_u[r] ^= ubit;
                if (hu && hw) par_v[r] ^= vbit;
                if (hu && hv) par_w[r] ^= wbit;
            }
        }
        if (((cnt ^ delta) & 1) != 0) return 0; /* scheme wasn't valid mod 2 */
        int half = (delta - cnt) / 2;
        rhs_par ^= (half & 1);
    }

    for (int r = 0; r < R; r++) {
        if (par_u[r] != 0u || par_v[r] != 0u || par_w[r] != 0u) return 0;
    }
    return rhs_par == 1;
}

/* ======================== Seed I/O ======================== */

static int load_seed_txt(const char *path, SchemeF2 *s) {
    FILE *fp = fopen(path, "r");
    if (!fp) return 0;
    if (fscanf(fp, "%d %d %d %d", &s->m, &s->n, &s->p, &s->R) != 4) {
        fclose(fp); return 0;
    }
    if (s->m <= 0 || s->n <= 0 || s->p <= 0 || s->R <= 0 || s->R > MAXR ||
        s->m * s->n > MAX_ENTRIES || s->n * s->p > MAX_ENTRIES || s->m * s->p > MAX_ENTRIES) {
        fclose(fp); return 0;
    }
    for (int r = 0; r < s->R; r++) {
        unsigned int u, v, w;
        if (fscanf(fp, "%x %x %x", &u, &v, &w) != 3) {
            fclose(fp); return 0;
        }
        s->v[0][r] = (uint32_t)u;
        s->v[1][r] = (uint32_t)v;
        s->v[2][r] = (uint32_t)w;
    }
    fclose(fp);
    rebuild_adj(s);
    return 1;
}

static int save_scheme_txt(const char *path, const SchemeF2 *s) {
    FILE *fp = fopen(path, "w");
    if (!fp) return 0;
    fprintf(fp, "%d %d %d %d\n", s->m, s->n, s->p, s->R);
    for (int r = 0; r < s->R; r++) {
        fprintf(fp, "%x %x %x\n", s->v[0][r], s->v[1][r], s->v[2][r]);
    }
    fclose(fp);
    return 1;
}

/* ======================== Search & Sparsify Engines ======================== */

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

typedef struct {
    SchemeF2 items[POOL_CAP];
    uint64_t hashes[POOL_CAP];
    int nnzs[POOL_CAP];
    int count;
    int best_rank;
} ElitePool;

static void pool_reset(ElitePool *pool, const SchemeF2 *s) {
    pool->count = 1;
    pool->best_rank = s->R;
    pool->items[0] = *s;
    pool->hashes[0] = scheme_hash(s);
    pool->nnzs[0] = scheme_nnz(s);
}

static void pool_try_add(ElitePool *pool, const SchemeF2 *s) {
    if (s->R > pool->best_rank) return;
    if (s->R < pool->best_rank) {
        pool_reset(pool, s);
        return;
    }
    uint64_t h = scheme_hash(s);
    int nnz = scheme_nnz(s);
    for (int i = 0; i < pool->count; i++) {
        if (pool->hashes[i] == h) return;
    }
    if (pool->count < POOL_CAP) {
        int idx = pool->count++;
        pool->items[idx] = *s;
        pool->hashes[idx] = h;
        pool->nnzs[idx] = nnz;
    } else {
        int worst = 0;
        for (int i = 1; i < pool->count; i++) {
            if (pool->nnzs[i] > pool->nnzs[worst]) worst = i;
        }
        if (nnz < pool->nnzs[worst]) {
            pool->items[worst] = *s;
            pool->hashes[worst] = h;
            pool->nnzs[worst] = nnz;
        }
    }
}

static int run_search(const char *seed_path, const char *out_path,
                      int target_rank, double time_budget_s,
                      uint64_t seed_u64, int max_plus) {
    SchemeF2 initial;
    if (!load_seed_txt(seed_path, &initial)) {
        fprintf(stderr, "ERROR: failed to load seed %s\n", seed_path);
        return 1;
    }
    if (verify_f2_exact(&initial) != 0) {
        fprintf(stderr, "ERROR: seed %s failed exact F_2 verification\n", seed_path);
        return 1;
    }
    rng_seed(seed_u64);
    reduce_all_full(&initial, m128_all(initial.R));
    while (check_reducible_neighbors(&initial, m128_all(initial.R))) {}

    ElitePool pool;
    pool_reset(&pool, &initial);
    SchemeF2 best = initial;
    int best_nnz = scheme_nnz(&best);
    if (out_path) save_scheme_txt(out_path, &best);

    double t0 = now_sec();
    uint64_t total_flips = 0;
    uint64_t restarts = 0;
    printf("[SEARCH] <%d,%d,%d> init_R=%d nnz=%d target=%d budget=%.1fs seed=%llu\n",
           best.m, best.n, best.p, best.R, best_nnz, target_rank,
           time_budget_s, (unsigned long long)seed_u64);
    fflush(stdout);

    static const int bias_sched[4] = { 0, 0, 0, 20 };

    while (now_sec() - t0 < time_budget_s) {
        if (best.R <= target_rank) break;
        restarts++;
        int pick = (int)(xorshift128p() % (uint64_t)pool.count);
        SchemeF2 cur = pool.items[pick];
        int bias = bias_sched[restarts & 3ULL];

        /* Apply plus transitions (mandatory if isolated vertex with zero edges) */
        int has_edges = m128_nonzero(cur.has_adj[0]) || m128_nonzero(cur.has_adj[1]) || m128_nonzero(cur.has_adj[2]);
        int n_plus = 0;
        if (!has_edges && max_plus > 0) {
            n_plus = (max_plus >= 2 && (xorshift128p() & 3ULL) == 0ULL) ? 2 : 1;
        } else if (restarts > 2 && max_plus > 0) {
            uint64_t rv = xorshift128p() % 10ULL;
            if (rv < 5) n_plus = 1;
            else if (rv < 8 && max_plus >= 2) n_plus = 2;
        }
        int cap_rank = best.R + max_plus;
        if (cap_rank > MAXR) cap_rank = MAXR;
        int cd = 0;
        for (int pl = 0; pl < n_plus; pl++) {
            if (do_plus_transition(&cur, cap_rank)) cd = 64;
        }

        int walk_len = 60000 + (int)(xorshift128p() % 140000ULL);
        for (int step = 0; step < walk_len; step++) {
            Mask128 dirty;
            if (!adaptive_flip(&cur, bias, &dirty)) {
                if (!do_plus_transition(&cur, cap_rank)) break;
                cd = 64;
                continue;
            }
            total_flips++;
            int red = reduce_all_full(&cur, dirty);
            if (!red && cd == 0 && check_reducible_neighbors(&cur, dirty)) red = 1;
            if (cd > 0) cd--;
            if (red) {
                if (cd == 0) {
                    while (check_reducible_neighbors(&cur, m128_all(cur.R))) {}
                }
                if (cur.R < best.R) {
                    if (verify_f2_exact(&cur) != 0) {
                        fprintf(stderr, "FATAL: verification failed after reduction!\n");
                        return 2;
                    }
                    best = cur;
                    best_nnz = scheme_nnz(&best);
                    pool_reset(&pool, &best);
                    if (out_path) save_scheme_txt(out_path, &best);
                    double dt = now_sec() - t0;
                    printf("  [IMPROVED] t=%.2fs flips=%llu R=%d nnz=%d (%.2fM flips/s)\n",
                           dt, (unsigned long long)total_flips, best.R, best_nnz,
                           (double)total_flips / (dt > 1e-6 ? dt * 1e6 : 1e6));
                    fflush(stdout);
                    if (best.R <= target_rank) break;
                } else if (cur.R == best.R) {
                    int nnz = scheme_nnz(&cur);
                    pool_try_add(&pool, &cur);
                    if (nnz < best_nnz && verify_f2_exact(&cur) == 0) {
                        best = cur;
                        best_nnz = nnz;
                        if (out_path) save_scheme_txt(out_path, &best);
                    }
                }
            } else if (cur.R == best.R && (step & 1023) == 0) {
                pool_try_add(&pool, &cur);
            }
            if ((step & 8191) == 0 && (now_sec() - t0 >= time_budget_s)) break;
        }
    }

    double dt = now_sec() - t0;
    int errs = verify_f2_exact(&best);
    printf("[DONE] <%d,%d,%d> best_R=%d best_nnz=%d verify_errs=%d flips=%llu restarts=%llu elapsed=%.2fs rate=%.2fM/s\n",
           best.m, best.n, best.p, best.R, best_nnz, errs,
           (unsigned long long)total_flips, (unsigned long long)restarts, dt,
           (double)total_flips / (dt > 1e-6 ? dt * 1e6 : 1e6));
    if (out_path) save_scheme_txt(out_path, &best);
    return errs == 0 ? 0 : 2;
}

/* Exact de Groote elementary basis moves over GL_m(F_2) x GL_n(F_2) x GL_p(F_2):
 *   axis=0 (P = E_{i,j} on m): row j of U_r ^= row i of U_r; row i of W_r ^= row j of W_r
 *   axis=1 (Q = E_{i,j} on n): col i of U_r ^= col j of U_r; row j of V_r ^= row i of V_r
 *   axis=2 (S = E_{i,j} on p): col i of V_r ^= col j of V_r; col j of W_r ^= col i of W_r
 */
static inline uint32_t xor_row(uint32_t mask, int cols, int dst_r, int src_r) {
    uint32_t rmask = ((1u << cols) - 1u);
    uint32_t src_bits = (mask >> (src_r * cols)) & rmask;
    return mask ^ (src_bits << (dst_r * cols));
}

static inline uint32_t xor_col(uint32_t mask, int rows, int cols, int dst_c, int src_c) {
    uint32_t out = mask;
    for (int r = 0; r < rows; r++) {
        uint32_t bit = (mask >> (r * cols + src_c)) & 1u;
        out ^= (bit << (r * cols + dst_c));
    }
    return out;
}

static void apply_degroote_elem(SchemeF2 *s, int axis, int i, int j) {
    int m = s->m, n = s->n, p = s->p, R = s->R;
    if (axis == 0) {
        for (int r = 0; r < R; r++) {
            s->v[0][r] = xor_row(s->v[0][r], n, j, i);
            s->v[2][r] = xor_row(s->v[2][r], p, i, j);
        }
    } else if (axis == 1) {
        for (int r = 0; r < R; r++) {
            s->v[0][r] = xor_col(s->v[0][r], m, n, i, j);
            s->v[1][r] = xor_row(s->v[1][r], p, j, i);
        }
    } else {
        for (int r = 0; r < R; r++) {
            s->v[1][r] = xor_col(s->v[1][r], n, p, i, j);
            s->v[2][r] = xor_col(s->v[2][r], m, p, j, i);
        }
    }
}

static int degroote_steepest_descent(SchemeF2 *s) {
    int cur_nnz = scheme_nnz(s);
    int dims[3] = { s->m, s->n, s->p };
    for (;;) {
        int best_ax = -1, best_i = 0, best_j = 0;
        int best_nnz = cur_nnz;
        for (int ax = 0; ax < 3; ax++) {
            int d = dims[ax];
            for (int i = 0; i < d; i++) {
                for (int j = 0; j < d; j++) {
                    if (i == j) continue;
                    apply_degroote_elem(s, ax, i, j);
                    int nnz = scheme_nnz(s);
                    apply_degroote_elem(s, ax, i, j); /* involution: undo */
                    if (nnz < best_nnz) {
                        best_nnz = nnz;
                        best_ax = ax; best_i = i; best_j = j;
                    }
                }
            }
        }
        if (best_ax < 0) break;
        apply_degroote_elem(s, best_ax, best_i, best_j);
        cur_nnz = best_nnz;
    }
    rebuild_adj(s);
    return cur_nnz;
}

static int run_sparsify(const char *seed_path, const char *out_path,
                        double time_budget_s, uint64_t seed_u64) {
    SchemeF2 cur;
    if (!load_seed_txt(seed_path, &cur) || verify_f2_exact(&cur) != 0) {
        fprintf(stderr, "ERROR: invalid seed %s\n", seed_path);
        return 1;
    }
    rng_seed(seed_u64);
    SchemeF2 best = cur;
    int init_nnz = scheme_nnz(&best);
    int best_nnz = degroote_steepest_descent(&best);
    double t0 = now_sec();
    uint64_t total_moves = 0;

    printf("[SPARSIFY] <%d,%d,%d> R=%d init_nnz=%d after_greedy_GL=%d budget=%.1fs seed=%llu\n",
           best.m, best.n, best.p, best.R, init_nnz, best_nnz, time_budget_s,
           (unsigned long long)seed_u64);
    fflush(stdout);
    if (out_path) save_scheme_txt(out_path, &best);

    int dims[3] = { best.m, best.n, best.p };
    int round = 0;
    while (now_sec() - t0 < time_budget_s) {
        round++;
        cur = best;

        /* Phase A: Multi-start de Groote GL_m x GL_n x GL_p random kick + steepest descent */
        int kicks = 2 + (int)(xorshift128p() % 8ULL);
        for (int k = 0; k < kicks; k++) {
            int ax = (int)(xorshift128p() % 3ULL);
            int d = dims[ax];
            if (d < 2) continue;
            int i = (int)(xorshift128p() % (uint64_t)d);
            int j = (int)(xorshift128p() % (uint64_t)(d - 1));
            if (j >= i) j++;
            apply_degroote_elem(&cur, ax, i, j);
            total_moves++;
        }
        int nnz = degroote_steepest_descent(&cur);
        if (nnz < best_nnz && verify_f2_exact(&cur) == 0) {
            best = cur;
            best_nnz = nnz;
            if (out_path) save_scheme_txt(out_path, &best);
            printf("  [DEGROOTE] t=%.2fs R=%d nnz=%d moves=%llu\n",
                   now_sec() - t0, best.R, best_nnz, (unsigned long long)total_moves);
            fflush(stdout);
        }

        /* Phase B: Plus-transition + re-reduce + de Groote descent (explores other R basins!) */
        if ((round % 4) == 0 && cur.R < MAXR) {
            cur = best;
            do_plus_transition(&cur, cur.R + 1);
            for (int step = 0; step < 30000 && cur.R > best.R; step++) {
                Mask128 dirty;
                if (!adaptive_flip(&cur, 15, &dirty)) break;
                total_moves++;
                reduce_all_full(&cur, dirty);
                check_reducible_neighbors(&cur, dirty);
            }
            if (cur.R <= best.R) {
                while (check_reducible_neighbors(&cur, m128_all(cur.R))) {}
                int bnnz = degroote_steepest_descent(&cur);
                if ((cur.R < best.R || (cur.R == best.R && bnnz < best_nnz)) &&
                    verify_f2_exact(&cur) == 0) {
                    best = cur;
                    best_nnz = bnnz;
                    if (out_path) save_scheme_txt(out_path, &best);
                    printf("  [PLUS+GL] t=%.2fs R=%d nnz=%d moves=%llu\n",
                           now_sec() - t0, best.R, best_nnz, (unsigned long long)total_moves);
                    fflush(stdout);
                }
            }
        }
    }

    int errs = verify_f2_exact(&best);
    if (out_path) save_scheme_txt(out_path, &best);
    printf("[SPARSIFY_DONE] <%d,%d,%d> R=%d best_nnz=%d verify_errs=%d moves=%llu elapsed=%.2fs\n",
           best.m, best.n, best.p, best.R, best_nnz, errs,
           (unsigned long long)total_moves, now_sec() - t0);
    return errs == 0 ? 0 : 2;
}

/* ======================== Adaptive Metropolis Beam Search ======================== */

#define BEAM_CAP 128

typedef struct {
    SchemeF2 items[BEAM_CAP];
    uint64_t hashes[BEAM_CAP];
    int scores[BEAM_CAP];
    int count;
    int max_rank;
} BeamPool;

static inline int scheme_edge_count(const SchemeF2 *s) {
    int e = 0;
    for (int mo = 0; mo < 3; mo++) {
        Mask128 act = s->has_adj[mo];
        while (m128_nonzero(act)) {
            int i = m128_pop_lsb(&act);
            e += m128_popcount(s->adj[mo][i]);
        }
    }
    return e >> 1;
}

static inline int scheme_beam_score(const SchemeF2 *s) {
    /* Lower is better: prefer sparse vectors with rich flip-graph connectivity */
    return scheme_nnz(s) - scheme_edge_count(s);
}

static void beam_clear(BeamPool *bp, int max_rank) {
    bp->count = 0;
    bp->max_rank = max_rank;
}

static void beam_add(BeamPool *bp, const SchemeF2 *s) {
    if (s->R > bp->max_rank) return;
    if (s->R < bp->max_rank) {
        bp->count = 0;
        bp->max_rank = s->R;
    }
    uint64_t h = scheme_hash(s);
    int sc = scheme_beam_score(s);
    for (int i = 0; i < bp->count; i++) {
        if (bp->hashes[i] == h) return;
    }
    if (bp->count < BEAM_CAP) {
        int idx = bp->count++;
        bp->items[idx] = *s;
        bp->hashes[idx] = h;
        bp->scores[idx] = sc;
    } else {
        int worst = 0;
        for (int i = 1; i < bp->count; i++) {
            if (bp->scores[i] > bp->scores[worst]) worst = i;
        }
        if (sc < bp->scores[worst]) {
            bp->items[worst] = *s;
            bp->hashes[worst] = h;
            bp->scores[worst] = sc;
        }
    }
}

/* Pure integer convex-potential Metropolis flip (zero floats):
 * Potential P(w) = max(0, w - w0)^2 lets weight 1..w0 move freely so basis
 * vectors combine easily, while exponentially suppressing dense high-weight
 * thermalization into the 2^(mn) ambient space.
 */
static inline int convex_pot(uint32_t x, int w0) {
    int w = __builtin_popcount(x);
    int ex = w - w0;
    return ex > 0 ? ex * ex : 0;
}

static int metropolis_flip(SchemeF2 *s, int temp_idx, Mask128 *dirty_out) {
    static const int w0_lut[4] = { 3, 4, 5, 32 };
    /* Acceptance probability out of 256 indexed by min(delta_pot, 15) */
    static const uint8_t acc_lut[4][16] = {
        /* temp 0 (w0=3): tight sparse */
        { 255, 180, 120,  72,  40,  22,  11,   5,   2,   1,   0,   0,   0,   0,   0,   0 },
        /* temp 1 (w0=4): recursive Strassen sweet spot */
        { 255, 212, 164, 118,  80,  52,  32,  18,   9,   4,   2,   1,   0,   0,   0,   0 },
        /* temp 2 (w0=5): warm manifold */
        { 255, 232, 200, 168, 134, 102,  74,  52,  34,  20,  12,   6,   3,   1,   0,   0 },
        /* temp 3 (w0=32): unconstrained KM flip */
        { 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255 },
    };
    int modes[3], nm = 0;
    for (int mo = 0; mo < 3; mo++) if (m128_nonzero(s->has_adj[mo])) modes[nm++] = mo;
    if (nm == 0) return 0;

    int ti = temp_idx & 3;
    int w0 = w0_lut[ti];

    for (int tries = 0; tries < 16; tries++) {
        int mo = modes[xorshift128p() % (uint64_t)nm];
        Mask128 act = s->has_adj[mo];
        int i = m128_nth_bit(act, (int)(xorshift128p() % (uint64_t)m128_popcount(act)));
        Mask128 peers = s->adj[mo][i];
        int j = m128_nth_bit(peers, (int)(xorshift128p() % (uint64_t)m128_popcount(peers)));
        int dir = (int)(xorshift128p() & 1ULL);
        int m1 = dir ? (mo + 1) % 3 : (mo + 2) % 3;
        int m2 = dir ? (mo + 2) % 3 : (mo + 1) % 3;

        uint32_t old_i = s->v[m1][i], old_j = s->v[m2][j];
        uint32_t new_i = old_i ^ s->v[m1][j];
        uint32_t new_j = old_j ^ s->v[m2][i];
        int ok = 1;
        if (ti < 3) {
            int dpot = (convex_pot(new_i, w0) + convex_pot(new_j, w0))
                     - (convex_pot(old_i, w0) + convex_pot(old_j, w0));
            if (dpot > 0) {
                int idx = (dpot > 15) ? 15 : dpot;
                uint8_t thr = acc_lut[ti][idx];
                if (thr == 0 || (uint8_t)(xorshift128p() & 255ULL) >= thr) ok = 0;
            }
        }
        if (ok || tries == 15) {
            set_vec(s, m1, i, new_i);
            set_vec(s, m2, j, new_j);
            *dirty_out = m128_or(m128_bit(i), m128_bit(j));
            return 1;
        }
    }
    return 0;
}

static int run_beam_search(const char *seed_path, const char *out_path,
                           int target_rank, double time_budget_s,
                           uint64_t seed_u64, int max_plus) {
    SchemeF2 initial;
    if (!load_seed_txt(seed_path, &initial) || verify_f2_exact(&initial) != 0) {
        fprintf(stderr, "ERROR: invalid seed %s\n", seed_path);
        return 1;
    }
    rng_seed(seed_u64);
    reduce_all_full(&initial, m128_all(initial.R));
    while (check_reducible_neighbors(&initial, m128_all(initial.R))) {}

    BeamPool *cur_pool  = (BeamPool *)malloc(sizeof(BeamPool));
    BeamPool *next_pool = (BeamPool *)malloc(sizeof(BeamPool));
    if (!cur_pool || !next_pool) {
        free(cur_pool); free(next_pool);
        fprintf(stderr, "ERROR: OOM allocating beam pools\n");
        return 1;
    }
    beam_clear(cur_pool, initial.R);
    beam_add(cur_pool, &initial);
    beam_clear(next_pool, initial.R - 1);

    SchemeF2 best = initial;
    int best_nnz = scheme_nnz(&best);
    if (out_path) save_scheme_txt(out_path, &best);

    double t0 = now_sec();
    double t_first_next = -1.0;
    double t_level_start = t0;
    uint64_t total_flips = 0;
    uint64_t walks = 0;

    printf("[BEAM] <%d,%d,%d> init_R=%d nnz=%d target=%d budget=%.1fs seed=%llu\n",
           best.m, best.n, best.p, best.R, best_nnz, target_rank,
           time_budget_s, (unsigned long long)seed_u64);
    fflush(stdout);

    static const uint64_t cd_sched[3] = { 48ULL, 128ULL, 256ULL };

    while (now_sec() - t0 < time_budget_s) {
        if (best.R <= target_rank) break;
        walks++;

        /* Advance beam level once next_pool has diverse schemes or patience expires */
        if (next_pool->count > 0) {
            double since_hit = now_sec() - t_first_next;
            int min_fill = (next_pool->max_rank <= target_rank + 5) ? 64 : 24;
            double wait_s = (next_pool->max_rank <= target_rank + 5) ? 2.5 : 0.35;
            if (next_pool->count >= min_fill || since_hit >= wait_s) {
                BeamPool *tmp = cur_pool;
                cur_pool = next_pool;
                next_pool = tmp;
                beam_clear(next_pool, cur_pool->max_rank - 1);
                t_first_next = -1.0;
                t_level_start = now_sec();
            }
        }

        int pick = (int)(xorshift128p() % (uint64_t)cur_pool->count);
        SchemeF2 cur = cur_pool->items[pick];
        int R_level = cur_pool->max_rank;

        /* Cycle temperatures: convex sparse manifold (w0=2,3,4) + occasional free KM */
        static const int temp_sched[8] = { 0, 1, 1, 2, 0, 1, 2, 3 };
        int temp_idx = temp_sched[walks & 7ULL];

        /* Apply plus transitions WITH anti-reversion cooldown when isolated or stalled */
        int has_edges = m128_nonzero(cur.has_adj[0]) || m128_nonzero(cur.has_adj[1]) || m128_nonzero(cur.has_adj[2]);
        double level_elapsed = now_sec() - t_level_start;
        int n_plus = 0;
        if (!has_edges && max_plus > 0) {
            n_plus = (max_plus >= 2 && (xorshift128p() & 3ULL) == 0ULL) ? 2 : 1;
        } else if (max_plus > 0 && level_elapsed > 1.5 && (walks % 3ULL) == 0ULL) {
            uint64_t rv = xorshift128p() % 10ULL;
            if (rv < 5) n_plus = 1;
            else if (rv < 8 && max_plus >= 2 && level_elapsed > 4.0) n_plus = 2;
        }
        int cap_rank = R_level + max_plus;
        if (cap_rank > MAXR) cap_rank = MAXR;
        uint64_t cd = 0;
        for (int pl = 0; pl < n_plus; pl++) {
            if (do_plus_transition(&cur, cap_rank)) {
                cd = cd_sched[(walks + (uint64_t)pl) % 3ULL];
            }
        }

        /* Focused walks stay inside the sparse high-collision manifold */
        int walk_len = 2500 + (int)(xorshift128p() % 8500ULL);
        if (level_elapsed > 4.0) walk_len += 12000;

        for (int step = 0; step < walk_len; step++) {
            Mask128 dirty;
            if (!metropolis_flip(&cur, temp_idx, &dirty)) {
                if (!do_plus_transition(&cur, cap_rank)) break;
                cd = cd_sched[walks % 3ULL];
                continue;
            }
            total_flips++;
            int red = reduce_all_full(&cur, dirty);
            if (!red && cd == 0 && check_reducible_neighbors(&cur, dirty)) red = 1;
            if (cd > 0) cd--;

            if (red) {
                if (cd == 0) {
                    while (check_reducible_neighbors(&cur, m128_all(cur.R))) {}
                }
                if (cur.R < R_level) {
                    if (cur.R < best.R) {
                        if (verify_f2_exact(&cur) != 0) {
                            fprintf(stderr, "FATAL: verification failed in beam!\n");
                            free(cur_pool); free(next_pool);
                            return 2;
                        }
                        best = cur;
                        best_nnz = scheme_nnz(&best);
                        if (out_path) save_scheme_txt(out_path, &best);
                        double dt = now_sec() - t0;
                        printf("  [BEAM_IMPROVED] t=%.2fs flips=%llu R=%d nnz=%d pool=%d (%.2fM/s)\n",
                               dt, (unsigned long long)total_flips, best.R, best_nnz,
                               cur_pool->count,
                               (double)total_flips / (dt > 1e-6 ? dt * 1e6 : 1e6));
                        fflush(stdout);
                    } else if (cur.R == best.R) {
                        int nnz = scheme_nnz(&cur);
                        if (nnz < best_nnz && verify_f2_exact(&cur) == 0) {
                            best = cur;
                            best_nnz = nnz;
                            if (out_path) save_scheme_txt(out_path, &best);
                        }
                    }
                    if (next_pool->count == 0) t_first_next = now_sec();
                    beam_add(next_pool, &cur);
                    break; /* keep beam diversity across independent trajectories */
                } else if (cur.R == R_level) {
                    beam_add(cur_pool, &cur);
                }
            } else if (cur.R == R_level && (step & 511) == 511) {
                beam_add(cur_pool, &cur);
            }
            if ((step & 2047) == 0 && (now_sec() - t0 >= time_budget_s)) break;
        }
    }

    double dt = now_sec() - t0;
    int errs = verify_f2_exact(&best);
    printf("[BEAM_DONE] <%d,%d,%d> best_R=%d best_nnz=%d verify_errs=%d flips=%llu walks=%llu elapsed=%.2fs rate=%.2fM/s\n",
           best.m, best.n, best.p, best.R, best_nnz, errs,
           (unsigned long long)total_flips, (unsigned long long)walks, dt,
           (double)total_flips / (dt > 1e-6 ? dt * 1e6 : 1e6));
    if (out_path) save_scheme_txt(out_path, &best);
    free(cur_pool);
    free(next_pool);
    return errs == 0 ? 0 : 2;
}

/* Pure uniform random flip (maximum speed ~4-5M flips/sec) */
static inline int uniform_flip(SchemeF2 *s, Mask128 *dirty_out) {
    int modes[3], nm = 0;
    for (int mo = 0; mo < 3; mo++) if (m128_nonzero(s->has_adj[mo])) modes[nm++] = mo;
    if (nm == 0) return 0;
    int mo = modes[xorshift128p() % (uint64_t)nm];
    Mask128 act = s->has_adj[mo];
    int i = m128_nth_bit(act, (int)(xorshift128p() % (uint64_t)m128_popcount(act)));
    Mask128 peers = s->adj[mo][i];
    int j = m128_nth_bit(peers, (int)(xorshift128p() % (uint64_t)m128_popcount(peers)));
    int dir = (int)(xorshift128p() & 1ULL);
    int m1 = dir ? (mo + 1) % 3 : (mo + 2) % 3;
    int m2 = dir ? (mo + 2) % 3 : (mo + 1) % 3;
    uint32_t new_i = s->v[m1][i] ^ s->v[m1][j];
    uint32_t new_j = s->v[m2][j] ^ s->v[m2][i];
    set_vec(s, m1, i, new_i);
    set_vec(s, m2, j, new_j);
    *dirty_out = m128_or(m128_bit(i), m128_bit(j));
    return 1;
}

/* Escalating plus-bridge search with cd=64 anti-reversion cooldown:
 * Prevents check_reducible_neighbors from immediately undoing do_plus_transition,
 * enabling genuine multi-plus bridges R -> R+1 -> R+2 -> R+3 -> R-1!
 */
static int run_bridge_search(const char *seed_path, const char *out_path,
                             int target_rank, double time_budget_s,
                             uint64_t seed_u64, int max_plus, uint64_t stall_limit) {
    SchemeF2 s;
    if (!load_seed_txt(seed_path, &s) || verify_f2_exact(&s) != 0) {
        fprintf(stderr, "ERROR: invalid seed %s\n", seed_path);
        return 1;
    }
    rng_seed(seed_u64);
    reduce_all_full(&s, m128_all(s.R));
    while (check_reducible_neighbors(&s, m128_all(s.R))) {}

    ElitePool pool;
    pool_reset(&pool, &s);
    SchemeF2 best = s;
    int best_nnz = scheme_nnz(&best);
    if (out_path) save_scheme_txt(out_path, &best);

    double t0 = now_sec();
    uint64_t total_flips = 0, no_red = 0, cd = 0, plus_cnt = 0;
    static const uint64_t cd_sched[3] = { 64ULL, 192ULL, 512ULL };

    printf("[BRIDGE] <%d,%d,%d> init_R=%d nnz=%d target=%d budget=%.1fs seed=%llu max_plus=%d stall=%llu\n",
           best.m, best.n, best.p, best.R, best_nnz, target_rank,
           time_budget_s, (unsigned long long)seed_u64, max_plus,
           (unsigned long long)stall_limit);
    fflush(stdout);

    for (;;) {
        if (best.R <= target_rank) break;
        if ((total_flips & 8191ULL) == 0ULL && (now_sec() - t0 >= time_budget_s)) break;

        Mask128 dirty;
        if (!uniform_flip(&s, &dirty)) {
            int cap = best.R + max_plus;
            if (cap > MAXR) cap = MAXR;
            if (!do_plus_transition(&s, cap)) {
                int pick = (int)(xorshift128p() % (uint64_t)pool.count);
                s = pool.items[pick];
                do_plus_transition(&s, cap);
            }
            plus_cnt++;
            cd = cd_sched[plus_cnt % 3ULL];
            no_red = 0;
            continue;
        }
        total_flips++;

        int red = reduce_all_full(&s, dirty);
        if (!red && cd == 0 && check_reducible_neighbors(&s, dirty)) red = 1;
        if (cd > 0) cd--;

        if (red) {
            no_red = 0;
            if (cd == 0) {
                while (check_reducible_neighbors(&s, m128_all(s.R))) {}
            }
            if (s.R < best.R) {
                if (verify_f2_exact(&s) != 0) {
                    fprintf(stderr, "FATAL: verification failed in bridge!\n");
                    return 2;
                }
                best = s;
                best_nnz = scheme_nnz(&best);
                pool_reset(&pool, &best);
                if (out_path) save_scheme_txt(out_path, &best);
                double dt = now_sec() - t0;
                printf("  [BRIDGE_IMPROVED] t=%.2fs flips=%llu R=%d nnz=%d plus=%llu (%.2fM/s)\n",
                       dt, (unsigned long long)total_flips, best.R, best_nnz,
                       (unsigned long long)plus_cnt,
                       (double)total_flips / (dt > 1e-6 ? dt * 1e6 : 1e6));
                fflush(stdout);
            } else if (s.R == best.R) {
                pool_try_add(&pool, &s);
                int nnz = scheme_nnz(&s);
                if (nnz < best_nnz && verify_f2_exact(&s) == 0) {
                    best = s;
                    best_nnz = nnz;
                    if (out_path) save_scheme_txt(out_path, &best);
                }
            }
        } else {
            if (s.R == best.R && (total_flips & 1023ULL) == 0ULL) {
                pool_try_add(&pool, &s);
            }
            no_red++;
            if (no_red >= stall_limit) {
                int cap = best.R + max_plus;
                if (cap > MAXR) cap = MAXR;
                if (s.R < cap) {
                    do_plus_transition(&s, cap);
                } else {
                    int pick = (int)(xorshift128p() % (uint64_t)pool.count);
                    s = pool.items[pick];
                    do_plus_transition(&s, cap);
                }
                plus_cnt++;
                no_red = 0;
                cd = cd_sched[plus_cnt % 3ULL];
            }
        }
    }

    double dt = now_sec() - t0;
    int errs = verify_f2_exact(&best);
    printf("[BRIDGE_DONE] <%d,%d,%d> best_R=%d best_nnz=%d verify_errs=%d flips=%llu plus=%llu pool=%d elapsed=%.2fs rate=%.2fM/s\n",
           best.m, best.n, best.p, best.R, best_nnz, errs,
           (unsigned long long)total_flips, (unsigned long long)plus_cnt, pool.count, dt,
           (double)total_flips / (dt > 1e-6 ? dt * 1e6 : 1e6));
    if (out_path) save_scheme_txt(out_path, &best);
    return errs == 0 ? 0 : 2;
}

/* ======================== Strict JSON Atlas Verifier ======================== */

static const char *skip_ws(const char *p) {
    while (*p && isspace((unsigned char)*p)) p++;
    return p;
}

static int parse_i64(const char **pp, int64_t *out) {
    const char *p = skip_ws(*pp);
    int neg = 0;
    if (*p == '-') { neg = 1; p++; }
    if (!isdigit((unsigned char)*p)) return 0;
    uint64_t limit = neg ? ((uint64_t)INT64_MAX + 1ULL) : (uint64_t)INT64_MAX;
    uint64_t v = 0;
    while (isdigit((unsigned char)*p)) {
        uint64_t d = (uint64_t)(*p - '0');
        if (v > (limit - d) / 10ULL) return 0;
        v = v * 10ULL + d;
        p++;
    }
    if (neg) {
        *out = (v == (uint64_t)INT64_MAX + 1ULL) ? INT64_MIN : -(int64_t)v;
    } else {
        *out = (int64_t)v;
    }
    *pp = p;
    return 1;
}

static int parse_str(const char **pp, char *dst, size_t cap) {
    const char *p = skip_ws(*pp);
    if (*p != '"') return 0;
    p++;
    size_t n = 0;
    while (*p && *p != '"') {
        if (*p == '\\' && p[1]) p++;
        if (n + 1 < cap) dst[n++] = *p;
        p++;
    }
    if (*p != '"') return 0;
    dst[n] = '\0';
    *pp = p + 1;
    return 1;
}

static int skip_json_val(const char **pp);

static int skip_json_array(const char **pp) {
    const char *p = skip_ws(*pp);
    if (*p != '[') return 0;
    p = skip_ws(p + 1);
    if (*p == ']') { *pp = p + 1; return 1; }
    for (;;) {
        if (!skip_json_val(&p)) return 0;
        p = skip_ws(p);
        if (*p == ',') { p++; continue; }
        if (*p == ']') { *pp = p + 1; return 1; }
        return 0;
    }
}

static int skip_json_obj(const char **pp) {
    const char *p = skip_ws(*pp);
    if (*p != '{') return 0;
    p = skip_ws(p + 1);
    if (*p == '}') { *pp = p + 1; return 1; }
    char dummy[128];
    for (;;) {
        if (!parse_str(&p, dummy, sizeof(dummy))) return 0;
        p = skip_ws(p);
        if (*p != ':') return 0;
        p++;
        if (!skip_json_val(&p)) return 0;
        p = skip_ws(p);
        if (*p == ',') { p++; continue; }
        if (*p == '}') { *pp = p + 1; return 1; }
        return 0;
    }
}

static int skip_json_val(const char **pp) {
    const char *p = skip_ws(*pp);
    if (*p == '{') return skip_json_obj(pp);
    if (*p == '[') return skip_json_array(pp);
    if (*p == '"') { char d[256]; return parse_str(pp, d, sizeof(d)); }
    if (strncmp(p, "true", 4) == 0)  { *pp = p + 4; return 1; }
    if (strncmp(p, "false", 5) == 0) { *pp = p + 5; return 1; }
    if (strncmp(p, "null", 4) == 0)  { *pp = p + 4; return 1; }
    int64_t iv;
    if (parse_i64(&p, &iv)) {
        if (*p == '.' || *p == 'e' || *p == 'E') {
            while (*p && (isalnum((unsigned char)*p) || *p == '.' || *p == '+' || *p == '-')) p++;
        }
        *pp = p;
        return 1;
    }
    return 0;
}

static int parse_int_array(const char **pp, int64_t *arr, int max_n, int *out_n) {
    const char *p = skip_ws(*pp);
    if (*p != '[') return 0;
    p = skip_ws(p + 1);
    int n = 0;
    if (*p == ']') { *pp = p + 1; *out_n = 0; return 1; }
    for (;;) {
        int64_t v;
        if (!parse_i64(&p, &v)) return 0;
        if (n >= max_n) return 0;
        arr[n++] = v;
        p = skip_ws(p);
        if (*p == ',') { p++; continue; }
        if (*p == ']') { *pp = p + 1; *out_n = n; return 1; }
        return 0;
    }
}

static int parse_u32_vec_dyn(const char **pp, uint32_t **out_arr, int *out_n) {
    const char *p = skip_ws(*pp);
    if (*p != '[') return 0;
    p = skip_ws(p + 1);
    int cap = 64, n = 0;
    uint32_t *arr = (uint32_t *)malloc((size_t)cap * sizeof(uint32_t));
    if (!arr) return 0;
    if (*p == ']') { *pp = p + 1; *out_arr = arr; *out_n = 0; return 1; }
    for (;;) {
        int64_t v;
        if (!parse_i64(&p, &v) || v < 0 || v > (int64_t)UINT32_MAX) { free(arr); return 0; }
        if (n >= cap) {
            cap *= 2;
            uint32_t *nb = (uint32_t *)realloc(arr, (size_t)cap * sizeof(uint32_t));
            if (!nb) { free(arr); return 0; }
            arr = nb;
        }
        arr[n++] = (uint32_t)v;
        p = skip_ws(p);
        if (*p == ',') { p++; continue; }
        if (*p == ']') { *pp = p + 1; *out_arr = arr; *out_n = n; return 1; }
        free(arr);
        return 0;
    }
}

static int parse_matrix(const char **pp, int64_t M[MAXR][MAX_ENTRIES], int *out_rows, int *out_cols) {
    const char *p = skip_ws(*pp);
    if (*p != '[') return 0;
    p = skip_ws(p + 1);
    int r = 0, cols = -1;
    while (*p && *p != ']') {
        if (r >= MAXR) return 0;
        int c = 0;
        if (!parse_int_array(&p, M[r], MAX_ENTRIES, &c)) return 0;
        if (cols < 0) cols = c;
        else if (c != cols) return 0;
        r++;
        p = skip_ws(p);
        if (*p == ',') p = skip_ws(p + 1);
    }
    if (*p != ']') return 0;
    *pp = p + 1;
    *out_rows = r;
    *out_cols = cols;
    return 1;
}

static int parse_bitmask_terms(const char **pp, SchemeF2 *s, int *out_R) {
    const char *p = skip_ws(*pp);
    if (*p != '[') return 0;
    p = skip_ws(p + 1);
    int r = 0;
    while (*p && *p != ']') {
        if (r >= MAXR) return 0;
        int64_t triple[3];
        int cnt = 0;
        if (!parse_int_array(&p, triple, 3, &cnt) || cnt != 3) return 0;
        if (triple[0] < 0 || triple[1] < 0 || triple[2] < 0 ||
            triple[0] > (int64_t)UINT32_MAX || triple[1] > (int64_t)UINT32_MAX ||
            triple[2] > (int64_t)UINT32_MAX) return 0;
        s->v[0][r] = (uint32_t)triple[0];
        s->v[1][r] = (uint32_t)triple[1];
        s->v[2][r] = (uint32_t)triple[2];
        r++;
        p = skip_ws(p);
        if (*p == ',') p = skip_ws(p + 1);
    }
    if (*p != ']') return 0;
    *pp = p + 1;
    *out_R = r;
    return 1;
}

static int verify_atlas_json(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) { fprintf(stderr, "ERROR: cannot open %s\n", path); return 1; }
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return 1; }
    long sz = ftell(fp);
    if (sz <= 0 || sz > 32 * 1024 * 1024L) { fclose(fp); return 1; }
    rewind(fp);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) { fclose(fp); return 1; }
    if (fread(buf, 1, (size_t)sz, fp) != (size_t)sz) { free(buf); fclose(fp); return 1; }
    buf[sz] = '\0';
    fclose(fp);

    const char *p = skip_ws(buf);
    if (*p != '{') { free(buf); return 1; }
    p = skip_ws(p + 1);

    int z_ok = 0, f2_ok = 0, certs_ok = 0;
    int64_t U[MAXR][MAX_ENTRIES], V[MAXR][MAX_ENTRIES], W[MAXR][MAX_ENTRIES];

    while (*p && *p != '}') {
        char key[128];
        if (!parse_str(&p, key, sizeof(key))) { free(buf); return 1; }
        p = skip_ws(p);
        if (*p != ':') { free(buf); return 1; }
        p = skip_ws(p + 1);

        if (strcmp(key, "integer_schemes") == 0) {
            if (*p != '[') { free(buf); return 1; }
            p = skip_ws(p + 1);
            while (*p && *p != ']') {
                if (*p != '{') { free(buf); return 1; }
                p = skip_ws(p + 1);
                char name[128] = "";
                int64_t fmt[3] = {0,0,0}, rank = 0;
                int fn = 0, ru = 0, cu = 0, rv = 0, cv = 0, rw = 0, cw = 0;
                while (*p && *p != '}') {
                    char fk[128];
                    if (!parse_str(&p, fk, sizeof(fk))) { free(buf); return 1; }
                    p = skip_ws(p);
                    if (*p != ':') { free(buf); return 1; }
                    p = skip_ws(p + 1);
                    if (strcmp(fk, "name") == 0) { if (!parse_str(&p, name, sizeof(name))) { free(buf); return 1; } }
                    else if (strcmp(fk, "format") == 0) { if (!parse_int_array(&p, fmt, 3, &fn) || fn != 3) { free(buf); return 1; } }
                    else if (strcmp(fk, "rank") == 0) { if (!parse_i64(&p, &rank)) { free(buf); return 1; } }
                    else if (strcmp(fk, "U") == 0) { if (!parse_matrix(&p, U, &ru, &cu)) { free(buf); return 1; } }
                    else if (strcmp(fk, "V") == 0) { if (!parse_matrix(&p, V, &rv, &cv)) { free(buf); return 1; } }
                    else if (strcmp(fk, "W") == 0) { if (!parse_matrix(&p, W, &rw, &cw)) { free(buf); return 1; } }
                    else { if (!skip_json_val(&p)) { free(buf); return 1; } }
                    p = skip_ws(p);
                    if (*p == ',') p = skip_ws(p + 1);
                }
                if (*p != '}') { free(buf); return 1; }
                p = skip_ws(p + 1);
                if (fmt[0] <= 0 || fmt[1] <= 0 || fmt[2] <= 0 ||
                    fmt[0] > MAX_ENTRIES || fmt[1] > MAX_ENTRIES || fmt[2] > MAX_ENTRIES ||
                    fmt[0] * fmt[1] > MAX_ENTRIES || fmt[1] * fmt[2] > MAX_ENTRIES ||
                    fmt[0] * fmt[2] > MAX_ENTRIES) {
                    fprintf(stderr, "FAIL: Z scheme %s non-positive or out-of-range format\n", name);
                    free(buf); return 1;
                }
                int m = (int)fmt[0], n = (int)fmt[1], q = (int)fmt[2];
                if (ru != rank || rv != rank || rw != rank ||
                    cu != m * n || cv != n * q || cw != m * q) {
                    fprintf(stderr, "FAIL: Z scheme %s shape mismatch\n", name);
                    free(buf); return 1;
                }
                int errs = verify_z_exact(m, n, q, (int)rank, U, V, W);
                if (errs != 0) {
                    fprintf(stderr, "FAIL: Z scheme %s errs=%d\n", name, errs);
                    free(buf); return 1;
                }
                printf("  [PASS] Z  %-26s <%d,%d,%d> R=%2d | %d/%d entries EXACT\n",
                       name, m, n, q, (int)rank, m*n*n*q*m*q, m*n*n*q*m*q);
                z_ok++;
                if (*p == ',') p = skip_ws(p + 1);
            }
            if (*p != ']') { free(buf); return 1; }
            p = skip_ws(p + 1);
        } else if (strcmp(key, "f2_schemes") == 0) {
            if (*p != '[') { free(buf); return 1; }
            p = skip_ws(p + 1);
            while (*p && *p != ']') {
                if (*p != '{') { free(buf); return 1; }
                p = skip_ws(p + 1);
                char name[128] = "";
                int64_t fmt[3] = {0,0,0}, rank = 0;
                int fn = 0, got_r = 0;
                SchemeF2 sc;
                memset(&sc, 0, sizeof(sc));
                uint32_t *dual_unres = NULL, *dual_supp = NULL;
                int n_dual_unres = 0, n_dual_supp = 0;
                int has_dual_unres = 0, has_dual_supp = 0;

                while (*p && *p != '}') {
                    char fk[128];
                    if (!parse_str(&p, fk, sizeof(fk))) { free(dual_unres); free(dual_supp); free(buf); return 1; }
                    p = skip_ws(p);
                    if (*p != ':') { free(dual_unres); free(dual_supp); free(buf); return 1; }
                    p = skip_ws(p + 1);
                    if (strcmp(fk, "name") == 0) {
                        if (!parse_str(&p, name, sizeof(name))) { free(dual_unres); free(dual_supp); free(buf); return 1; }
                    } else if (strcmp(fk, "format") == 0) {
                        if (!parse_int_array(&p, fmt, 3, &fn) || fn != 3) { free(dual_unres); free(dual_supp); free(buf); return 1; }
                    } else if (strcmp(fk, "rank") == 0) {
                        if (!parse_i64(&p, &rank)) { free(dual_unres); free(dual_supp); free(buf); return 1; }
                    } else if (strcmp(fk, "terms_bitmask") == 0) {
                        if (!parse_bitmask_terms(&p, &sc, &got_r)) { free(dual_unres); free(dual_supp); free(buf); return 1; }
                    } else if (strcmp(fk, "mod4_unrestricted_dual_cert") == 0) {
                        if (*p == 'n') { if (!skip_json_val(&p)) { free(dual_unres); free(dual_supp); free(buf); return 1; } }
                        else {
                            if (!parse_u32_vec_dyn(&p, &dual_unres, &n_dual_unres)) { free(dual_unres); free(dual_supp); free(buf); return 1; }
                            has_dual_unres = 1;
                        }
                    } else if (strcmp(fk, "mod4_sign_dual_cert") == 0) {
                        if (*p == 'n') { if (!skip_json_val(&p)) { free(dual_unres); free(dual_supp); free(buf); return 1; } }
                        else {
                            if (!parse_u32_vec_dyn(&p, &dual_supp, &n_dual_supp)) { free(dual_unres); free(dual_supp); free(buf); return 1; }
                            has_dual_supp = 1;
                        }
                    } else {
                        if (!skip_json_val(&p)) { free(dual_unres); free(dual_supp); free(buf); return 1; }
                    }
                    p = skip_ws(p);
                    if (*p == ',') p = skip_ws(p + 1);
                }
                if (*p != '}') { free(dual_unres); free(dual_supp); free(buf); return 1; }
                p = skip_ws(p + 1);

                if (fmt[0] <= 0 || fmt[1] <= 0 || fmt[2] <= 0 ||
                    fmt[0] > MAX_ENTRIES || fmt[1] > MAX_ENTRIES || fmt[2] > MAX_ENTRIES) {
                    fprintf(stderr, "FAIL: F2 scheme %s non-positive or out-of-range format\n", name);
                    free(dual_unres); free(dual_supp); free(buf); return 1;
                }
                sc.m = (int)fmt[0]; sc.n = (int)fmt[1]; sc.p = (int)fmt[2];
                sc.R = got_r;
                if (got_r != rank || sc.m * sc.n > MAX_ENTRIES ||
                    sc.n * sc.p > MAX_ENTRIES || sc.m * sc.p > MAX_ENTRIES) {
                    fprintf(stderr, "FAIL: F2 scheme %s rank/shape mismatch\n", name);
                    free(dual_unres); free(dual_supp); free(buf); return 1;
                }
                uint32_t u_mask_lim = (sc.m * sc.n == 32) ? ~0u : ((1u << (sc.m * sc.n)) - 1u);
                uint32_t v_mask_lim = (sc.n * sc.p == 32) ? ~0u : ((1u << (sc.n * sc.p)) - 1u);
                uint32_t w_mask_lim = (sc.m * sc.p == 32) ? ~0u : ((1u << (sc.m * sc.p)) - 1u);
                for (int r = 0; r < sc.R; r++) {
                    if ((sc.v[0][r] & ~u_mask_lim) || (sc.v[1][r] & ~v_mask_lim) || (sc.v[2][r] & ~w_mask_lim)) {
                        fprintf(stderr, "FAIL: F2 scheme %s out-of-range bitmask\n", name);
                        free(dual_unres); free(dual_supp); free(buf); return 1;
                    }
                }
                int errs = verify_f2_exact(&sc);
                if (errs != 0) {
                    fprintf(stderr, "FAIL: F2 scheme %s errs=%d\n", name, errs);
                    free(dual_unres); free(dual_supp); free(buf); return 1;
                }
                if (has_dual_unres) {
                    if (!verify_mod4_dual_cert(&sc, 0, dual_unres, n_dual_unres)) {
                        fprintf(stderr, "FAIL: F2 scheme %s invalid mod4_unrestricted_dual_cert\n", name);
                        free(dual_unres); free(dual_supp); free(buf); return 1;
                    }
                    certs_ok++;
                }
                if (has_dual_supp) {
                    if (!verify_mod4_dual_cert(&sc, 1, dual_supp, n_dual_supp)) {
                        fprintf(stderr, "FAIL: F2 scheme %s invalid mod4_sign_dual_cert\n", name);
                        free(dual_unres); free(dual_supp); free(buf); return 1;
                    }
                    certs_ok++;
                }
                int total_ent = (sc.m * sc.n) * (sc.n * sc.p) * (sc.m * sc.p);
                printf("  [PASS] F2 %-26s <%d,%d,%d> R=%2d nnz=%3d | %d/%d EXACT | mod4_certs=%d\n",
                       name, sc.m, sc.n, sc.p, sc.R, scheme_nnz(&sc), total_ent, total_ent,
                       (has_dual_unres ? 1 : 0) + (has_dual_supp ? 1 : 0));
                free(dual_unres);
                free(dual_supp);
                f2_ok++;
                if (*p == ',') p = skip_ws(p + 1);
            }
            if (*p != ']') { free(buf); return 1; }
            p = skip_ws(p + 1);
        } else {
            if (!skip_json_val(&p)) { free(buf); return 1; }
        }
        p = skip_ws(p);
        if (*p == ',') p = skip_ws(p + 1);
    }

    free(buf);
    if (f2_ok == 0) {
        fprintf(stderr, "FAIL: zero F2 schemes verified\n");
        return 1;
    }
    printf("BILINEAR_W2_C11_VERIFIED: z_schemes=%d f2_schemes=%d mod4_dual_certs=%d zero_floats=1 status=PASS\n",
           z_ok, f2_ok, certs_ok);
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 3 && strcmp(argv[1], "--verify") == 0) {
        return verify_atlas_json(argv[2]);
    }
    if (argc >= 7 && strcmp(argv[1], "--search") == 0) {
        const char *seed_path = argv[2];
        const char *out_path = argv[3];
        int target = atoi(argv[4]);
        double budget = atof(argv[5]);
        uint64_t seed = (uint64_t)strtoull(argv[6], NULL, 10);
        int max_plus = (argc >= 8) ? atoi(argv[7]) : 2;
        return run_search(seed_path, out_path, target, budget, seed, max_plus);
    }
    if (argc >= 7 && strcmp(argv[1], "--beam") == 0) {
        const char *seed_path = argv[2];
        const char *out_path = argv[3];
        int target = atoi(argv[4]);
        double budget = atof(argv[5]);
        uint64_t seed = (uint64_t)strtoull(argv[6], NULL, 10);
        int max_plus = (argc >= 8) ? atoi(argv[7]) : 2;
        return run_beam_search(seed_path, out_path, target, budget, seed, max_plus);
    }
    if (argc >= 7 && strcmp(argv[1], "--bridge") == 0) {
        const char *seed_path = argv[2];
        const char *out_path = argv[3];
        int target = atoi(argv[4]);
        double budget = atof(argv[5]);
        uint64_t seed = (uint64_t)strtoull(argv[6], NULL, 10);
        int max_plus = (argc >= 8) ? atoi(argv[7]) : 3;
        uint64_t stall = (argc >= 9) ? (uint64_t)strtoull(argv[8], NULL, 10) : 5000ULL;
        return run_bridge_search(seed_path, out_path, target, budget, seed, max_plus, stall);
    }
    if (argc >= 6 && strcmp(argv[1], "--sparsify") == 0) {
        const char *seed_path = argv[2];
        const char *out_path = argv[3];
        double budget = atof(argv[4]);
        uint64_t seed = (uint64_t)strtoull(argv[5], NULL, 10);
        return run_sparsify(seed_path, out_path, budget, seed);
    }
    fprintf(stderr,
            "Usage:\n"
            "  %s --verify <bilinear_atlas_w2.json>\n"
            "  %s --search <seed.txt> <out.txt> <target_rank> <seconds> <seed_u64> [max_plus]\n"
            "  %s --beam   <seed.txt> <out.txt> <target_rank> <seconds> <seed_u64> [max_plus]\n"
            "  %s --bridge <seed.txt> <out.txt> <target_rank> <seconds> <seed_u64> [max_plus] [stall]\n"
            "  %s --sparsify <seed.txt> <out.txt> <seconds> <seed_u64>\n",
            argv[0], argv[0], argv[0], argv[0], argv[0]);
    return 2;
}
