/* SPDX-License-Identifier: Apache-2.0
 *
 * Exact Bilinear Matrix-Multiplication Verifier (Z and F_2) & Bitwise uint64_t
 * GF(2) Flip-Graph Search Engine (Kauers-Moosbauer flips + Arai-Ichikawa-Hukushima
 * GF(2) Gaussian-elimination clique reductions + plus transitions).
 *
 * Zero floating-point arithmetic in verification and search.
 * Build: gcc -std=c11 -O2 -Wall -Wextra -Werror -o flip_graph_f2 flip_graph_f2.c
 */
#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXR 64
#define MAX_ENTRIES 16

typedef struct {
    int R;
    uint32_t v[3][MAXR];
    uint64_t adj[3][MAXR];
    uint64_t has_adj[3];
} SchemeF2;

static uint64_t rng_s[2] = { 0x9e3779b97f4a7c15ULL, 0xd1b54a32d192ed03ULL };

static inline uint64_t xorshift128p(void) {
    uint64_t x = rng_s[0], y = rng_s[1];
    rng_s[0] = y;
    x ^= x << 23;
    rng_s[1] = x ^ y ^ (x >> 17) ^ (y >> 26);
    return rng_s[1] + y;
}

static void rebuild_adj(SchemeF2 *s) {
    int R = s->R;
    for (int m = 0; m < 3; m++) {
        s->has_adj[m] = 0;
        for (int i = 0; i < R; i++) s->adj[m][i] = 0;
        for (int i = 0; i < R; i++) {
            uint32_t vi = s->v[m][i];
            for (int j = i + 1; j < R; j++) {
                if (s->v[m][j] == vi) {
                    s->adj[m][i] |= (1ULL << j);
                    s->adj[m][j] |= (1ULL << i);
                }
            }
            if (s->adj[m][i]) s->has_adj[m] |= (1ULL << i);
        }
    }
}

static inline void set_vec(SchemeF2 *s, int m, int idx, uint32_t newval) {
    uint32_t oldval = s->v[m][idx];
    if (oldval == newval) return;
    uint64_t bit = 1ULL << idx;
    uint64_t old_eq = s->adj[m][idx];
    if (old_eq) {
        uint64_t tmp = old_eq;
        while (tmp) {
            int k = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            s->adj[m][k] &= ~bit;
            if (!s->adj[m][k]) s->has_adj[m] &= ~(1ULL << k);
        }
        s->adj[m][idx] = 0;
        s->has_adj[m] &= ~bit;
    }
    s->v[m][idx] = newval;
    uint64_t new_eq = 0;
    int R = s->R;
    for (int k = 0; k < R; k++) {
        if (k != idx && s->v[m][k] == newval) {
            new_eq |= (1ULL << k);
            s->adj[m][k] |= bit;
            s->has_adj[m] |= (1ULL << k);
        }
    }
    s->adj[m][idx] = new_eq;
    if (new_eq) s->has_adj[m] |= bit;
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

static int reduce_clique_on_mode(SchemeF2 *s, uint64_t clique, int dep_m, int oth_m) {
    uint32_t basis_vec[16];
    uint64_t basis_comb[16];
    int nb = 0;
    uint64_t tmp = clique;
    while (tmp) {
        int r = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
        uint32_t vec = s->v[dep_m][r];
        uint64_t comb = 1ULL << r;
        for (int b = 0; b < nb; b++) {
            uint32_t msb = 1u << (31 - __builtin_clz(basis_vec[b]));
            if (vec & msb) {
                vec ^= basis_vec[b];
                comb ^= basis_comb[b];
            }
        }
        if (vec == 0) {
            uint64_t others = comb & ~(1ULL << r);
            uint32_t oth_p = s->v[oth_m][r];
            while (others) {
                int q = __builtin_ctzll(others);
                others &= others - 1;
                s->v[oth_m][q] ^= oth_p;
            }
            remove_term(s, r);
            return 1;
        }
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

static int reduce_all_full(SchemeF2 *s, uint64_t touched_mask) {
    int reduced = 0;
    int full_scan = 0;
    for (;;) {
        int found = 0;
        for (int i = 0; i < s->R; i++) {
            if (s->v[0][i] == 0 || s->v[1][i] == 0 || s->v[2][i] == 0) {
                remove_term(s, i);
                reduced = 1; found = 1; full_scan = 1;
                break;
            }
        }
        if (found) continue;
        for (int m = 0; m < 3 && !found; m++) {
            int a = (m + 1) % 3, b = (m + 2) % 3;
            uint64_t cand = s->has_adj[a] & s->has_adj[b];
            if (!full_scan) cand &= touched_mask;
            while (cand) {
                int i = __builtin_ctzll(cand);
                cand &= cand - 1;
                uint64_t common = s->adj[a][i] & s->adj[b][i];
                if (common) {
                    int j = __builtin_ctzll(common);
                    uint32_t x = s->v[m][i] ^ s->v[m][j];
                    if (x == 0) {
                        int hi = i > j ? i : j, lo = i < j ? i : j;
                        remove_term(s, hi); remove_term(s, lo);
                    } else {
                        s->v[m][i] = x; remove_term(s, j);
                    }
                    reduced = 1; found = 1; full_scan = 1;
                    break;
                }
            }
        }
        if (found) continue;
        for (int m = 0; m < 3 && !found; m++) {
            uint64_t todo = s->has_adj[m];
            if (!full_scan) todo &= touched_mask;
            uint64_t seen = 0;
            while (todo && !found) {
                int i = __builtin_ctzll(todo);
                uint64_t clique = s->adj[m][i] | (1ULL << i);
                todo &= ~clique;
                if (seen & (1ULL << i)) continue;
                seen |= clique;
                if (__builtin_popcountll(clique) < 3) continue;
                int m1 = (m + 1) % 3, m2 = (m + 2) % 3;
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

static inline int try_dir_reducible(SchemeF2 *s, int m, int m1, int m2, int i, int j) {
    uint32_t new_m1_i = s->v[m1][i] ^ s->v[m1][j];
    uint32_t new_m2_j = s->v[m2][j] ^ s->v[m2][i];
    if (new_m1_i == 0 || new_m2_j == 0) {
        set_vec(s, m1, i, new_m1_i);
        set_vec(s, m2, j, new_m2_j);
        reduce_all_full(s, ~0ULL);
        return 1;
    }
    uint64_t chk_i = s->adj[m][i] | (s->adj[m2][i] & ~(1ULL << j));
    while (chk_i) {
        int k = __builtin_ctzll(chk_i);
        chk_i &= chk_i - 1;
        if (s->v[m1][k] == new_m1_i) {
            set_vec(s, m1, i, new_m1_i);
            set_vec(s, m2, j, new_m2_j);
            reduce_all_full(s, ~0ULL);
            return 1;
        }
    }
    uint64_t chk_j = s->adj[m][j] | (s->adj[m1][j] & ~(1ULL << i));
    while (chk_j) {
        int k = __builtin_ctzll(chk_j);
        chk_j &= chk_j - 1;
        if (s->v[m2][k] == new_m2_j) {
            set_vec(s, m1, i, new_m1_i);
            set_vec(s, m2, j, new_m2_j);
            reduce_all_full(s, ~0ULL);
            return 1;
        }
    }
    return 0;
}

static int check_reducible_neighbors(SchemeF2 *s, uint64_t dirty_mask) {
    int R = s->R;
    uint64_t valid = (R == 64) ? ~0ULL : ((1ULL << R) - 1ULL);
    dirty_mask &= valid;
    for (int m = 0; m < 3; m++) {
        int m1 = (m + 1) % 3, m2 = (m + 2) % 3;
        uint64_t outer = s->has_adj[m] & dirty_mask;
        while (outer) {
            int i = __builtin_ctzll(outer);
            outer &= outer - 1;
            uint64_t peers = s->adj[m][i];
            while (peers) {
                int j = __builtin_ctzll(peers);
                peers &= peers - 1;
                if (try_dir_reducible(s, m, m1, m2, i, j)) return 1;
                if (try_dir_reducible(s, m, m2, m1, i, j)) return 1;
            }
        }
    }
    return 0;
}

static int do_plus_transition(SchemeF2 *s, int max_rank) {
    if (s->R >= max_rank || s->R >= MAXR) return 0;
    int R = s->R;
    for (int tries = 0; tries < 64; tries++) {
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

static int random_flip(SchemeF2 *s, uint64_t *dirty_out) {
    int modes[3], nm = 0;
    for (int m = 0; m < 3; m++) if (s->has_adj[m]) modes[nm++] = m;
    if (nm == 0) return 0;
    int m = modes[xorshift128p() % (uint64_t)nm];
    uint64_t act = s->has_adj[m];
    int cnt = __builtin_popcountll(act);
    int pick = (int)(xorshift128p() % (uint64_t)cnt);
    int i = 0;
    uint64_t tmp = act;
    for (int t = 0; t <= pick; t++) {
        i = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
    }
    uint64_t peers = s->adj[m][i];
    int pcnt = __builtin_popcountll(peers);
    int ppick = (int)(xorshift128p() % (uint64_t)pcnt);
    int j = 0;
    tmp = peers;
    for (int t = 0; t <= ppick; t++) {
        j = __builtin_ctzll(tmp);
        tmp &= tmp - 1;
    }
    int dir = (int)(xorshift128p() & 1ULL);
    int m1 = dir ? (m + 1) % 3 : (m + 2) % 3;
    int m2 = dir ? (m + 2) % 3 : (m + 1) % 3;
    uint32_t new_i = s->v[m1][i] ^ s->v[m1][j];
    uint32_t new_j = s->v[m2][j] ^ s->v[m2][i];
    set_vec(s, m1, i, new_i);
    set_vec(s, m2, j, new_j);
    *dirty_out = (1ULL << i) | (1ULL << j);
    return 1;
}

/* Exact Strassen 2x2x2 tensor product -> 49-term <4,4,4> scheme over F_2 */
static void init_strassen_444(SchemeF2 *s) {
    static const uint32_t u2[7] = { 0x9, 0xC, 0x1, 0x8, 0x3, 0x5, 0xA };
    static const uint32_t v2[7] = { 0x9, 0x1, 0xA, 0x5, 0x8, 0x3, 0xC };
    static const uint32_t w2[7] = { 0x9, 0xC, 0xA, 0x5, 0x3, 0x8, 0x1 };
    s->R = 49;
    int idx = 0;
    for (int a = 0; a < 7; a++) {
        for (int b = 0; b < 7; b++) {
            uint32_t um = 0, vm = 0, wm = 0;
            for (int r1 = 0; r1 < 2; r1++)
            for (int c1 = 0; c1 < 2; c1++)
            for (int r2 = 0; r2 < 2; r2++)
            for (int c2 = 0; c2 < 2; c2++) {
                int bit1 = r1 * 2 + c1;
                int bit2 = r2 * 2 + c2;
                int full = (r1 * 2 + r2) * 4 + (c1 * 2 + c2);
                if (((u2[a] >> bit1) & 1u) && ((u2[b] >> bit2) & 1u)) um |= (1u << full);
                if (((v2[a] >> bit1) & 1u) && ((v2[b] >> bit2) & 1u)) vm |= (1u << full);
                if (((w2[a] >> bit1) & 1u) && ((w2[b] >> bit2) & 1u)) wm |= (1u << full);
            }
            s->v[0][idx] = um;
            s->v[1][idx] = vm;
            s->v[2][idx] = wm;
            idx++;
        }
    }
    rebuild_adj(s);
}

static int verify_f2_exact(int m, int n, int p, const SchemeF2 *s) {
    int errs = 0;
    for (int i = 0; i < m; i++)
    for (int j = 0; j < n; j++) {
        uint32_t ubit = 1u << (i * n + j);
        for (int k = 0; k < n; k++)
        for (int l = 0; l < p; l++) {
            uint32_t vbit = 1u << (k * p + l);
            for (int q = 0; q < m; q++)
            for (int t = 0; t < p; t++) {
                uint32_t wbit = 1u << (q * p + t);
                int acc = 0;
                for (int r = 0; r < s->R; r++) {
                    if ((s->v[0][r] & ubit) && (s->v[1][r] & vbit) && (s->v[2][r] & wbit))
                        acc ^= 1;
                }
                int expected = (q == i && j == k && t == l) ? 1 : 0;
                if (acc != expected) errs++;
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
                for (int r = 0; r < R; r++) {
                    acc += U[r][aidx] * V[r][bidx] * W[r][cidx];
                }
                int64_t expected = (q == i && j == k && t == l) ? 1 : 0;
                if (acc != expected) errs++;
            }
        }
    }
    return errs;
}

/* Minimal strict JSON parser for bilinear_atlas.json */
static const char *skip_ws(const char *p) {
    while (*p && isspace((unsigned char)*p)) p++;
    return p;
}

static int parse_i64(const char **pp, int64_t *out) {
    const char *p = skip_ws(*pp);
    int neg = 0;
    if (*p == '-') { neg = 1; p++; }
    if (!isdigit((unsigned char)*p)) return 0;
    uint64_t v = 0;
    while (isdigit((unsigned char)*p)) {
        v = v * 10ULL + (uint64_t)(*p - '0');
        p++;
    }
    *out = neg ? -(int64_t)v : (int64_t)v;
    *pp = p;
    return 1;
}

static int parse_str(const char **pp, char *dst, size_t cap) {
    const char *p = skip_ws(*pp);
    if (*p != '"') return 0;
    p++;
    size_t n = 0;
    while (*p && *p != '"') {
        if (n + 1 < cap) dst[n++] = *p;
        p++;
    }
    if (*p != '"') return 0;
    dst[n] = '\0';
    *pp = p + 1;
    return 1;
}

static const char *find_key_in_range(const char *p, const char *end, const char *key) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    size_t plen = strlen(pat);
    for (const char *cur = p; cur + plen < end; cur++) {
        if (memcmp(cur, pat, plen) == 0) {
            const char *q = skip_ws(cur + plen);
            if (*q == ':') return skip_ws(q + 1);
        }
    }
    return NULL;
}

static const char *find_matching_brace(const char *p) {
    int depth = 0;
    int in_str = 0;
    for (; *p; p++) {
        if (*p == '"') in_str = !in_str;
        if (in_str) continue;
        if (*p == '{') depth++;
        else if (*p == '}') {
            depth--;
            if (depth == 0) return p;
        }
    }
    return NULL;
}

static int parse_i64_vec(const char **pp, int64_t *arr, int max_n, int *out_n) {
    const char *p = skip_ws(*pp);
    if (*p != '[') return 0;
    p++;
    int cnt = 0;
    for (;;) {
        p = skip_ws(p);
        if (*p == ']') { p++; break; }
        if (cnt >= max_n || !parse_i64(&p, &arr[cnt])) return 0;
        cnt++;
        p = skip_ws(p);
        if (*p == ',') p++;
        else if (*p == ']') { p++; break; }
        else return 0;
    }
    *out_n = cnt;
    *pp = p;
    return 1;
}

static int parse_i64_mat(const char **pp, int64_t mat[MAXR][MAX_ENTRIES], int *out_r, int *out_c) {
    const char *p = skip_ws(*pp);
    if (*p != '[') return 0;
    p++;
    int rows = 0, cols = -1;
    for (;;) {
        p = skip_ws(p);
        if (*p == ']') { p++; break; }
        if (rows >= MAXR) return 0;
        int c = 0;
        if (!parse_i64_vec(&p, mat[rows], MAX_ENTRIES, &c)) return 0;
        if (cols < 0) cols = c;
        else if (cols != c) return 0;
        rows++;
        p = skip_ws(p);
        if (*p == ',') p++;
        else if (*p == ']') { p++; break; }
        else return 0;
    }
    *out_r = rows;
    *out_c = cols < 0 ? 0 : cols;
    *pp = p;
    return 1;
}

static int verify_atlas_file(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) { fprintf(stderr, "Cannot open %s\n", path); return 1; }
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return 1; }
    long sz = ftell(fp);
    if (sz <= 0 || sz > 16L * 1024L * 1024L) { fclose(fp); return 1; }
    rewind(fp);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) { fclose(fp); return 1; }
    if (fread(buf, 1, (size_t)sz, fp) != (size_t)sz) { free(buf); fclose(fp); return 1; }
    buf[sz] = '\0';
    fclose(fp);

    int total_schemes = 0;
    int64_t total_entries = 0;

    /* 1. Verify integer_schemes */
    const char *p = find_key_in_range(buf, buf + sz, "integer_schemes");
    if (!p || *p != '[') { free(buf); fprintf(stderr, "Missing integer_schemes\n"); return 1; }
    p++;
    for (;;) {
        p = skip_ws(p);
        if (*p == ']') break;
        if (*p == ',') { p++; continue; }
        if (*p != '{') { free(buf); return 1; }
        const char *end = find_matching_brace(p);
        if (!end) { free(buf); return 1; }
        char name[64] = "";
        int64_t dims[3] = {0,0,0}, rank = 0;
        int nd = 0, ru = 0, cu = 0, rv = 0, cv = 0, rw = 0, cw = 0;
        static int64_t U[MAXR][MAX_ENTRIES], V[MAXR][MAX_ENTRIES], W[MAXR][MAX_ENTRIES];
        const char *q;
        if (!(q = find_key_in_range(p, end, "name")) || !parse_str(&q, name, sizeof(name))) { free(buf); return 1; }
        if (!(q = find_key_in_range(p, end, "format")) || !parse_i64_vec(&q, dims, 3, &nd) || nd != 3) { free(buf); return 1; }
        if (!(q = find_key_in_range(p, end, "rank")) || !parse_i64(&q, &rank)) { free(buf); return 1; }
        if (!(q = find_key_in_range(p, end, "U")) || !parse_i64_mat(&q, U, &ru, &cu)) { free(buf); return 1; }
        if (!(q = find_key_in_range(p, end, "V")) || !parse_i64_mat(&q, V, &rv, &cv)) { free(buf); return 1; }
        if (!(q = find_key_in_range(p, end, "W")) || !parse_i64_mat(&q, W, &rw, &cw)) { free(buf); return 1; }
        if (dims[0] <= 0 || dims[1] <= 0 || dims[2] <= 0 ||
            dims[0] > MAX_ENTRIES || dims[1] > MAX_ENTRIES || dims[2] > MAX_ENTRIES ||
            dims[0] * dims[1] > MAX_ENTRIES || dims[1] * dims[2] > MAX_ENTRIES ||
            dims[0] * dims[2] > MAX_ENTRIES) {
            fprintf(stderr, "Invalid dimension in %s\n", name);
            free(buf);
            return 1;
        }
        int m = (int)dims[0], n = (int)dims[1], pp = (int)dims[2];
        if (ru != rank || rv != rank || rw != rank || cu != m * n || cv != n * pp || cw != m * pp) {
            fprintf(stderr, "Dimension mismatch in %s\n", name);
            free(buf);
            return 1;
        }
        int errs = verify_z_exact(m, n, pp, (int)rank, U, V, W);
        if (errs != 0) {
            fprintf(stderr, "FAIL Z scheme %s: errs=%d\n", name, errs);
            free(buf);
            return 1;
        }
        int64_t entries = (int64_t)m * n * n * pp * m * pp;
        total_entries += entries;
        total_schemes++;
        printf("  [PASS] %-22s field=Z  <%d,%d,%d> R=%2lld entries=%4lld errs=0\n",
               name, m, n, pp, (long long)rank, (long long)entries);
        p = end + 1;
    }

    /* 2. Verify f2_schemes */
    p = find_key_in_range(buf, buf + sz, "f2_schemes");
    if (!p || *p != '[') { free(buf); fprintf(stderr, "Missing f2_schemes\n"); return 1; }
    p++;
    for (;;) {
        p = skip_ws(p);
        if (*p == ']') break;
        if (*p == ',') { p++; continue; }
        if (*p != '{') { free(buf); return 1; }
        const char *end = find_matching_brace(p);
        if (!end) { free(buf); return 1; }
        char name[64] = "";
        int64_t dims[3] = {0,0,0}, rank = 0;
        int nd = 0, rt = 0, ct = 0;
        static int64_t T[MAXR][MAX_ENTRIES];
        const char *q;
        if (!(q = find_key_in_range(p, end, "name")) || !parse_str(&q, name, sizeof(name))) { free(buf); return 1; }
        if (!(q = find_key_in_range(p, end, "format")) || !parse_i64_vec(&q, dims, 3, &nd) || nd != 3) { free(buf); return 1; }
        if (!(q = find_key_in_range(p, end, "rank")) || !parse_i64(&q, &rank)) { free(buf); return 1; }
        if (!(q = find_key_in_range(p, end, "terms_bitmask")) || !parse_i64_mat(&q, T, &rt, &ct) || ct != 3) { free(buf); return 1; }
        if (rt != rank || rank > MAXR) { free(buf); return 1; }
        SchemeF2 s;
        memset(&s, 0, sizeof(s));
        s.R = (int)rank;
        for (int r = 0; r < s.R; r++) {
            s.v[0][r] = (uint32_t)T[r][0];
            s.v[1][r] = (uint32_t)T[r][1];
            s.v[2][r] = (uint32_t)T[r][2];
        }
        if (dims[0] <= 0 || dims[1] <= 0 || dims[2] <= 0 ||
            dims[0] > MAX_ENTRIES || dims[1] > MAX_ENTRIES || dims[2] > MAX_ENTRIES ||
            dims[0] * dims[1] > MAX_ENTRIES || dims[1] * dims[2] > MAX_ENTRIES ||
            dims[0] * dims[2] > MAX_ENTRIES) {
            fprintf(stderr, "Invalid dimension in %s\n", name);
            free(buf);
            return 1;
        }
        int m = (int)dims[0], n = (int)dims[1], pp = (int)dims[2];
        int errs = verify_f2_exact(m, n, pp, &s);
        if (errs != 0) {
            fprintf(stderr, "FAIL F2 scheme %s: errs=%d\n", name, errs);
            free(buf);
            return 1;
        }
        int64_t entries = (int64_t)m * n * n * pp * m * pp;
        total_entries += entries;
        total_schemes++;
        printf("  [PASS] %-22s field=F2 <%d,%d,%d> R=%2lld entries=%4lld errs=0\n",
               name, m, n, pp, (long long)rank, (long long)entries);
        p = end + 1;
    }

    free(buf);
    printf("BILINEAR_C11_VERIFIED: schemes=%d | total_tensor_entries=%lld | status=PASS\n",
           total_schemes, (long long)total_entries);
    return total_schemes == 6 ? 0 : 1;
}

static int run_search_444(uint64_t seed, uint64_t max_steps) {
    rng_s[0] ^= seed * 0x9e3779b97f4a7c15ULL;
    rng_s[1] ^= seed * 0xbf58476d1ce4e5b9ULL;
    SchemeF2 s, best;
    init_strassen_444(&s);
    if (verify_f2_exact(4, 4, 4, &s) != 0) {
        fprintf(stderr, "Strassen 49 initial check failed\n");
        return 1;
    }
    best = s;
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    uint64_t no_red = 0, cd = 0;
    for (uint64_t step = 0; step < max_steps && best.R > 47; step++) {
        uint64_t dirty = 0;
        if (!random_flip(&s, &dirty)) {
            do_plus_transition(&s, best.R + 3);
            cd = 64; no_red = 0;
            continue;
        }
        int red = reduce_all_full(&s, dirty);
        if (!red && cd == 0 && check_reducible_neighbors(&s, dirty)) red = 1;
        if (cd > 0) cd--;
        if (red) {
            no_red = 0;
            if (s.R < best.R) best = s;
        } else {
            no_red++;
            if (no_red >= 5000ULL) {
                if (s.R < best.R + 3) do_plus_transition(&s, best.R + 3);
                else { s = best; do_plus_transition(&s, best.R + 3); }
                no_red = 0; cd = 64;
            }
        }
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (double)(t1.tv_sec - t0.tv_sec) + (double)(t1.tv_nsec - t0.tv_nsec) * 1e-9;
    int errs = verify_f2_exact(4, 4, 4, &best);
    if (errs != 0) {
        fprintf(stderr, "FAIL: flip-graph invariant broken (errs=%d)\n", errs);
        return 1;
    }
    printf("FLIP_GRAPH_444_SEARCH: seed=%llu | steps=%llu | start_R=49 | best_R=%d | errs=0 | elapsed=%.3fs | flips_per_sec=%.0f\n",
           (unsigned long long)seed, (unsigned long long)max_steps, best.R, dt,
           dt > 0.0 ? (double)max_steps / dt : 0.0);
    return 0;
}

int main(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--verify") == 0 && i + 1 < argc) {
            return verify_atlas_file(argv[i + 1]);
        }
        if (strcmp(argv[i], "--search-444") == 0) {
            uint64_t seed = 1001ULL;
            uint64_t steps = 200000ULL;
            for (int j = i + 1; j < argc; j++) {
                if (strcmp(argv[j], "--seed") == 0 && j + 1 < argc) seed = (uint64_t)strtoull(argv[++j], NULL, 10);
                else if (strcmp(argv[j], "--max-steps") == 0 && j + 1 < argc) steps = (uint64_t)strtoull(argv[++j], NULL, 10);
            }
            return run_search_444(seed, steps);
        }
    }
    fprintf(stderr, "Usage: %s --verify <bilinear_atlas.json> | --search-444 [--seed S] [--max-steps N]\n", argv[0]);
    return 2;
}
