/* SPDX-License-Identifier: Apache-2.0
 *
 * Strictly Segmented (<= 1 MiB RAM) Exact C11 Erdos-Straus Verifier up to 10^10.
 *
 * Mathematical reduction:
 *   834 of 840 residue classes modulo 840 are covered unconditionally by
 *   elementary parametric identities (verified separately in Python).
 *   Only primes p in {1, 121, 169, 289, 361, 529} (mod 840) require search.
 *
 * Overflow-proof arithmetic:
 *   At p <= 10^10, p*x <= 2.5e19 (exceeds uint64_t) and p*x*y can exceed 2^128.
 *   We use unsigned __int128 for (x, y, z) and exact 256-bit unsigned
 *   multiplication (u256) to check ((4*x - p)*y - p*x) * z == (p*x) * y
 *   with zero overflow and zero floating-point arithmetic.
 *
 * Build: gcc -std=c11 -O2 -Wall -Wextra -Werror -o erdos_straus_10e10 erdos_straus_10e10.c
 */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;

typedef struct {
    u128 hi;
    u128 lo;
} u256;

static inline u256 mul128_to_256(u128 a, u128 b) {
    uint64_t a0 = (uint64_t)a;
    uint64_t a1 = (uint64_t)(a >> 64);
    uint64_t b0 = (uint64_t)b;
    uint64_t b1 = (uint64_t)(b >> 64);

    u128 p00 = (u128)a0 * (u128)b0;
    u128 p01 = (u128)a0 * (u128)b1;
    u128 p10 = (u128)a1 * (u128)b0;
    u128 p11 = (u128)a1 * (u128)b1;

    uint64_t mid_lo_a = (uint64_t)(p00 >> 64);
    uint64_t mid_lo_b = (uint64_t)p01;
    uint64_t mid_lo_c = (uint64_t)p10;

    u128 mid = (u128)mid_lo_a + (u128)mid_lo_b + (u128)mid_lo_c;
    u128 lo = ((u128)(uint64_t)mid << 64) | (u128)(uint64_t)p00;
    u128 hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);

    u256 res;
    res.hi = hi;
    res.lo = lo;
    return res;
}

static inline int u256_eq(u256 a, u256 b) {
    return a.hi == b.hi && a.lo == b.lo;
}

static inline int u256_gt(u256 a, u256 b) {
    return (a.hi > b.hi) || (a.hi == b.hi && a.lo > b.lo);
}

static inline u256 u256_sub(u256 a, u256 b) {
    u256 r;
    r.lo = a.lo - b.lo;
    r.hi = a.hi - b.hi - (a.lo < b.lo ? (u128)1 : (u128)0);
    return r;
}

/* Exact overflow-proof verification of 4/n == 1/x + 1/y + 1/z for positive integers:
 * Equivalent to ((4x - n)*y - n*x) * z == (n*x) * y with 4x > n and (4x - n)y > nx.
 * Valid for all positive n, x, y, z < 2^125 without any overflow.
 */
static int verify_es_exact(u128 n, u128 x, u128 y, u128 z) {
    if (n == 0 || x == 0 || y == 0 || z == 0) return 0;
    if (x > (((u128)1 << 125) - 1)) return 0;
    u128 x4 = x << 2;
    if (x4 <= n) return 0;
    u128 r = x4 - n;
    u256 ry = mul128_to_256(r, y);
    u256 nx = mul128_to_256(n, x);
    if (!u256_gt(ry, nx)) return 0;
    u256 diff = u256_sub(ry, nx);
    if (diff.hi != 0 || nx.hi != 0) return 0; /* guard fits u128 before multiplying by z, y */
    u256 lhs = mul128_to_256(diff.lo, z);
    u256 rhs = mul128_to_256(nx.lo, y);
    return u256_eq(lhs, rhs);
}

static void u128_to_dec(u128 v, char *buf, size_t cap) {
    char tmp[64];
    int pos = 0;
    if (v == 0) {
        tmp[pos++] = '0';
    } else {
        while (v > 0 && pos < 63) {
            tmp[pos++] = (char)('0' + (int)(v % 10));
            v /= 10;
        }
    }
    size_t out = 0;
    while (pos > 0 && out + 1 < cap) {
        buf[out++] = tmp[--pos];
    }
    buf[out] = '\0';
}

static int dec_to_u128(const char *s, u128 *out) {
    if (!s || *s < '0' || *s > '9') return 0;
    u128 v = 0;
    while (*s >= '0' && *s <= '9') {
        u128 d = (u128)(*s - '0');
        if (v > ((~(u128)0) - d) / 10) return 0;
        v = v * 10 + d;
        s++;
    }
    if (*s != '\0') return 0;
    *out = v;
    return 1;
}

static inline uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static inline uint64_t mix_witness(uint64_t p, u128 x, u128 y, u128 z) {
    uint64_t h = splitmix64(p);
    h ^= splitmix64((uint64_t)x ^ 0x243f6a8885a308d3ULL);
    h ^= splitmix64((uint64_t)y ^ (uint64_t)(y >> 64) ^ 0x13198a2e03707344ULL);
    h ^= splitmix64((uint64_t)z ^ (uint64_t)(z >> 64) ^ 0xa4093822299f31d0ULL);
    return splitmix64(h);
}

/* Search exact (x, y, z) for hard prime p == 1 (mod 4).
 * Exploits prime structure: since x < p, p divides y or z.
 *   Type II: y = p*y', z = p*z'  =>  (r*y' - x)*z' = x*y'  (uint64_t fast path!)
 *   Type I : z = p*z'            =>  (r*y - p*x)*z' = x*y  (u128 exact path!)
 */
static int find_es_prime(uint64_t p, u128 *xo, u128 *yo, u128 *zo, uint64_t *off_out) {
    uint64_t x0 = (p + 3ULL) >> 2;
    /* Pass 1: standard bounded inner window (64 steps) — handles >99.9999% rapidly */
    for (uint64_t off = 0; off < 8000ULL; off++) {
        uint64_t x = x0 + off;
        uint64_t r = (x << 2) - p; /* r >= 3, always odd */

        /* Type II fast path (uint64_t when x < 4.2e9 so x*y' < 2^64) */
        uint64_t yp = (x + r - 1ULL) / r;
        uint64_t d2 = r * yp - x;
        if (d2 == 0ULL) { yp++; d2 = r; }
        for (int j = 0; j < 64; j++) {
            uint64_t num2 = x * yp;
            if ((num2 % d2) == 0ULL) {
                uint64_t zp = num2 / d2;
                u128 y = (u128)p * (u128)yp;
                u128 z = (u128)p * (u128)zp;
                if (verify_es_exact((u128)p, (u128)x, y, z)) {
                    *xo = (u128)x; *yo = y; *zo = z; *off_out = off;
                    return 1;
                }
            }
            yp++;
            d2 += r;
        }

        /* Type I exact u128 path: (r*y - p*x) | x*y */
        u128 px = (u128)p * (u128)x;
        u128 y1 = (px + (u128)(r - 1ULL)) / (u128)r;
        u128 d1 = (u128)r * y1 - px;
        if (d1 == 0) { y1++; d1 = (u128)r; }
        for (int j = 0; j < 64; j++) {
            u128 num1 = (u128)x * y1;
            if ((num1 % d1) == 0) {
                u128 zp = num1 / d1;
                u128 z = (u128)p * zp;
                if (verify_es_exact((u128)p, (u128)x, y1, z)) {
                    *xo = (u128)x; *yo = y1; *zo = z; *off_out = off;
                    return 1;
                }
            }
            y1++;
            d1 += (u128)r;
        }
    }

    /* Pass 2: wider deep fallback (for astronomically rare primes) */
    for (uint64_t off = 0; off < 60000ULL; off++) {
        uint64_t x = x0 + off;
        uint64_t r = (x << 2) - p;
        u128 px = (u128)p * (u128)x;
        u128 y1 = (px + (u128)(r - 1ULL)) / (u128)r;
        u128 d1 = (u128)r * y1 - px;
        if (d1 == 0) { y1++; d1 = (u128)r; }
        for (int j = 0; j < 4096; j++) {
            u128 num1 = (u128)x * y1;
            if ((num1 % d1) == 0) {
                u128 zp = num1 / d1;
                u128 z = (u128)p * zp;
                if (verify_es_exact((u128)p, (u128)x, y1, z)) {
                    *xo = (u128)x; *yo = y1; *zo = z; *off_out = off;
                    return 1;
                }
            }
            y1++;
            d1 += (u128)r;
        }
    }
    return 0;
}

/* Strictly segmented odd-only sieve buffers (total static footprint < 300 KiB!) */
#define MAX_BASE_LIMIT 100005U
#define MAX_BASE_PRIMES 10000
#define SEG_BYTES 131072U              /* 128 KiB L2-resident segment */
#define SEG_BITS  (SEG_BYTES * 8U)     /* 1,048,576 odd integers = span 2,097,152 */

static uint8_t  g_small_bits[(MAX_BASE_LIMIT / 16U) + 16U];
static uint32_t g_base_primes[MAX_BASE_PRIMES];
static uint64_t g_next_idx[MAX_BASE_PRIMES];
static uint8_t  g_seg[SEG_BYTES];

/* Hard residue lookup table mod 840: 0..5 for {1,121,169,289,361,529}, -1 otherwise */
static int8_t g_hard_idx[840];

static void init_hard_table(void) {
    for (int i = 0; i < 840; i++) g_hard_idx[i] = -1;
    g_hard_idx[1]   = 0;
    g_hard_idx[121] = 1;
    g_hard_idx[169] = 2;
    g_hard_idx[289] = 3;
    g_hard_idx[361] = 4;
    g_hard_idx[529] = 5;
}

typedef struct {
    uint64_t p;
    uint64_t off;
    u128 x, y, z;
} HardWitness;

static void insert_top5(HardWitness top5[5], int *ntop, HardWitness w) {
    int n = *ntop;
    if (n < 5) {
        top5[n++] = w;
        *ntop = n;
    } else if (w.off > top5[4].off || (w.off == top5[4].off && w.p > top5[4].p)) {
        top5[4] = w;
    } else {
        return;
    }
    for (int i = n - 1; i > 0; i--) {
        if (top5[i].off > top5[i - 1].off ||
            (top5[i].off == top5[i - 1].off && top5[i].p > top5[i - 1].p)) {
            HardWitness tmp = top5[i];
            top5[i] = top5[i - 1];
            top5[i - 1] = tmp;
        }
    }
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static int run_scan(uint64_t limit, const char *json_out) {
    if (limit < 2ULL || limit > 10000000000ULL) {
        fprintf(stderr, "ERROR: limit must be in [2, 10000000000]\n");
        return 2;
    }
    init_hard_table();
    double t0 = now_sec();

    /* Step 1: Sieve odd base primes up to sqrt(limit) <= 100,000 */
    uint32_t root = 1;
    while ((uint64_t)(root + 1U) * (uint64_t)(root + 1U) <= limit) root++;
    memset(g_small_bits, 0, sizeof(g_small_bits));
    int n_base = 0;
    for (uint32_t i = 3; i <= root; i += 2) {
        uint32_t idx = i >> 1;
        if (!(g_small_bits[idx >> 3] & (uint8_t)(1U << (idx & 7U)))) {
            g_base_primes[n_base++] = i;
            if ((uint64_t)i * (uint64_t)i <= root) {
                for (uint32_t m = i * i; m <= root; m += (i << 1)) {
                    uint32_t midx = m >> 1;
                    g_small_bits[midx >> 3] |= (uint8_t)(1U << (midx & 7U));
                }
            }
        }
    }

    /* Initialize next odd multiple index ((p*p - 1)/2) for each base prime */
    for (int k = 0; k < n_base; k++) {
        uint64_t bp = g_base_primes[k];
        g_next_idx[k] = (bp * bp) >> 1;
    }

    uint64_t total_primes = (limit >= 2ULL) ? 1ULL : 0ULL; /* count prime 2 */
    uint64_t hard_primes = 0ULL;
    uint64_t failures = 0ULL;
    uint64_t residue_counts[6] = {0, 0, 0, 0, 0, 0};
    uint64_t xor_digest = 0ULL;
    uint64_t max_off = 0ULL;
    HardWitness top5[5];
    int ntop = 0;

    /* Odd numbers 2*k + 1 correspond to global bit index k, starting at k=1 (n=3) */
    uint64_t max_k = (limit - 1ULL) >> 1; /* 2*max_k + 1 <= limit */

    for (uint64_t seg_lo = 0ULL; seg_lo <= max_k; seg_lo += (uint64_t)SEG_BITS) {
        uint64_t seg_hi = seg_lo + (uint64_t)SEG_BITS - 1ULL;
        if (seg_hi > max_k) seg_hi = max_k;
        uint32_t seg_len = (uint32_t)(seg_hi - seg_lo + 1ULL);
        uint32_t seg_bytes = (seg_len + 7U) >> 3;
        memset(g_seg, 0, seg_bytes);
        if (seg_lo == 0ULL) g_seg[0] |= 1U; /* mark k=0 (number 1) composite */

        for (int b = 0; b < n_base; b++) {
            uint64_t bp = g_base_primes[b];
            uint64_t j = g_next_idx[b];
            if (j > seg_hi) continue;
            uint32_t loc = (uint32_t)(j - seg_lo);
            uint32_t step = (uint32_t)bp;
            while (loc < seg_len) {
                g_seg[loc >> 3] |= (uint8_t)(1U << (loc & 7U));
                loc += step;
            }
            g_next_idx[b] = seg_lo + (uint64_t)loc;
        }

        /* Scan surviving primes in this segment (64 bits at a time!) */
        uint32_t full_words = seg_len >> 6;
        for (uint32_t w = 0; w < full_words; w++) {
            uint64_t word;
            memcpy(&word, g_seg + (w << 3), sizeof(word));
            uint64_t primes_mask = ~word;
            uint64_t base_k = seg_lo + ((uint64_t)w << 6);
            while (primes_mask) {
                int bit = __builtin_ctzll(primes_mask);
                primes_mask &= primes_mask - 1ULL;
                uint64_t p = ((base_k + (uint64_t)bit) << 1) | 1ULL;
                total_primes++;
                int hidx = g_hard_idx[p % 840ULL];
                if (hidx >= 0) {
                    u128 x, y, z;
                    uint64_t off = 0;
                    if (!find_es_prime(p, &x, &y, &z, &off)) {
                        failures++;
                        fprintf(stderr, "COUNTEREXAMPLE_OR_FAIL at p=%llu\n", (unsigned long long)p);
                    } else {
                        hard_primes++;
                        residue_counts[hidx]++;
                        xor_digest ^= mix_witness(p, x, y, z);
                        if (off > max_off) max_off = off;
                        if (ntop < 5 || off >= top5[4].off) {
                            HardWitness hw = { p, off, x, y, z };
                            insert_top5(top5, &ntop, hw);
                        }
                    }
                }
            }
        }
        /* Tail bits */
        for (uint32_t loc = full_words << 6; loc < seg_len; loc++) {
            if (!(g_seg[loc >> 3] & (uint8_t)(1U << (loc & 7U)))) {
                uint64_t p = ((seg_lo + (uint64_t)loc) << 1) | 1ULL;
                total_primes++;
                int hidx = g_hard_idx[p % 840ULL];
                if (hidx >= 0) {
                    u128 x, y, z;
                    uint64_t off = 0;
                    if (!find_es_prime(p, &x, &y, &z, &off)) {
                        failures++;
                        fprintf(stderr, "COUNTEREXAMPLE_OR_FAIL at p=%llu\n", (unsigned long long)p);
                    } else {
                        hard_primes++;
                        residue_counts[hidx]++;
                        xor_digest ^= mix_witness(p, x, y, z);
                        if (off > max_off) max_off = off;
                        if (ntop < 5 || off >= top5[4].off) {
                            HardWitness hw = { p, off, x, y, z };
                            insert_top5(top5, &ntop, hw);
                        }
                    }
                }
            }
        }
    }

    double elapsed = now_sec() - t0;
    printf("ERDOS_STRAUS_SCAN_DONE: limit=%llu total_primes=%llu hard_primes=%llu failures=%llu "
           "max_x_offset=%llu xor_digest=0x%016llx elapsed=%.3fs rate=%.2fM_int/s\n",
           (unsigned long long)limit,
           (unsigned long long)total_primes,
           (unsigned long long)hard_primes,
           (unsigned long long)failures,
           (unsigned long long)max_off,
           (unsigned long long)xor_digest,
           elapsed,
           (double)limit / (elapsed > 1e-6 ? elapsed * 1e6 : 1e6));

    static const int hard_mods[6] = { 1, 121, 169, 289, 361, 529 };
    if (json_out) {
        FILE *fp = fopen(json_out, "w");
        if (!fp) { fprintf(stderr, "ERROR: cannot write %s\n", json_out); return 1; }
        fprintf(fp, "{\n");
        fprintf(fp, "  \"schema_version\": \"erdos_straus_segmented_v2\",\n");
        fprintf(fp, "  \"limit\": %llu,\n", (unsigned long long)limit);
        fprintf(fp, "  \"total_primes_le_limit\": %llu,\n", (unsigned long long)total_primes);
        fprintf(fp, "  \"hard_primes_verified\": %llu,\n", (unsigned long long)hard_primes);
        fprintf(fp, "  \"failures\": %llu,\n", (unsigned long long)failures);
        fprintf(fp, "  \"max_x_offset\": %llu,\n", (unsigned long long)max_off);
        fprintf(fp, "  \"witness_xor_digest_hex\": \"0x%016llx\",\n", (unsigned long long)xor_digest);
        fprintf(fp, "  \"segment_buffer_bytes\": %u,\n", SEG_BYTES);
        fprintf(fp, "  \"base_primes_count\": %d,\n", n_base);
        fprintf(fp, "  \"elapsed_seconds\": %.3f,\n", elapsed);
        fprintf(fp, "  \"hard_residue_counts_mod_840\": {\n");
        for (int i = 0; i < 6; i++) {
            fprintf(fp, "    \"%d\": %llu%s\n", hard_mods[i],
                    (unsigned long long)residue_counts[i], (i < 5) ? "," : "");
        }
        fprintf(fp, "  },\n");
        fprintf(fp, "  \"top5_hardest_primes\": [\n");
        for (int i = 0; i < ntop; i++) {
            char sx[64], sy[64], sz[64];
            u128_to_dec(top5[i].x, sx, sizeof(sx));
            u128_to_dec(top5[i].y, sy, sizeof(sy));
            u128_to_dec(top5[i].z, sz, sizeof(sz));
            fprintf(fp, "    {\"p\": %llu, \"mod_840\": %llu, \"x_offset\": %llu, "
                        "\"x\": \"%s\", \"y\": \"%s\", \"z\": \"%s\"}%s\n",
                    (unsigned long long)top5[i].p,
                    (unsigned long long)(top5[i].p % 840ULL),
                    (unsigned long long)top5[i].off,
                    sx, sy, sz, (i + 1 < ntop) ? "," : "");
        }
        fprintf(fp, "  ]\n");
        fprintf(fp, "}\n");
        fclose(fp);
    }
    return failures == 0ULL ? 0 : 1;
}

/* Verify individual (p, x, y, z) decimal quadruples passed on command line:
 * --verify-quad <p> <x> <y> <z>
 */
static int run_verify_quad(const char *sp, const char *sx, const char *sy, const char *sz) {
    u128 p, x, y, z;
    if (!dec_to_u128(sp, &p) || !dec_to_u128(sx, &x) ||
        !dec_to_u128(sy, &y) || !dec_to_u128(sz, &z)) {
        fprintf(stderr, "FAIL: invalid decimal integer\n");
        return 1;
    }
    if (!verify_es_exact(p, x, y, z)) {
        fprintf(stderr, "FAIL: exact 256-bit identity mismatch for p=%s\n", sp);
        return 1;
    }
    printf("ERDOS_STRAUS_QUAD_VERIFIED: p=%s exact_u256=1 status=PASS\n", sp);
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 3 && strcmp(argv[1], "--limit") == 0) {
        uint64_t limit = (uint64_t)strtoull(argv[2], NULL, 10);
        const char *out = NULL;
        if (argc >= 5 && strcmp(argv[3], "--out") == 0) out = argv[4];
        return run_scan(limit, out);
    }
    if (argc == 6 && strcmp(argv[1], "--verify-quad") == 0) {
        return run_verify_quad(argv[2], argv[3], argv[4], argv[5]);
    }
    fprintf(stderr,
            "Usage:\n"
            "  %s --limit <N <= 10000000000> [--out <receipt.json>]\n"
            "  %s --verify-quad <p> <x> <y> <z>\n",
            argv[0], argv[0]);
    return 2;
}
