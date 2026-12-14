/*
 * Exact zero-float Erdos-Straus prime scanner and witness verifier.
 *
 * Combined with the machine-checked mod-840 universal reduction in
 * ErdosStrausReductionCert.lean (which resolves 834 of 840 residue classes
 * modulo 840 and propagates multiplicatively to all composite integers),
 * certifying 4/p = 1/x + 1/y + 1/z for every prime p <= N in the six
 * surviving classes {1, 121, 169, 289, 361, 529} (mod 840) certifies
 * the Erdos-Straus conjecture for every integer 2 <= n <= N.
 *
 * Zero floating-point arithmetic. Overflow-guarded __uint128_t exact checks.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;

typedef struct {
    uint64_t p;
    uint64_t x;
    uint64_t y;
    uint64_t z;
    uint64_t k_offset;
} HardWitness;

/* Overflow-proof exact check of 4/n = 1/x + 1/y + 1/z for positive n, x, y, z.
 * Requires n <= 2^31 and x <= 2^31 so n*x < 2^62 and n*x*y < 2^126 < 2^128. */
static int verify_es_exact(uint64_t n, uint64_t x, uint64_t y, uint64_t z) {
    if (n < 2 || x == 0 || y == 0 || z == 0) return 0;
    if (n > (1ULL << 31) || x > (1ULL << 31)) return 0;
    uint64_t four_x = 4ULL * x;
    if (four_x <= n) return 0;
    uint64_t rem = four_x - n;
    u128 nx = (u128)n * (u128)x;
    u128 rem_y = (u128)rem * (u128)y;
    if (rem_y <= nx) return 0;
    u128 den = rem_y - nx;
    /* nx < 2^62, y < 2^64 => nx * y < 2^126 (no overflow in u128). */
    u128 prod = nx * (u128)y;
    if (prod % den != 0) return 0;
    u128 q = prod / den;
    return q == (u128)z;
}

static int find_es_prime(uint64_t p, uint64_t *ox, uint64_t *oy, uint64_t *oz, uint64_t *ok) {
    uint64_t x0 = (p + 3ULL) / 4ULL;
    for (uint64_t k = 0; k < 25000ULL; k++) {
        uint64_t x = x0 + k;
        uint64_t rem = 4ULL * x - p;
        /* Case B: y = ceil(p*x / rem) + j */
        uint64_t y_min = (uint64_t)(((u128)p * x + rem - 1) / rem);
        for (uint64_t j = 0; j < 16ULL; j++) {
            uint64_t y = y_min + j;
            u128 num = (u128)rem * y - (u128)p * x;
            if (num == 0) continue;
            u128 prod = (u128)p * x * y;
            if (prod % num == 0) {
                u128 z = prod / num;
                if (z <= UINT64_MAX && verify_es_exact(p, x, y, (uint64_t)z)) {
                    *ox = x; *oy = y; *oz = (uint64_t)z; *ok = k;
                    return 1;
                }
            }
        }
        /* Case A: y = p * yp, z = p * zp */
        uint64_t yp_min = (x + rem - 1ULL) / rem;
        for (uint64_t j = 0; j < 16ULL; j++) {
            uint64_t yp = yp_min + j;
            u128 num = (u128)rem * yp - (u128)x;
            if (num == 0) continue;
            u128 prod = (u128)x * yp;
            if (prod % num == 0) {
                u128 zp = prod / num;
                u128 y = (u128)p * yp;
                u128 z = (u128)p * zp;
                if (y <= UINT64_MAX && z <= UINT64_MAX &&
                    verify_es_exact(p, x, (uint64_t)y, (uint64_t)z)) {
                    *ox = x; *oy = (uint64_t)y; *oz = (uint64_t)z; *ok = k;
                    return 1;
                }
            }
        }
    }
    /* Exhaustive fallback for rare hard primes */
    uint64_t x_max = (3ULL * p + 3ULL) / 4ULL;
    for (uint64_t x = x0; x <= x_max; x++) {
        uint64_t rem = 4ULL * x - p;
        uint64_t y_min = (uint64_t)(((u128)p * x + rem - 1) / rem);
        uint64_t y_max = (uint64_t)(((u128)2 * p * x) / rem);
        for (uint64_t y = y_min; y <= y_max; y++) {
            u128 num = (u128)rem * y - (u128)p * x;
            if (num == 0) continue;
            u128 prod = (u128)p * x * y;
            if (prod % num == 0) {
                u128 z = prod / num;
                if (z <= UINT64_MAX && verify_es_exact(p, x, y, (uint64_t)z)) {
                    *ox = x; *oy = y; *oz = (uint64_t)z; *ok = x - x0;
                    return 1;
                }
            }
        }
    }
    return 0;
}

static uint64_t splitmix64(uint64_t v) {
    v += 0x9e3779b97f4a7c15ULL;
    v = (v ^ (v >> 30)) * 0xbf58476d1ce4e5b9ULL;
    v = (v ^ (v >> 27)) * 0x94d049bb133111ebULL;
    return v ^ (v >> 31);
}

static int is_open_residue_840(uint64_t r) {
    return (r == 1ULL || r == 121ULL || r == 169ULL ||
            r == 289ULL || r == 361ULL || r == 529ULL);
}

static void insert_top5(HardWitness top[5], int *cnt, HardWitness cand) {
    /* Maintain top-5 distinct primes ranked by (k_offset, p) descending. */
    int pos = *cnt;
    if (pos < 5) {
        top[pos] = cand;
        (*cnt)++;
    } else if (cand.k_offset > top[4].k_offset ||
               (cand.k_offset == top[4].k_offset && cand.p > top[4].p)) {
        top[4] = cand;
    } else {
        return;
    }
    for (int i = *cnt - 1; i > 0; i--) {
        if (top[i].k_offset > top[i - 1].k_offset ||
            (top[i].k_offset == top[i - 1].k_offset && top[i].p > top[i - 1].p)) {
            HardWitness tmp = top[i - 1];
            top[i - 1] = top[i];
            top[i] = tmp;
        }
    }
}

int main(int argc, char **argv) {
    uint64_t limit = 100000000ULL;
    const char *json_out = NULL;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--limit") == 0 && i + 1 < argc) {
            limit = strtoull(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--json-out") == 0 && i + 1 < argc) {
            json_out = argv[++i];
        } else if (strcmp(argv[i], "--verify") == 0 && i + 4 < argc) {
            uint64_t n = strtoull(argv[i + 1], NULL, 10);
            uint64_t x = strtoull(argv[i + 2], NULL, 10);
            uint64_t y = strtoull(argv[i + 3], NULL, 10);
            uint64_t z = strtoull(argv[i + 4], NULL, 10);
            return verify_es_exact(n, x, y, z) ? 0 : 1;
        }
    }
    if (limit < 2ULL || limit > (1ULL << 31)) {
        fprintf(stderr, "limit out of overflow-guarded range [2, 2^31]\n");
        return 2;
    }

    size_t nbits = (size_t)(limit / 2ULL + 1ULL);
    uint8_t *comp = (uint8_t *)calloc((nbits + 7U) / 8U, 1U);
    if (!comp) {
        fprintf(stderr, "allocation failed\n");
        return 2;
    }
    for (uint64_t i = 3ULL; i * i <= limit; i += 2ULL) {
        if (!((comp[i >> 4] >> ((i >> 1) & 7U)) & 1U)) {
            for (uint64_t j = i * i; j <= limit; j += 2ULL * i) {
                comp[j >> 4] |= (uint8_t)(1U << ((j >> 1) & 7U));
            }
        }
    }

    uint64_t total_primes = (limit >= 2ULL) ? 1ULL : 0ULL;
    uint64_t hard_primes_checked = 0ULL;
    uint64_t failures = 0ULL;
    uint64_t xor_digest = 0ULL;
    uint64_t per_residue[6] = {0, 0, 0, 0, 0, 0};
    const uint64_t open_res[6] = {1ULL, 121ULL, 169ULL, 289ULL, 361ULL, 529ULL};
    HardWitness top5[5];
    int top_cnt = 0;

    for (uint64_t p = 3ULL; p <= limit; p += 2ULL) {
        if ((comp[p >> 4] >> ((p >> 1) & 7U)) & 1U) continue;
        total_primes++;
        uint64_t r = p % 840ULL;
        if (!is_open_residue_840(r)) continue;
        for (int idx = 0; idx < 6; idx++) {
            if (r == open_res[idx]) { per_residue[idx]++; break; }
        }
        uint64_t x = 0, y = 0, z = 0, k_off = 0;
        if (!find_es_prime(p, &x, &y, &z, &k_off)) {
            failures++;
            fprintf(stderr, "FAILURE at prime p=%llu\n", (unsigned long long)p);
            break;
        }
        hard_primes_checked++;
        xor_digest ^= splitmix64(p ^ splitmix64(x) ^ splitmix64(y) ^ splitmix64(z));
        HardWitness hw = {p, x, y, z, k_off};
        insert_top5(top5, &top_cnt, hw);
    }
    free(comp);

    FILE *out = stdout;
    if (json_out) {
        out = fopen(json_out, "w");
        if (!out) {
            fprintf(stderr, "cannot open %s\n", json_out);
            return 2;
        }
    }
    fprintf(out, "{\n");
    fprintf(out, "  \"schema_version\": 1,\n");
    fprintf(out, "  \"scan_limit\": %llu,\n", (unsigned long long)limit);
    fprintf(out, "  \"total_primes_le_limit\": %llu,\n", (unsigned long long)total_primes);
    fprintf(out, "  \"mod840_open_residues\": [1, 121, 169, 289, 361, 529],\n");
    fprintf(out, "  \"hard_primes_checked\": %llu,\n", (unsigned long long)hard_primes_checked);
    fprintf(out, "  \"per_residue_counts\": {\"1\": %llu, \"121\": %llu, \"169\": %llu, \"289\": %llu, \"361\": %llu, \"529\": %llu},\n",
            (unsigned long long)per_residue[0], (unsigned long long)per_residue[1],
            (unsigned long long)per_residue[2], (unsigned long long)per_residue[3],
            (unsigned long long)per_residue[4], (unsigned long long)per_residue[5]);
    fprintf(out, "  \"failures\": %llu,\n", (unsigned long long)failures);
    fprintf(out, "  \"witness_xor_digest_hex\": \"%016llx\",\n", (unsigned long long)xor_digest);
    fprintf(out, "  \"top5_hardest_primes\": [\n");
    for (int i = 0; i < top_cnt; i++) {
        fprintf(out, "    {\"p\": %llu, \"mod840\": %llu, \"x\": %llu, \"y\": %llu, \"z\": %llu, \"k_offset\": %llu}%s\n",
                (unsigned long long)top5[i].p,
                (unsigned long long)(top5[i].p % 840ULL),
                (unsigned long long)top5[i].x,
                (unsigned long long)top5[i].y,
                (unsigned long long)top5[i].z,
                (unsigned long long)top5[i].k_offset,
                (i + 1 < top_cnt) ? "," : "");
    }
    fprintf(out, "  ]\n");
    fprintf(out, "}\n");
    if (json_out) fclose(out);
    return (failures == 0ULL) ? 0 : 1;
}
