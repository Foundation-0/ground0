/* SPDX-License-Identifier: Apache-2.0
 *
 * Exact __int128 Farkas Subtree-Infeasibility Verifier & Throughput Benchmark.
 * Zero floating-point arithmetic in verification: every certificate (n, m, A, b, y)
 * is checked directly for y_i >= 0, (y^T A)_j >= 0, and y^T b < 0.
 *
 * Build: gcc -std=c11 -O2 -Wall -Wextra -Werror -o farkas_cert_check farkas_cert_check.c
 */
#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_CERTS 256
#define MAX_ROWS 32
#define MAX_COLS 32

typedef struct {
    int cert_id;
    int instance_id;
    int depth;
    int n_vars;
    int m_rows;
    int64_t A[MAX_ROWS][MAX_COLS];
    int64_t b[MAX_ROWS];
    int64_t y[MAX_ROWS];
    int64_t y_dot_b;
} FarkasCert;

static FarkasCert g_certs[MAX_CERTS];
static int g_num_certs = 0;

static const char *skip_ws(const char *p) {
    while (*p && isspace((unsigned char)*p)) p++;
    return p;
}

static int parse_int64(const char **pp, int64_t *out) {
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

static const char *find_key(const char *p, const char *key) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *q = strstr(p, pat);
    if (!q) return NULL;
    q += strlen(pat);
    q = skip_ws(q);
    if (*q != ':') return NULL;
    return skip_ws(q + 1);
}

static int parse_int_array(const char **pp, int64_t *arr, int max_len, int *out_len) {
    const char *p = skip_ws(*pp);
    if (*p != '[') return 0;
    p++;
    int cnt = 0;
    for (;;) {
        p = skip_ws(p);
        if (*p == ']') { p++; break; }
        if (cnt >= max_len) return 0;
        if (!parse_int64(&p, &arr[cnt])) return 0;
        cnt++;
        p = skip_ws(p);
        if (*p == ',') p++;
        else if (*p == ']') { p++; break; }
        else return 0;
    }
    *out_len = cnt;
    *pp = p;
    return 1;
}

static int parse_matrix(const char **pp, int64_t mat[MAX_ROWS][MAX_COLS], int *out_rows, int *out_cols) {
    const char *p = skip_ws(*pp);
    if (*p != '[') return 0;
    p++;
    int rows = 0, cols = -1;
    for (;;) {
        p = skip_ws(p);
        if (*p == ']') { p++; break; }
        if (rows >= MAX_ROWS) return 0;
        int rlen = 0;
        if (!parse_int_array(&p, mat[rows], MAX_COLS, &rlen)) return 0;
        if (cols < 0) cols = rlen;
        else if (rlen != cols) return 0;
        rows++;
        p = skip_ws(p);
        if (*p == ',') p++;
        else if (*p == ']') { p++; break; }
        else return 0;
    }
    *out_rows = rows;
    *out_cols = cols < 0 ? 0 : cols;
    *pp = p;
    return 1;
}

static int load_certs(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) { fprintf(stderr, "Cannot open %s\n", path); return 0; }
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return 0; }
    long sz = ftell(fp);
    if (sz <= 0 || sz > 16L * 1024L * 1024L) { fclose(fp); return 0; }
    rewind(fp);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (!buf) { fclose(fp); return 0; }
    if (fread(buf, 1, (size_t)sz, fp) != (size_t)sz) { free(buf); fclose(fp); return 0; }
    buf[sz] = '\0';
    fclose(fp);

    const char *p = find_key(buf, "certificates");
    if (!p || *p != '[') { free(buf); return 0; }
    p++;
    g_num_certs = 0;
    while (g_num_certs < MAX_CERTS) {
        p = skip_ws(p);
        if (*p == ']') break;
        if (*p == ',') { p++; continue; }
        if (*p != '{') { free(buf); return 0; }
        FarkasCert *c = &g_certs[g_num_certs];
        memset(c, 0, sizeof(*c));
        const char *q;
        int64_t tmp = 0;
        if (!(q = find_key(p, "cert_id")) || !parse_int64(&q, &tmp)) { free(buf); return 0; }
        c->cert_id = (int)tmp;
        if (!(q = find_key(p, "instance_id")) || !parse_int64(&q, &tmp)) { free(buf); return 0; }
        c->instance_id = (int)tmp;
        if (!(q = find_key(p, "depth")) || !parse_int64(&q, &tmp)) { free(buf); return 0; }
        c->depth = (int)tmp;
        if (!(q = find_key(p, "n_vars")) || !parse_int64(&q, &tmp)) { free(buf); return 0; }
        c->n_vars = (int)tmp;
        if (!(q = find_key(p, "m_rows")) || !parse_int64(&q, &tmp)) { free(buf); return 0; }
        c->m_rows = (int)tmp;
        int mr = 0, nc = 0, bl = 0, yl = 0;
        if (!(q = find_key(p, "A")) || !parse_matrix(&q, c->A, &mr, &nc)) { free(buf); return 0; }
        if (!(q = find_key(p, "b")) || !parse_int_array(&q, c->b, MAX_ROWS, &bl)) { free(buf); return 0; }
        if (!(q = find_key(p, "y")) || !parse_int_array(&q, c->y, MAX_ROWS, &yl)) { free(buf); return 0; }
        if (!(q = find_key(p, "y_dot_b")) || !parse_int64(&q, &c->y_dot_b)) { free(buf); return 0; }
        if (mr != c->m_rows || nc != c->n_vars || bl != c->m_rows || yl != c->m_rows) {
            free(buf);
            return 0;
        }
        const char *end_obj = strchr(q, '}');
        if (!end_obj) { free(buf); return 0; }
        p = end_obj + 1;
        g_num_certs++;
    }
    free(buf);
    return g_num_certs > 0;
}

static inline int verify_farkas_exact_i128(const FarkasCert *c) {
    if (c->m_rows <= 0 || c->n_vars <= 0) return 0;
    for (int i = 0; i < c->m_rows; i++) {
        if (c->y[i] < 0) return 0;
    }
    for (int j = 0; j < c->n_vars; j++) {
        __int128 dot = 0;
        for (int i = 0; i < c->m_rows; i++) {
            dot += (__int128)c->y[i] * (__int128)c->A[i][j];
        }
        if (dot < 0) return 0;
    }
    __int128 yb = 0;
    for (int i = 0; i < c->m_rows; i++) {
        yb += (__int128)c->y[i] * (__int128)c->b[i];
    }
    if (yb >= 0) return 0;
    if (yb != (__int128)c->y_dot_b) return 0;
    return 1;
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
    const char *path = NULL;
    int bench_reps = 50000;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--receipt") == 0 && i + 1 < argc) {
            path = argv[++i];
        } else if (strcmp(argv[i], "--bench-reps") == 0 && i + 1 < argc) {
            bench_reps = atoi(argv[++i]);
        }
    }
    if (!path) {
        fprintf(stderr, "Usage: %s --receipt <farkas_bnb_receipt.json> [--bench-reps N]\n", argv[0]);
        return 2;
    }
    if (!load_certs(path)) {
        fprintf(stderr, "Failed to parse Farkas certificates from %s\n", path);
        return 1;
    }

    int passed = 0;
    for (int i = 0; i < g_num_certs; i++) {
        if (!verify_farkas_exact_i128(&g_certs[i])) {
            fprintf(stderr, "FAIL: cert_id=%d failed exact __int128 Farkas verification\n", g_certs[i].cert_id);
            return 1;
        }
        passed++;
    }

    double t0 = now_sec();
    volatile int sink = 0;
    int64_t total_checks = 0;
    for (int r = 0; r < bench_reps; r++) {
        for (int i = 0; i < g_num_certs; i++) {
            sink += verify_farkas_exact_i128(&g_certs[i]);
            total_checks++;
        }
    }
    double dt = now_sec() - t0;
    if (sink != total_checks) {
        fprintf(stderr, "FAIL: benchmark verification mismatch\n");
        return 1;
    }
    double rate = dt > 0.0 ? (double)total_checks / dt : 0.0;
    printf("FARKAS_C11_VERIFIED: certs=%d/%d | bench_checks=%lld | elapsed_sec=%.4f | certs_per_sec=%.0f | status=PASS\n",
           passed, g_num_certs, (long long)total_checks, dt, rate);
    return 0;
}
