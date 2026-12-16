/* SPDX-License-Identifier: Apache-2.0
 *
 * Self-contained C11 Arbitrary-Precision Signed BigInt / BigRat Verifier (512-limb)
 * for the Complete 22-Dimension Delsarte-Gegenbauer Kissing-Number Certificate Atlas
 * (every dimension d in {3, 4, ..., 24}).
 *
 * Zero floating-point arithmetic, zero external libraries.
 * Independently verifies for every dimension d in 3..24:
 *   1. Distinct coverage of all 22 dimensions d = 3..24.
 *   2. c_0 = 1, c_k >= 0, and exact f_d(1) = sum c_k < upper_bound + 1.
 *   3. Exact Gegenbauer 3-term recurrence and normalization G_k^(d)(1) = 1.
 *   4. Exact C > 0, right-linear roots a >= 1/2, left-linear roots b <= -1,
 *      quadratic SOS factors ((t - r)^2 + s^2) >= 0.
 *   5. Residual diagonal dominance R_0 >= sum_{k >= 1} |R_k| (=> R(t) >= 0 on [-1, 1]).
 *   6. Exact polynomial identity -f_d(t) = C * F(t) + R(t) for every monomial coefficient.
 *
 * Build: gcc -std=c11 -O2 -Wall -Wextra -Werror -o kissing_exact_check_w2 kissing_exact_check_w2.c
 */
#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_LIMBS 512
#define MAX_DEG 32

typedef struct {
    int sign; /* -1, 0, +1 */
    int len;
    uint32_t d[MAX_LIMBS];
} BigInt;

typedef struct {
    BigInt num;
    BigInt den; /* always > 0 */
} BigRat;

typedef struct {
    int deg;
    BigRat c[MAX_DEG];
} Poly;

static void die_msg(const char *msg) {
    fprintf(stderr, "FATAL: %s\n", msg);
    exit(1);
}

static void bi_norm(BigInt *a) {
    while (a->len > 0 && a->d[a->len - 1] == 0) a->len--;
    if (a->len == 0) a->sign = 0;
}

static BigInt bi_zero(void) {
    BigInt r;
    r.sign = 0;
    r.len = 0;
    return r;
}

static BigInt bi_from_i64(int64_t v) {
    BigInt r = bi_zero();
    if (v == 0) return r;
    uint64_t u;
    if (v < 0) { r.sign = -1; u = (uint64_t)(-(v + 1)) + 1ULL; }
    else { r.sign = 1; u = (uint64_t)v; }
    r.d[0] = (uint32_t)(u & 0xFFFFFFFFULL);
    r.len = 1;
    if (u >> 32) {
        r.d[1] = (uint32_t)(u >> 32);
        r.len = 2;
    }
    bi_norm(&r);
    return r;
}

static int bi_cmp_abs(const BigInt *a, const BigInt *b) {
    if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
    for (int i = a->len - 1; i >= 0; i--) {
        if (a->d[i] != b->d[i]) return (a->d[i] < b->d[i]) ? -1 : 1;
    }
    return 0;
}

static int bi_cmp(const BigInt *a, const BigInt *b) {
    if (a->sign != b->sign) return (a->sign < b->sign) ? -1 : 1;
    if (a->sign == 0) return 0;
    int c = bi_cmp_abs(a, b);
    return (a->sign > 0) ? c : -c;
}

static BigInt bi_abs(BigInt a) {
    if (a.sign < 0) a.sign = 1;
    return a;
}

static BigInt bi_neg(BigInt a) {
    a.sign = -a.sign;
    return a;
}

static BigInt bi_add_abs(const BigInt *a, const BigInt *b) {
    BigInt r = bi_zero();
    int n = (a->len > b->len) ? a->len : b->len;
    uint64_t carry = 0;
    for (int i = 0; i < n; i++) {
        uint64_t av = (i < a->len) ? a->d[i] : 0;
        uint64_t bv = (i < b->len) ? b->d[i] : 0;
        uint64_t s = av + bv + carry;
        r.d[i] = (uint32_t)(s & 0xFFFFFFFFULL);
        carry = s >> 32;
    }
    r.len = n;
    if (carry) {
        if (r.len >= MAX_LIMBS) die_msg("BigInt add overflow");
        r.d[r.len++] = (uint32_t)carry;
    }
    r.sign = (r.len > 0) ? 1 : 0;
    return r;
}

/* Requires |a| >= |b| */
static BigInt bi_sub_abs(const BigInt *a, const BigInt *b) {
    BigInt r = bi_zero();
    int64_t borrow = 0;
    for (int i = 0; i < a->len; i++) {
        int64_t av = (int64_t)a->d[i];
        int64_t bv = (i < b->len) ? (int64_t)b->d[i] : 0;
        int64_t diff = av - bv - borrow;
        if (diff < 0) { diff += (1LL << 32); borrow = 1; }
        else borrow = 0;
        r.d[i] = (uint32_t)diff;
    }
    r.len = a->len;
    r.sign = 1;
    bi_norm(&r);
    return r;
}

static BigInt bi_add(const BigInt *a, const BigInt *b) {
    if (a->sign == 0) return *b;
    if (b->sign == 0) return *a;
    if (a->sign == b->sign) {
        BigInt r = bi_add_abs(a, b);
        r.sign = a->sign;
        return r;
    }
    int c = bi_cmp_abs(a, b);
    if (c == 0) return bi_zero();
    if (c > 0) {
        BigInt r = bi_sub_abs(a, b);
        r.sign = a->sign;
        return r;
    }
    BigInt r = bi_sub_abs(b, a);
    r.sign = b->sign;
    return r;
}

static BigInt bi_mul_u32_add(const BigInt *a, uint32_t m, uint32_t addv) {
    BigInt r = bi_zero();
    uint64_t carry = addv;
    for (int i = 0; i < a->len; i++) {
        uint64_t cur = (uint64_t)a->d[i] * (uint64_t)m + carry;
        r.d[i] = (uint32_t)(cur & 0xFFFFFFFFULL);
        carry = cur >> 32;
    }
    r.len = a->len;
    if (carry) {
        if (r.len >= MAX_LIMBS) die_msg("BigInt mul_u32 overflow");
        r.d[r.len++] = (uint32_t)carry;
    }
    r.sign = (r.len > 0) ? 1 : 0;
    bi_norm(&r);
    return r;
}

static BigInt bi_mul(const BigInt *a, const BigInt *b) {
    if (a->sign == 0 || b->sign == 0) return bi_zero();
    if (a->len + b->len > MAX_LIMBS) die_msg("BigInt mul limb overflow");
    BigInt r = bi_zero();
    for (int i = 0; i < a->len + b->len; i++) r.d[i] = 0;
    for (int i = 0; i < a->len; i++) {
        uint64_t carry = 0;
        for (int j = 0; j < b->len; j++) {
            uint64_t cur = (uint64_t)r.d[i + j] + (uint64_t)a->d[i] * (uint64_t)b->d[j] + carry;
            r.d[i + j] = (uint32_t)(cur & 0xFFFFFFFFULL);
            carry = cur >> 32;
        }
        int k = i + b->len;
        while (carry) {
            if (k >= MAX_LIMBS) die_msg("BigInt mul carry overflow");
            uint64_t cur = (uint64_t)r.d[k] + carry;
            r.d[k] = (uint32_t)(cur & 0xFFFFFFFFULL);
            carry = cur >> 32;
            k++;
        }
    }
    r.len = a->len + b->len;
    r.sign = a->sign * b->sign;
    bi_norm(&r);
    return r;
}

static int bi_bit_length(const BigInt *a) {
    if (a->len == 0) return 0;
    uint32_t top = a->d[a->len - 1];
    return (a->len - 1) * 32 + (32 - __builtin_clz(top));
}

static int bi_get_bit(const BigInt *a, int bit) {
    int limb = bit >> 5;
    if (limb >= a->len) return 0;
    return (int)((a->d[limb] >> (bit & 31)) & 1u);
}

static void bi_set_bit(BigInt *a, int bit) {
    int limb = bit >> 5;
    if (limb >= MAX_LIMBS) die_msg("BigInt set_bit overflow");
    while (a->len <= limb) a->d[a->len++] = 0;
    a->d[limb] |= (1u << (bit & 31));
    a->sign = 1;
}

static void bi_shl1(BigInt *a) {
    if (a->len == 0) return;
    uint32_t carry = 0;
    for (int i = 0; i < a->len; i++) {
        uint32_t nc = a->d[i] >> 31;
        a->d[i] = (a->d[i] << 1) | carry;
        carry = nc;
    }
    if (carry) {
        if (a->len >= MAX_LIMBS) die_msg("BigInt shl1 overflow");
        a->d[a->len++] = carry;
    }
}

static void bi_shr1(BigInt *a) {
    if (a->len == 0) return;
    uint32_t carry = 0;
    for (int i = a->len - 1; i >= 0; i--) {
        uint32_t nc = a->d[i] & 1u;
        a->d[i] = (a->d[i] >> 1) | (carry << 31);
        carry = nc;
    }
    bi_norm(a);
}

static void bi_divmod_abs(const BigInt *a, const BigInt *b, BigInt *q_out, BigInt *r_out) {
    if (b->len == 0) die_msg("BigInt division by zero");
    BigInt q = bi_zero();
    BigInt r = bi_zero();
    int nbits = bi_bit_length(a);
    for (int bit = nbits - 1; bit >= 0; bit--) {
        bi_shl1(&r);
        if (bi_get_bit(a, bit)) {
            if (r.len == 0) { r.d[0] = 1; r.len = 1; r.sign = 1; }
            else r.d[0] |= 1u;
        }
        if (bi_cmp_abs(&r, b) >= 0) {
            r = bi_sub_abs(&r, b);
            bi_set_bit(&q, bit);
        }
    }
    bi_norm(&q);
    bi_norm(&r);
    if (q_out) *q_out = q;
    if (r_out) *r_out = r;
}

static BigInt bi_div_exact(const BigInt *a, const BigInt *b) {
    if (a->sign == 0) return bi_zero();
    BigInt q, r;
    bi_divmod_abs(a, b, &q, &r);
    if (r.len != 0) die_msg("BigInt non-exact division");
    q.sign = (q.len > 0) ? (a->sign * b->sign) : 0;
    return q;
}

static BigInt bi_gcd(BigInt a, BigInt b) {
    a = bi_abs(a);
    b = bi_abs(b);
    if (a.len == 0) return b;
    if (b.len == 0) return a;
    int shift = 0;
    while (((a.d[0] | b.d[0]) & 1u) == 0u) {
        bi_shr1(&a);
        bi_shr1(&b);
        shift++;
    }
    while ((a.d[0] & 1u) == 0u) bi_shr1(&a);
    while (b.len > 0) {
        while ((b.d[0] & 1u) == 0u) bi_shr1(&b);
        if (bi_cmp_abs(&a, &b) > 0) {
            BigInt t = a; a = b; b = t;
        }
        b = bi_sub_abs(&b, &a);
    }
    for (int i = 0; i < shift; i++) bi_shl1(&a);
    return a;
}

static BigRat br_norm(BigInt n, BigInt d) {
    if (d.sign == 0) die_msg("BigRat zero denominator");
    if (d.sign < 0) { n = bi_neg(n); d = bi_neg(d); }
    if (n.sign == 0) {
        BigRat r = { bi_zero(), bi_from_i64(1) };
        return r;
    }
    BigInt g = bi_gcd(n, d);
    if (!(g.len == 1 && g.d[0] == 1)) {
        n = bi_div_exact(&n, &g);
        d = bi_div_exact(&d, &g);
    }
    BigRat r = { n, d };
    return r;
}

static BigRat br_from_i64(int64_t n, int64_t d) {
    return br_norm(bi_from_i64(n), bi_from_i64(d));
}

static BigRat br_add(const BigRat *a, const BigRat *b) {
    if (a->num.sign == 0) return *b;
    if (b->num.sign == 0) return *a;
    BigInt g = bi_gcd(a->den, b->den);
    BigInt ad = bi_div_exact(&a->den, &g);
    BigInt bd = bi_div_exact(&b->den, &g);
    BigInt t1 = bi_mul(&a->num, &bd);
    BigInt t2 = bi_mul(&b->num, &ad);
    BigInt num = bi_add(&t1, &t2);
    BigInt den = bi_mul(&ad, &b->den);
    return br_norm(num, den);
}

static BigRat br_mul(const BigRat *a, const BigRat *b) {
    if (a->num.sign == 0 || b->num.sign == 0) return br_from_i64(0, 1);
    BigInt g1 = bi_gcd(a->num, b->den);
    BigInt g2 = bi_gcd(b->num, a->den);
    BigInt n1 = bi_div_exact(&a->num, &g1);
    BigInt d2 = bi_div_exact(&b->den, &g1);
    BigInt n2 = bi_div_exact(&b->num, &g2);
    BigInt d1 = bi_div_exact(&a->den, &g2);
    return br_norm(bi_mul(&n1, &n2), bi_mul(&d1, &d2));
}

static BigRat br_neg(const BigRat *a) {
    BigRat r = { bi_neg(a->num), a->den };
    return r;
}

static BigRat br_abs(const BigRat *a) {
    BigRat r = { bi_abs(a->num), a->den };
    return r;
}

static int br_cmp(const BigRat *a, const BigRat *b) {
    BigInt lhs = bi_mul(&a->num, &b->den);
    BigInt rhs = bi_mul(&b->num, &a->den);
    return bi_cmp(&lhs, &rhs);
}

static Poly poly_zero(void) {
    Poly p;
    p.deg = 0;
    for (int i = 0; i < MAX_DEG; i++) p.c[i] = br_from_i64(0, 1);
    return p;
}

static void poly_trim(Poly *p) {
    while (p->deg > 0 && p->c[p->deg].num.sign == 0) p->deg--;
}

static Poly poly_add(const Poly *a, const Poly *b) {
    Poly r = poly_zero();
    r.deg = (a->deg > b->deg) ? a->deg : b->deg;
    for (int i = 0; i <= r.deg; i++) {
        BigRat av = (i <= a->deg) ? a->c[i] : br_from_i64(0, 1);
        BigRat bv = (i <= b->deg) ? b->c[i] : br_from_i64(0, 1);
        r.c[i] = br_add(&av, &bv);
    }
    poly_trim(&r);
    return r;
}

static Poly poly_scale(const Poly *a, const BigRat *s) {
    Poly r = poly_zero();
    r.deg = a->deg;
    for (int i = 0; i <= a->deg; i++) r.c[i] = br_mul(&a->c[i], s);
    poly_trim(&r);
    return r;
}

static Poly poly_mul(const Poly *a, const Poly *b) {
    Poly r = poly_zero();
    if (a->deg + b->deg >= MAX_DEG) die_msg("Poly degree overflow");
    r.deg = a->deg + b->deg;
    for (int i = 0; i <= a->deg; i++) {
        if (a->c[i].num.sign == 0) continue;
        for (int j = 0; j <= b->deg; j++) {
            if (b->c[j].num.sign == 0) continue;
            BigRat prod = br_mul(&a->c[i], &b->c[j]);
            r.c[i + j] = br_add(&r.c[i + j], &prod);
        }
    }
    poly_trim(&r);
    return r;
}

/* JSON parser helpers */
static const char *skip_ws(const char *p) {
    while (*p && isspace((unsigned char)*p)) p++;
    return p;
}

static int parse_bigint(const char **pp, BigInt *out) {
    const char *p = skip_ws(*pp);
    int neg = 0;
    if (*p == '-') { neg = 1; p++; }
    if (!isdigit((unsigned char)*p)) return 0;
    BigInt acc = bi_zero();
    while (isdigit((unsigned char)*p)) {
        acc = bi_mul_u32_add(&acc, 10u, (uint32_t)(*p - '0'));
        p++;
    }
    if (neg && acc.len > 0) acc.sign = -1;
    *out = acc;
    *pp = p;
    return 1;
}

static int parse_rat_pair(const char **pp, BigRat *out) {
    const char *p = skip_ws(*pp);
    if (*p != '[') return 0;
    p++;
    BigInt n, d;
    if (!parse_bigint(&p, &n)) return 0;
    p = skip_ws(p);
    if (*p != ',') return 0;
    p++;
    if (!parse_bigint(&p, &d)) return 0;
    p = skip_ws(p);
    if (*p != ']') return 0;
    p++;
    if (d.sign <= 0) return 0;
    *out = br_norm(n, d);
    *pp = p;
    return 1;
}

static int parse_rat_list(const char **pp, BigRat *arr, int max_n, int *out_n) {
    const char *p = skip_ws(*pp);
    if (*p != '[') return 0;
    p++;
    int cnt = 0;
    for (;;) {
        p = skip_ws(p);
        if (*p == ']') { p++; break; }
        if (cnt >= max_n || !parse_rat_pair(&p, &arr[cnt])) return 0;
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

static int parse_quad_list(const char **pp, BigRat r_arr[MAX_DEG], BigRat s_arr[MAX_DEG], int *out_n) {
    const char *p = skip_ws(*pp);
    if (*p != '[') return 0;
    p++;
    int cnt = 0;
    for (;;) {
        p = skip_ws(p);
        if (*p == ']') { p++; break; }
        if (*p != '[' || cnt >= MAX_DEG) return 0;
        p++;
        if (!parse_rat_pair(&p, &r_arr[cnt])) return 0;
        p = skip_ws(p);
        if (*p != ',') return 0;
        p++;
        if (!parse_rat_pair(&p, &s_arr[cnt])) return 0;
        p = skip_ws(p);
        if (*p != ']') return 0;
        p++;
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

static const char *find_key_range(const char *p, const char *end, const char *key) {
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
    int depth = 0, in_str = 0;
    for (; *p; p++) {
        if (*p == '"') in_str = !in_str;
        if (in_str) continue;
        if (*p == '{') depth++;
        else if (*p == '}') { depth--; if (depth == 0) return p; }
    }
    return NULL;
}

static int verify_one_cert(const char *obj_start, const char *obj_end, int *dim_out) {
    const char *q;
    BigInt bi_d, bi_deg, bi_ub;
    BigRat f1_json, C;
    static BigRat coeffs[MAX_DEG], rlin[MAX_DEG], llin[MAX_DEG], qr[MAX_DEG], qs[MAX_DEG], R[MAX_DEG];
    int n_coeffs = 0, n_rlin = 0, n_llin = 0, n_quads = 0, n_R = 0;

    if (!(q = find_key_range(obj_start, obj_end, "d")) || !parse_bigint(&q, &bi_d)) return 0;
    if (!(q = find_key_range(obj_start, obj_end, "degree")) || !parse_bigint(&q, &bi_deg)) return 0;
    if (!(q = find_key_range(obj_start, obj_end, "upper_bound")) || !parse_bigint(&q, &bi_ub)) return 0;
    if (!(q = find_key_range(obj_start, obj_end, "f1")) || !parse_rat_pair(&q, &f1_json)) return 0;
    if (!(q = find_key_range(obj_start, obj_end, "coeffs")) || !parse_rat_list(&q, coeffs, MAX_DEG, &n_coeffs)) return 0;
    if (!(q = find_key_range(obj_start, obj_end, "C")) || !parse_rat_pair(&q, &C)) return 0;
    if (!(q = find_key_range(obj_start, obj_end, "right_lin")) || !parse_rat_list(&q, rlin, MAX_DEG, &n_rlin)) return 0;
    if (!(q = find_key_range(obj_start, obj_end, "left_lin")) || !parse_rat_list(&q, llin, MAX_DEG, &n_llin)) return 0;
    if (!(q = find_key_range(obj_start, obj_end, "quads")) || !parse_quad_list(&q, qr, qs, &n_quads)) return 0;
    if (!(q = find_key_range(obj_start, obj_end, "R")) || !parse_rat_list(&q, R, MAX_DEG, &n_R)) return 0;

    if (bi_d.sign <= 0 || bi_d.len != 1 || bi_deg.sign <= 0 || bi_deg.len != 1) return 0;
    if (bi_ub.sign <= 0 || bi_ub.len > 2) return 0;
    int d = (int)bi_d.d[0];
    int deg = (int)bi_deg.d[0];
    int64_t ub = (int64_t)bi_ub.d[0];
    if (bi_ub.len == 2) ub |= ((int64_t)bi_ub.d[1] << 32);
    if (dim_out) *dim_out = d;

    /* 1. Verify c_0 = 1, c_k >= 0, sum c_k == f1_json < ub + 1 */
    BigRat one = br_from_i64(1, 1);
    BigRat zero = br_from_i64(0, 1);
    if (n_coeffs != deg + 1) return 0;
    if (br_cmp(&coeffs[0], &one) != 0) return 0;
    BigRat f1_sum = zero;
    for (int k = 0; k < n_coeffs; k++) {
        if (coeffs[k].num.sign < 0) return 0;
        f1_sum = br_add(&f1_sum, &coeffs[k]);
    }
    if (br_cmp(&f1_sum, &f1_json) != 0) return 0;
    BigRat ub_plus_1 = br_from_i64(ub + 1, 1);
    if (br_cmp(&f1_sum, &ub_plus_1) >= 0) return 0;

    /* 2. Build exact normalized Gegenbauer polynomials G_0..G_deg and verify G_k(1) == 1 */
    static Poly G[MAX_DEG];
    G[0] = poly_zero(); G[0].deg = 0; G[0].c[0] = one;
    if (deg >= 1) {
        G[1] = poly_zero(); G[1].deg = 1; G[1].c[1] = one;
    }
    for (int k = 1; k < deg; k++) {
        BigRat a_fac = br_from_i64(2 * k + d - 2, k + d - 2);
        BigRat b_fac = br_from_i64(-k, k + d - 2);
        Poly tGk = poly_zero();
        tGk.deg = G[k].deg + 1;
        for (int j = 0; j <= G[k].deg; j++) tGk.c[j + 1] = G[k].c[j];
        Poly p1 = poly_scale(&tGk, &a_fac);
        Poly p2 = poly_scale(&G[k - 1], &b_fac);
        G[k + 1] = poly_add(&p1, &p2);
    }
    for (int k = 0; k <= deg; k++) {
        BigRat g1 = zero;
        for (int j = 0; j <= G[k].deg; j++) g1 = br_add(&g1, &G[k].c[j]);
        if (br_cmp(&g1, &one) != 0) return 0;
    }

    /* 3. Build f_d(t) = sum c_k G_k(t) */
    static Poly fd;
    fd = poly_zero();
    for (int k = 0; k <= deg; k++) {
        if (coeffs[k].num.sign == 0) continue;
        Poly term = poly_scale(&G[k], &coeffs[k]);
        fd = poly_add(&fd, &term);
    }

    /* 4. Check C > 0, factor signs, and build F(t) */
    if (C.num.sign <= 0) return 0;
    BigRat half = br_from_i64(1, 2);
    BigRat neg1 = br_from_i64(-1, 1);
    static Poly F;
    F = poly_zero();
    F.deg = 0; F.c[0] = one;

    for (int i = 0; i < n_rlin; i++) {
        if (br_cmp(&rlin[i], &half) < 0) return 0;
        Poly lin = poly_zero();
        lin.deg = 1;
        lin.c[0] = rlin[i];
        lin.c[1] = neg1;
        F = poly_mul(&F, &lin);
    }
    for (int i = 0; i < n_llin; i++) {
        if (br_cmp(&llin[i], &neg1) > 0) return 0;
        Poly lin = poly_zero();
        lin.deg = 1;
        lin.c[0] = br_neg(&llin[i]);
        lin.c[1] = one;
        F = poly_mul(&F, &lin);
    }
    for (int i = 0; i < n_quads; i++) {
        BigRat r2 = br_mul(&qr[i], &qr[i]);
        BigRat s2 = br_mul(&qs[i], &qs[i]);
        BigRat two = br_from_i64(-2, 1);
        Poly qf = poly_zero();
        qf.deg = 2;
        qf.c[0] = br_add(&r2, &s2);
        qf.c[1] = br_mul(&two, &qr[i]);
        qf.c[2] = one;
        F = poly_mul(&F, &qf);
    }

    /* 5. Check residual R(t) diagonal dominance: R[0] >= sum_{k>=1} |R[k]| */
    if (n_R == 0) return 0;
    BigRat tail_abs = zero;
    static Poly Rpoly;
    Rpoly = poly_zero();
    Rpoly.deg = n_R - 1;
    for (int k = 0; k < n_R; k++) {
        Rpoly.c[k] = R[k];
        if (k >= 1) {
            BigRat ak = br_abs(&R[k]);
            tail_abs = br_add(&tail_abs, &ak);
        }
    }
    poly_trim(&Rpoly);
    if (br_cmp(&R[0], &tail_abs) < 0) return 0;

    /* 6. Verify exact polynomial identity: -f_d(t) == C * F(t) + R(t) */
    static Poly CF, rhs, neg_fd;
    CF = poly_scale(&F, &C);
    rhs = poly_add(&CF, &Rpoly);
    neg_fd = poly_scale(&fd, &neg1);
    int maxd = (neg_fd.deg > rhs.deg) ? neg_fd.deg : rhs.deg;
    for (int k = 0; k <= maxd; k++) {
        BigRat lv = (k <= neg_fd.deg) ? neg_fd.c[k] : zero;
        BigRat rv = (k <= rhs.deg) ? rhs.c[k] : zero;
        if (br_cmp(&lv, &rv) != 0) return 0;
    }

    int zero_res = (Rpoly.deg == 0 && Rpoly.c[0].num.sign == 0);
    printf("  [PASS] d=%2d | deg=%2d | tau_d <= %6lld | C>0 | %s | -f_d(t) == C*F(t)+R(t) EXACT\n",
           d, deg, (long long)ub, zero_res ? "R=0         " : "R0>=sum|Rk| ");
    return 1;
}

int main(int argc, char **argv) {
    const char *path = NULL;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--atlas") == 0 && i + 1 < argc) path = argv[++i];
    }
    if (!path) {
        fprintf(stderr, "Usage: %s --atlas <kissing_atlas_d3_24.json>\n", argv[0]);
        return 2;
    }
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

    const char *p = skip_ws(buf);
    if (*p != '[') { free(buf); return 1; }
    p++;
    int count = 0;
    uint32_t seen_mask = 0;
    for (;;) {
        p = skip_ws(p);
        if (*p == ']') break;
        if (*p == ',') { p++; continue; }
        if (*p != '{') { free(buf); return 1; }
        const char *end = find_matching_brace(p);
        if (!end) { free(buf); return 1; }
        int dim = 0;
        if (!verify_one_cert(p, end, &dim)) {
            fprintf(stderr, "FAIL on kissing cert #%d (d=%d)\n", count, dim);
            free(buf);
            return 1;
        }
        if (dim < 3 || dim > 24 || (seen_mask & (1u << dim))) {
            fprintf(stderr, "FAIL duplicate or out-of-range dimension d=%d\n", dim);
            free(buf);
            return 1;
        }
        seen_mask |= (1u << dim);
        count++;
        p = end + 1;
    }
    free(buf);
    uint32_t want_mask = 0;
    for (int d = 3; d <= 24; d++) want_mask |= (1u << d);
    int ok = (count == 22 && seen_mask == want_mask);
    printf("KISSING_C11_512LIMB_VERIFIED: dims=%d/22 | d=3..24_complete=%d | zero_floats=1 | status=%s\n",
           count, ok, ok ? "PASS" : "FAIL");
    return ok ? 0 : 1;
}
