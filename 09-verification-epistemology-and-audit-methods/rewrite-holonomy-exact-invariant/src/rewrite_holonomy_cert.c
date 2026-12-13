/* Exact homogeneous products with reduced rational entries. */
#include <float.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

_Static_assert(FLT_RADIX == 2 && DBL_MANT_DIG == 53 && DBL_MAX_EXP == 1024,
               "binary64 required");
__extension__ typedef __int128 wide;
typedef int64_t Z;
typedef struct { Z p, d; } Q;
typedef struct { Q x[4][4]; } Matrix;

static const Z den = INT64_C(1) << 54;
static int faithful, drifting;

static void check(bool ok, const char *what) {
    if (!ok) {
        fprintf(stderr, "failed: %s\n", what);
        exit(EXIT_FAILURE);
    }
}

static Z narrow(wide x) {
    check(x >= -INT64_MAX && x <= INT64_MAX, "integer range");
    return (Z)x;
}

static wide gcd(wide a, wide b) {
    while (b) {
        wide r = a % b;
        a = b;
        b = r;
    }
    return a;
}

/* Each cross product is bounded by (2^63 - 1)^2. Two fit in signed 128 bits. */
static Q rat(wide p, wide d) {
    check(d > 0, "positive denominator");
    wide g = gcd(p < 0 ? -p : p, d);
    return (Q){narrow(p/g), narrow(d/g)};
}

static Q add(Q a, Q b) {
    return rat((wide)a.p*b.d + (wide)b.p*a.d, (wide)a.d*b.d);
}

static Q mul(Q a, Q b) {
    return rat((wide)a.p*b.p, (wide)a.d*b.d);
}

static Q neg(Q a) { return (Q){-a.p, a.d}; }

static Matrix eye(void) {
    Matrix a;
    for (int i=0; i<4; ++i)
        for (int j=0; j<4; ++j)
            a.x[i][j] = (Q){i == j, 1};
    return a;
}

static Matrix step(int i, int j, Z p, Z d) {
    Matrix a = eye();
    a.x[i][j] = add(a.x[i][j], rat(p,d));
    return a;
}

static Matrix product(Matrix a, Matrix b) {
    Matrix c;
    for (int i=0; i<4; ++i)
        for (int j=0; j<4; ++j) {
            Q x = {0,1};
            for (int k=0; k<4; ++k)
                x = add(x, mul(a.x[i][k], b.x[k][j]));
            c.x[i][j] = x;
        }
    return c;
}

static Matrix difference(Matrix a, Matrix b) {
    for (int i=0; i<4; ++i)
        for (int j=0; j<4; ++j)
            a.x[i][j] = add(a.x[i][j], neg(b.x[i][j]));
    return a;
}

static Matrix path(const Matrix *ts, int len) {
    Matrix a = eye();
    for (int i=0; i<len; ++i)
        a = product(a,ts[i]);
    return a;
}

static Matrix conjugate(Matrix a) {
    Matrix g = product(step(0,0,1,2), step(1,0,1,1));
    Matrix r = product(step(1,0,-1,1), step(0,0,-1,3));
    return product(product(g,a),r);
}

static Q trace(Matrix a, int n) {
    Q t = {0,1};
    for (int i=0; i<n; ++i) t = add(t,a.x[i][i]);
    return t;
}

static Z denominator(Matrix a, int n) {
    Z d = 1;
    for (int i=0; i<n; ++i)
        for (int j=0; j<=n; ++j) {
            Z e = a.x[i][j].d;
            d = narrow((d/gcd(d,e))*e);
        }
    return d;
}

static Z clear(Q a, Z d) { return narrow((wide)a.p*(d/a.d)); }

/* Clear each 2 by 2 minor before reducing its two cancelling products. */
static Q minor2(Matrix a, Z d, int i, int j) {
    wide x = (wide)clear(a.x[0][i],d)*clear(a.x[1][j],d);
    wide y = (wide)clear(a.x[0][j],d)*clear(a.x[1][i],d);
    return rat(x-y,(wide)d*d);
}

static Q det(Matrix a, int n) {
    Z d = denominator(a,n);
    if (n == 2) return minor2(a,d,0,1);
    Q result = {0,1};
    for (int i=0; i<3; ++i) {
        Q minor = minor2(a,d,(i+1)%3,(i+2)%3);
        result = add(result,mul(a.x[2][i],minor));
    }
    return result;
}

static Z energy(Matrix a, int n) {
    Matrix h = difference(a, eye());
    Z d = denominator(h,n), e = 0;
    for (int i=0; i<n; ++i)
        for (int j=0; j<=n; ++j) {
            Z x = clear(h.x[i][j],d);
            e = narrow(e + (wide)x*x);
        }
    return e;
}

static void emit(Matrix a, int n) {
    Z d = denominator(a,n);
    printf("[%" PRId64, d);
    for (int i=0; i<n; ++i)
        for (int j=0; j<=n; ++j)
            printf(",%" PRId64, clear(a.x[i][j],d));
    putchar(']');
}

static void row(const char *kind, int n, int k, const Matrix *ts, int len, bool label) {
    Matrix a = path(ts,len), b = conjugate(a);
    Matrix delta = difference(product(ts[0],ts[1]), product(ts[1],ts[0]));
    Z e = energy(a,n);
    Q t = trace(a,n), d = det(a,n);
    check((e > 0) == label, "cycle label");
    check(!add(t,neg(trace(b,n))).p && !add(d,neg(det(b,n))).p, "gauge invariants");
    if (faithful + drifting) putchar(',');
    if (e) ++drifting;
    else ++faithful;
    printf("{\"kind\":\"%s\",\"n\":%d,\"k\":%d,\"passes\":[",kind,n,k);
    for (int i=0; i<len; ++i) {
        if (i) putchar(',');
        emit(ts[i],n);
    }
    printf("],\"square\":"); emit(delta,n);
    printf(",\"loop\":"); emit(a,n);
    printf(",\"gauge\":"); emit(b,n);
    printf(",\"trace\":[%" PRId64 ",%" PRId64 "],\"det\":[%" PRId64 ",%" PRId64
           "],\"energy\":%" PRId64 ",\"drift\":%s}", t.p,t.d,d.p,d.d,e,e?"true":"false");
}

static void cycle(const char *kind, int n, int k, int i, int j, int x, bool label) {
    Matrix ts[] = {step(0,1,k,1), step(i,j,x,1), step(0,1,-k,1), step(i,j,-x,1)};
    row(kind,n,k,ts,4,label);
}

static void family(int n, int k) {
    cycle("parallel",n,k,0,1,2,false);
    cycle("fixed_shift",n,k,0,n,2,false);
    cycle("boundary",n,k,1,n,2,true);
    cycle("opposite",n,k,1,0,1,true);
    Matrix t = step(0,1,k,1);
    Matrix powers[] = {t,t,t,t};
    row("power",n,k,powers,abs(k)+1,true);
    Matrix fraction[] = {step(1,0,k,5),step(0,n,1,3)};
    row("fraction",n,k,fraction,2,true);
    Matrix singular[] = {step(1,1,-1,1),t,step(1,n,k,1)};
    row("singular",n,k,singular,3,true);
    if (n == 3) cycle("central",n,k,1,2,1,true);
}

static void certificate(void) {
    printf("{\"version\":1,\"rows\":[");
    for (int n=2; n<=3; ++n)
        for (int k=-3; k<=3; ++k)
            if (k) family(n,k);
    Matrix ts[] = {step(0,0,1,den), step(0,1,1,1), step(0,0,-1,den+1), step(0,1,-1,1)};
    row("cancellation",3,1,ts,4,true);
    Q residual = path(ts,4).x[0][1];
    check(residual.p == 1 && residual.d == den, "exact residual");
    volatile double eps = (double)residual.p / (double)residual.d;
    volatile double diag = 1.0 + eps;
    volatile double inv = 1.0 / diag;
    double dx = diag*inv - 1.0, off = diag - diag*inv;
    double composed = dx*dx + off*off, direct = eps*eps;
    check(composed == 0.0 && direct == 0x1p-108, "binary64 control");
    int pairs = faithful*drifting;
    printf("],\"faithful\":%d,\"drifting\":%d,\"wins\":%d,\"pairs\":%d,"
           "\"binary64\":{\"composed_energy\":%.1f,\"direct_energy\":\"%.13a\"}}\n",
           faithful,drifting,pairs,pairs,composed,direct);
    check(!ferror(stdout), "output");
}

static volatile uint64_t state = 1;

static void bench(void) {
    struct timespec start, end;
    const int count = 100000;
    check(timespec_get(&start,TIME_UTC) == TIME_UTC, "start clock");
    for (int i=0; i<count; ++i) {
        uint64_t s = state;
        int x = 1 + (int)(s % 89), y = 1 + (int)((s >> 8) % 97);
        Matrix ts[] = {step(0,1,x,1),step(1,2,y,1),step(0,1,-x,1),step(1,2,-y,1)};
        Z e = energy(path(ts,4),3);
        state = s * UINT64_C(6364136223846793005) + (uint64_t)e + 1;
    }
    check(timespec_get(&end,TIME_UTC) == TIME_UTC, "end clock");
    double elapsed = difftime(end.tv_sec,start.tv_sec) + (end.tv_nsec-start.tv_nsec)*1e-9;
    check(elapsed > 0, "elapsed time");
    printf("%d cycles in %.6f s, %.0f cycles/s, checksum %" PRIu64 "\n",
           count,elapsed,count/elapsed,state);
}

int main(int argc, char **argv) {
    if (argc == 1) certificate();
    else if (argc == 2 && !strcmp(argv[1],"--bench")) bench();
    else return EXIT_FAILURE;
    return EXIT_SUCCESS;
}
