#!/usr/bin/env python3
"""Exact tests for the leading-order threshold. No repository imports."""
import json
import sys
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path

checks = Counter()


def check(ok, label):
    if not ok:
        raise ValueError(label)
    checks[label] += 1


def det(a):
    if not a:
        return 1
    return sum((-1)**j * x * det([r[:j] + r[j+1:] for r in a[1:]])
               for j, x in enumerate(a[0]) if x)


def discriminant(h):
    # Minus Res(y^3 - 2y + h, 3y^2 - 2).
    return -det([[1, 0, -2, h, 0], [0, 1, 0, -2, h],
                 [3, 0, -2, 0, 0], [0, 3, 0, -2, 0], [0, 0, 3, 0, -2]])


def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def sturm(h, linear=-2):
    # Ascending coefficients. Count distinct roots at -infinity, 0 and +infinity.
    seq = [[h, Q(linear), Q(0), Q(1)], [Q(linear), Q(0), Q(3)]]
    while True:
        a, b = seq[-2][:], seq[-1]
        while len(a) >= len(b):
            f = a[-1] / b[-1]
            for i in range(1, len(b) + 1):
                a[-i] -= f * b[-i]
            trim(a)
        if not a:
            break
        seq.append([-x for x in a])

    def variations(side):
        vals = [p[-1] * side**(len(p)-1) if side else p[0] for p in seq]
        signs = [x > 0 for x in vals if x]
        return sum(x != y for x, y in zip(signs, signs[1:]))

    return variations(-1) - variations(0), variations(0) - variations(1)


def spin(t):
    return 2*t / (1 + t*t)


def positive_count(n, m, chi2):
    if n <= 0 or m <= 0 or not 0 < chi2 <= 1:
        raise ValueError("outside domain")
    z = Q(32*n*n, 27*m*m)
    if z > 1:
        return 2
    boundary = 4*z / (1 + z)**2
    return int(chi2 < boundary) + int(chi2 <= boundary)


def pair(t, u, v):
    """Primitive (n,m) with rational root y=u/v, or None."""
    a, b = t.numerator, t.denominator
    A = u * (2*v*v - u*u)
    if v <= 0 or gcd(u, v) != 1 or A <= 0:
        return None
    g = gcd(a*v**3, b*A)
    return a*v**3 // g, b*A // g


def divisors(n):
    return {x for d in range(1, isqrt(n)+1) if n % d == 0 for x in (d, n//d)}


def rational_roots(h):
    # Rational root theorem on the primitive integer cubic.
    return {x for u in divisors(h.numerator) for v in divisors(h.denominator)
            for x in (Q(u, v), Q(-u, v)) if x**3 - 2*x + h == 0}


def thresholds():
    for h in map(Q, (-2, 0, 1, 2)):
        check(discriminant(h) == 32 - 27*h*h, "resultant interpolation")
    census = Counter()
    for t in (Q(1, 3), Q(1, 2), Q(2, 3), Q(1)):
        chi, s = spin(t), (1 - t*t) / (1 + t*t)
        check(chi**2 + s**2 == 1 and chi/(1+s) == t == (1-s)/chi, "horizon")
        check((1-s)/(1+s) == t*t, "Cayley square")
        for n in range(1, 11):
            for m in range(1, 17):
                h = m*t/n
                d = discriminant(h)
                k = positive_count(n, m, chi**2)
                check(sturm(h) == (1, k) and k == 2*int(d > 0), "Sturm counts")
                check(sturm(-h) == (k, 1), "reversed target")
                if m <= n:
                    check(k == 2, "no fold for m <= n")
                roots = rational_roots(h)
                # v^3 must divide the denominator n*b before cancellation.
                generated = set()
                for v in range(1, n*t.denominator + 1):
                    if (n*t.denominator) % (v**3):
                        continue
                    # |y| <= max(2, 1+h) by y^3 = 2y - h.
                    bound = v * (2 + h.numerator // h.denominator)
                    for u in range(-bound, bound+1):
                        if pair(t, u, v) == (n//gcd(n, m), m//gcd(n, m)):
                            generated.add(Q(u, v))
                check(generated == roots and len(roots) <= 1, "divisor oracle")
                for x in roots:
                    u, v = x.numerator, x.denominator
                    D = 8*v*v - 3*u*u
                    check(D < 0 or isqrt(D)**2 != D, "irreducible cofactor")
                    check(-x*(x*x-2) == h and (D > 0) == (k == 2), "division")
                census[f"{k} positive, {len(roots)} rational"] += 1
    # If z^2 + 3u^2 = 8v^2, reduction mod 9 forces 3 | u,v,z.
    for u in range(9):
        for v in range(9):
            for z in range(9):
                if (z*z + 3*u*u - 8*v*v) % 9 == 0:
                    check(u % 3 == v % 3 == z % 3 == 0, "mod 9 descent")
    return dict(census)


def quadratic_tests():
    # Generate y=A+B sqrt(D), 0<y<1. Then t=(2y-y^3)/2 lies in (0,1).
    for D in (2, 3, 5):
        for i in range(1, 5):
            for j in range(1, 4):
                A, B = Q(i, 12), Q(j, 12)
                check(A < 1 and D*B**2 < (1-A)**2, "quadratic domain")
                x, y = A*A + D*B*B, 2*A*B
                L, M = 2*A - x*A - D*y*B, 2*B - x*B - y*A
                T = 2 - D*B*B - M/B
                check(T == 3*A*A and T*(2-T/3-3*D*B*B)**2 == 3*L*L,
                      "quadratic elimination")
    # A spurious sign survives squaring at A=B=1/4, D=2.
    A = B = Q(1, 4)
    L = Q(25, 64)
    check(A*(2-A*A-6*B*B) == L and -A*(2-A*A-6*B*B) != L, "wrong rational part")


def controls():
    # At the fold work over Q in units of c=sqrt(2/3), y=c X.
    c2 = Q(2, 3)
    h2 = Q(16, 9)*c2
    check(27*h2 == 32 and sturm(Q(2), -3) == (1, 1), "scaled fold Sturm")
    # Independent factorisation at the same fold.
    for x in range(-2, 3):
        check(c2*x**3 - 2*x + Q(4, 3) == c2*(x-1)**2*(x+2), "double root")
    z = h2/4
    chi2 = 4*z/(1+z)**2
    check(positive_count(1, 2, chi2) == 1 and chi2 == Q(864, 1225), "critical spin")
    check([positive_count(1, 2, a) for a in (chi2/2, (1+chi2)/2, 1)] == [2, 0, 0],
          "both sides and doubled target")
    ghost = Q(128, 27)
    check(positive_count(2, 1, 4*ghost/(1+ghost)**2) == 2, "reciprocal outside horizon")
    # Polynomial remainder modulo alpha^2 + alpha - 1, recorded constant first.
    for n in range(1, 11):
        for m in range(1, 11):
            check(((n*n*m-1, 2-2*n*n) == (0, 0)) == (n == m == 1), "golden")
    check(pair(Q(1), 1, 1) == (1, 1) and pair(Q(1), 1, 2) == (8, 7), "extremal")
    # Force cancellation of the whole cube in the primitive ratio.
    for v in range(2, 10):
        check(pair(Q(1, v**3), 1, v) == (1, 2*v*v-1), "primitive cancellation")
    check(pair(Q(1), -2, 1) == (1, 4), "negative rational root")
    check(2**2 < 5 < Q(7, 3)**2 and c2 < 1, "golden location")
    # t^2=1/3, s=1/2. Check all three roots a+b*t coefficient by coefficient.
    q = Q(1, 3)
    check(4*q/(1+q)**2 == Q(3, 4) and isqrt(3)**2 != 3, "irrational horizon")
    for a, b in ((1, -1), (-1, -1), (0, 2)):
        check(a*(a*a+3*b*b*q-2) == 0 and b*(3*a*a+b*b*q-2) == -Q(4, 3),
              "quadratic horizon roots")
    # 211 at chi=4/5. P>0 means growth. Zero target gives no growth here.
    for x, grows in ((Q(1, 4), True), (Q(13, 50), False)):
        w = x - x**3/8
        check(0 < w and (w < Q(1, 4)) == grows and spin(Q(1, 2)) == Q(4, 5),
              "211 bracket and zero target")


def char(a):
    n = len(a)
    b = [[int(i == j) for j in range(n)] for i in range(n)]
    coeffs = []
    for k in range(1, n+1):
        b = [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]
        c, rem = divmod(-sum(b[i][i] for i in range(n)), k)
        check(rem == 0, "integral trace coefficient")
        coeffs.append(c)
        for i in range(n):
            b[i][i] += c
    return coeffs


def catalogues():
    # Integer planar positions, radius 5. No self counts.
    result = {}
    for name, r, y in (("star", 4, 0), ("cycle", 3, 20)):
        pts = [(r, 0), (0, r), (-r, 0), (0, -r), (0, y)]
        a = [[int(0 < (x-u)**2+(z-v)**2 <= 25) for u, v in pts] for x, z in pts]
        d = list(map(sum, a))
        check(char(a) == [0, -4, 0, 0, 0], "cospectral neighbours")
        diag = [[v*int(i == j) for j in range(5)] for i, v in enumerate(d)]
        c1, c2 = char(diag)[:2]
        ordered = sum(2*sum(row[i]*row[j] for i, j in combinations(range(5), 2))
                      for row in a)
        check(ordered == c1*c1 - 2*c2 + c1, "factorial count")
        result[name] = [-c1, ordered-c1]
    check(result == {"star": [8, 20], "cycle": [8, 16]}, "third moment separation")
    return result


def run():
    quadratic_tests()
    census = thresholds()
    controls()
    counts = catalogues()
    return {"checks": sum(checks.values()), "by_test": dict(checks),
            "grid": census, "count_sums_q2_q3": counts, "critical_chi_squared_1_2": "864/1225",
            "extremal_examples": [[1, 1], [8, 7], [1, 4]]}


if __name__ == "__main__":
    output = (json.dumps(run(), sort_keys=True, indent=2) + "\n").encode("ascii")
    if sys.argv[1:] == []:
        if Path(__file__).with_name("CERT.json").read_bytes() != output:
            raise ValueError("certificate mismatch")
    elif sys.argv[1:] != ["--emit"]:
        raise ValueError("usage: verify.py [--emit]")
    sys.stdout.buffer.write(output)
