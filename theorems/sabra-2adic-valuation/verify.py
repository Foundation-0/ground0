"""Exact rational checks for two Sabra flux modes and their finite power sums."""

import json
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial


checks = Counter()
INF = None  # The valuation of zero.


def check(group, condition, detail):
    if not condition:
        raise ValueError(f"{group}: {detail}")
    checks[group] += 1


def valuation(x, prime=2):
    if x == 0:
        return INF
    z = Q(x)
    num, den = z.numerator, z.denominator
    order = 0
    while num % prime == 0:
        num //= prime
        order += 1
    while den % prime == 0:
        den //= prime
        order -= 1
    return order


def shift(order, amount):
    return INF if order is INF else order+amount


def sigma(n, eps, delta, k0=1, spacing=2, c=Q(-1, 2)):
    return (eps-delta*c**n)/(2*(1-c)*k0*spacing**n)


def predict(n, eps, delta, k0=1, spacing=2, c=Q(-1, 2), prime=2):
    """Normalise both numerator terms before comparison at an arbitrary prime."""
    offset = -valuation(2*(1-c)*k0, prime)-n*valuation(spacing, prime)
    if not eps:
        return shift(valuation(delta, prime), n*valuation(c, prime)+offset)
    if not delta:
        return valuation(eps, prime)+offset
    left = valuation(eps, prime)
    right = valuation(delta, prime)+n*valuation(c, prime)
    if left != right:
        return min(left, right)+offset
    unit = eps/(delta*c**n)
    return shift(valuation(unit-1, prime), left+offset)


def flux_checks():
    spacings = [Q(2), Q(3), Q(3, 2), Q(4), Q(5, 3)]
    values = [Q(0), Q(1), Q(-3, 4), Q(5, 8), Q(2), Q(-1, 3)]
    for spacing, k0, eps, delta, n in product(spacings, [Q(1), Q(6, 5)], values, values, range(13)):
        row = n, eps, delta, k0, spacing
        c = Q(-1, 2)
        v = sigma(*row)
        X = k0*spacing**n*v
        Y = k0*spacing**(n+1)*sigma(n+1, eps, delta, k0, spacing)
        check("flux", 2*(Y-c*X) == eps and 2*(Y-X)/c**n == delta, row)
        for p in (2, 3, 5):
            check("valuation", valuation(v, p) == predict(*row, prime=p), (p, row))
    return {"spacings": list(map(str, spacings)), "amplitudes": list(map(str, values)),
            "k0": ["1", "6/5"], "n_inclusive": [0, 12], "primes": [2, 3, 5]}


def resonances():
    indices = (0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 81, 256)
    jumps = (1, 2, 3, 7, 16, 31, 64, 129, INF)
    for star, jump, odd in product(indices, jumps, [Q(1), Q(-3, 5)]):
        s = (-1)**star
        R = s if jump is INF else s + 2**jump*odd
        delta, k0 = Q(-5, 8), Q(6, 7)
        eps = delta*R/2**star
        check("resonance", -valuation(eps/delta) == star, "location")
        for n in range(max(0, star-1), star+2):
            base = min(valuation(eps)+n, valuation(delta))-2*n-valuation(k0)
            expected = shift(jump, base) if n == star else base
            check("resonance", valuation(sigma(n, eps, delta, k0)) == expected,
                  (star, jump, n, odd))
    return {"indices": indices, "jumps": jumps}


def digit_sum(n):
    return bin(n).count("1")


def carries(m, j):
    return digit_sum(j)+digit_sum(m-j)-digit_sum(m)


def legendre():
    for m in range(130):
        check("legendre", valuation(factorial(m)) == m-digit_sum(m), m)
        for j in range(m+1):
            check("kummer", valuation(comb(m, j)) == carries(m, j), (m, j))


def geometric(ratio, N):
    return Q(1-ratio**(N+1), 1-ratio)


def polynomial(N, m, R):
    """Integer numerator after removal of the odd denominator of R."""
    u, v = R.as_integer_ratio()
    s = (-1)**N
    buckets = Counter()
    for j in range(m+1):
        if not u and j != m:
            continue
        alpha = valuation(u) if u else 0
        beta = valuation(v)
        e = carries(m, j)
        coeff = comb(m, j) >> e
        g = geometric((-1)**j*2**(m+j), N)
        check("geometric", g.denominator == 1 and g.numerator % 2, (m, j, N))
        term = coeff*(u >> alpha)**(m-j)*(-s*(v >> beta))**j*g.numerator
        order = e + (m-j)*alpha + j*beta
        buckets[order] += term
    return buckets, v


def first_bit(buckets):
    """Propagate signed integers up the columns until the first nonzero digit."""
    lo, hi = min(buckets), max(buckets)
    carry = 0
    for i in range(lo, hi+1):
        carry += buckets[i]
        if carry % 2:
            return i
        carry //= 2
    return shift(valuation(carry), hi+1)


def moment_checks():
    orders = (1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33)
    endpoints = (0, 1, 2, 3, 7, 8, 9, 16)
    for N, m in product(endpoints, orders):
        s = (-1)**N
        A, B = 2**(N+1)-1, geometric(-4, N)
        for R in map(Q, [0, 2, Q(-1, 6), Q(4, 3), s, s+2, s-4, Q(1, 3), s*B/A]):
            delta, k0 = Q(-3, 8), Q(2, 5)
            eps = R*delta/2**N
            scale = delta/(3*k0*4**N)
            direct = sum(sigma(n, eps, delta, k0)**m for n in range(N+1))
            buckets, v = polynomial(N, m, R)
            integer = sum(c << i for i, c in buckets.items())
            test = N, m, R
            check("moment", direct == (scale/v)**m*integer, test)
            check("carry", valuation(direct) ==
                  shift(first_bit(buckets), m*valuation(scale/v)), test)
            if m == 1:
                check("prefix", direct == scale*(A*R-s*B), test)
            if R == 0 or valuation(R) != 0:
                offset = min(0, valuation(R)) if R else 0
                check("dominance", valuation(direct) == m*(valuation(scale)+offset), test)
            elif N:
                t = (R-s)/2
                if not t or valuation(t) > 0:
                    extra = 0
                elif m % 2 == 0:
                    extra = 1
                else:
                    extra = None
                if extra is not None:
                    check("tie", valuation(direct) == m*(valuation(scale)+1)+extra, test)
    for N, m in product(endpoints, orders):
        direct = sum(sigma(n, Q(5, 3), Q(0))**m for n in range(N+1))
        check("one_mode", valuation(direct) == -m*N, (N, m))
    return {"orders": orders, "endpoints": endpoints}


def reduced(N, m, t):
    s = (-1)**N
    return t**m + sum(2**((i-1)*m)*(s+2*t-s*(-2)**i)**m for i in range(1, N+1))


def lift_checks():
    examples = {}
    for N, m in product((1, 2, 3, 8, 9), (1, 3, 5, 7, 9, 17)):
        t = 1
        for h in range(1, 25):
            candidates = (t, t+2**h)
            vals = [reduced(N, m, x) for x in candidates]
            check("lifting", (vals[1]-vals[0]) % 2**(h+1) == 2**h, (N, m, h))
            hits = [x for x, y in zip(candidates, vals) if y % 2**(h+1) == 0]
            check("lifting", len(hits) == 1, "unique child")
            miss = sum(candidates)-hits[0]
            eps = Q((-1)**N+2*miss, 2**N)
            direct = sum(sigma(n, eps, Q(1))**m for n in range(N+1))
            check("lifting", valuation(direct) == m*(1-2*N)+h, "exact missed bit")
            t = hits[0]
        if N == 3:
            examples[str(m)] = t
    return examples


def mode_recovery():
    for c, spacing, delta, n in product((Q(-1, 2), Q(-1, 3)), (2, 3),
                                        (Q(0), Q(-2, 3)), (0, 1, 2, 7, 32)):
        eps, k0 = Q(5, 8), Q(3, 7)
        X, Y, Z, W = (k0*spacing**j*sigma(j, eps, delta, k0, spacing, c)
                      for j in range(n, n+4))
        if delta == 0:
            check("recovery", X == Y == Z == W, "constant mode")
            continue
        root = (Z-Y)/(Y-X)
        energy, helicity = 2*(Y-root*X), 2*(Y-X)/root**n
        check("recovery", (root, energy, helicity) == (c, eps, delta), "inputs")
        check("recovery", W == Z+root*(Z-Y), "held-out shell")


def neighbours():
    for n in range(1, 258):
        for spacing in (Q(2), Q(3), Q(3, 2)):
            v = sigma(n, Q(1), Q(1), spacing=spacing)
            check("fixed", valuation(v) == -(1+valuation(spacing))*n, (n, spacing))
            check("fixed", valuation(v, 3) == valuation(n, 3)-n*valuation(spacing, 3),
                  (n, spacing))
        for p in (2, 3, 5, 7):
            c = Q(-1, p)
            v = sigma(n, Q(1), Q(1), spacing=p, c=c)
            X = p**n*v
            Y = p**(n+1)*sigma(n+1, Q(1), Q(1), spacing=p, c=c)
            check("retuned_flux", 2*(Y-c*X) == 1 and 2*(Y-X) == c**n, (p, n))
            check("retuned", valuation(v, p) == 1-valuation(2, p)-2*n, (p, n))
            if p == 3:
                check("retuned", valuation(v) == valuation(n)-1, n)
        # Either mode can be removed by a first-order filter.
        X = 2**n*sigma(n, Q(1), Q(1))
        Y = 2**(n+1)*sigma(n+1, Q(1), Q(1))
        check("filter", Y-X == Q(-1, 2)**n/2 and Y+X/2 == Q(1, 2), n)
    buckets, _ = polynomial(1, 2, Q(1))
    check("control", valuation(buckets[0]) == 1 and first_bit(buckets) == 3,
          "lowest column alone loses two bits")
    check("control", sigma(0, Q(1), Q(1)) == 0 and valuation(sigma(1, Q(1), Q(8))) == -1,
          "zero shell and early slope")
    for c in (Q(-1, 2), Q(-1, 3), Q(-1, 5)):
        check("control", sigma(1, Q(1), Q(1), spacing=3, c=c) == Q(1, 6),
              "first shell is blind to c")
    check("control", (predict(2, Q(1), Q(1), spacing=3, prime=3),
                      predict(2, Q(1), Q(1), spacing=3, c=Q(-1, 3), prime=3)) ==
          (-2, -3), "second shell separates coefficients")


def main():
    grid = flux_checks()
    jumps = resonances()
    legendre()
    powers = moment_checks()
    roots = lift_checks()
    mode_recovery()
    neighbours()
    print(json.dumps({"checks": checks, "total": sum(checks.values()), "grid": grid,
                      "resonance": jumps, "moments": powers, "zero_order": INF,
                      "roots_mod_2^25_at_N=3": roots, "lowest_only_vs_full": [1, 3]},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
