"""Prediction 2a. Divided differences, exact energy losses and power gaps."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb, prod


def check(condition, label):
    if not condition:
        raise ValueError(label)


def dot(xs, ys):
    return sum(x*y for x, y in zip(xs, ys, strict=True))


def weights(xs):
    return [Q(1, prod(x-y for j, y in enumerate(xs) if j != i))
            for i, x in enumerate(xs)]


def dd_power(xs, p):
    """Confluent power divided difference at sorted nodes by Newton recursion."""
    col = [x**p for x in xs]
    for r in range(1, len(xs)):
        col = [(comb(p, r)*x**(p-r) if r <= p else 0) if x == y
               else Q(col[i+1]-col[i], y-x)
               for i, (x, y) in enumerate(zip(xs, xs[r:]))]
    return col[0]


def homogeneous(xs, degree):
    if degree < 0:
        return 0
    coeff = [1] + [0]*degree
    for x in xs:
        for j in range(1, degree+1):
            coeff[j] += x*coeff[j-1]
    return coeff[-1]


def quotient(p, x, m):
    return sum((j+1)*x**(p-2-j)*m**j for j in range(p-1))


def gap(p, x, m):
    return x**p - m**p - p*m**(p-1)*(x-m)


def mixed_quotient(p, q, x, m):
    return sum((p-1-j - Q(p, q)*max(0, q-1-j))*x**j*m**(p-2-j)
               for j in range(p-1))


def root_count(p, q, a, b, c):
    """Distinct positive roots of a*x**p+c = b*x**q."""
    check(p > q >= 1 and min(a, b, c) > 0, "power domain")
    left = (p*c)**(p-q)*(p*a)**q
    right = ((p-q)*b)**(p-q)*(q*b)**q
    return 2 if left < right else int(left == right)


def tighten(f, lo, hi, eps):
    """Enclose a sign change (negative at lo, positive at hi)."""
    check(f(lo) < 0 < f(hi), "bracket")
    while hi-lo > eps or lo == 0:
        mid = (lo+hi)*Q(1, 2)
        y = f(mid)
        if y == 0:
            return mid, mid
        if y > 0:
            hi = mid
        else:
            lo = mid
    return lo, hi


def isolate(p, q, a, b, c, eps):
    count = root_count(p, q, a, b, c)
    check(eps > 0, "resolution")
    if not count:
        return []
    f = lambda x: a*x**p + c - b*x**q
    derivative = lambda x: p*a*x**(p-q) - q*b
    right = 1 + Q(b, a)
    if count == 1:
        return [tighten(derivative, Q(0), right, eps)]
    lo, hi = Q(0), right
    while True:
        mid = (lo+hi)*Q(1, 2)
        if f(mid) < 0:
            break
        if derivative(mid) > 0:
            hi = mid
        else:
            lo = mid
    left = tighten(lambda x: -f(x), Q(0), mid, eps)
    upper = tighten(f, mid, right, eps)
    # A shared negative endpoint can be removed by exact local contraction.
    if left[1] == upper[0]:
        step = min(mid-left[0], upper[1]-mid)*Q(1, 2)
        while f(mid-step) >= 0 or f(mid+step) >= 0:
            step *= Q(1, 2)
        left, upper = (left[0], mid-step), (mid+step, upper[1])
    return [left, upper]


def projection(xs, ys):
    """Fit secants of polynomials of degree <= k-2 in the length-weighted norm."""
    w = weights(xs)
    gamma = [-sum(w[:i]) for i in range(1, len(xs))]
    widths = [v-u for u, v in zip(xs, xs[1:])]
    sec = [Q(v-u, a) for u, v, a in zip(ys, ys[1:], widths)]
    norm = dot(widths, [g*g for g in gamma])
    coeff = dot(w, ys)
    fitted = [s - coeff*g/norm for s, g in zip(sec, gamma, strict=True)]
    return coeff, coeff**2/norm, fitted


def projection_tests():
    for k in range(3, 10):
        xs = [Q(j*j+3*j, 5) for j in range(k)]
        w = weights(xs)
        for p in range(0, k+3):
            check(dot(w, [x**p for x in xs]) == homogeneous(xs, p+1-k), "barycentric")
        a = [y-x for x, y in zip(xs, xs[1:])]
        for ys in ([Q((-2)**j, j+1) for j in range(k)], [x**(k-2) for x in xs]):
            coeff, energy, fit = projection(xs, ys)
            vals = [ys[0]]
            for h, f in zip(a, fit, strict=True):
                vals.append(vals[-1] + h*f)
            check(dot(w, vals) == 0, "polynomial fit")
            diff = [Q(y-x, h)-f for x, y, h, f in zip(ys, ys[1:], a, fit)]
            check(sum(h*d*d for h, d in zip(a, diff, strict=True)) == energy,
                  "energy")
            for p in range(1, k-1):
                check(dot(diff, [y**p-x**p for x, y in zip(xs, xs[1:])]) == 0,
                      "normal equations")
            tab = [[4*(x-z)*(y-v) for z, v in zip(xs, ys)] for x, y in zip(xs, ys)]
            dw = [dot(row, w) for row in tab]
            check(dot(w, dw) == 0 and dw[0]-dw[-1] == 4*(xs[-1]-xs[0])*coeff,
                  "balanced probe")

    for ys in ([16, 25, 64], [0, 1, 1], [3, 17, 55]):
        xs = [1, 8, 27]
        a, b = 7, 19
        u, v = Q(ys[1]-ys[0], a), Q(ys[2]-ys[1], b)
        center = Q(ys[2]-ys[0], a+b)
        coeff, energy, fit = projection(xs, ys)
        l = dot([b, -a-b, a], ys)
        x, y, z = xs
        cad = (y*y-x*x)*(z-x) - (z*z-x*x)*(y-x)
        check(cad == -a*b*(a+b) and -cad*coeff == l == a*b*(v-u), "CAD")
        check(fit == [center]*2 and energy == Q(l*l, a*b*(a+b)) ==
              a*gap(2, u, center)+b*gap(2, v, center), "quadratic gap")
        if ys[0] == 16:
            check((l, energy, 4*(a+b)*l) == (102, Q(5202, 1729), 10608), "shell")


def power_tests():
    cases = 0
    for k in range(1, 7):
        for xs in combinations_with_replacement((-1, 0, 2), k):
            for p in range(11):
                check(dd_power(xs, p) == homogeneous(xs, p-k+1), "confluent power")
                cases += 1
    pts = ((Q(1, 3), Q(2, 5)), (Q(5, 2), Q(5, 2)), (4, 1), (2, 3))
    for p in range(2, 13):
        for x, m in pts:
            z = quotient(p, x, m)
            check(z == dd_power(sorted((m, m, x)), p) and z > 0, "Taylor quotient")
            check(gap(p, x, m) == (x-m)**2*z, "power gap")
        for q in range(1, p):
            r, m, s = Q(2, 3), Q(5, 4), Q(7, 3)
            a, b = m**p-r**p, s**p-m**p
            l = dot([b, -a-b, a], [r**q, m**q, s**q])
            factor = Q(p, q)*m**(p-q)
            rhs = 0
            for x, w in ((r, b), (s, a)):
                z = mixed_quotient(p, q, x, m)
                check((x-m)**2*z == gap(p, x, m) - factor*gap(q, x, m) > 0,
                      "mixed gap")
                rhs += w*(x-m)**2*z
            check(rhs == -factor*l > 0, "power shell")
    div = sum(Q(x**3-m**3, 3) - m*m*(x-m) for x, m in pts)
    check(3*div == sum((x-m)**2*(x+2*m) for x, m in pts), "cubic")
    return cases


def root_tests():
    eps = Q(1, 2**12)
    count = 0
    for p in range(2, 10):
        for q in range(1, p):
            m = Q(3, 2)
            a, b, cap = q, p*m**(p-q), (p-q)*m**p
            for c, expected in ((cap*Q(2, 3), 2), (cap, 1), (cap+1, 0)):
                check(root_count(p, q, a, b, c) == expected, "root threshold")
                spans = isolate(p, q, a, b, c, eps)
                check(len(spans) == expected, "isolation count")
                f = lambda x: a*x**p+c-b*x**q
                for i, (lo, hi) in enumerate(spans):
                    check(0 < lo <= hi and hi-lo <= eps, "isolation width")
                    if expected == 1:
                        check(lo <= m <= hi, "tangency")
                    else:
                        check(f(lo)*f(hi) <= 0 and (hi < m if i == 0 else lo > m),
                              "two branches")
                count += 1
    # Rational exact roots, irrational critical point and nearly touching roots.
    for p, q, a, b, c in [(2, 1, 1, 3, 2), (5, 2, 1, 5, 1),
                          (3, 1, 1, 3, 2-Q(1, 10**16))]:
        (l, r), (s, t) = isolate(p, q, a, b, c, eps)
        f = lambda x: a*x**p+c-b*x**q
        check(l <= r < s <= t and f(l) >= 0 >= f(r) and f(s) <= 0 <= f(t),
              "disjoint brackets")
    return count + 3


def run():
    cases = power_tests()
    projection_tests()
    roots = root_tests()
    print(f"C power DD={cases} fits k=3..9 mixed gaps=66 root problems={roots} shell L=102")


MUTATIONS = (
    ("comb(p, r)*x", "comb(p, r+1)*x", "confluent power"),
    ("y-x)\n               for i", "x-y)\n               for i", "confluent power"),
    ("coeff[j] += x", "coeff[j] -= x", "confluent power"),
    ("(j+1)*x**(p-2-j)", "(j+2)*x**(p-2-j)", "Taylor quotient"),
    ("p*m**(p-1)*(x-m)", "p*m**(p-1)*(m-x)", "power gap"),
    ("max(0, q-1-j)", "max(0, q-j)", "mixed gap"),
    ("if j != i", "if j < i", "barycentric"),
    ("-sum(w[:i])", "sum(w[:i])", "polynomial fit"),
    ("coeff**2/norm", "coeff**2*norm", "energy"),
    ("(p*c)**(p-q)", "(p*c)**q", "root threshold"),
    ("left < right", "left <= right", "root threshold"),
    ("if left[1] == upper[0]", "if left[1] > upper[0]", "disjoint brackets"),
    ("(z*z-x*x)*(y-x)", "(z*z-x*x)*(x-y)", "CAD"),
    ("4*(x-z)*(y-v)", "2*(x-z)*(y-v)", "balanced probe"),
)

if __name__ == "__main__":
    run()
