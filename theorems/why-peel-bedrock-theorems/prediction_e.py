"""Exact checks for depth, gauge paths, and the limits of compressed observations."""

from fractions import Fraction as F
from itertools import permutations
from math import factorial


def check(condition, label):
    if not condition:
        raise ValueError(label)


# Matrices are tuples of rows. Layers and increments are listed input first.
def matrix(n, entry):
    return tuple(tuple(entry(i, j) for j in range(n)) for i in range(n))


def eye(n):
    return matrix(n, lambda i, j: int(i == j))


def unit(n, r, c):
    return matrix(n, lambda i, j: int(i == r and j == c))


def plus(a, b, scale=1):
    return tuple(tuple(x + scale * y for x, y in zip(p, q, strict=True))
                 for p, q in zip(a, b, strict=True))


def scale(a, s):
    return tuple(tuple(s * x for x in row) for row in a)


def mul(a, b):
    columns = tuple(zip(*b, strict=True))
    return tuple(tuple(sum(x * y for x, y in zip(row, col, strict=True))
                       for col in columns) for row in a)


def is_zero(a):
    return all(not any(row) for row in a)


def coefficients(base, delta):
    """Coefficients of (A_L+tE_L)...(A_1+tE_1), also for rectangular factors."""
    poly = [eye(len(base[0][0]))]
    for a, e in zip(base, delta, strict=True):
        out = [mul(a, h) for h in poly]
        out.append(mul(e, poly[-1]))
        for j in range(1, len(poly)):
            out[j] = plus(out[j], mul(e, poly[j - 1]))
        poly = out
    return poly


def evaluate(base, delta, t):
    p = eye(len(base[0][0]))
    for a, e in zip(base, delta, strict=True):
        p = mul(plus(a, e, t), p)
    return p


def reconstruct(poly, t):
    h = poly[-1]
    for c in reversed(poly[:-1]):
        h = plus(c, h, t)
    return h


def sharp_chain(n):
    steps = [unit(n, j, j + 1) for j in reversed(range(n - 1))]
    last = matrix(n, lambda i, j: -int(j == i + 1))
    return steps + [last]


def sample_control(n):
    # A product of affine layers hiding at both anchors and n-2 specified inner knots.
    roots = [F(j, n - 1) for j in range(n)]
    base = [((1,), (0,))]
    delta = [((0,), (1,))]
    for r in roots[1:-1]:
        base.append(((1, 0), (0, -r)))
        delta.append(((0, 0), (0, 1)))
    base.append(((1, -1),))
    delta.append(((0, 1),))
    check(all(evaluate(base, delta, r) == ((1,),) for r in roots), "hidden samples")
    check(evaluate(base, delta, F(1, n)) != ((1,),), "hidden defect")


def depth_tests():
    base = [((1, 0), (0, 1), (1, 1)), ((2, 0, 1),), ((1,), (2,))]
    delta = [((1, -1), (2, 1), (-1, 2)), ((2, 1, 0),), ((2,), (0,))]
    poly = coefficients(base, delta)
    check(poly[0] == ((3, 1), (6, 2)), "rectangular constant")
    check(poly[-1] == ((8, -2), (0, 0)), "rectangular leading")
    for t in (F(-1), F(1, 3), F(1, 2), F(1), F(2)):
        check(reconstruct(poly, t) == evaluate(base, delta, t), "ordered expansion")

    for n in range(2, 7):
        sample_control(n)
        ident = eye(n)
        chain = sharp_chain(n)
        check(chain[0] == unit(n, n - 2, n - 1), "chain order")
        poly = coefficients([ident] * n, chain)
        check(poly[0] == ident and all(map(is_zero, poly[1:])), "chain identity")
        power = ident
        for _ in range(n - 1):
            power = mul(chain[-1], power)
        check(not is_zero(power) and is_zero(mul(power, chain[-1])), "sharp index")
        if n >= 3:
            check(not is_zero(mul(chain[1], chain[0])), "nonzero word")

    # Same depth and Jordan types, reversed first two factors, adjusted endpoint.
    a, b, last = sharp_chain(3)
    j2 = unit(3, 0, 2)
    bad = [b, a, plus(last, j2)]
    ident = eye(3)
    check(evaluate([ident] * 3, bad, 1) == ident, "reversed endpoints")
    check(evaluate([ident] * 3, bad, F(1, 2)) == plus(ident, j2, F(1, 4)),
          "reversed barrier")

    ident = eye(2)
    a, b = unit(2, 0, 1), unit(2, 1, 0)
    path = [a, b, scale(b, -1), scale(a, -1)]
    check(all(map(is_zero, coefficients([ident] * 4, path)[1:])), "nested inverses")
    h2 = evaluate([ident] * 2, path[:2], 1)
    check(h2 == ((1, 1), (1, 2)), "nonunipotent interface")


def inverse2(a):
    ((p, q), (r, s)) = a
    d = p * s - q * r
    if d == 0:
        raise ValueError("singular chart")
    return ((F(s, d), F(-q, d)), (F(-r, d), F(p, d)))


def cayley(d, bend, t, u):
    ident = eye(2)
    c = mul(plus(d, ident, -1), inverse2(plus(d, ident)))
    x = plus(scale(c, t), bend, u * t * (1 - t))
    h = mul(plus(ident, x), inverse2(plus(ident, x, -1)))
    return h, inverse2(h)


def relu(x):
    return tuple(tuple(max(0, v) for v in row) for row in x)


def outputs(h, k, nonlinear):
    samples = ((1, -1), (-1, 1))
    hidden = mul(h, samples)
    return mul(k, relu(hidden) if nonlinear else hidden)


def mse(a, b):
    errors = plus(a, b, -1)
    return sum((F(x) ** 2 for row in errors for x in row), F(0)) / 4


def cosh_bounds(x):
    """Even series for 0 <= x <= 2. Each tail term is <= half its predecessor."""
    check(0 <= x <= 2, "cosh domain")
    lower = sum(x ** (2 * j) / factorial(2 * j) for j in range(8))
    return lower, lower + 2 * x ** 16 / factorial(16)


def log_bounds(x):
    """atanh expansion at z=(x-1)/(x+1), with a geometric tail."""
    check(x >= 1, "log domain")
    z = (x - 1) / (x + 1)
    lower = 2 * sum(z ** k / k for k in range(1, 12, 2))
    return lower, lower + 2 * z ** 13 / (13 * (1 - z ** 2))


def ce_gap(mid, end):
    """Mean binary CE increase for opposite contrasts and common class zero."""
    def contrast(z):
        d = z[0][0] - z[1][0]
        check(d == z[1][1] - z[0][1], "balanced contrasts")
        return F(d, 2)

    a, b = cosh_bounds(contrast(mid))
    c, d = cosh_bounds(contrast(end))
    return log_bounds(a / d)[0], log_bounds(b / c)[1]


def path_tests():
    ident = eye(2)
    d = ((2, 0), (0, F(1, 2)))
    shear = unit(2, 0, 1)
    diag = ((F(1, 4), 0), (0, 0))
    for g in (d, plus(ident, shear), ((2, 1), (1, 1))):
        inv = inverse2(g)
        check(mul(g, inv) == ident, "inverse")
        n = plus(g, ident, -1)
        defect = mul(inv, mul(n, n))
        for t in (F(1, 3), F(1, 2)):
            straight = evaluate([ident, ident], [n, plus(inv, ident, -1)], t)
            check(straight == plus(ident, defect, t * (1 - t)), "bilinear defect")
            check((straight == ident) == (g == plus(ident, shear)), "square zero")

    for bend in (diag, shear):
        for u in (-1, 0, 1):
            for i in range(9):
                t = F(i, 8)
                h, k = cayley(d, bend, t, u)
                check(mul(k, h) == ident, "paired rational inverse")
                check(i != 0 or h == ident, "left anchor")
                check(i != 8 or h == d, "right anchor")
                if bend == diag:
                    check(outputs(h, k, True) == outputs(ident, ident, True), "ReLU orbit")
                if bend == shear and i == 4 and u == 1:
                    check(h[0][1] == F(18, 35), "independent bend")
                    check(outputs(h, k, True) != outputs(ident, ident, True), "ReLU escape")
    for pole in (((-1, 0), (0, 1)), scale(ident, -2)):
        try:
            cayley(pole, diag, F(1, 3), 0)
        except ValueError as exc:
            check(str(exc) == "singular chart", "pole type")
        else:
            raise ValueError("chart pole")

    half = F(1, 2)
    h = plus(ident, plus(d, ident, -1), half)
    k = plus(ident, plus(inverse2(d), ident, -1), half)
    results = []
    for nonlinear, loss in ((False, F(1, 64)), (True, F(1, 128))):
        end = outputs(ident, ident, nonlinear)
        mid = outputs(h, k, nonlinear)
        check(outputs(d, inverse2(d), nonlinear) == end, "same task")
        check(mse(mid, end) == loss, "midpoint mse")
        lo, hi = ce_gap(mid, end)
        tick = lo * 10**6 // 1
        check(0 < tick < hi * 10**6 < tick + 1, "CE enclosure")
        results.append(tick)
    check(results == [98278, 30388], "CE reference")
    return results


def side_tests():
    def moments(xs):
        return tuple(sum(x**p for x in xs) for p in range(1, 5))

    a, b = moments((1, 5, 8, 12)), moments((2, 3, 10, 11))
    check(a[:3] == b[:3] == (26, 234, 2366) and a[3] - b[3] == 720, "PTE")
    table = (2, 9, -1, 6, 5)
    avg = F(sum(table), 5)
    delta = tuple(x - avg for x in table)
    check(all(sum(row) == 0 for row in permutations(delta)), "standard part")
    check(all(sum(col) == 120 * avg for col in zip(*permutations(table))), "S5 mean")

    # The scalar ReLU rule includes a moving-gate term when the sign changes.
    for x, y in ((1, 2), (-1, 2), (3, -2), (-2, -1)):
        t, w0, w1 = F(1, 3), 2, -1
        h0, h1 = max(0, x), max(0, y)
        ht = max(0, (1 - t) * x + t * y)
        wt = (1 - t) * w0 + t * w1
        gap = (1 - t) * h0 + t * h1 - ht
        residual = wt * ht - ((1 - t) * w0 * h0 + t * w1 * h1)
        check(residual == -t * (1 - t) * (w1 - w0) * (h1 - h0) - wt * gap,
              "moving gate")
    for v in (F(0), F(1, 10), F(2), F(11, 4)):
        for a in (F(0), F(1, 4), F(2), v):
            risk = (a * a + v) / (1 + a) ** 2
            check(risk - v / (1 + v) == (a - v) ** 2 / ((1 + v) * (1 + a) ** 2),
                  "ridge optimum")


def run():
    depth_tests()
    gaps = path_tests()
    side_tests()
    print("E depth=2..6 sharp, reversed=E13/4, Cayley=54, PTE delta4=720, S5=120")
    print(f"E midpoint MSE=(1/64,1/128) CE micro-nat floors={tuple(gaps)} -> paired=(0,0)")


MUTATIONS = (
    ("out.append(mul(e, poly[-1]))", "out.append(mul(a, poly[-1]))", "rectangular leading"),
    ("base.append(((1, 0), (0, -r)))", "base.append(((1, 0), (0, r)))", "hidden samples"),
    ("range(1, len(poly))", "range(2, len(poly))", "ordered expansion"),
    ("reversed(range(n - 1))", "range(n - 1)", "chain order"),
    ("-int(j == i + 1)", "int(j == i + 1)", "chain identity"),
    ("plus(last, j2)", "plus(last, j2, -1)", "reversed endpoints"),
    ("p * s - q * r", "p * s + q * r", "inverse"),
    ("mul(inv, mul(n, n))", "mul(inv, n)", "bilinear defect"),
    ("return h, inverse2(h)", "return h, h", "paired rational inverse"),
    ("scale(c, t)", "scale(c, t / 2)", "right anchor"),
    ("u * t * (1 - t)", "u * t * (1 - t) ** 2", "independent bend"),
    ("max(0, v)", "v", "ReLU escape"),
    ("F(x) ** 2", "F(x) ** 4", "midpoint mse"),
    ("return F(d, 2)", "return F(d, 1)", "cosh domain"),
    ("lower = 2 * sum(z", "lower = 1 * sum(z", "CE reference"),
    ("range(1, 5)", "range(2, 6)", "PTE"),
    ("F(sum(table), 5)", "F(sum(table), 4)", "standard part"),
    ("- wt * gap", "+ wt * gap", "moving gate"),
    ("(a * a + v)", "(a * a + v * v)", "ridge optimum"),
)


if __name__ == "__main__":
    run()
