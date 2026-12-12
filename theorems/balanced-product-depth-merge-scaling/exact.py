"""Fraction witnesses for THEORY.md. No imported model or numerical library."""
from fractions import Fraction as F


def check(ok, name):
    if not ok:
        raise ValueError(name)


def mat(n, f):
    return tuple(tuple(f(i, j) for j in range(n)) for i in range(n))


def eye(n):
    return mat(n, lambda i, j: int(i == j))


def unit(n, r, c):
    return mat(n, lambda i, j: int(i == r and j == c))


def scale(a, s):
    return tuple(tuple(s * x for x in row) for row in a)


def add(a, b, s=1):
    return tuple(tuple(x + s * y for x, y in zip(p, q, strict=True))
                 for p, q in zip(a, b, strict=True))


def mul(a, b):
    cols = tuple(zip(*b, strict=True))
    return tuple(tuple(sum(x * y for x, y in zip(row, col, strict=True))
                       for col in cols) for row in a)


def inverse2(a):
    (p, q), (r, s) = a
    return scale(((s, -q), (-r, p)), F(1, p*s - q*r))


GRID = tuple(F(i, 10) for i in range(11))
HALF = F(1, 2)


def pair(d, t):
    i = eye(2)
    c = mul(add(d, i, -1), inverse2(add(d, i)))
    p, q = add(i, c, t), add(i, c, -t)
    return mul(p, inverse2(q)), mul(q, inverse2(p))


def gauge():
    i = eye(2)
    shear = add(i, unit(2, 0, 1))
    diagonal = ((2, 0), (0, HALF))
    for d in (diagonal, shear, ((2, 1), (1, 1)), ((0, -1), (1, 0))):
        n = add(d, i, -1)
        m = add(inverse2(d), i, -1)
        defect = mul(inverse2(d), mul(n, n))
        for t in GRID:
            h, k = pair(d, t)
            check(mul(k, h) == i, "paired inverse")
            check(t != 0 or h == i, "left anchor")
            check(t != 1 or h == d, "right anchor")
            straight = mul(add(i, m, t), add(i, n, t))
            check(straight == add(i, defect, t*(1-t)), "bilinear defect")
            if 0 < t < 1:
                check((straight == i) == (d == shear), "square-zero criterion")

    for d, t in ((scale(i, -1), HALF), (scale(i, -2), F(1, 3)),
                 (scale(i, F(-1, 2)), F(1, 3))):
        try:
            pair(d, t)
        except ZeroDivisionError:
            continue
        raise ValueError("accepted singular chart")

    def relu(a):
        return tuple((max(0, x),) for (x,) in a)

    x = ((-1,), (1,))
    for t in GRID:
        h, k = pair(diagonal, t)
        check(mul(k, relu(mul(h, x))) == relu(x), "ReLU diagonal")
    h, k = pair(shear, HALF)
    check(mul(k, relu(mul(h, x))) != relu(x), "ReLU shear")
    for t in GRID:
        gap = t - max(0, 2*t-1)
        check(gap == min(t, 1-t), "gate crossing")

    straight = (1+HALF)*(1-HALF/2)
    h, k = pair(diagonal, HALF)
    paired = h[0][0]*k[0][0]
    # CE strictly increases with the wrong-minus-right margin.
    check((paired-F(17, 16), straight-F(17, 16)) == (F(-1, 16), F(1, 16)),
          "strict CE and accuracy order, reversed by flipping the label")


def at(steps, t):
    product = i = eye(len(steps[0]))
    for n in steps:
        product = mul(add(i, n, t), product)
    return product


def sharp():
    for depth in (2, 3, 4):
        i = eye(depth)
        zero = scale(i, 0)
        chain = [unit(depth, j, j+1) for j in reversed(range(depth-1))]
        last = mat(depth, lambda r, c: -int(c == r+1))
        power = i
        for _ in chain:
            power = mul(last, power)
        check(power != zero and mul(last, power) == zero, "sharp nilpotence")
        check(all(at(chain+[last], t) == i for t in GRID), "ordered cancellation")
        # Two nonnilpotent scalar increments, followed by identity layers.
        c = F(1, 7)
        scalar = [((c,),), ((-c/(1+c),),)] + [((0,),)]*(depth-2)
        for t in GRID:
            check(at(scalar, t) == ((1+t*(1-t)*c*c/(1+c),),), "bounded drift")
        if depth == 3:
            j2 = mul(last, last)
            bad = list(reversed(chain)) + [add(last, j2)]
            check(all(at(bad, t) == add(i, j2, t*(1-t)) for t in GRID),
                  "reversed chain")


def chart3(d, t):
    """Finite Cayley expansion for a unipotent 3 by 3 interface."""
    i = eye(3)
    n = add(d, i, -1)
    n2 = mul(n, n)
    check(mul(n, n2) == scale(i, 0), "unipotent interface")
    c = add(scale(n, HALF), n2, F(-1, 4))
    check(mul(c, add(d, i)) == n, "Cayley generator")
    h = add(add(i, n, t), n2, t*(t-1)/2)
    k = add(add(i, n, -t), n2, t*(t+1)/2)
    check(mul(h, add(i, c, -t)) == add(i, c, t) and mul(h, k) == i, "chart")
    return h, k


def commutator():
    i = eye(3)
    x, y, z = unit(3, 0, 1), unit(3, 1, 2), unit(3, 0, 2)
    check(mul(x, y) == z and mul(y, x) == scale(i, 0), "matrix units")
    a = F(1, 32)
    for m in (1, 2, 4):
        increments = (scale(x, a), scale(y, a), scale(x, -a),
                      add(scale(y, -a), z, m*a*a))
        check(all(mul(n, n) == scale(i, 0) for n in increments), "square-zero")
        steps = [n for n in increments for _ in range(m)]
        for t in GRID:
            check(at(steps, t) == add(i, z, m*m*a*a*t*(1-t)), "quadratic drift")
            d = previous_inverse = product = i
            for n in steps:
                d = mul(add(i, n), d)
                h, k = chart3(d, t)
                layer = mul(h, previous_inverse)
                check(t != 0 or layer == i, "deep left anchor")
                check(t != 1 or layer == add(i, n), "deep right anchor")
                product = mul(layer, product)
                previous_inverse = k
            check(product == i and d == i, "paired telescoping")


def rank_and_loss():
    # Two orthogonal rank-two projectors. All four singular values are visible.
    a = mat(4, lambda i, j: int(i == j and i < 2))
    b = mat(4, lambda i, j: int(i == j and i >= 2))
    for t in GRID[1:-1]:
        target = add(scale(a, 1-t), b, t)
        inv = add(scale(a, 1/(1-t)), b, 1/t)
        check(mul(target, inv) == eye(4), "interior rank four")
    factor = add(scale(a, F(4, 5)), b, F(3, 5))
    target = add(scale(a, F(16, 25)), b, F(9, 25))
    check(mul(factor, factor) == target, "balanced rational SVD")
    tail = add(target, scale(a, F(16, 25)), -1)
    check(sum(x*x for row in tail for x in row) == 2*F(9, 25)**2, "discarded tail")

    # Both score and value products use the same two scalar factors.
    chord = lambda t: (1-t)*1 + t*2*F(-1, 2)
    linear = lambda t: (1+t)*(1-F(3, 2)*t)
    check((chord(0), chord(1)) == (linear(0), linear(1)) == (1, -1), "head endpoints")
    check(chord(HALF) == 0 < linear(HALF) == F(3, 8) < 1, "strict softmax order")


def run():
    gauge()
    sharp()
    commutator()
    rank_and_loss()
    return ("Passed rational checks for sharp L=2,3,4, square-zero drift L=4,8,16, "
            "Cayley, ReLU, rank 2->4, CE reversals")


if __name__ == "__main__":
    print(run())
