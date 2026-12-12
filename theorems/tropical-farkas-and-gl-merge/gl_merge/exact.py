"""Exact rational witnesses for THEORY.md. No trained weights or floating point."""
from fractions import Fraction as F
from math import isqrt

GRID = tuple(F(i, 10) for i in range(11))
HALF = F(1, 2)
checks = 0


def equal(a, b):
    global checks
    if a != b:
        raise ArithmeticError((a, b))
    checks += 1


def vec(*xs):
    return tuple(map(F, xs))


def matrix(*rows):
    return tuple(vec(*row) for row in rows)


def transpose(m):
    return tuple(zip(*m, strict=True))


def add(a, b):
    if isinstance(a, tuple):
        return tuple(add(x, y) for x, y in zip(a, b, strict=True))
    return a + b


def scale(q, a):
    if isinstance(a, tuple):
        return tuple(scale(q, x) for x in a)
    return q * a


def diff(a, b):
    return add(a, scale(-1, b))


def mix(a, b, t):
    return add(scale(1-t, a), scale(t, b))


def dot(x, y):
    return sum((u*v for u, v in zip(x, y, strict=True)), F(0))


def mul(a, b):
    cols = transpose(b)
    return tuple(tuple(dot(row, col) for col in cols) for row in a)


def product(pair):
    l, r = pair
    return mul(transpose(l), r)


def relu(x):
    return max(F(0), x)


def rescale(unit, s):
    u, w = unit
    return scale(s, u), scale(1/F(s), w)


def radius4(unit):
    u, w = unit
    a, b = dot(u, u), dot(w, w)
    if a and b:
        return b/a
    return 1/(a*a) if a else b*b if b else F(1)


def root4(x):
    q = F(isqrt(isqrt(x.numerator)), isqrt(isqrt(x.denominator)))
    return q if q**4 == x else None


def lift_unit(a, b):
    # The ratio can be rational even when both individual roots are irrational.
    s = root4(radius4(b)/radius4(a))
    if s and rescale(b, s) == a:
        return rescale(b, s)
    return None


def fire(unit, x):
    u, w = unit
    return scale(relu(dot(u, x)), w)


def test_relu(units, copies):
    for unit, d in zip(units[:-1], (2, 1, HALF, F(1, 5), 5, 1, 2), strict=True):
        equal(radius4(unit), F(d)**4)
        u, w = rescale(unit, d)
        if any(u) and any(w):
            equal(dot(u, u), dot(w, w))
    equal(root4(radius4(units[-1])), None)
    probes = (vec(2, -1, 1), vec(-3, 2, 1), vec(0, 0, 1))
    for a, b in zip(units, copies, strict=True):
        for x in probes:
            ha, hb = relu(dot(a[0], x)), relu(dot(b[0], x))
            for t in GRID:
                ut, wt = mix(a, b, t)
                gap = mix(ha, hb, t) - relu(dot(ut, x))
                err = diff(fire((ut, wt), x), mix(fire(a, x), fire(b, x), t))
                equal(err, diff(scale(-t*(1-t)*(hb-ha), diff(b[1], a[1])),
                                scale(gap, wt)))
                if t == HALF:
                    left, right = dot(a[0], x), dot(b[0], x)
                    equal(gap, min(abs(left), abs(right))/2 if left*right < 0 else F(0))
            for s in (F(3, 7), F(19), F(10**36)):
                c = rescale(a, s)
                equal(lift_unit(a, c), a)
                equal(fire(c, x), fire(a, x))
                for t in GRID:
                    equal(fire(mix(a, c, t), x),
                          scale(1+t*(1-t)*(s+1/s-2), fire(a, x)))
    for n in (1, 10, 100):
        a = (vec(1), vec(1))
        s = F(10**n)
        wrong = fire(mix(a, rescale(a, s), HALF), vec(1))[0] - 2
        equal(wrong, -1 + (s+1/s-2)/4)
        equal(wrong > s/4-2, True)


I = matrix((1, 0), (0, 1))
ROT = scale(F(1, 5), matrix((3, -4), (4, 3)))
REF = scale(F(1, 13), matrix((5, 12), (12, -5)))
NEG = scale(-1, I)


def act(pair, g, inv):
    equal(mul(g, inv), I)
    return mul(g, pair[0]), mul(transpose(inv), pair[1])


def stack(pair):
    return tuple(x+y for x, y in zip(*pair, strict=True))


def lift_pair(a, b):
    # Rational zero-cost Procrustes via successive Householder reflections.
    left, right = stack(a), stack(b)
    if mul(transpose(left), left) != mul(transpose(right), right):
        return None
    p = I
    for x, y in zip(transpose(left), transpose(right), strict=True):
        v = diff(mul(p, transpose((y,))), transpose((x,)))
        norm2 = mul(transpose(v), v)[0][0]
        if norm2:
            reflect = diff(I, scale(2/norm2, mul(v, transpose(v))))
            p = mul(reflect, p)
    equal(mul(transpose(p), p), I)
    return act(b, p, transpose(p))


def lift_head(a, b):
    p = tuple(lift_pair(x, y) for x, y in zip(a, b, strict=True))
    return None if None in p else p


def match(a, b, lift):
    # Exact equivalence classes allow a greedy bijection at zero cost.
    unused, result = list(b), []
    for x in a:
        for j, y in enumerate(unused):
            lifted = lift(x, y)
            if lifted is not None:
                equal(lifted, x)
                result.append(lifted)
                unused.pop(j)
                break
        else:
            raise ArithmeticError("no orbit match")
    equal(unused, [])
    return tuple(result)


def test_pair(a, b):
    for t in GRID:
        err = diff(product(mix(a, b, t)), mix(product(a), product(b), t))
        equal(err, scale(-t*(1-t), product(diff(b, a))))
        if t == HALF:
            equal(err, scale(F(-1, 4), product(diff(b, a))))


def test_heads(heads, copies):
    for a, b in zip(heads, copies, strict=True):
        for pair, other in zip(a, b, strict=True):
            test_pair(pair, other)
            for p in (I, ROT, REF, NEG):
                moved = act(pair, p, transpose(p))
                equal(lift_pair(pair, moved), pair)
                equal(product(moved), product(pair))
                test_pair(pair, moved)
                core = mul(transpose(diff(p, I)), diff(p, I))
                equal(diff(product(mix(pair, moved, HALF)), product(pair)),
                      scale(F(-1, 4), mul(transpose(pair[0]), mul(core, pair[1]))))
                equal(product(mix(pair, act(pair, NEG, NEG), HALF)),
                      scale(0, product(pair)))
    # A half turn erases the VO contribution. Vary the network to grow the loss.
    for margin in (1, 10, 10**36):
        vo = I, matrix((-margin-1, 0), (0, 1))
        turned = act(vo, NEG, NEG)
        for t, expected in ((0, -1), (HALF, margin), (1, -1)):
            equal(product(mix(vo, turned, t))[0][0] + margin, expected)
    # Nonuniform rational probabilities test the output identity for arbitrary S.
    sa, sb, st = (matrix((q, 1-q)) for q in (F(1, 3), F(2, 3), F(2, 5)))
    x = matrix((1, 4), (3, -2))
    va, vb = heads[0][1], copies[0][1]
    za, zb = mul(x, product(va)), mul(x, product(vb))
    for t in GRID:
        zt = mul(x, product(mix(va, vb, t)))
        zbar, sbar = mix(za, zb, t), mix(sa, sb, t)
        delta = diff(mul(st, zt), mix(mul(sa, za), mul(sb, zb), t))
        equal(delta, add(add(mul(st, diff(zt, zbar)), mul(diff(st, sbar), zbar)),
                         scale(-t*(1-t), mul(diff(sb, sa), diff(zb, za)))))


def test_gl():
    base = I, REF
    g = matrix((2, 1), (1, 2))
    inv = scale(F(1, 3), matrix((2, -1), (-1, 2)))
    moved = act(base, g, inv)
    test_pair(base, moved)
    equal(product(moved), product(base))
    equal(lift_pair(base, moved), None)
    h, j = (mul(x, transpose(x)) for x in moved)
    z = mul(inv, inv)
    equal(mul(mul(z, h), z), j)
    equal(act(moved, inv, g), base)
    shear = matrix((1, 5), (0, 1))
    other = act(base, shear, matrix((1, -5), (0, 1)))
    equal(lift_pair(base, other), None)
    for t in GRID:
        equal(product(mix(base, other, t)), product(base))
    for s in (F(2), F(1, 7), F(10**36)):
        scaled = act(base, scale(s, I), scale(1/s, I))
        equal(lift_pair(base, scaled), None)
        equal(product(mix(base, scaled, HALF)), scale((2+s+1/s)/4, product(base)))


def uniform_forward(model, query, context):
    # Two identical context tokens give exact softmax probabilities (1/2,1/2).
    units, heads = model
    x = (context, context)
    residual = (query,)
    for qk, vo in heads:
        scores = mul(mul((query,), product(qk)), transpose(x))[0]
        equal(scores[0], scores[1])
        residual = add(residual, mul(matrix((HALF, HALF)), mul(x, product(vo))))
    y = vec(0, 0)
    for unit in units:
        y = add(y, fire(unit, residual[0] + vec(1)))
    return y


def main():
    units = ((vec(1, 2, 2), vec(12, 0)), (vec(0, 3, 4), vec(3, 4)),
             (vec(1, 0, 0), vec(0, F(1, 4))), (vec(-3, -4, 0), vec(0, 0)),
             (vec(0, 0, 0), vec(-3, 4)), (vec(0, 0, 0), vec(0, 0)))
    units += (units[0], (vec(1, 1, 0), vec(3, 1)))
    copies = tuple(rescale(units[i], F(j+1, 9-j))
                   for j, i in enumerate((3, 4, 6, 5, 7, 1, 2, 0)))
    test_relu(units, copies)
    zero = scale(0, I)
    rank1 = matrix((1, -2), (0, 0))
    heads = (((I, ROT), (REF, I)), ((zero, zero), (rank1, scale(-2, rank1))),
             ((REF, rank1), (NEG, ROT)))
    changed = tuple((act(heads[i][0], p, transpose(p)), act(heads[i][1], q, transpose(q)))
                    for i, p, q in ((1, NEG, ROT), (2, REF, NEG), (0, ROT, REF)))
    test_heads(heads, changed)
    test_gl()
    original = units, heads
    aligned = match(units, copies, lift_unit), match(heads, changed, lift_head)
    for query, ctx in ((vec(1, 2), vec(-2, 3)), (vec(-1, 0), vec(3, 2))):
        y = uniform_forward(original, query, ctx)
        equal(uniform_forward((copies, changed), query, ctx), y)
        for t in GRID:
            path = mix(original, aligned, t)
            equal(path, original)
            equal(uniform_forward(path, query, ctx), y)
    print(f"Fraction: {checks} exact equalities passed, 11 path points, zero aligned drift")


if __name__ == "__main__":
    main()
