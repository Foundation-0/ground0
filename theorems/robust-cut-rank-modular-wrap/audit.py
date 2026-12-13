"""Independent exact arithmetic for thm:robust-cut-rank.

The theorem takes a shared-index target, a denominator exponent b, a
divisibility exponent q and a relative Frobenius error. Neither exponent is a
storage rate. All matrix inputs must be integers or fractions.Fraction values.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import ceil, isqrt, lcm


def _natural(x, minimum=0):
    if type(x) is not int or x < minimum:
        raise ValueError(f"expected integer >= {minimum}")
    return x


def _rational(x):
    if isinstance(x, Fraction):
        return x
    if type(x) is int:
        return Fraction(x)
    raise TypeError("convert entries explicitly to int or Fraction")


def _log_bounds(t):
    """Enclose log2(1 + sqrt(t)) in tightening rational intervals."""
    whole = (1 + isqrt(t.numerator // t.denominator)).bit_length() - 1
    if t == ((1 << whole) - 1) ** 2:
        yield whole, whole
        return

    # Extract binary digits by repeated squaring on [1, 2). At twice the
    # requested precision, round the two endpoints outwards at every step.
    digits = 16
    while True:
        unit = 1 << (2 * digits)
        root = isqrt(unit * unit * t.numerator // t.denominator)
        lo = (unit + root) >> whole
        hi = lo + 1  # strict upper endpoint
        prefix, scale = whole, 1
        for _ in range(digits):
            lo = lo * lo // unit
            hi = (hi * hi + unit - 1) // unit
            if lo >= 2 * unit:
                bit = 1
                lo, hi = lo // 2, (hi + 1) // 2
            elif hi <= 2 * unit:
                bit = 0
            else:
                break  # The next digit is uncertain. Retry at higher precision.
            prefix = 2 * prefix + bit
            scale *= 2
        yield Fraction(prefix, scale), Fraction(prefix + 1, scale)
        digits *= 2


def _mass(r, q, eps2):
    """Nonnegative ceiling of the theorem numerator, common to all widths."""
    _natural(r, 1)
    _natural(q, 1)
    eps2 = _rational(eps2)
    if not 0 <= eps2 < 1:
        raise ValueError("relative error squared must lie in [0, 1)")
    a = (1 - eps2) * r

    # No nonintegral rational log can cause an unresolved ceiling tie.
    # If x = 1 + sqrt(t) = 2^(p/d) in lowest terms then x has degree d
    # (Bezout and Eisenstein for X^d - 2), hence d <= 2. For d = 2,
    # x^2 = 1 + t + 2 sqrt(t) rational would already make x rational.
    for lo, hi in _log_bounds(eps2 / (1 - eps2)):
        lower = max(0, ceil(a * (q - hi)))
        upper = max(0, ceil(a * (q - lo)))
        if lower == upper:
            return lower
    raise ArithmeticError("unresolved integer bound")


def _ceil_div(n, d):
    return (n + d - 1) // d


def rank_floor(r, b, q, eps2):
    """Minimum integer rank allowed by the inequality, clipped at zero."""
    _natural(b)
    return _ceil_div(_mass(r, q, eps2), q + b)


def frontier(r, b_max, q, eps2):
    """Nondominated (denominator exponent, minimum rank) pairs at fixed q."""
    _natural(b_max)
    # For positive integer k, ceil(x/k) = ceil(ceil(x)/k).
    mass = _mass(r, q, eps2)
    result = []
    b = 0
    while b <= b_max:
        minimum = _ceil_div(mass, q + b)
        result.append((b, minimum))
        if minimum <= 1:
            break
        b = _ceil_div(mass, minimum - 1) - q
    return result


def _matrix(rows):
    rows = [list(map(_rational, row)) for row in rows]
    if not rows or not rows[0] or any(len(row) != len(rows[0]) for row in rows):
        raise ValueError("expected a nonempty rectangular matrix")
    return rows


def _triple(y, z, g):
    y, z, g = map(_matrix, (y, z, g))
    if len({(len(m), len(m[0])) for m in (y, z, g)}) != 1:
        raise ValueError("matrix shapes must agree")
    return y, z, g


def _rank(rows):
    # Clear denominators row by row, then use fraction-free elimination.
    a = []
    for row in rows:
        multiple = lcm(*(x.denominator for x in row))
        a.append([x.numerator * (multiple // x.denominator) for x in row])
    r, previous = 0, 1
    for j in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        p = a[r][j]
        for i in range(r + 1, len(a)):
            x = a[i][j]
            for k in range(j + 1, len(a[i])):
                a[i][k] = (p * a[i][k] - x * a[r][k]) // previous
        r += 1
        previous = p
        if r == len(a):
            break
    return r


def rank(matrix):
    """Exact rational matrix rank."""
    return _rank(_matrix(matrix))


def _shared(y):
    # A binary matrix reduces to J (all ones) tensor I after deleting zeros
    # and permuting iff distinct nonempty row supports are disjoint, of equal
    # size and repeated equally often. Restriction to these rows and columns
    # preserves ||Y||, can only shrink ||E|| and cannot increase rank(Z).
    if any(x not in (0, 1) for row in y for x in row):
        return False
    counts = Counter(frozenset(i for i, x in enumerate(row) if x) for row in y)
    counts.pop(frozenset(), None)
    return (len(set(counts.values())) == 1
            and len(set(map(len, counts))) == 1
            and len(frozenset().union(*counts)) == sum(map(len, counts)))


def audit(y, z, g, b, q):
    """Measure an exact decomposition. Only report a floor where certified."""
    fine, coarse = 1 << _natural(b), 1 << _natural(q, 1)
    y, z, g = _triple(y, z, g)
    error, energy = Fraction(), Fraction()
    for rows in zip(y, z, g):
        for target, residual, wrap in zip(*rows):
            if fine % residual.denominator:
                raise ValueError("Z is off the fine lattice")
            if wrap.denominator != 1 or wrap.numerator % coarse:
                raise ValueError("G is off the coarse lattice")
            error += (target - residual - wrap) ** 2
            energy += target ** 2
    if not energy:
        raise ValueError("relative error is undefined for a zero target")
    eps2 = error / energy
    r, R = _rank(y), _rank(z)
    shared = _shared(y)
    applicable = shared and eps2 < 1
    floor = rank_floor(r, b, q, eps2) if applicable else None
    if applicable and R < floor:
        raise ArithmeticError("rank below certified floor")
    return dict(r=r, R=R, eps2=eps2, shared=shared, applicable=applicable,
                floor=floor, gap=R - floor if applicable else None,
                ratio=Fraction(R, floor) if floor else None)


def _product(left, right):
    columns = list(zip(*right))
    return [[sum(x * y for x, y in zip(row, col)) for col in columns] for row in left]


def _integer_contraction(x):
    """Pick P so each column of XP is a nearest signed sum to its target e_j."""
    n = len(x)
    scale = lcm(*(v.denominator for row in x for v in row))
    columns = [(0, (0,) * n)]
    for i, col in enumerate(zip(*x), 1):
        values = tuple(v.numerator * (scale // v.denominator) for v in col)
        columns.extend(((i, values), (-i, tuple(-v for v in values))))

    # Zero, singles, then pairs with repetition. Keep the first minimiser
    # and omit the common scale^2 term in ||c - scale e_j||^2.
    best, choices = [0] * n, [(0, 0)] * n
    for (a, u), (b, v) in combinations_with_replacement(columns, 2):
        c = [s + t for s, t in zip(u, v)]
        norm = sum(t * t for t in c)
        for j, t in enumerate(c):
            cost = norm - 2 * scale * t
            if cost < best[j]:
                best[j], choices[j] = cost, (a, b)
    p = [[0] * n for _ in x[0]]
    for j, pair in enumerate(choices):
        for i in pair:
            if i:
                p[abs(i) - 1][j] += 1 if i > 0 else -1
    return p


def lattice_probe(x, z, g, b):
    """Keep both lattices in the identity witness via an integer contraction.

    X, Z and G use the same normalised units. The columns of P depend on X
    alone. The audit measures I - ZP - GP, including the mismatch I - XP.
    """
    x, z, g = _triple(x, z, g)
    physical = audit(x, z, g, b, 1)
    p = _integer_contraction(x)
    zp, gp = _product(z, p), _product(g, p)
    n = len(x)
    identity = [[int(i == j) for j in range(n)] for i in range(n)]
    data = audit(identity, zp, gp, b, 1)
    if data["R"] > physical["R"]:
        raise ArithmeticError("integer contraction increased rank")
    pairs = gap = None
    if data["applicable"]:
        pairs = list(map(list, frontier(n, b, 1, data["eps2"])))
        gap = physical["R"] - data["floor"]
    return dict(eps2=str(physical["eps2"]), R=physical["R"], rank_g=_rank(g),
                witness_rank=data["R"], witness_rank_g=_rank(gp),
                witness_eps2=str(data["eps2"]), applicable=data["applicable"],
                floor=data["floor"], gap=gap, frontier=pairs)


def _right_inverse(a, scale):
    """Round the right pseudoinverse of a/scale to units of 2^-16."""
    n = len(a)
    transpose = list(zip(*a))
    gram = _product(a, transpose)
    # Fraction-free Gauss-Jordan on [Gram | I] yields [det I | adjugate].
    # A nonsingular Gram matrix is positive definite and needs no pivoting.
    for i, row in enumerate(gram):
        row.extend(int(i == j) for j in range(n))
    previous = 1
    for k, pivot in enumerate(gram):
        p = pivot[k]
        if not p:
            return None
        for i, row in enumerate(gram):
            if i != k:
                x = row[k]
                for j in range(k + 1, 2 * n):
                    row[j] = (p * row[j] - x * pivot[j]) // previous
        previous = p
    numerator = _product(transpose, [row[n:] for row in gram])
    return [[round(Fraction(x * scale * 65536, previous)) for x in row]
            for row in numerator]


def witness(y, z, g):
    """Certify a rank floor for a fixed correction G via the identity target.

    Measure physical ranks and error on the unmodified dyadic tile. Then form
    M from Y-G alone and audit I = ZM + 0 + (I-ZM). Every certified bound
    transfers to rank(Z) because right multiplication cannot increase rank.
    The witness error and denominator exponent refer only to this identity.
    """
    y, z, g = _triple(y, z, g)
    scale = lcm(*(x.denominator for m in (y, z, g) for row in m for x in row))
    if scale & (scale - 1):
        raise ValueError("witness inputs must be dyadic")
    result = dict(r=_rank(y), R=_rank(z), rank_g=_rank(g), eps2=None,
                  witness_rank=None, witness_b=None, witness_eps2=None,
                  floor_q1=None, floor_q64=None, floor_limit=None,
                  gap_q1=None, gap_q64=None, gap_limit=None, frontier_q64=None)

    def integers(matrix):
        return [[x.numerator * (scale // x.denominator) for x in row] for row in matrix]

    y, z, g = map(integers, (y, z, g))
    energy = sum(x * x for row in y for x in row)
    if not energy:
        return dict(result, status="zero_target")
    a = [[x - w for x, w in zip(*rows)] for rows in zip(y, g)]
    error = sum((x - v) ** 2 for rows in zip(a, z) for x, v in zip(*rows))
    result["eps2"] = str(Fraction(error, energy))
    if error >= energy:
        return dict(result, status="physical_error")
    inverse = _right_inverse(a, scale)
    if inverse is None:
        return dict(result, status="singular")
    zm = [[Fraction(x, scale * 65536) for x in row] for row in _product(z, inverse)]
    b = max(x.denominator for row in zm for x in row).bit_length() - 1
    n = len(y)
    identity = [[int(i == j) for j in range(n)] for i in range(n)]
    data = audit(identity, zm, [[0] * n] * n, b, 1)
    eps2 = data["eps2"]
    result.update(witness_rank=data["R"], witness_b=b, witness_eps2=str(eps2))
    if not data["applicable"]:
        return dict(result, status="witness_error")

    # The transformed coarse term is zero for every q, including arbitrarily
    # large q. Taking the limit recovers the norm-only bound for this target.
    floors = dict(q1=data["floor"], q64=rank_floor(n, b, 64, eps2),
                  limit=ceil((1 - eps2) * n))
    if not max(floors.values()) <= data["R"] <= result["R"]:
        raise ArithmeticError("inconsistent identity witness")
    for name, floor in floors.items():
        result["floor_" + name] = floor
        result["gap_" + name] = result["R"] - floor
    pairs = frontier(n, b, 64, eps2)
    return dict(result, status="ok", frontier_q64=list(map(list, pairs)))


def extremal(r, d, q):
    """Tile I_r with size-d blocks. Each block of Z is one outer product."""
    _natural(r, 1)
    _natural(d, 1)
    _natural(q, 1)
    if r % d:
        raise ValueError("block size must divide rank")
    y = [[int(i == j) for j in range(r)] for i in range(r)]
    z = [[Fraction(2) ** (q * (j - i)) if i // d == j // d else 0
          for j in range(r)] for i in range(r)]
    g = [[-x if j > i else 0 for j, x in enumerate(row)] for i, row in enumerate(z)]
    return y, z, g


def synthetic():
    """JSON-ready exact audit of a family approaching equality as q increases."""
    records = []
    for q in (1, 2, 4, 8):
        for d in (1, 2, 3, 4, 6, 12):
            b = q * (d - 1)
            record = audit(*extremal(12, d, q), b, q)
            pairs = frontier(12, b, q, record["eps2"])
            record.update(d=d, b=b, q=q, frontier=list(map(list, pairs)))
            records.append({k: str(v) if isinstance(v, Fraction) else v
                            for k, v in record.items()})
    return records
