"""Small-dimension searches and integer checks of switching rigidity.

No certificate input. A set bit denotes a negative sign. The clique search
uses antipodal representatives with the last coordinate positive. Its first
row can be made positive everywhere by switching columns.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import isqrt


def need(condition, name):
    if not condition:
        raise ValueError(name)


def anchored_census(n):
    """Visit every clique containing zero once, in increasing mask order."""
    words = range(1 << (n - 1))
    neighbors = [
        sum(1 << y for y in words if x < y and abs(n - 2*(x ^ y).bit_count()) <= 2)
        for x in words
    ]
    counts = [0] * (n + 2)

    def extend(size, available):
        counts[size] += 1
        while available:
            vertex = available & -available
            available ^= vertex
            extend(size + 1, available & neighbors[vertex.bit_length() - 1])

    extend(1, neighbors[0])
    return counts


def plane12():
    """Four parallel classes of lines of the affine plane of order three.

    The first four rows mark whole classes. Each remaining row marks
    the four lines through a point. This uses no character tables.
    """
    classes = [7 << (3*h) for h in range(4)]
    points = []
    for x, y in product(range(3), repeat=2):
        labels = (x, y, (x + y) % 3, (x - y) % 3)
        points.append(sum(1 << (3*h + t) for h, t in enumerate(labels)))
    return tuple(classes + points)


def signs(word, width):
    return tuple(1 - 2*((word >> i) & 1) for i in range(width))


def observe(rows, n):
    """Measure both Gram matrices directly from Hamming distances."""
    m = len(rows)
    need(m == n + 1 and all(0 <= x < 1 << n for x in rows), "shape")
    columns = tuple(sum(((x >> j) & 1) << i for i, x in enumerate(rows)) for j in range(n))
    p = tuple((-1)**(x.bit_count() % 2) for x in rows)
    v = tuple((-1)**(x.bit_count() % 2) for x in columns)
    scores = tuple(sum(a*b for a, b in zip(signs(x, n), v, strict=True)) for x in rows)
    sigma = tuple(1 if z >= 0 else -1 for z in scores)
    row_gram = tuple(tuple(n - 2*(x ^ y).bit_count() - n*(i == j)
                           for j, y in enumerate(rows)) for i, x in enumerate(rows))
    col_gram = tuple(tuple(m - 2*(x ^ y).bit_count() - n*(i == j)
                           for j, y in enumerate(columns)) for i, x in enumerate(columns))
    return dict(p=p, v=v, scores=scores, sigma=sigma, B=row_gram, C=col_gram)


def audit(rows, n, *, p, v, scores, sigma, B, C):
    """Check identities without assuming the conclusion in dimension four."""
    m = len(rows)
    r = sum(p)
    need(all(B[i][j]**2 == 2 - 2*p[i]*p[j] for i in range(m) for j in range(m)),
         "row parity")
    eb = sum(x*x for row in B for x in row)
    ec = sum(x*x for row in C for x in row)
    need(eb == 2*(m*m - r*r) == ec + n*n, "second moment")
    need(all(s*z == abs(z) for s, z in zip(sigma, scores, strict=True)), "orientation")
    residual = []
    mass = energy = 0
    for j, line in enumerate(C):
        for k, c in enumerate(line):
            z = c - v[j]*v[k]
            if z:
                need(j != k and not z % 4 and z*z + 2 <= 2*c*c, "column lattice")
                residual.append((j, k, z))
                mass += abs(z)
                energy += z*z
    need(4*mass <= energy <= 8*n + 4 - 4*r*r and mass <= 2*n, "budget")
    gap = 4*n*(2*n) - (2*n)**2 - 2*(8*n)
    need(gap == 4*n*(n - 4) and (n < 8 or gap > 0), "strict gap")

    # Compute R x directly, including all the nonzero boundary cases at n=4.
    switched = True
    for i, x in enumerate(rows):
        rx = [0] * n
        for j, k, z in residual:
            rx[j] += z * (1 - 2*((x >> k) & 1))
        norm = sum(t*t for t in rx)
        need(4*norm <= mass*mass + 2*energy, "degree")
        if not scores[i]:
            need(norm == n*sum(b*b for b in B[i]), "zero score synthesis")
        for k, y in enumerate(rows):
            if p[i] == p[k]:
                continue
            w = sum(a*b for a, b in zip(rx, signs(y, n), strict=True)) if residual else 0
            need(abs(w) <= mass and w + scores[i]*scores[k] == n*B[i][k], "pairing")
            if sigma[i]*sigma[k]*B[i][k] != 2:
                switched = False
                need(2*n + abs(scores[i]*scores[k]) <= mass, "wrong sign")
    if n >= 8:
        need(switched, "switching")
    if switched:
        # Explicit parity-column completion and the PSD witness X^T w.
        oriented = [x ^ ((1 << n) - 1) if s < 0 else x
                    for x, s in zip(rows, sigma, strict=True)]
        finished = [x + ((a < 0) << n) for x, a in zip(oriented, p, strict=True)]
        need(all((x ^ y).bit_count() * 2 == n for x, y in combinations(finished, 2)),
             "completion")
        weights = [(n+m)*a - r for a in p]
        y = [sum(w * (1 - 2*((x >> j) & 1)) for w, x in zip(weights, oriented, strict=True))
             for j in range(n)]
        need(sum(t*t for t in y) == (m*(m+n)-r*r)*(r*r-2*n-1) == 0, "PSD")
        need(energy == mass == 0 and r*r == 2*n + 1, "square")
    return abs(r), mass, energy, scores.count(0), switched


def completions(data):
    """Enumerate normalized row switches and recover the only possible column.

    Fix both independent global signs at the first row. Then the first
    Gram row determines every remaining entry e_j of the added column.
    This search does not assume e is the parity vector.
    """
    b = data["B"]
    m = len(b)
    for tail in product((-1, 1), repeat=m-1):
        u = (1,) + tail
        e = (1,) + tuple(1 - u[j] * b[0][j] for j in range(1, m))
        if all(abs(z) == 1 for z in e) and all(
            u[i] * u[j] * b[i][j] + e[i] * e[j] == 1
            for i, j in combinations(range(1, m), 2)
        ):
            yield u, e


def search_four():
    tally = Counter()
    for rows in combinations(range(8), 5):
        data = observe(rows, 4)
        stats = audit(rows, 4, **data)
        tally[stats] += 1
        need(len(list(completions(data))) == int(stats[-1]), "all completions")
    need(tally == {(1, 8, 32, 2, False): 48, (3, 0, 0, 0, True): 8},
         "n=4 census")
    return tally


def switch_tests():
    base = plane12()
    count = 0
    # Separate complete sweeps of the row and column sign groups.
    for axis, width in enumerate((13, 12)):
        for mask in range(1 << width):
            rows = tuple(x ^ (mask if axis else 4095*((mask >> i) & 1))
                         for i, x in enumerate(base))
            data = observe(rows, 12)
            need(audit(rows, 12, **data) == (5, 0, 0, 0, True), "plane")
            expected = tuple((6 if i < 4 else 4) *
                             (1 if axis else (-1)**(mask.bit_count() + ((mask >> i) & 1)))
                             for i in range(13))
            need(data["scores"] == expected, "score covariance")
            count += 1
    return count


def degree_tests():
    """All symmetric loopless 4×4 matrices on {0, ±4, ±8} up to vector sign."""
    triples = tuple(product((-1, 1), repeat=3))
    count = tight = 0
    for a, b, c, d, e, f in product((-8, -4, 0, 4, 8), repeat=6):
        edges = (a, b, c, d, e, f)
        total = 2*sum(map(abs, edges))
        energy = 2*sum(t*t for t in edges)
        upper = total*total + 2*energy
        for x, y, z in triples:
            norm = ((a*x+b*y+c*z)**2 + (a+d*y+e*z)**2 +
                    (b+d*x+f*z)**2 + (c+e*x+f*y)**2)
            need(4*norm <= upper, "weighted degree")
            tight += int(0 < 4*norm == upper)
            count += 1
    need((count, tight) == (125000, 1984), "degree census")
    return count, tight


def mutations():
    """Each defect must be caught by its designated mathematical check."""
    rows = plane12()
    # Mixed switching makes both the parity lift and the score signs nonconstant.
    mixed = tuple(x ^ 37 ^ (4095 if i in (0, 2, 7) else 0) for i, x in enumerate(rows))
    data = observe(mixed, 12)
    need(audit(mixed, 12, **data) == (5, 0, 0, 0, True), "mixed control")
    canonical = tuple(tuple(x[0]*z for z in x) for x in (data["sigma"], data["p"]))
    need(list(completions(data)) == [canonical], "unique completion")
    killed = 0

    def flip(seq):
        return (-seq[0],) + seq[1:]

    def edit(matrix, i, j, transform):
        copy = list(map(list, matrix))
        copy[i][j] = copy[j][i] = transform(matrix[i][j])
        return tuple(map(tuple, copy))

    def reject(expected, frame=mixed, **edits):
        nonlocal killed
        try:
            audit(frame, 12, **(data | edits))
        except ValueError as exc:
            if str(exc) != expected:
                raise
            killed += 1
        else:
            raise RuntimeError(f"surviving mutation at {expected}")

    reject("row parity", p=flip(data["p"]))
    reject("row parity", B=edit(data["B"], 0, 1, lambda _: 2))
    reject("second moment", C=edit(data["C"], 0, 1, lambda c: c + 4))
    reject("column lattice", C=edit(data["C"], 0, 1, lambda c: -c))
    reject("column lattice", v=flip(data["v"]))
    reject("orientation", sigma=flip(data["sigma"]))
    reject("orientation", sigma=(1,) * 13)
    reject("pairing", scores=tuple(2*s for s in data["scores"]))
    reject("pairing", B=edit(data["B"], 0, 4, lambda b: -b))
    reject("completion", frame=(mixed[0] ^ 1,) + mixed[1:])
    reject("completion", frame=(mixed[0] ^ 4095,) + mixed[1:])
    need(killed == 11, "mutation count")
    return killed


def two_point(n):
    """Test a relaxation of the binary packing problem at all degrees.

    The degree-n and degree-2 inequalities give the upper bound n²/(n−2).
    Evaluate all constraints of a matching rational distance distribution
    by the three-term binary Krawtchouk recurrence.
    """
    need(n % 4 == 0 and n >= 8, "LP width")
    m = Fraction(n * n, n - 2)
    weights = (Fraction(1), m / 4, m / 2 - 1, m / 4)
    need(sum(weights) == m and min(weights) >= 0 and n+2 < m < n+3, "LP objective")
    previous, current = [0]*4, [1]*4
    for j in range(n+1):
        value = sum(w*x for w, x in zip(weights, current, strict=True))
        need(value >= 0 and (j not in (2, n) or value == 0), "LP constraint")
        following = []
        for z, x, y in zip((n, 2, 0, -2), current, previous, strict=True):
            t, rem = divmod(z*x - (n-j+1)*y, j+1)
            need(rem == 0, "Krawtchouk recurrence")
            following.append(t)
        previous, current = current, following
    need(current == [0]*4, "terminal coefficient")
    return n + 1


def main():
    widths = (8, 12, 16, 24, 32, 64, 112, 128, 256, 264, 512, 760, 1024, 1984)
    print("rational two-point LP degrees checked", sum(map(two_point, widths)))
    four = search_four()
    print("n=4 normalized codes", sum(four.values()), "unswitchable", four[1, 8, 32, 2, False])
    eight = anchored_census(8)
    need(eight[1:] == [1, 91, 2835, 38745, 248850, 749070, 982170, 444630, 0],
         "n=8 clique census")
    need(isqrt(17)**2 != 17, "n=8 discriminant")
    print("n=8 anchored clique census", eight[1:])
    print("n=12 separate row and column masks", switch_tests())
    count, tight = degree_tests()
    print("degree tests", count, "nonzero equalities", tight)
    print("mutations rejected", mutations(), "of 11")


if __name__ == "__main__":
    main()
