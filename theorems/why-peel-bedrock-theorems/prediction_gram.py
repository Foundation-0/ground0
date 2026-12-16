"""Prediction 2b. Signed pinned completion and four-vertex response over Q."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, prod


def check(condition, label):
    if not condition:
        raise ValueError(label)


def det(matrix):
    """Small exact determinants, including the empty minor."""
    if not matrix:
        return Q(1)
    return sum((-1)**j * x * det([row[:j] + row[j+1:] for row in matrix[1:]])
               for j, x in enumerate(matrix[0]) if x)


def minor(matrix, i, j):
    return [row[:j] + row[j+1:] for r, row in enumerate(matrix) if r != i]


def jacobi(matrix, i, j):
    pivot = [[x for c, x in enumerate(row) if c not in (i, j)]
             for r, row in enumerate(matrix) if r not in (i, j)]
    g = det(pivot)
    a = det(minor(matrix, i, i))
    b = det(minor(matrix, j, j))
    c = det(minor(matrix, i, j))
    check(g * det(matrix) == a*b - c*c, "symmetric Jacobi")
    return g, a, b, c


def gram(form, columns):
    return [[sum(x * gij * y for x, row in zip(u, form, strict=True)
                 for gij, y in zip(row, v, strict=True))
             for v in columns] for u in columns]


def intervals(points, signs):
    def distance(u, v):
        return sum(e*(a-b)**2 for a, b, e in zip(u, v, signs, strict=True))
    return [[distance(u, v) for v in points] for u in points]


def moments(table, weights, i, j):
    check(sum(weights) == 0, "balance")
    dw = [sum(a*b for a, b in zip(row, weights, strict=True)) for row in table]
    tau = -sum(a*b for a, b in zip(weights, dw, strict=True))
    return tau, dw[i] - dw[j]


def pinned(table):
    """Read only face and incident edges. All apex-apex slots may be None."""
    def pol(i, j):
        return Q(table[0][i] + table[0][j] - table[i][j], 2)

    face = [[pol(i, j) for j in (1, 2)] for i in (1, 2)]
    g = det(face)
    if not g:
        return None
    (a, b), (_, c) = face
    pins = [(pol(1, k), pol(2, k)) for k in range(3, len(table))]
    proj = gram([[c/g, -b/g], [-b/g, a/g]], pins)
    norms = table[0][3:]
    heights = [x - proj[i][i] for i, x in enumerate(norms)]
    mu = [[x + y - 2*proj[i][j] for j, y in enumerate(norms)]
          for i, x in enumerate(norms)]
    return face, heights, mu


def radical(x):
    root = Q(isqrt(x.numerator), isqrt(x.denominator))
    check(root**2 == x, "rational fixture")
    return root


def recover(table):
    face, (h, k), mu = pinned(table)
    mid = mu[0][1]
    offset = 2*radical(h*k)
    return det(face), h, k, mid, (mid-offset, mid+offset)


def from_distances(table):
    return [[Q(table[0][i]+table[0][j]-table[i][j], 2)
             for j in range(1, len(table))] for i in range(1, len(table))]


def mask(table):
    return [[None if i >= 3 and j >= 3 and i != j else x
             for j, x in enumerate(row)] for i, row in enumerate(table)]


def two_apices():
    origin = (0, 0, 0)
    fixtures = [
        ([(0, 1, 1), (Q(2, 3), Q(1, 2), Q(1, 2)), (1, 0, 1), (1, 1, 0)],
         (Q(8, 9), Q(1, 2), Q(1, 2), 1, (0, 2))),
        ([(0, 200, 0), (-63, 100, 84), (0, 0, 2), (4, 0, 3)],
         (441000000, Q(36, 25), 25, 29, (17, 41))),
    ]
    for points, expected in fixtures:
        table = intervals([origin] + points, (1, 1, 1))
        check(recover(mask(table)) == expected, "nine bars")
        g, h, k, mid, roots = expected
        spatial = intervals([(0, *p) for p in [origin] + points], (1, -1, -1, -1))
        base = from_distances(table)
        for i, j in product(range(1, 5), repeat=2):
            probe = [-1] + [int(t == i) for t in range(1, 5)]
            check(moments(spatial, probe, 0, j) ==
                  (-2*table[0][i], -2*base[i-1][j-1]), "signed polarization")
        for d in (*roots, mid):
            table[3][4] = table[4][3] = d
            mat = from_distances(table)
            check(jacobi(mat, 2, 3) == (g, g*k, g*h, g*Q(mid-d, 2)), "face minors")
            check((det(mat) == 0) == (d in roots), "rank cutoff")

    # A timelike face in signature (+--), with a spacelike normal.
    signed = intervals([origin, (1, 0, 0), (0, 1, 0), (2, 0, 2), (1, 1, 3)], (1, -1, -1))
    check(recover(mask(signed)) == (-1, -4, -9, -13, (-25, -1)), "signed heights")
    # A nondegenerate spacelike face has a timelike normal.
    signed = intervals([origin, (0, 1, 0), (0, 0, 1), (2, 1, 0), (3, 1, 1)], (1, -1, -1))
    check(recover(mask(signed)) == (1, 4, 9, 12, (0, 24)), "timelike normal")


def null_controls():
    tables = [intervals([(0, 0, 0), (1, 1, 0), (0, 0, 1), (t, t, 0), (1, 0, 0)],
                        (1, -1, -1)) for t in (2, 3, 4)]
    check(all(pinned(t) is None and mask(t) == mask(tables[0]) for t in tables)
          and [t[3][4] for t in tables] == [-3, -5, -7], "radical ambiguity")
    ambiguous = [intervals([(0, 0), (1, 1), (t, t)], (1, -1)) for t in (-1, 2)]
    check(ambiguous[0] == ambiguous[1] and moments(ambiguous[0], [-1, 1, 0], 0, 2)
          == (0, 0), "null probe")
    d = intervals([(0, 0), (1, 1), (2, -1)], (1, -1))
    c = d[0][2] - d[1][2]
    w = 1 - d[0][2]
    check(c != 0 and moments(d, [-w-c, w, c], 0, 1) == (2*c*c, c*c),
          "separated null anchor")


PAIRS = ((0, 1), (0, 2), (1, 2))


def three_consistent(h, r, sigma):
    if any(sigma*x < 0 for x in h):
        return False
    if any(x*x != h[i]*h[j] for x, (i, j) in zip(r, PAIRS, strict=True)):
        return False
    return r[0]*r[1]*r[2] == h[0]*h[1]*h[2]


def three_apices():
    count = 0
    for sigma in (-1, 1):
        signs = (1, 1, sigma)
        for z in ((1, 2, 3), (Q(2, 3), 0, 4), (0, 0, 5), (0, 0, 0)):
            face = [(0, 0, 0), (2, 1, 0), (1, 3, 0)]
            apex = [(1, -1), (1, 2), (2, 4)]
            def direct(s):
                return intervals(face + [(*xy, a*b) for xy, a, b in
                                         zip(apex, z, s, strict=True)], signs)
            table = direct((1, 1, 1))
            g, h, mu = pinned(mask(table))
            distinct = {tuple(t[3+i][3+j] for i, j in PAIRS)
                        for t in map(direct, product((-1, 1), repeat=3))}
            check(len(distinct) == 2**max(0, sum(bool(a) for a in z)-1), "branch count")
            for branch in product((-1, 1), repeat=3):
                r = [s*radical(h[i]*h[j]) for s, (i, j) in zip(branch, PAIRS, strict=True)]
                ds = tuple(mu[i][j]-2*x for x, (i, j) in zip(r, PAIRS, strict=True))
                for d, (i, j) in zip(ds, PAIRS, strict=True):
                    table[3+i][3+j] = table[3+j][3+i] = d
                big = from_distances(table)
                predicted = 2*det(g)*(r[0]*r[1]*r[2]-h[0]*h[1]*h[2])
                check(det(big) == predicted, "three-apex determinant")
                check(three_consistent(h, r, sigma) == (ds in distinct) == (predicted == 0),
                      "cycle parity")
                count += 1
    check(not three_consistent([1, 1, 1], [2, 1, Q(1, 2)], 1), "pair test")
    check(not three_consistent([-1]*3, [-1]*3, 1), "inertia test")
    return count


def envelope(m, n, a, b, d):
    x = m*d + n*(b-d)
    y = m*(b-d) + n*(a-2*b+d)
    low = m*n*b*b
    high = n*a*y - n*n*(a-b)**2
    return x, y, low, high


def rayleigh_jacobi(m, n, a, b, d):
    s, w = b-d, a*d-b*b
    x, y, low, high = envelope(m, n, a, b, d)
    base = [[m*s, 0, 0], [0, n*d, n*b], [0, n*b, n*a]]
    cols = [(n, m, 0), (1, 1, -1), (0, 0, 1)]
    mat = gram(base, cols)
    check(mat == [[m*n*x, 0, m*n*b], [0, y, -n*(a-b)], [m*n*b, -n*(a-b), n*a]],
          "orthogonal borders")
    check(jacobi(mat, 0, 2) == (y, high, m*n*x*y, -m*n*b*y), "Rayleigh minors")
    check(det(mat) == m*n*(x*high-y*low) == m*n*n*(n-m)**2*s*w, "Rayleigh width")


def feasible(m, n, a, b, d, f):
    x, y, low, high = envelope(m, n, a, b, d)
    return (0 <= d <= b <= a and b*b <= a*d and (b != d or f == n*d)
            and low <= f*x and f*y <= high)


def cell(a, b, d, k):
    if b == d:
        return Q(0), Q(0), b, a-b
    g = Q((b-k)**2, b-d)
    h = Q((b-k)**2, d-k)
    return g, h, k, a-k-h


def measure(m, n, graph):
    """Energies for old 2--1 and added 0--2, 0--1, 0--3. Pins (1,0)."""
    g, h, k, spur = graph
    check(min(graph) >= 0, "conductance")
    def voltage(i, j):
        return Q(j*h, i*g+j*h) if i*g+j*h else Q(0)
    q, r = voltage(1, 1), voltage(m, n)
    a = h+k+spur
    d = h*(1-q)**2+k
    b = g*q*q+d
    f = m*g*r*r+n*(h*(1-r)**2+k)
    return a, b, d, f


def inverse(m, n, a, b, d, f):
    x, _, low, _ = envelope(m, n, a, b, d)
    if b == d or n == m:
        return cell(a, b, d, 0)
    k = Q(f*x-low, m*f+n*(x-2*m*b))
    return cell(a, b, d, k)


def slacks(m, n, a, b, d, f):
    x, y, low, high = envelope(m, n, a, b, d)
    return f*x-low, high-f*y


def rayleigh_tests():
    scales = [(3, 1), (2, 1), (1, 1), (1, 2), (1, 3)]
    cases = 0
    for a, b, d in product(range(7), repeat=3):
        for m, n in scales:
            rayleigh_jacobi(m, n, a, b, d)
            cases += 1
    synth = 0
    for a, b, d in [(0, 0, 0), (3, 0, 0), (5, 2, 2), (4, 2, 1),
                    (10, 6, 4), (Q(19, 3), 3, Q(5, 2))]:
        for m, n in scales:
            x, y, low, high = envelope(m, n, a, b, d)
            left, right = (n*d, n*d) if b == d else (Q(low, x), Q(high, y))
            for f in {left-1, left, (left+right)*Q(1, 2), right, right+1}:
                ok = feasible(m, n, a, b, d, f)
                check(ok == (left <= f <= right), "flat or interval")
                if ok:
                    graph = inverse(m, n, a, b, d, f)
                    check(measure(m, n, graph) == (a, b, d, f), "resynthesis")
                    synth += 1
    check(not feasible(1, 2, 3, 2, 1, 3), "moment cone")
    check(feasible(1, 2, 10, 6, 4, 9) and slacks(1, 2, 10, 6, 4, 9) == (0, 2),
          "four vertices necessary")
    for k in (0, Q(1, 3), 1, 2):
        graph = cell(10, 6, 4, k)
        for m, n in scales:
            data = measure(m, n, graph)
            lo, hi = slacks(m, n, *data)
            check(lo*(4-2*k) == hi*2*k, "projective slack")
    fcc = tuple(x*221**2 for x in measure(1, 2, (9, 4, 0, 0)))
    check(fcc == (195364, 135252, 93636, 206856)
          and slacks(1, 2, *fcc) == (0, 0), "FCC star")
    for m, n in scales:
        for graph in ((1, 1, 0, 0), (2, 1, 3, 4)):
            if m != n:
                check(inverse(m, n, *measure(m, n, graph))[2] == graph[2],
                      "one spectral mode")
    strict = []
    for m, n in scales:
        if m == n:
            continue
        data = tuple(sum(pair) for pair in zip(measure(m, n, (1, 1, 0, 0)),
                                               measure(m, n, (2, 1, 0, 0)), strict=True))
        check(data[:3] == (2, Q(7, 6), Q(25, 36)), "parallel dividers")
        lo, hi = slacks(m, n, *data)
        k = inverse(m, n, *data)[2]
        t = Q(n, m)
        weights = [(Q(g, (1+g)**2), Q(1, 1+g)) for g in (1, 2)]
        spec = [(rho/(1+(t-1)*lam), lam) for rho, lam in weights]
        ell = sum(z*lam for z, lam in spec)/sum(z for z, _ in spec)
        check(k == data[1] - (data[1]-data[2])/ell, "spectral inverse")
        if m == 1:
            check(k == {2: Q(1, 30), 3: Q(2, 77)}[n], "two spectral modes")
        strict.append(Q(lo, hi))
    check(all(x > y for x, y in zip(strict, strict[1:])), "strict slack decrease")
    lo1, hi1 = slacks(1, 2, *measure(1, 2, cell(10, 6, 4, 0)))
    lo2, hi2 = slacks(1, 3, *measure(1, 3, cell(10, 6, 4, 2)))
    check(lo1*hi2 < hi1*lo2, "incompatible contrasts")
    return cases, synth, strict


def vandermonde(nodes):
    return prod(y-x for x, y in combinations(nodes, 2))


def loewner(gain, xx, yy):
    return [[(gain[y]-gain[x])/(x-y) for y in yy] for x in xx]


def cross_minor(modes, xx, yy):
    total = Q(0)
    for subset in combinations(modes, len(xx)):
        den = prod(1+(t-1)*lam for t in xx+yy for lam in subset)
        total += vandermonde(subset)**2 * prod(modes[lam] for lam in subset) / den
    return vandermonde(xx)*vandermonde(yy)*total


def spectral_tests():
    """Compare contrast-only determinants to the modes of explicit networks."""
    nodes = [Q(i, 3) for i in range(1, 11)]
    cases = 0
    for branches in ([], [(1, 1)], [(1, 1), (2, 2)], [(1, 1), (2, 1)],
                     [(1, 3), (2, 5), (3, 7)], [(1, 1), (2, 1), (3, 1), (4, 3)]):
        modes = {}
        for g, h in branches:
            lam = Q(h, g+h)
            modes[lam] = modes.get(lam, 0) + h*lam*(1-lam)
        for direct, spur in ((0, 0), (Q(2, 3), Q(5, 4))):
            gain = {}
            for t in nodes:
                m, n = t.denominator, t.numerator
                a, b, d, f = map(sum, zip(measure(m, n, (0, 0, direct, spur)),
                                          *(measure(m, n, (g, h, 0, 0))
                                            for g, h in branches), strict=True))
                gain[t] = Q(f, n)
                k = b-sum(rho/lam for lam, rho in modes.items())
                hs = {lam: rho/(lam*(1-lam)) for lam, rho in modes.items()}
                check(k == direct and a-k-sum(hs.values()) == spur, "spectral limits")
                recovered = [measure(m, n, (0, 0, k, spur))]
                recovered.extend(measure(m, n, (h*(1-lam)/lam, h, 0, 0))
                                 for lam, h in hs.items())
                check(tuple(map(sum, zip(*recovered, strict=True))) == (a, b, d, f),
                      "all contrasts")
            for size in range(1, 6):
                xx, yy = nodes[:2*size:2], nodes[1:2*size:2]
                delta = det(loewner(gain, xx, yy))
                check(delta == cross_minor(modes, xx, yy), "Cauchy-Binet")
                check(delta >= 0 and (delta > 0) == (len(modes) >= size), "mode rank")
                cases += 1
    x, y = (Q(1), Q(3)), (Q(2), Q(4))
    example = {t: 1/(1+t)+2/(2+t) for t in x+y}
    check(det(loewner(example, x, y)) == Q(1, 5400), "rank two")
    # One coupling makes the two active poles irrational although the data are rational.
    coupled = {}
    for t in nodes:
        den = 2+5*t+t*t
        u, v = t*(2+t)/den, t*t/den
        check(u + t*(2*u-v-1) == 0 and 2*v+t*(v-u) == 0, "coupled KCL")
        coupled[t] = 1-u
    for size in (1, 2, 3):
        minor_value = det(loewner(coupled, nodes[:2*size:2], nodes[1:2*size:2]))
        check(minor_value >= 0 and bool(minor_value) == (size <= 2), "irrational poles")
    return cases


def run():
    ranks = spectral_tests()
    two_apices()
    null_controls()
    count = three_apices()
    cases, synth, strict = rayleigh_tests()
    print(f"B pinned=(0,2),(17,41) signed=(-25,-1),(0,24) null=PASS three-apex={count}")
    print(f"Meta Loewner minors={ranks} modes=0..4")
    print(f"D Jacobi={cases} synthesis={synth} slack ratios=" + ",".join(map(str, strict)))


MUTATIONS = (
    ("gain[y]-gain[x]", "gain[x]-gain[y]", "Cauchy-Binet"),
    ("vandermonde(subset)**2", "vandermonde(subset)", "Cauchy-Binet"),
    ("rho/(lam*(1-lam))", "rho/lam", "spectral limits"),
    ("h*(1-lam)/lam", "h*(1-lam)", "all contrasts"),
    ("dw[i] - dw[j]", "dw[j] - dw[i]", "signed polarization"),
    ("-b/g, a/g", "b/g, a/g", "nine bars"),
    ("x - proj[i][i]", "x + proj[i][i]", "nine bars"),
    ("offset = 2*radical", "offset = radical", "nine bars"),
    ("a*b - c*c", "a*b + c*c", "symmetric Jacobi"),
    ("r[0]*r[1]*r[2] == h[0]*h[1]*h[2]", "abs(r[0]*r[1]*r[2]) == abs(h[0]*h[1]*h[2])", "cycle parity"),
    ("sigma*x < 0", "sigma*x <= 0", "cycle parity"),
    ("(n, m, 0)", "(m, n, 0)", "orthogonal borders"),
    ("n*(a-2*b+d)", "n*(a-b+d)", "orthogonal borders"),
    ("high = n*a*y - n*n", "high = n*a*y - m*n", "Rayleigh minors"),
    ("(b != d or f == n*d)", "(b != d or f >= n*d)", "flat or interval"),
    ("f*x-low, m*f+n*", "f*x-low, n*f+n*", "conductance"),
    ("k, a-k-h", "k, a-h", "resynthesis"),
    ("rho/(1+(t-1)*lam)", "rho/(1+t*lam)", "spectral inverse"),
)

if __name__ == "__main__":
    run()
