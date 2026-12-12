"""Independent rational replays and isolated deletion/inversion tests.

Run directly with an isolated Python interpreter. There are no external inputs.
All measurements come from coordinates, energies or finite counting problems.
"""

import ast
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path


class Refusal(Exception):
    """A failed mathematical comparison, identified by its measured field."""


def eliminate(matrix, rhs=None):
    """Pivoted elimination. The optional last column solves a linear system."""
    n = len(matrix)
    m = [list(map(Q, row)) for row in matrix]
    if rhs is not None:
        for row, value in zip(m, rhs, strict=True):
            row.append(Q(value))
    det = Q(1)
    for k in range(n):
        pivot = next((i for i in range(k, n) if m[i][k]), None)
        if pivot is None:
            return Q(0), None
        if pivot != k:
            m[k], m[pivot] = m[pivot], m[k]
            det = -det
        scale = m[k][k]
        det *= scale
        m[k] = [v / scale for v in m[k]]
        for i in range(n):
            if i != k and m[i][k]:
                m[i] = [u - m[i][k] * v for u, v in zip(m[i], m[k], strict=True)]
    return det, tuple(row[-1] for row in m) if rhs is not None else None


def det(matrix):
    return eliminate(matrix)[0]


def solve(matrix, rhs):
    return eliminate(matrix, rhs)[1]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def sub(u, v):
    return tuple(a - b for a, b in zip(u, v, strict=True))


def combine(weights, points):
    return tuple(dot(weights, axis) for axis in zip(*points, strict=True))


def metric(signs, x, y):
    return sum(s * a * b for s, a, b in zip(signs, x, y, strict=True))


def distance(signs, x, y):
    z = sub(x, y)
    return metric(signs, z, z)


def readings(signs, points, edges):
    return tuple(distance(signs, points[i], points[j]) for i, j in edges)


def jacobian(signs, points, edges, free):
    """Exact centered first differences of the *actual* squared lengths."""
    columns = []
    for i, k in free:
        def probe(t):
            p = list(points)
            x = list(p[i])
            x[k] += t
            p[i] = tuple(x)
            return readings(signs, p, edges)

        columns.append(tuple(Q(v, 2) for v in sub(probe(1), probe(-1))))
    return tuple(zip(*columns, strict=True))


def check_face(c):
    if c["polarization"] != c["direct"]:
        raise Refusal("polarization")
    if c["heights"] != c["schur"]:
        raise Refusal("heights")
    if c["reflected_bars"] != c["original_bars"]:
        raise Refusal("reflected_bars")
    if c["center"] != c["mu"]:
        raise Refusal("center")
    if c["cleared"] != 4 * c["hu"] * c["hv"]:
        raise Refusal("cleared")
    if c["gap"] != 16 * c["product"]:
        raise Refusal("gap")
    if c["multiplicity"] != (1 if c["product"] == 0 else 2):
        raise Refusal("multiplicity")
    if c["jacobian_sq"] != 2 ** (4 * c["dim"]) * c["gram"]**2 * c["product"]:
        raise Refusal("jacobian_sq")
    if c["orientation"] != c["signed_jacobian"]:
        raise Refusal("orientation")
    if c["cayley"] != c["predicted"]:
        raise Refusal("cayley")
    if c["regular"] != (c["product"] != 0):
        raise Refusal("regular")


def check_peer(c):
    if c["face_det"] != c["expected_det"]:
        raise Refusal("face_det")
    if c["squared_heights"] != c["expected_heights"]:
        raise Refusal("squared_heights")
    if c["branches"] != c["expected_pair"]:
        raise Refusal("branches")
    if c["abs_jacobian"] != c["expected_abs"]:
        raise Refusal("abs_jacobian")


def cayley(table, n, t):
    """Bordered squared-distance determinant at a trial missing value."""
    m = [[0] + [1]*n] + [[1] + [0]*n for _ in range(n)]
    for (i, j), z in table.items():
        m[i+1][j+1] = m[j+1][i+1] = z
    m[-1][-2] = m[-2][-1] = t
    return det(m)


def completion(signs, pins, u, v, expected=None):
    d = len(signs)
    origin = pins[0]
    basis = tuple(sub(p, origin) for p in pins[1:])
    points = pins + (u, v)
    bars = tuple(combinations(range(d + 2), 2))[:-1]
    known = readings(signs, points, bars)
    table = dict(zip(bars, known, strict=True))

    def polar(i, j):
        dij = Q(0) if i == j else table[min(i, j), max(i, j)]
        return Q(table[0, i] + table[0, j] - dij, 2)

    g = tuple(tuple(polar(i, j) for j in range(1, d)) for i in range(1, d))
    gram = det(g)
    p, q = (tuple(polar(i, j) for i in range(1, d)) for j in (d, d + 1))
    a, b = solve(g, p), solve(g, q)
    mu = table[0, d] + table[0, d + 1] - 2 * dot(p, b)
    schur = table[0, d] - dot(p, a), table[0, d + 1] - dot(q, b)
    ru = sub(sub(u, origin), combine(a, basis))
    rv = sub(sub(v, origin), combine(b, basis))
    heights = metric(signs, ru, ru), metric(signs, rv, rv)
    hu, hv = (gram * z for z in schur)
    # Pin and coordinate indices both span 0,...,d-1.
    free = arms = tuple(product((d, d + 1), range(d)))
    initial = det(jacobian(signs, points, arms, free))
    # Three samples determine the quadratic in the two symmetric unknown entries.
    samples = tuple(cayley(table, d + 2, t) for t in range(3))
    predicted = tuple((-1)**d * 2**(d-1) * gram * (4*schur[0]*schur[1] - (t-mu)**2)
                      for t in range(3))
    branches = tuple(product((u, sub(sub(u, ru), ru)), (v, sub(sub(v, rv), rv))))
    missing = tuple(distance(signs, x, y) for x, y in branches)
    for (x, y), value, sign in zip(branches, missing, (1, -1, -1, 1), strict=True):
        reflected = pins + (x, y)
        jac = det(jacobian(signs, reflected, arms, free))
        certify(check_face,
                polarization=g, direct=tuple(tuple(metric(signs, i, j) for j in basis)
                                             for i in basis),
                heights=heights, schur=schur,
                reflected_bars=readings(signs, reflected, bars), original_bars=known,
                center=Q(min(missing) + max(missing), 2), mu=mu,
                cleared=(gram * (value - mu))**2, hu=hu, hv=hv,
                gap=(max(missing) - min(missing))**2, product=heights[0] * heights[1],
                multiplicity=len(set(missing)), jacobian_sq=jac**2, dim=d, gram=gram,
                orientation=jac, signed_jacobian=sign * initial,
                cayley=samples, predicted=predicted, regular=bool(jac))
        if expected is not None:
            eg, eh, ep, ej = expected
            certify(check_peer, face_det=gram, expected_det=eg,
                    squared_heights=heights, expected_heights=eh,
                    branches=tuple(sorted(set(missing))), expected_pair=ep,
                    abs_jacobian=abs(jac), expected_abs=ej)


def check_null(c):
    if c["null_det"] != 0:
        raise Refusal("null_det")
    if c["observations"] != 1:
        raise Refusal("observations")
    if c["missing_values"] != (1, 7, 13):
        raise Refusal("missing_values")


def null_plane():
    signs = (-1, 1, 1)
    pins = ((0, 0, 0), (1, 1, 0), (0, 0, 1))
    g = [[metric(signs, x, y) for y in pins[1:]] for x in pins[1:]]
    chords = tuple(combinations(range(5), 2))
    values = tuple(readings(signs, pins + ((i, i, 2), (3, 0, 0)), chords)
                   for i in (1, 2, 3))
    certify(check_null, null_det=det(g), observations=len({v[:-1] for v in values}),
            missing_values=tuple(v[-1] for v in values))


def check_split(c):
    if c["arms"] != c["barycentric"]:
        raise Refusal("arms")
    if c["split_orientation"] != -8 * c["factor"] * c["volume"] * c["old"]:
        raise Refusal("split_orientation")
    if c["split_sq"] != 64 * (c["factor"] * c["volume"] * c["old"])**2:
        raise Refusal("split_sq")
    if c["singular"] != (not c["old"] or not c["factor"] or not c["volume"]):
        raise Refusal("singular")


def check_chart(c):
    if c["old_det"] != c["old_target"]:
        raise Refusal("old_det")
    if c["new_det"] != c["new_target"]:
        raise Refusal("new_det")


E3 = (1, 1, 1)
K4 = tuple(combinations(range(4), 2))
FCC = ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0))


def split(points, weights, expected=None):
    pin = combine(weights, points)
    full = points + (pin,)
    spokes = tuple((i, 4) for i in range(4))
    cols = tuple(product(range(5), range(3)))
    weighted_arms = combine(weights, jacobian(E3, full, spokes, cols))
    pair = tuple(weights[i] * weights[j] for i, j in K4)
    weighted_bars = combine(pair, jacobian(E3, full, K4, cols))
    volume = det([sub(x, points[0]) for x in points[1:]])
    # First pin a whole triangle. Then retain all six rows in a coordinate chart.
    for old_edges, old_free in (
        (((0, 3), (1, 3), (2, 3)), cols[9:12]),
        (K4, ((1, 1), (2, 1), (2, 2)) + cols[9:12]),
    ):
        new_free = old_free + cols[12:]
        old = det(jacobian(E3, points, old_edges, old_free))
        new = det(jacobian(E3, full, old_edges[:-1] + spokes, new_free))
        certify(check_split, arms=weighted_arms, barycentric=weighted_bars,
                split_sq=new**2, split_orientation=new, factor=pair[-1], volume=volume, old=old, singular=not new)
        if len(old_edges) == 3 and expected is not None:
            certify(check_chart, old_det=abs(old), old_target=expected[0],
                    new_det=abs(new), new_target=expected[1])


def geometry():
    z, b, u, v = FCC
    completion(E3, (z, b, (Q(2, 3), Q(1, 2), Q(1, 2))), u, v,
               (Q(8, 9), (Q(1, 2), Q(1, 2)), (0, 2), Q(256, 9)))
    c, u = (0, 200, 0), (0, 0, 2)
    completion(E3, (z, c, (-63, 100, 84)), u, (4, 0, 3),
               (441000000, (Q(36, 25), 25), (17, 41), 169344000000))
    signs = (-1, 1, 1)
    completion(signs, (z, (0, 1, 0), (0, 0, 1)), (1, 0, 0), (2, 1, 1),
               (1, (-1, -4), (-7, 1), 128))
    completion(signs, (z, (1, 0, 0), (0, 0, 1)), (0, 1, 0), (1, 2, 1),
               (-1, (1, 4), (1, 9), 128))
    # Oblique faces in every diagonal signature in dimensions 2 through 5.
    for d in range(2, 6):
        origin = tuple(range(d))
        pins = (origin,) + tuple(tuple(t + (3 if j == i else int(j == d - 1))
                                      for j, t in enumerate(origin)) for i in range(d - 1))
        for signs in product((1, -1), repeat=d):
            completion(signs, pins, (2,) * d, (-3,) * d)
    completion(E3, FCC[:3], FCC[0], FCC[3])
    null_plane()
    for i, target in ((2, Q(256, 9)), (1, Q(64, 9)), (0, 0)):
        split(FCC, tuple(Q(t, 6) for t in (3-i, 3-i, i, i)), (16, target))
    for s in (1, -1):
        w1, w2, w3 = Q(1, 2), Q(525, 8), -s * Q(63, 4)
        split((z, c, u, (4*s, 0, 3*s)), (1-w1-w2-w3, w1, w2, w3),
              (12800, 169344000000))
    for i, j in product(range(-4, 5), repeat=2):
        points = ((i, 2, j), (0, 3-i, 2), (1, j, 5), (-2, i+j, i*j))
        a, b = Q(i, 5), Q(j, 7)
        split(points, (-a, 1-b, a, b))


def check_star(c):
    if c["balance"] != (0, 0):
        raise Refusal("balance")
    if c["harmonic"] != c["chord"]:
        raise Refusal("harmonic")
    if c["minimum"] != c["L"]**2:
        raise Refusal("minimum")
    if c["excess"] != c["quadratic"]:
        raise Refusal("excess")
    if c["nonnegative"] < 0:
        raise Refusal("nonnegative")
    if c["optima"] != (0,):
        raise Refusal("optima")
    if c["vanishes"] != (c["L"] == 0):
        raise Refusal("vanishes")
    if c["moment"] != (c["L"], -c["L"]):
        raise Refusal("moment")
    if c["tau"] != 0:
        raise Refusal("tau")
    if c["interval"] != 4 * c["length"] * c["L"]:
        raise Refusal("interval")
    if c["concave"] != (c["L"] <= 0):
        raise Refusal("concave")
    if c["slope_order"] != (c["L"] <= 0):
        raise Refusal("slope_order")
    if c["cad"] != -c["scale"]:
        raise Refusal("cad")
    if c["coefficient"] != c["L"]:
        raise Refusal("coefficient")
    if c["cross"] != c["L"]:
        raise Refusal("cross")


def check_example(c):
    if c["gravity"] != c["target"]:
        raise Refusal("gravity")


def star(x, y, target=None):
    a, b = sub(x[1:], x[:2])
    weights = (b, -a-b, a)
    L = dot(weights, y)
    scale = a * b * (a+b)
    slopes = (Q(y[1]-y[0], a), Q(y[2]-y[1], b))

    def energy(t):
        return dot((a, b), tuple((s-t)**2 for s in slopes))

    # Recover the optimum from three energy samples, without using L.
    center = (energy(-1) - energy(1)) / (2 * (energy(1) + energy(-1) - 2 * energy(0)))
    opt = energy(center)
    offsets = (Q(-7, 6), Q(0), Q(2, 5))
    rows = tuple((1, t*t, t) for t in x)
    C = solve(rows, y)[1]
    points = tuple((u+v, u-v) for u, v in zip(x, y, strict=True))
    dw = tuple(dot(weights, [distance((1, -1), p, q) for q in points]) for p in points)
    delta = dw[0] - dw[2]
    certify(check_star, balance=(sum(weights), dot(weights, x)),
            harmonic=center, chord=Q(y[2]-y[0], a+b), minimum=scale*opt, L=L,
            excess=tuple(energy(center+t)-opt for t in offsets),
            quadratic=tuple((a+b)*t*t for t in offsets), vanishes=not opt,
            nonnegative=opt, optima=tuple(t for t in offsets if energy(center+t) <= opt),
            moment=combine(weights, points), tau=-dot(dw, weights),
            slope_order=slopes[0] >= slopes[1],
            interval=delta, length=a+b, concave=delta <= 0,
            cad=det(rows), scale=scale, coefficient=-C*det(rows),
            cross=det(tuple(zip((1, 1, 1), x, y, strict=True))))
    if target is not None:
        certify(check_example, gravity=(L, C, delta), target=target)


def check_material(c):
    if c["reference"] != (Q(1, 3),)*3 + (0, 0, 0, Q(1, 24)):
        raise Refusal("reference")
    if c["apex"] != (Q(3, 4), Q(1, 2), Q(1, 2)):
        raise Refusal("apex")
    if c["isotropic"] != (Q(352, 1073),)*3 + (0, 0, 0):
        raise Refusal("isotropic")
    if c["shear"] != Q(176, 3219):
        raise Refusal("shear")
    if c["bulk"] >= 1:
        raise Refusal("bulk")
    if c["advantage"] <= 0:
        raise Refusal("advantage")


def response(weights, edge01, mixed):
    """Eliminate the three translations by actual force equilibrium.

    Each row records pin displacement and six engineering strain coefficients.
    A denominator |d|² converts its extension numerator to squared extension.
    """
    pin = combine(weights, FCC)
    points = FCC + (pin,)
    bars = K4[:-1] + tuple((i, 4) for i in range(4))
    stiffness = (edge01,) + (mixed,)*4 + (1, 1, 2, 2)
    budget = Q(0)
    rows = []
    for (i, j), k in zip(bars, stiffness, strict=True):
        d = (x, y, z) = sub(points[j], points[i])
        length_sq = dot(d, d)
        budget += k*length_sq
        u = d if j == 4 else (0, 0, 0)
        strain = (x*x, y*y, z*z, y*z, z*x, x*y)
        rows.append((Q(k, length_sq), u, strain))

    normal = [[sum(w*u[i]*u[j] for w, u, _ in rows) for j in range(3)] for i in range(3)]

    def stress(load):
        force = tuple(-sum(w*dot(s, load)*u[i] for w, u, s in rows) for i in range(3))
        displacement = solve(normal, force)
        traction = tuple(w * (dot(s, load) + dot(u, displacement)) / budget
                         for w, u, s in rows)
        return combine(traction, tuple(s for _, _, s in rows))

    return pin, stress((1, 1, 1, 0, 0, 0)), stress((0, 0, 0, 0, 0, 1))[-1]


def dirichlet():
    x = tuple(r**3 for r in (1, 2, 3))
    star(x, (16, 25, 64), (102, Q(51, 1729), 10608))
    star(x, (16, 36, 64), (-184, -Q(92, 1729), -19136))
    for abscissae in (x, (0, 1, 2), (-2, Q(-1, 3), Q(1, 5))):
        for y in product((-3, 0, Q(2, 7), 5), repeat=3):
            star(abscissae, y)
    _, hydro, shear = response(tuple(Q(i, 6) for i in (1, 1, 2, 2)), Q(1, 2), Q(1, 3))
    pin, new_hydro, new_shear = response(tuple(Q(i, 8) for i in (1, 1, 3, 3)),
                                         Q(88, 115), Q(66, 115))
    certify(check_material, reference=hydro+(shear,), apex=pin,
            isotropic=new_hydro, shear=new_shear, bulk=sum(new_hydro[:3]),
            advantage=new_shear-shear)


def check_count(c):
    if c["sizes"] != {c["vertices"]}:
        raise Refusal("sizes")
    if c["counts"] != {c["formula"]}:
        raise Refusal("counts")


def counting():
    """Propagate stipulated fiber sizes under all interleavings of attachments."""
    dp = {}
    for k, j, r in product(range(5), repeat=3):
        index = (k, j, r)
        states = {(5, 4)} if sum(index) == 0 else set()
        for axis, (vertices, choices) in enumerate(((4, 64), (5, 144), (1, 2))):
            if index[axis]:
                prev = list(index)
                prev[axis] -= 1
                states.update((n+vertices, m*choices) for n, m in dp[tuple(prev)])
        dp[index] = states
        certify(check_count, sizes={n for n, _ in states}, vertices=5+4*k+5*j+r,
                counts={m for _, m in states}, formula=4*64**k*144**j*2**r)


# Keep this manifest independent of AST discovery. A deleted source comparison
# must fail the audit even if a caller removes the whole conditional statement.
REQUIRED = set("""
polarization heights reflected_bars center cleared gap multiplicity jacobian_sq
orientation cayley regular face_det squared_heights branches abs_jacobian
null_det observations missing_values arms split_sq split_orientation singular old_det new_det
balance harmonic minimum excess nonnegative optima vanishes moment tau interval
concave slope_order cad coefficient cross gravity reference apex isotropic
shear bulk advantage sizes counts
""".split())

SAMPLES = {}
TOTALS = {}


def certify(check, **observed):
    check(observed)
    SAMPLES.setdefault(check.__name__, observed)
    TOTALS[check.__name__] = TOTALS.get(check.__name__, 0) + 1


def perturb(v):
    """Alter one measured scalar, holding the entire prediction fixed."""
    if type(v) is tuple:
        return (perturb(v[0]),) + v[1:]
    if type(v) is set:
        return {perturb(next(iter(v)))}
    if type(v) is bool:
        return not v
    return v + (1 if v >= 0 else -1)


def outcome(check, witness):
    try:
        check(witness)
    except Refusal as failure:
        return failure.args[0]
    return None


def mutations():
    """Mutate every actual refusal. A crash never counts as a kill.

    Each bad transcript must trip only its designated comparison. Its deletion
    must make that same transcript pass, and inversion must also reject the good
    control at exactly that site. Discover the sites from source, not a count.
    """
    source = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(source)
    sites = set()
    for fn in tree.body:
        if not isinstance(fn, ast.FunctionDef) or not fn.name.startswith("check_"):
            continue
        good = SAMPLES[fn.name]
        original = globals()[fn.name]
        for i, gate in enumerate(fn.body):
            key = gate.body[0].exc.args[0].value
            if key in sites:
                raise RuntimeError(f"duplicate guard {key}")
            sites.add(key)
            boundaries = {"bulk": 1, "advantage": 0, "nonnegative": -1}
            changed = boundaries.get(key, perturb(good[key]))
            bad = {**good, key: changed}
            if outcome(original, bad) != key:
                raise RuntimeError(f"ineffective negative control {key}")
            inverted = ast.If(ast.UnaryOp(ast.Not(), gate.test), gate.body, [])
            for mutated, valid_result in ((ast.Pass(), None), (inverted, key)):
                fn.body[i] = mutated
                module = ast.fix_missing_locations(ast.Module([fn], []))
                scope = {"Q": Q, "Refusal": Refusal}
                exec(compile(module, "<mutation>", "exec"), scope)
                mutant = scope[fn.name]
                if outcome(mutant, good) != valid_result or outcome(mutant, bad) is not None:
                    raise RuntimeError(f"mutation not isolated at {key}")
            fn.body[i] = gate
    if len(sites) != sum(isinstance(node, ast.Raise) and
                         isinstance(node.exc, ast.Call) and
                         isinstance(node.exc.func, ast.Name) and
                         node.exc.func.id == "Refusal" for node in ast.walk(tree)):
        raise RuntimeError("an untested refusal exists")
    if sites != REQUIRED:
        raise RuntimeError(f"guard manifest mismatch: {sorted(sites ^ REQUIRED)}")
    return len(sites)


def main():
    geometry()
    dirichlet()
    counting()
    n = mutations()
    print(f'Geometry PASS  placements={TOTALS["check_face"]} split charts={TOTALS["check_split"]}'
          '  FCC={0,2} support={17,41} null={1,7,13}')
    print(f'Dirichlet PASS  triples={TOTALS["check_star"]}  9K=1056/1073 C66=176/3219')
    print(f'Conditional counting PASS  parameter triples={TOTALS["check_count"]}')
    print(f'Mutation suite PASS  guards={n}  killed={2*n}/{2*n} (100%)  survivors=0')


if __name__ == "__main__":
    main()
