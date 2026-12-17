"""Rebuild the AeST certificate with exact Laurent polynomials and fractions."""

import json
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod


checks = Counter()


def check(group, condition, detail):
    if not condition:
        raise ValueError(f"{group}: {detail}")
    checks[group] += 1


class Poly:
    """Sparse rational Laurent polynomials. Only monomials are inverted."""

    def __init__(self, terms):
        self.terms = {m: Q(c) for m, c in terms.items() if c}

    @staticmethod
    def lift(value):
        if isinstance(value, Poly):
            return value
        if not isinstance(value, (int, Q)):
            raise TypeError(value)
        return Poly({(): value})

    def __eq__(self, other):
        return self.terms == self.lift(other).terms

    def __add__(self, other):
        terms = self.terms.copy()
        for m, c in self.lift(other).terms.items():
            terms[m] = terms.get(m, 0) + c
        return Poly(terms)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        terms = Counter()
        for m, c in self.terms.items():
            for n, d in self.lift(other).terms.items():
                exps = Counter(dict(m))
                exps.update(dict(n))
                key = tuple(sorted((i, e) for i, e in exps.items() if e))
                terms[key] += c*d
        return Poly(terms)

    __rmul__ = __mul__

    def __pow__(self, n):
        if n < 0:
            (item,) = self.terms.items()
            m, c = item
            return Poly({tuple((i, n*e) for i, e in m): c**n})
        return prod([self]*n, start=self.lift(1))

    def __truediv__(self, other):
        return self * self.lift(other)**-1

    def __rtruediv__(self, other):
        return other * self**-1


def symbols(names):
    return [Poly({((s, 1),): 1}) for s in names.split()]


def det(matrix):
    n = len(matrix)
    total = 0
    for perm in permutations(range(n)):
        inversions = sum(perm[i] > perm[j] for i in range(n) for j in range(i+1, n))
        total += (-1)**inversions * prod(matrix[i][j] for i, j in enumerate(perm))
    return total


def energy(r, B, lam, chi, p, charge, sign=1):
    b = 2-B
    gamma, phi = p/8, charge/(4*r)
    field = ((p+charge)/(2*r)-b*chi)/B
    lag = 4*gamma**2 + r*(-2*phi**2 + B*field**2 + sign*2*b*field*chi
                           - b*(1+lam)*chi**2)
    return p*(gamma+phi) + (p+charge)*(field-phi) - lag


def polarise(r, B, lam, sign=1):
    def value(e):
        return energy(r, B, lam, *e, sign=sign)

    basis = [tuple(Q(i == j) for i in range(3)) for j in range(3)]
    return [[value(tuple(x+y for x, y in zip(e, f)))-value(e)-value(f)
             for f in basis] for e in basis]


def hessian(r, B, lam):
    b, d, v = 2-B, 2+B*lam, 1/(2*B*r)
    return [[2*r*b*d/B, -b/B, -b/B],
            [-b/B, Q(1, 8)+v, v],
            [-b/B, v, v-1/(4*r)]]


def moments(h):
    return sum(row[i] for i, row in enumerate(h)), sum(x*x for row in h for x in row)


def symbolic():
    r, B, lam = symbols("r B lambda")
    b, d = 2-B, 2+B*lam
    S, T = b*r*lam-4*(1+lam), r*d+4*(1+lam)
    h = hessian(r, B, lam)
    check("symbolic", polarise(r, B, lam) == h, "Legendre polarisation")
    e = symbols("chi p P")
    check("symbolic", 2*energy(r, B, lam, *e) ==
          sum(e[i]*h[i][j]*e[j] for i, j in product(range(3), repeat=2)), "energy")
    A, L, U = h[0]
    D, V = h[1][1:]
    W = h[2][2]
    minor = A*D-L**2
    check("symbolic", minor == b*T/(4*B), "fast minor")
    check("symbolic", det(h) == b*S/(16*B*r), "determinant")
    check("symbolic", D*W-V**2 == (b*r-4)/(32*B*r**2), "momentum minor")
    adj_term = D*U**2 - 2*L*U*V + A*V**2
    check("symbolic", 4*r*T*(minor*W-adj_term) == minor*S, "Schur complement")
    chi, p, charge = e
    check("symbolic", 2*A*minor*energy(r, B, lam, *e) ==
          minor*(A*chi+L*p+U*charge)**2 + (minor*p+(A*V-L*U)*charge)**2
          + A*det(h)*charge**2, "diagonal congruence")

    M = [[8*B*r*z for z in row] for row in h]
    X, Y, Z, w = M[0][0], M[1][1], M[2][2], b*r
    tr, f = moments(M)
    check("symbolic", tr == 16*r**2*b*d+B*r+4+2*b, "trace")
    check("symbolic", 2*f-tr**2 == (X-Y-Z)**2 + 512*(w-B/128)**2
          + B*(32-B/32), "strict two-moment gap")
    check("symbolic", (tr**2-f)/2 == X*(Y+Z)-128*w**2+2*B*(w-4), "second invariant")
    check("symbolic", S == (w-4)*lam-4, "crossing orientation")
    check("symbolic", d == 1+b/2+B*(lam+Q(1, 2)), "positive fast factor")


def sharpness():
    # Normalised variables on and above the Schur surface.
    x, y, L, X, t, c = symbols("x y L X t c")
    # L = 1+x. Clear L and (1+y) separately to keep denominators monomial.
    z, = symbols("z")
    w = 4*z
    B, b = 2*x/L, 2/L
    r = 2*z*L
    check("sharpness", 16*r*(2+B/y) == 64*z*(L+x/y), "X at binding")
    check("sharpness", (B*r+4+2*b)/w == x+(1+1/L)/z, "normalised trace")
    check("sharpness", 2*B*4*y/w**2 == x*y/(L*z**2), "normalised offset")
    check("sharpness", (X+t)**2-132*(X*t-c) == (X-65*t)**2+132*(c-32*t**2),
          "discriminant")
    check("sharpness", (2-x)*(1+x)*(1+y)-(2+x) == (1+x)*(2-x)*y-x**2,
          "trace deficit")
    check("sharpness", (1+x)*(2-x) == 2+x*(1-x), "small x")
    check("sharpness", (x+1)*x-(x+Q(1, 4))**2 == x/2-Q(1, 16), "large x")
    check("sharpness", 64*(1+Q(18, 5)) > 130*Q(9, 4)
          and Q(18, 5)**2 < Q(40, 3), "intermediate bound")
    check("sharpness", (1+y)*(1+x+x/y) == 1+2*x+(1+x)*y+x/y, "AM-GM inputs")
    check("sharpness", 64*(1+2*x+2*(x+Q(1, 4)))-130*(x+Q(3, 2))
          == 27+126*(x-1), "large x margin")
    check("sharpness", (2*x+5/(3*x))**2-Q(40, 3) == (2*x-5/(3*x))**2,
          "intermediate AM-GM")
    check("sharpness", 32*(2-t)*(2+t)-x*y/(L*z**2)
          == (128-x*y/(L*z**2))-32*t**2, "large y margin")
    check("sharpness", Q(130*2-128, (130+2)**2) == Q(1, 132), "surface limit")
    for m in (16, 64, 256, 1024):
        r = B = Q(1, m)
        lam = (1/(2*(2-B)*r**2)-2)/B
        h = hessian(r, B, lam)
        tr, f = moments(h)
        check("sharpness", lam > 0 and det(h) < 0 and 8*B*r*h[0][0] == 8
              and 0 < 2-tr**2/f < Q(2, m), "cone limit")
        y = Q(1, m)
        x = 33*y/32
        B, r = 2*x/(1+x), 2*(1+y)*(1+x)
        for delta in (0, 1):
            h = hessian(r, B, 1/y+delta)
            tr, f = moments(h)
            check("sharpness", (det(h) == 0 if delta == 0 else det(h) > 0)
                  and 0 < Q(66, 65)-tr**2/f < y, "sharp family")


def inertia(h):
    """Symmetric elimination on the cone. Only the final pivot may vanish."""
    if h != [list(row) for row in zip(*h)]:
        raise ValueError("asymmetric input")
    a = h[0][0]
    d = h[1][1]-h[0][1]**2/a
    e = h[1][2]-h[0][1]*h[0][2]/a
    s = h[2][2]-h[0][2]**2/a-e**2/d
    pivots = (a, d, s)
    return (sum(p > 0 for p in pivots), sum(p < 0 for p in pivots),
            sum(p == 0 for p in pivots)), s


def grid():
    rs = [Q(1, 2), 1, 2, 5, 7, 8, 9, 16]
    bs = [Q(1, 2), 1, Q(3, 2)]
    ls = [Q(-1, 2), 0, 1, 2]
    census, rounded, gaps = Counter(), Counter(), []
    for row in product(rs, bs, ls):
        r, B, lam = map(Q, row)
        h = polarise(r, B, lam)
        check("grid", h == hessian(r, B, lam), row)
        S = (2-B)*r*lam-4*(1+lam)
        T = r*(2+B*lam)+4*(1+lam)
        signature, s = inertia(h)
        check("grid", signature == (2+(S > 0), int(S < 0), int(S == 0)), row)
        check("grid", s == S/(4*r*T), row)
        tr, f = moments(h)
        R = tr**2/f
        check("grid", 0 < R < 2 and (S < 0 or 1 < R < Q(66, 65)), row)
        gaps.append((signature[0]-R, row, tr, f))
        census[",".join(map(str, signature))] += 1
        rounded[str(1+int(R > 1))] += 1
    gap, point, tr, f = min(gaps)
    check("grid", census == {"2,1,0": 78, "2,0,1": 2, "3,0,0": 16}, "census")
    check("grid", (gap, point, tr, f) ==
          (Q(169, 305), (Q(1, 2), Q(3, 2), 2), Q(21, 8), Q(305, 64)), "minimum")
    for B, lam in product(bs, (Q(1, 3), Q(1), Q(2), Q(17))):
        B = Q(B)
        root = 4*(1+lam)/((2-B)*lam)
        for shift in (-1, 0, 1):
            r = root + Q(shift, 10**30)
            h = polarise(r, B, lam)
            check("crossing", inertia(h)[0] == {
                -1: (2, 1, 0), 0: (2, 0, 1), 1: (3, 0, 0)}[shift], (r, B, lam))
    check("crossing", inertia(polarise(Q(8), Q(1), Q(1))) == ((2, 0, 1), 0), "r=8")
    return {"r": list(map(str, rs)), "B": list(map(str, bs)), "lambda": list(map(str, ls)),
            "inertia": census, "ceiling": rounded, "minimum": str(gap),
            "at_r_B_lambda": list(map(str, point)), "trace": str(tr), "trace_square_matrix": str(f)}


def controls():
    r, B, lam = Q(1, 2), Q(1, 2), Q(-1, 2)
    h = polarise(r, B, lam)
    pp = det([row[1:] for row in h[1:]])
    cs = (2-B)*(2+B*lam)/(4*B)
    check("control", (pp, cs) == (Q(-13, 16), Q(21, 16)), "momentum sign")
    check("control", h[1][1] > 0 and inertia(h)[0] == (2, 1, 0), "fast kinetic")
    edge = polarise(Q(3), Q(2), Q(1))
    check("control", edge[0] == [0, 0, 0] and det(edge) == 0, "B=2")
    for row in [(3, 3, 1), (1, 1, -3)]:
        h = polarise(*map(Q, row))
        check("control", h[0][0] < 0 and inertia(h)[0] == (1, 2, 0), row)
    h = polarise(Q(7), Q(1), Q(1))
    bad = polarise(Q(7), Q(1), Q(1), sign=-1)
    check("control", det(bad) != det(h), "mixed sign")
    h[0][2] += 1
    try:
        inertia(h)
    except ValueError as error:
        check("control", str(error) == "asymmetric input", "symmetry guard")
    else:
        raise ValueError("asymmetry accepted")
    # Two moments alone: same trace and squared norm, distinct positive counts.
    for diag, count in [((1, 1, 4), 3), ((0, 3, 3), 2)]:
        check("control", (sum(diag), sum(x*x for x in diag), sum(x > 0 for x in diag))
              == (6, 18, count), diag)
    # For u positive, t nonpositive and trace tau = u+t, these diagonals
    # below cover the two intervals of squared norms for R < 2.
    tau, d, t = symbols("tau d t")
    check("sharpness", (tau+d)**2+d**2-tau**2 == 2*d*(tau+d), "one positive")
    check("sharpness", ((tau+d)/2)**2+((tau-d)/2)**2 == (tau**2+d**2)/2,
          "two positives")
    check("sharpness", (tau-t)**2+t**2-tau**2 == -2*t*(tau-t), "upper endpoint")
    return {"momentum_det": str(pp), "speed_squared": str(cs),
            "wrong_sign_det": str(det(bad)), "binding_r_at_unit_couplings": 8}


def response():
    a, B, k, r, q, H, W, C, Cd = symbols("a B k r q H W C Cd")
    check("jeans", det([[8*a**3, 0], [0, 2*a*B*k**2]]) == 16*a**4*B*k**2,
          "velocity block")
    # Identical K, different spatial pencils. Only their zeros matter here.
    for stiffness, k4 in [(1, a), (a, 1)]:
        potential = [[stiffness*k**4/a**4-a**-3, 0], [0, 1]]
        check("jeans", a**4*det(potential) == stiffness*(k**4-k4), "quartic balance")
    for z in (Q(0), Q(1, 2), Q(15), Q(1100)):
        scale = 1/(1+z)
        k4 = scale**4*(1+z)**3
        check("jeans", k4*(1+z) == 1 and (z == 0 or k4 != k4/scale), z)
    # Rows are coefficients in (D, m, Z, chi). Keep C and Cdot independent.
    rows = []
    Hdot, Hddot = -W/2, symbols("Hddot")[0]
    for i in range(4):
        D, m, Z, chi = (Q(i == j) for j in range(4))
        phi = -(D+3*H*m)/(2*r)
        phid = -H*phi+m/2
        p = C*(D+r*Z)
        Dd = -3*H*(D+p)+3*W*phid-r*m
        md = -3*H*m+p+W*phi
        Zd = (-H+1+q)*Z+(4*q-3*(1+q))*chi
        pd = Cd*(D+r*Z)+C*(Dd-2*H*r*Z+r*Zd)
        # Differentiate both constraints, retaining rdot = -2 H r.
        check("response", Dd+3*Hdot*m+3*H*md+2*r*(phid-2*H*phi) == 0,
              "density constraint propagation")
        phidd = -Hdot*phi-H*phid+md/2
        check("response", 2*(phidd+4*H*phid+(2*Hdot+3*H**2)*phi) == p,
              "Einstein trace")
        phiddd = (pd/2-4*H*phidd-(6*Hdot+3*H**2)*phid-(2*Hddot+6*H*Hdot)*phi)
        recovered_Z = (p/C-D)/r
        residual = pd-Cd*(D+r*recovered_Z)-C*(Dd+r*(1+q-3*H)*recovered_Z)
        check("response", recovered_Z == Z and residual == C*r*(q-3)*chi,
              "reconstruction")
        rows.append([D, m, p, pd, phi, phid, phidd, phiddd])
    J = C**2*r**2*(q-3)
    check("response", det([row[:4] for row in rows]) == J, "pressure derivative")
    check("response", det([row[4:6]+row[2:4] for row in rows]) == -J/(4*r),
          "potential derivatives")
    check("response", det([row[4:] for row in rows]) == -J/(16*r), "metric jet")
    check("response", (4*q-3*(1+q)) == q-3, "fourth coupling")
    check("response", rows[2][2] == C*r and rows[3][2] == 0
          and rows[3][3] == C*r*(q-3), "hidden directions")
    for q0 in (Q(1, 100), Q(1, 800)):
        gain = q0/(1+q0)*36
        check("response", gain > 0 and gain*(q0-3) < 0, "tracking")
    return {"pressure_jacobian": "C^2 r^2 (q-3)", "jeans_ratio_fourth_power_z1100": "1/1101"}


def crossing():
    # Cold initial velocities. Push the uniform label density through x=l+u(l).
    results = []
    l, u = symbols("l u")
    check("fold", l+(l**3/u**2-2*l) == l*(l-u)*(l+u)/u**2, "three branches")
    check("fold", l**4/(4*u**2)-l**2/2 + u**2/4 ==
          (l**2-u**2)**2/(4*u**2), "tied minimisers")
    for length in (Q(1), Q(2), Q(7, 3)):
        moments_out = [Q(0)]*3
        for label in (-length, Q(0), length):
            velocity = label**3/length**2-2*label
            jac = 3*label**2/length**2-1
            check("fold", label+velocity == 0 and jac != 0, "regular preimage")
            action = label**4/(4*length**2)-label**2/2
            check("fold", action == (-length**2/4 if label else 0), "action")
            for j in range(3):
                moments_out[j] += velocity**j/abs(jac)
        check("fold", moments_out == [2, 0, length**2], "moment defect")
        results.append(list(map(str, moments_out)))
    check("fold", len({m[2] for m in results}) == 3, "nonunique flux")
    return results


def main():
    symbolic()
    sharpness()
    result = {"grid": grid(), "controls": controls(), "tracking": response(),
              "fold_rho_j_second": crossing(), "bounds": {"cone_sup": "2", "S_ge_0_sup": "66/65"},
              "checks": checks, "total": sum(checks.values())}
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
