"""External proof audit, exact arithmetic oracle, and single-site mutation checks."""
import ast
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb, isqrt, prod
from pathlib import Path
import re
import subprocess
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "scripts/formulas.py"


class Mismatch(ValueError):
    """A specific mathematical check rejected a candidate value."""


def check(ok, label):
    if not ok:
        raise Mismatch(label)


def transpose(a):
    return tuple(zip(*a))


def matmul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True))
                       for col in transpose(b)) for row in a)


def add(a, b, t=1):
    return tuple(tuple(x+t*y for x, y in zip(row, col, strict=True))
                 for row, col in zip(a, b, strict=True))


def identity(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def det(a):
    """Pivoted exact elimination, independent of cofactor expansion."""
    rows = [list(map(F, r)) for r in a]
    value = F(1)
    for i in range(len(rows)):
        j = next((j for j in range(i, len(rows)) if rows[j][i]), None)
        if j is None:
            return F(0)
        if i != j:
            rows[i], rows[j] = rows[j], rows[i]
            value = -value
        pivot = rows[i][i]
        value *= pivot
        for row in rows[i+1:]:
            if row[i]:
                k = row[i]/pivot
                for j in range(i, len(rows)):
                    row[j] -= k*rows[i][j]
    return value


def minor(a, i, j):
    return tuple(tuple(x for k, x in enumerate(r) if k != j)
                 for l, r in enumerate(a) if l != i)


def frame(c):
    for t, p, a in product(range(2, 25), (3, 5, 7, 11, 13, 17, 31, 127, 257, 8191), range(1, 10)):
        n = (1 << t) * p**a
        check(c.survives(t, p, a) == (isqrt(n+n+1)**2 == n+n+1), "square")
    check(17**2 == 2*144+1 and c.survives(4, 3, 2), "square")
    base = ((1, 1), (1, -1))
    h = base
    for d in range(1, 5):
        h = c.tensor(h, base)
        n = len(h)
        walsh = tuple(tuple((-1)**((i & j).bit_count()) for j in range(n)) for i in range(n))
        check(tuple(map(tuple, h)) == walsh, "tensor")
        check(matmul(h, transpose(h)) == tuple(tuple(n*x for x in row) for row in identity(n)), "gram")
        check(c.lift(2, d) == (n, det(h)**2), "lift")
        if d >= 2:
            check(isqrt(2*n+1)**2 != 2*n+1, "extra")
    for n in (2, 4, 8, 12):
        g = tuple(tuple(n*v+1 for v in row) for row in identity(n+1))
        check(det(g) == c.bound(n), "bound")
        for i, j in [(0, 0), (0, 1), (2, 0), (n, n)]:
            check((-1)**(i+j)*det(minor(g, i, j)) == c.cofactor(n, i, j), "cofactor")
    y = tuple(tuple(1-2*int((i-j) % 13 in {0, 1, 3, 9}) for j in range(13)) for i in range(13))
    check(matmul(y, transpose(y)) == g and det(y)**2 == c.bound(12), "design")
    x = [r[:-1] for r in y]
    p = list(map(prod, x))
    check(sum(p)**2 == 25 and all(abs(v) in (0, 2, 12) for row in matmul(x, transpose(x))
                                  for v in row), "border")
    cube = [(1, *r) for r in product((-1, 1), repeat=3)]
    check(all(abs(sum(a*b for a, b in zip(r, s))) <= 2 for r, s in combinations(cube, 2)), "width four")


def distance(u, v):
    return sum((a-b)**2 for a, b in zip(u, v, strict=True))


def apex(c):
    for b, d, u, v, w, target, sc in [
        ((0, 6, 6), (4, 3, 3), (6, 0, 6), (6, 6, 0), (6, 0, 6), {0, 72}, (1152, 18, 18, 36)),
        ((0, 200, 0), (-63, 100, 84), (0, 0, 2), (4, 0, 3), (-4, 0, -3), {17, 41},
         (441000000, F(36, 25), 25, 29)),
    ]:
        pins = [(0, 0, 0), b, d]
        check(all(distance(x, v) == distance(x, w) for x in pins), "pins")
        g = det(matmul((b, d), transpose((b, d))))
        uv = det((b, d, u))*det((b, d, v))/g
        mu = distance(u, v)+2*uv
        check((g, det((b, d, u))**2/g, det((b, d, v))**2/g, mu) == sc, "heights")
        check(c.branches(mu, abs(uv)) == {distance(u, v), distance(u, w)} == target, "branch")
    signs = list(product((-1, 1), repeat=3))
    for s, h in product((-1, 1), [(1, 1, 1), (2, 3, 5), (0, 2, 3), (0, 0, 0)]):
        a, b, d = diag = tuple(s*x*x for x in h)
        feasible = {tuple(s*h[i]*h[j]*r[i]*r[j] for i, j in combinations(range(3), 2))
                    for r in signs}
        for e in signs:
            x, y, z = edges = tuple(k*h[i]*h[j] for k, (i, j) in zip(e, combinations(range(3), 2)))
            check(c.cycle(diag, edges) == (edges in feasible), "cycle")
            actual = det(((a, x, y), (x, b, z), (y, z, d)))
            check(c.residual_det(diag, edges) == actual, "residual")
            for r in signs:
                switched = c.switch(edges, r)
                check(prod(switched) == prod(edges) and
                      switched == tuple(v*r[i]*r[j] for v, (i, j) in zip(edges, combinations(range(3), 2))),
                      "switch")
        for i in range(3):
            # A zero component makes the cycle alone insufficient.
            if 0 in h:
                bad = list(next(iter(feasible)))
                bad[i] += 1
                check(not c.cycle(diag, bad), "cycle")
    check(len({c.switch((1, 1, 1), r) for r in signs}) == 4, "switch")
    for edges, value in [((1, 1, -1), -4), ((1, 0, 0), 0)]:
        check(not c.cycle((1, 1, 1), edges), "cycle")
        check(c.residual_det((1, 1, 1), edges) == value, "residual")
    check(c.cycle((0, 4, 9), (0, 0, -6)), "cycle")
    negative_gram = tuple(tuple(-v for v in row) for row in matmul(((1,),)*3, ((1, 1, 1),)))
    check(c.cycle((-1,)*3, (-1,)*3) and negative_gram == ((-1,)*3,)*3
          and min(negative_gram[i][i] for i in range(3)) < 0, "inertia")


def newton(xs, ys):
    col = list(ys)
    for k in range(1, len(xs)):
        col = [F(v-u, xs[i+k]-xs[i]) for i, (u, v) in enumerate(zip(col, col[1:]))]
    return col[0]


def sign(x):
    return (x > 0) - (x < 0)


def differences(c):
    for k in range(2, 9):
        xs = [F(i*i+i-5, 3) for i in range(k)]
        weights = c.weights(xs)
        for p in range(k+4):
            values = [x**p for x in xs]
            dd = newton(xs, values)
            check(dd == sum(a*b for a, b in zip(values, weights)), "weights")
            hom = sum(prod(v) for v in combinations_with_replacement(xs, p-k+1)) if p >= k-1 else 0
            check(dd == hom, "series")
        ys = [F((i+1)**k, i+2) for i in range(k)]
        top, loss, slopes = c.project(xs, ys)
        check(top == newton(xs, ys), "projection")
        fitted = [F(0)]
        actual = F(0)
        for i, s in enumerate(slopes):
            width = xs[i+1]-xs[i]
            fitted.append(fitted[-1]+s*width)
            actual += (ys[i+1]-ys[i]-s*width)**2/width
        check(newton(xs, fitted) == 0 and actual == loss, "projection")
        for d in range(1, k-1):
            check(sum((ys[i+1]-ys[i]-slopes[i]*(xs[i+1]-xs[i])) *
                      (xs[i+1]**d-xs[i]**d)/(xs[i+1]-xs[i]) for i in range(k-1)) == 0, "normal")
    val, loss, _ = c.project([1, 8, 27], [16, 25, 64])
    check(val*3458 == 102 and loss == F(5202, 1729), "projection")
    check(newton([1, 8, 27], [1, 4, 9])*3458 == -22, "shell")
    for p in range(2, 11):
        for q in range(1, p):
            for x, m in [(F(1, 3), 2), (3, 3), (5, F(3, 2))]:
                exact = x**p-m**p-p*m**(p-1)*(x-m)
                check(c.gap(p, x, m) == exact and (exact == 0) == (x == m), "gap")
                check(sum(prod(v) for v in combinations_with_replacement([m]*3, p-2))
                      == comb(p, 2)*m**(p-2), "confluence")
                a, b = q, p*m**(p-q)
                f = lambda t: a*t**p - b*t**q
                check(c.mixed(p, q, x, m) == f(x)-f(m) and (f(x) > f(m)) == (x != m), "mixed")
                for shift in (-1, 0, 1):
                    const = -f(m) + F(shift, 10**6)
                    check(sign(c.threshold(p, q, a, b, const)) == sign(shift), "threshold")
            left, right = 2**p-1, 3**p-2**p
            shell = left*(3**q-2**q) - right*(2**q-1)
            check(-p*2**(p-q)*shell == right*c.mixed(p, q, 1, 2) + left*c.mixed(p, q, 3, 2)
                  >= right+left, "shell separation")
            for u, v in [(-3, 7), (5, 2), (4, 9)]:
                exact = 3*F(u, v)**p+1-7*F(u, v)**q
                cleared = 3*u**p+v**p-7*u**q*v**(p-q)
                check(exact*v**p == cleared and sign(exact) == sign(cleared), "rational grid")


def mode_matrices(z, w, k):
    gain = lambda t: 7 + sum(F(a, t+b) for a, b in zip(w, z))
    moment = lambda i: sum(a*b**i for a, b in zip(w, z))
    x = [2*j+1 for j in range(k)]
    y = [2*j+2 for j in range(k)]
    lo = [[(gain(b)-gain(a))/(a-b) for b in y] for a in x]
    ha = [[moment(i+j) for j in range(k)] for i in range(k)]
    return x, y, lo, ha


def modes(c):
    # Include a negative residue and a zero exponential base in the Hankel test.
    for z, w in [([0, 2], [3, -1]), ([-3, 0, 4], [1, 2, 3])]:
        m = [sum(a*b**i for a, b in zip(w, z)) for i in range(2*len(z)+1)]
        h = [[m[i+j] for j in range(len(z)+1)] for i in range(len(z)+1)]
        check(det(minor(h, len(z), len(z))) == c.hankel(z, w), "hankel")
        check(det(h) == 0, "rank")
    for r in range(1, 6):
        z = [F(i*i+3, 3) for i in range(r)]
        w = [(-1)**i * (i+1) for i in range(r)]
        for poles, weights in [(z, w), (z, w[:-1]+[0]), (z[1:]+[z[-1]], w)]:
            x, y, lo, ha = mode_matrices(poles, weights, r)
            dl, dh = det(lo), det(ha)
            check(dh == c.hankel(poles, weights), "hankel")
            check(dl == c.loewner(poles, weights, x, y), "loewner")
            check(c.active(poles, weights) == bool(dl) == bool(dh), "active")
            _, _, lo, ha = mode_matrices(poles, weights, r+1)
            check(det(lo) == det(ha) == 0, "rank")
    x, y, lo, _ = mode_matrices([1, 2], [1, 2], 2)
    samples = [(3*t+4, (t+1)*(t+2)) for t in sorted(x+y)]
    check(samples == [(7, 6), (10, 12), (13, 20), (16, 30)], "samples")
    for t in x+y:
        check(c.two(t) == F(1, 1+t) + F(2, 2+t), "gain")
    den = lambda t: (t+1)*(t+2)
    cleared = [[lo[i][j]*den(u)*den(v) for j, v in enumerate(y)] for i, u in enumerate(x)]
    check(cleared == [[24, 38], [44, 70]] and det(cleared) == 8 and det(lo) == F(1, 5400), "two poles")


def path(factors, t):
    eye = identity(len(factors[0]))
    acc = eye
    for a in factors:
        acc = matmul(acc, add(eye, a, t))
    return acc


def unit(n, i, j):
    return tuple(tuple(int(x == i and y == j) for y in range(n)) for x in range(n))


def transport(c):
    eye = identity(2)
    a = ((0, 1), (-1, 0))
    u, v = ((1, -2, 1), (5, 2, 3)), ((1, 2), (4, 1), (0, -1))
    x, y, z = (unit(4, i, j) for i, j in [(0, 1), (1, 2), (0, 2)])
    bend = add(z, add(x, y), -1)
    for t in (F(1, 2), F(-3, 4), F(0), F(1), F(2)):
        q = c.chart(t)
        check(matmul(q, add(eye, a, t)) == add(eye, a, -t), "chart")
        check(matmul(q, transpose(q)) == matmul(transpose(q), q) == eye, "orthogonal")
        left, right = matmul(v, transpose(q)), matmul(q, u)
        check(matmul(left, right) == matmul(v, u)
              and matmul(transpose(right), right) == matmul(transpose(u), u)
              and matmul(left, transpose(left)) == matmul(v, transpose(v)), "transport")
        u0, v0 = t.numerator, t.denominator
        d = v0**2 + u0**2
        n = ((v0*v0-u0*u0, -2*u0*v0), (2*u0*v0, v0*v0-u0*u0))
        check(d > 0 and n == tuple(tuple(d*a for a in row) for row in q), "numerator")
        rotated = matmul(n, ((3,), (-4,)))
        check(sum(row[0]**2 for row in rotated) == 25*d*d, "norm")
        if t == 1:
            check(q == ((0, -1), (1, 0)), "turn")
        for d in range(2, 10):
            check(c.defect(t, d) == t**d-t, "chord")
        check(c.scalar(t) == path([((-2,),), ((-2,),)], t)[0][0], "scalar")
        check(path([((1,),)], t) == ((1+t,),), "affine")
        check(path([bend, y, x], t) == add(identity(4), z, c.reversed_entry(t)), "reversal")
    check(c.scalar(0) == c.scalar(1) == 1 and c.scalar(F(1, 2)) == 0, "scalar")
    for a in (bend, x, y):
        check(not any(map(any, matmul(a, matmul(a, a)))), "index")
    for n in range(2, 7):
        links = [unit(n, i, i+1) for i in range(n-1)]
        j = tuple(tuple(-int(b == a+1) for b in range(n)) for a in range(n))
        p = identity(n)
        for _ in range(n-1):
            p = matmul(p, j)
        check(any(map(any, p)) and not any(map(any, matmul(p, j))), "sharp")
        for t in (F(1, 3), F(1), F(-1)):
            check(path([j]+links, t) == identity(n), "chain")


# Each edit has a unique site and a named, independently computed rejection.
FAMILIES = {
    frame: [
        ("t - 1", "t + 1", "square"),
        ("a == 1", "a == 2", "square"),
        ("q - 1", "q - 3", "square"),
        ("q + 1", "q + 3", "square"),
        ("(4, 3, 2)", "(4, 3, 3)", "square"),
        ("n**n * (2*n + 1)", "n**n * (2*n - 1)", "bound"),
        ("n**(n-1)", "n**(n-2)", "cofactor"),
        ("i == j", "i != j", "cofactor"),
        ("(i == j) - 1", "(i == j) + 1", "cofactor"),
        ("2 * h**d", "h**d", "lift"),
        ("n, n**n", "n, n**(n+1)", "lift"),
        ("a*b for a in x", "a*a for a in x", "tensor"),
    ],
    apex: [
        ("x*x == a*b", "True", "cycle"),
        ("y*y == a*c", "True", "cycle"),
        ("z*z == b*c", "True", "cycle"),
        ("x*y*z == a*b*c", "abs(x*y*z) == abs(a*b*c)", "cycle"),
        ("+ 2*x*y*z", "- 2*x*y*z", "residual"),
        ("- a*z*z", "- a*y*y", "residual"),
        ("- b*y*y", "- b*x*x", "residual"),
        ("- c*x*x", "+ c*x*x", "residual"),
        ("i*j*x", "i*x", "switch"),
        ("i*k*y", "i*j*y", "switch"),
        ("j*k*z", "i*k*z", "switch"),
        ("mu - 2*h", "mu - h", "branch"),
        ("mu + 2*h", "mu + h", "branch"),
    ],
    differences: [
        ("prod(x-y", "prod(y-x", "weights"),
        ("a*b for a, b in zip(w, ys)", "a+b for a, b in zip(w, ys)", "projection"),
        ("-sum(w[:i+1])", "sum(w[:i+1])", "projection"),
        ("h*u*u", "h*h*u*u", "projection"),
        ("c*c/b", "c*c*b", "projection"),
        ("c*t/b", "c*t*b", "projection"),
        ("(i+1)*m**i", "(i+2)*m**i", "gap"),
        ("x**(p-2-i)", "x**(p-1-i)", "gap"),
        ("(x-m)**2 * q", "(x-m)**3 * q", "gap"),
        ("q*(p-1-j)", "q*(p-j)", "mixed"),
        ("max(0,q-1-j)", "max(0,q-j)", "mixed"),
        ("m**(p-2-j)", "x**(p-2-j)", "mixed"),
        ("(p*c)**(p-q)", "(p*c)**p", "threshold"),
        ("(q*b)**q", "(p*b)**q", "threshold"),
    ],
    modes: [
        ("b-a for i, a", "b+a for i, a", "hankel"),
        ("xs[i+1:]", "xs[i+2:]", "hankel"),
        ("prod(w)*vand(z)**2\n", "prod(w)*vand(z)\n", "hankel"),
        ("return prod(w)*", "return sum(w)*", "hankel"),
        ("prod(t+a", "prod(t+2*a", "loewner"),
        ("for t in x+y", "for t in x+x", "loewner"),
        ("vand(z)**2*vand(x)", "vand(z)*vand(x)", "loewner"),
        ("vand(x)*vand(y)", "vand(x)+vand(y)", "loewner"),
        ("F(prod(w)*", "F(sum(w)*", "loewner"),
        ("all(w)", "any(w)", "active"),
        ("len(set(z))", "len(z)", "active"),
        ("3*t+4", "3*t+3", "gain"),
    ],
    transport: [
        ("1-t*t", "1+t*t", "chart"),
        ("1+t*t)\n    b", "2+t*t)\n    b", "chart"),
        ("F(2*t,", "F(t,", "chart"),
        ("(a, -b)", "(a, b)", "chart"),
        ("(b, a))", "(-b, a))", "chart"),
        ("return -t*", "return t*", "chord"),
        ("range(degree-1)", "range(degree)", "chord"),
        ("t**k for k", "t**(k+1) for k", "chord"),
        ("return t*(1-t)", "return t*(1+t)", "reversal"),
        ("1-4*t+4*t*t", "1-4*t-4*t*t", "scalar"),
        ("1-4*t+4*t*t", "1-2*t+4*t*t", "scalar"),
    ],
}


def load_formulas(text):
    tree = ast.parse(text, filename=SOURCE.name)
    check(not any(isinstance(node, ast.Assert) for node in ast.walk(tree)), "bare assertion")
    env = {}
    exec(compile(tree, SOURCE.name, "exec"), env)
    return SimpleNamespace(**env), ast.dump(tree)


def oracle():
    source = SOURCE.read_text(encoding="utf8")
    base, original = load_formulas(source)
    seen = {original}
    for test in FAMILIES:
        test(base)
    print("Exact witnesses and controls passed for all five families")
    for test, changes in FAMILIES.items():
        for before, after, label in changes:
            check(source.count(before) == 1, f"nonunique edit {before!r}")
            mutant, key = load_formulas(source.replace(before, after))
            check(key not in seen, f"duplicate mutation {before!r}")
            seen.add(key)
            try:
                test(mutant)
            except Mismatch as exc:
                check(exc.args == (label,), f"unrelated failure {before!r} raised {exc}")
            else:
                raise Mismatch(f"survived {before!r} -> {after!r}")
        print(f"{test.__name__} mutations killed {len(changes)}/{len(changes)}")
    total = len(seen)-1
    check(total >= 50, "mutation count")
    print(f"R5 structural mutations killed {total}/{total}")


def audited_lean():
    name = "BedrockTheorems"
    modules = [ROOT / (name+".lean"), *sorted((ROOT/name).glob("*.lean"))]
    expected = {p.relative_to(ROOT).with_suffix("").as_posix().replace("/", ".") for p in modules}
    for p in modules:
        src = p.read_text(encoding="utf8")
        check(not re.search(r"\b(axiom|sorry|admit|native_decide|unsafe|implemented_by)\b", src), p.name)
        imports = re.findall(r"(?m)^\s*(?:public\s+)?import[ \t]+(.+)$", src)
        check(imports and set(imports) <= expected | {"Init"}, f"unexpected import in {p.name}")
    # Rebuild a clean checkout or an edited module before inspecting its proofs.
    def needs_build(p):
        compiled = ROOT / ".lake/build/lib/lean" / p.relative_to(ROOT).with_suffix(".olean")
        return not compiled.is_file() or p.stat().st_mtime_ns > compiled.stat().st_mtime_ns

    if any(map(needs_build, modules)):
        subprocess.run(["bash", "scripts/build.sh"], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
    cmd = ["flock", "-w", "900", "/tmp/astra_lean_pool.lock", "env", "LEAN_NUM_THREADS=1",
           "LEAN_PATH=.lake/build/lib/lean", "lean", "-j1", "-DwarningAsError=true", "scripts/Audit.lean"]
    audit = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, text=True, check=False)
    if audit.returncode:
        raise Mismatch(audit.stdout)
    log = audit.stdout
    found = re.findall(r"^MODULE (.+)$", log, re.M)
    check(set(found) == expected and len(found) == len(expected), "incomplete module coverage")
    thms = re.findall(r"^THEOREM (.+)$", log, re.M)
    names = re.findall(r"^'(.+)' does not depend on any axioms$", log, re.M)
    check(Counter(thms) == Counter(names) and len(thms) == len(set(thms)), "incomplete #print axioms")
    summary = re.findall(r"^(\d+) declarations, (\d+) theorems, axioms \[\], (\d+) Prop binders, 0 unused$",
                         log, re.M)
    check(len(summary) == 1 and int(summary[0][1]) == len(thms) > 0, "incomplete binder audit")
    check("depends on axioms:" not in log and "error:" not in log, "unexpected audit failure")
    for short in ("hadamardPower", "classify", "barbaCofactor", "consistency", "polynomialKernel",
                  "shellMargin", "loewner_factor", "hankel_drop", "chordNilpotent", "cayleyPath"):
        check(any(t.endswith("."+short) for t in thms), "missing theorem "+short)
    decls, count, props = summary[0]
    print(f"{len(found)} modules, {decls} declarations, {count} theorems")
    declared = [t for p in modules for t in re.findall(r"(?m)^(private )?theorem ", p.read_text())]
    print(f"{len(declared)} source theorems, {declared.count('')} public")
    print(f"#print axioms [] on {count}/{count}, {props} Prop binders, 0 unused")


def main():
    for p in sorted((ROOT/"scripts").glob("*.py")):
        check(not any(isinstance(x, ast.Assert) for x in ast.walk(ast.parse(p.read_text(encoding="utf8")))),
              "bare assertion in "+p.name)
    oracle()
    audited_lean()


if __name__ == "__main__":
    main()
