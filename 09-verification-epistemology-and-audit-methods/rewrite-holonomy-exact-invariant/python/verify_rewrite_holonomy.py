"""Reconstruct the exact affine certificate. Only --write changes the file."""

import argparse
import json
import math
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path

TARGET = Path(__file__).resolve().parents[1] / "certificate.json"
D = 2**54


def require(condition, message):
    if not condition:
        raise ValueError(message)


def add(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def act(a, x):
    return tuple(sum(u*v for u, v in zip(row, x, strict=True)) for row in a)


def mul(a, b):
    return tuple(zip(*(act(a, col) for col in zip(*b, strict=True)), strict=True))


@dataclass(frozen=True)
class Affine:
    a: tuple
    b: tuple

    def __matmul__(self, other):
        return Affine(mul(self.a, other.a), add(act(self.a, other.b), self.b))

    def __sub__(self, other):
        return Affine(tuple(map(sub, self.a, other.a)), sub(self.b, other.b))

    def at(self, x):
        return add(act(self.a, x), self.b)

    def entries(self):
        return [e for row, v in zip(self.a, self.b, strict=True) for e in (*row, v)]

    def clear(self):
        values = self.entries()
        d = math.lcm(*(v.denominator for v in values))
        return [d, *(v.numerator * (d // v.denominator) for v in values)]


def step(n, row, col, k):
    a = tuple(tuple(int(i == j) + (k if (i, j) == (row, col) else 0)
                    for j in range(n)) for i in range(n))
    b = tuple(k if (i, n) == (row, col) else 0 for i in range(n))
    return Affine(a, b)


def identity(n):
    return step(n, 0, 0, 0)


def path(ts):
    result = identity(len(ts[0].b))
    for t in reversed(ts):
        result = t @ result
    return result


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def determinant(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**i * e * determinant(tuple(row[:i] + row[i+1:] for row in a[1:]))
               for i, e in enumerate(a[0]))


def invariants(t):
    a = t.a
    d = determinant(a)
    p = trace(a)
    q = trace(mul(a, a))
    if len(a) == 2:
        require(2*d == p*p - q, "quadratic determinant")
    else:
        r = trace(mul(mul(a, a), a))
        require(6*d == p**3 - 3*p*q + 2*r, "cubic determinant")
    return p, d


def gauge(n):
    diag = step(n, 0, 0, Q(1, 2))
    inv = step(n, 0, 0, Q(-1, 3))
    return diag @ step(n, 1, 0, 1), step(n, 1, 0, -1) @ inv


def square(t, u):
    eye = identity(len(t.b))
    comm = t @ u - u @ t
    lhs = act((t - eye).a, u.b)
    rhs = act((u - eye).a, t.b)
    require(comm.b == sub(lhs, rhs), "boundary")
    require((not any(comm.entries())) == (mul(t.a, u.a) == mul(u.a, t.a) and lhs == rhs),
            "square criterion")
    return comm


def cases():
    for n in (2, 3):
        for k in (-3, -2, -1, 1, 2, 3):
            t, r = step(n, 0, 1, k), step(n, 0, 1, -k)

            def cycle(i, j, x):
                return [t, step(n, i, j, x), r, step(n, i, j, -x)]

            yield "parallel", k, cycle(0, 1, 2), False
            yield "fixed_shift", k, cycle(0, n, 2), False
            yield "boundary", k, cycle(1, n, 2), True
            yield "opposite", k, cycle(1, 0, 1), True
            yield "power", k, [t] * (abs(k)+1), True
            yield "fraction", k, [step(n, 1, 0, Q(k, 5)), step(n, 0, n, Q(1, 3))], True
            yield "singular", k, [step(n, 1, 1, -1), t, step(n, 1, n, k)], True
            if n == 3:
                yield "central", k, cycle(1, 2, 1), True
    yield "cancellation", 1, [
        step(3, 0, 0, Q(1, D)), step(3, 0, 1, 1), step(3, 0, 0, Q(-1, D+1)), step(3, 0, 1, -1)
    ], True


def record(kind, k, ts, label):
    n = len(ts[0].b)
    eye = identity(n)
    g, r = gauge(n)
    require(g @ r == eye == r @ g, "basis inverse")
    loop = path(ts)
    encoded = path([g @ t @ r for t in ts])
    require(encoded == g @ loop @ r, "path conjugation")
    p, d = invariants(loop)
    require(invariants(encoded) == (p, d) and (encoded == eye) == (loop == eye), "gauge")
    comm = square(*ts[:2])
    if len(ts) == 4 and kind != "power":
        require(ts[0] @ ts[2] == eye == ts[1] @ ts[3], "cycle inverses")
        require((loop == eye) == (not any(comm.entries())), "group commutator")
    if kind == "power":
        require(loop == step(n, 0, 1, k*len(ts)), "linear accumulation")
    if kind == "central":
        require(loop == step(n, 0, 2, k), "central obstruction")
    if kind == "boundary":
        require(loop == step(n, 0, n, 2*k), "translation obstruction")
    drift = loop - eye
    den, *coeff = drift.clear()
    energy = sum(x*x for x in coeff)
    require(Q(energy, den*den) == sum(x*x for x in drift.entries()), "clearing")
    probes = [(0,)*n, *eye.a]
    require(any(loop.at(x) != x for x in probes) == label == (energy >= 1), "separation")
    return dict(kind=kind, n=n, k=k, passes=[t.clear() for t in ts], square=comm.clear(),
                loop=loop.clear(), gauge=encoded.clear(), trace=[p.numerator, p.denominator],
                det=[d.numerator, d.denominator], energy=energy, drift=label)


def control(row, ts):
    def rounded(t):
        return Affine(tuple(tuple(map(float, v)) for v in t.a), tuple(map(float, t.b)))

    fp = path([rounded(t) for t in ts]) - identity(3)
    rounded_energy = sum(x*x for x in fp.entries())
    direct = sum(float(x)**2 for x in (path(ts) - identity(3)).entries())
    require(row["loop"] == step(3, 0, 1, Q(1, D)).clear(), "small shear")
    require(row["square"] == (path(ts)-identity(3)).clear(), "small bracket")
    require(row["energy"] == 1 and rounded_energy == 0.0 and direct == 2.0**-108, "control")
    return dict(composed_energy=rounded_energy, direct_energy=direct.hex())


def generate():
    rows = []
    for kind, k, ts, label in cases():
        row = record(kind, k, ts, label)
        rows.append(row)
        if kind == "cancellation":
            binary64 = control(row, ts)
    good = [r["energy"] for r in rows if not r["drift"]]
    bad = [r["energy"] for r in rows if r["drift"]]
    wins = sum(a < b for a in good for b in bad)
    require(wins == len(good)*len(bad) > 0, "strict ranking")
    return dict(version=1, rows=rows, faithful=len(good), drifting=len(bad),
                wins=wins, pairs=len(good)*len(bad), binary64=binary64)


def dump(data):
    return (json.dumps(data, separators=(",", ":"), allow_nan=False) + "\n").encode()


def verify(raw, expected):
    data = json.loads(raw)
    require(data == expected, "different certificate values")
    require(raw == dump(expected), "noncanonical serialization")


def mutants(expected):
    rows = expected["rows"]
    for i, row in enumerate(rows):
        for name, value in row.items():
            if name == "passes":
                changed = value[::-1] if value != value[::-1] else value[:-1]
            elif type(value) is list:
                changed = [*value[:-1], value[-1]+1]
            elif type(value) is str:
                changed = value + "_"
            elif type(value) is bool:
                changed = not value
            else:
                changed = value + 1
            yield dump({**expected, "rows": [*rows[:i], {**row, name: changed}, *rows[i+1:]]})
        # Erase the first nonzero defect, including the tiny off-diagonal.
        for field in ("square", "loop", "gauge"):
            block = row[field]
            target = [block[0]] + [0]*(len(block)-1)
            if field != "square":
                for j in range(row["n"]):
                    target[1 + j*(row["n"]+2)] = block[0]
            changes = [i for i, (x, y) in enumerate(zip(block, target, strict=True)) if x != y]
            if changes:
                changed = block.copy()
                changed[changes[0]] = target[changes[0]]
                yield dump({**expected, "rows": [*rows[:i], {**row, field: changed}, *rows[i+1:]]})
            if block[0] > 1:
                yield dump({**expected, "rows": [
                    *rows[:i], {**row, field: [1, *block[1:]]}, *rows[i+1:]]})
    for name in expected:
        yield dump({k: v for k, v in expected.items() if k != name})
    for name in expected["binary64"]:
        yield dump({**expected, "binary64": {**expected["binary64"], name: 1}})
    yield dump({**expected, "rows": rows[::-1]})
    yield dump({**expected, "version": True})
    yield dump({**expected, "wins": expected["wins"] - 1})
    yield dump(expected)[:-5]
    yield b'{"version":1,' + dump(expected)[1:]
    yield dump(expected) + b" "


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    expected = generate()
    raw = dump(expected) if args.write else TARGET.read_bytes()
    verify(raw, expected)
    count = 0
    for mutant in mutants(expected):
        try:
            verify(mutant, expected)
        except ValueError:
            count += 1
        else:
            raise ValueError("false acceptance")
    require(count >= 90, "insufficient mutations")
    if args.write:
        TARGET.write_bytes(raw)
    print(f"{len(expected['rows'])} cycles, {expected['wins']}/{expected['pairs']} wins, "
          f"{count}/{count} mutants rejected, 0 false accepts")


if __name__ == "__main__":
    main()
