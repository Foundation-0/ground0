"""Trusted checker. Run with just this file and any self-contained proof JSON.

Rows are integer A[i] v <= b[i]. Variables are the raw box inputs, then
the hidden outputs in topological order, up to but excluding the target layer.
No optimizer, numerical packages, training data, or generated code needed.
"""
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

BOX = 128
METHODS = ("ibp", "linear", "lp")


def need(ok, why):
    if not ok:
        raise ValueError(why)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True) if x and y)


def validate(model):
    n = model["d"]
    need(type(n) is int and n > 0 and len(model["layers"]) >= 2, "invalid dimension")
    for l in model["layers"]:
        need(len(l["W"]) == len(l["b"]) > 0, "bias shape")
        for row, bias in zip(l["W"], l["b"]):
            need(len(row) == n and all(type(x) is int for x in [*row, bias]), "noninteger or shape")
        n = len(l["b"])
    need(n == 1, "expected scalar head")


def interval(w, b, bounds):
    lo = hi = b
    for a, (l, u) in zip(w, bounds, strict=True):
        lo += min(a*l, a*u)
        hi += max(a*l, a*u)
    return lo, hi


def prefix(model, depth):
    """Construct valid inequalities by induction, independently of any proof."""
    d = model["d"]
    n = d + sum(len(layer["b"]) for layer in model["layers"][:depth])
    rows, bands, info = [], [], {}
    def axis(k, s):
        return [0]*k + [s] + [0]*(n-k-1)
    def band(k, lo, hi):
        bands.append((len(rows), len(rows)+1))
        rows.extend([(axis(k, 1), hi), (axis(k, -1), -lo)])
    for j in range(d):
        band(j, -BOX, BOX)
    bounds, start = [(-BOX, BOX)]*d, 0
    for layer in model["layers"][:depth]:
        new, first = [], len(bands)
        for w, bias in zip(layer["W"], layer["b"], strict=True):
            j = len(bands)
            z = [0]*start + w + [0]*(n-start-len(w))
            lo, hi = interval(w, bias, bounds)
            new.append((max(0, lo), max(0, hi)))
            band(j, *new[-1])
            # y >= z and y >= 0 (the latter follows from the lower band).
            lower = len(rows)
            lower_row = z.copy()
            lower_row[j] = -1
            rows.append((lower_row, -bias))
            if hi <= 0:
                upper = bands[j][0]
            elif lo >= 0:
                upper = len(rows)
                rows.append(([-a for a in lower_row], bias))
            else:
                # (hi-lo)*y <= hi*(z-lo), the secant of ReLU.
                upper = len(rows)
                sec = [-hi*a for a in z]
                sec[j] = hi-lo
                rows.append((sec, hi*(bias-lo)))
            info[j] = (lo, hi, lower, upper)
        bounds, start = new, first
    return rows, bands, info, start


def children(rows, info, j):
    lo, hi, lower, _ = info[j]
    need(lo < 0 < hi, "split must be unstable")
    r, b = rows[lower]
    axis = [0]*len(r)
    axis[j] = 1
    # y=ReLU(z) implies y<=0 OR y<=z. The reverse inequalities already hold.
    return (axis, 0), ([-v for v in r], -b)


def parse(s):
    need(type(s) is str, "rationals must be strings")
    q = Q(s)
    need(str(q) == s, "noncanonical fraction")
    return q


def dual(rows, target, encoded):
    """Verify lambda >= 0, lambda^T A = target. Return lambda^T b."""
    accum, rhs, last = [0]*len(target), 0, -1
    for index, value in encoded:
        need(type(index) is int and last < index < len(rows), "invalid row index")
        last = index
        lam = parse(value)
        need(lam > 0, "nonpositive sparse multiplier")
        a, b = rows[index]
        for k, term in enumerate(a):
            if term:
                accum[k] += term*lam
        rhs += b*lam
    need(accum == target, "dual coefficient mismatch")
    return rhs


def prove(rows, info, c, b, tree, used=frozenset()):
    if set(tree) == {"dual"}:
        need(dual(rows, c, tree["dual"]) + b <= 0, "upper bound fails")
        return 1
    if set(tree) == {"empty"}:
        need(dual(rows, [0]*len(c), tree["empty"]) < 0, "false infeasibility")
        return 1
    need(set(tree) == {"split", "cases"}, "invalid proof kind")
    j = tree["split"]
    need(type(j) is int and j in info and j not in used, "invalid split index")
    return sum(prove(rows+[row], info, c, b, t, used | {j})
               for row, t in zip(children(rows, info, j), tree["cases"], strict=True))


def actual(model, x, depth):
    need(len(x) == model["d"] and all(-BOX <= a <= BOX for a in x), "outside box")
    vals = list(x)
    for layer in model["layers"][:depth]:
        vals = [max(0, dot(w, vals)+b) for w, b in zip(layer["W"], layer["b"], strict=True)]
    return vals


def check(bundle):
    need(bundle["box"] == [-BOX, BOX] and bundle["format"] == 1, "box or format")
    model = bundle["model"]
    validate(model)
    statuses = {s: [] for s in METHODS}
    stats = dict(eliminations=0, leaves=0, optima=0, crossing=0, unknown=0)
    for depth, (layer, proofs) in enumerate(zip(model["layers"][:-1], bundle["proofs"], strict=True)):
        rows, bands, info, start = prefix(model, depth)
        for s in METHODS:
            statuses[s].append([])
        for w, bias, p in zip(layer["W"], layer["b"], proofs, strict=True):
            c = [0]*start + w
            # Two exact primal/dual equalities certify tight LP relaxation bounds.
            previous = None
            for s in METHODS:
                bounds = []
                for direction, claim in zip((1, -1), p[s], strict=True):
                    t, b = [direction*a for a in c], direction*bias
                    score = dual(rows, t, claim["dual"]) + b
                    if s == "lp":
                        v = list(map(parse, claim["primal"]))
                        need(all(dot(row, v) <= rhs for row, rhs in rows), "primal infeasible")
                        need(dot(t, v)+b == score, "duality gap")
                        stats["optima"] += 1
                    if s == "ibp":
                        need(all(k in {i for pair in bands for i in pair} for k, _ in claim["dual"]),
                             "IBP must use coordinate bounds")
                    bounds.append(score)
                need(previous is None or all(a <= b for a, b in zip(bounds, previous)), "bound regression")
                previous = bounds
                sign = "dead" if bounds[0] <= 0 else "active" if bounds[1] <= 0 else "open"
                if s == "lp" and sign == "open":
                    proof = p["refine"]
                    if "tree" in proof:
                        direction = proof["direction"]
                        need(type(direction) is int and direction in (1, -1), "bad direction")
                        leaves = prove(rows, info, [direction*a for a in c], direction*bias, proof["tree"])
                        stats["leaves"] += leaves - 1
                        sign = "dead" if direction == 1 else "active"
                    else:
                        witnesses = proof["witnesses"]
                        need(len(witnesses) == 2, "missing witness slot")
                        for side, x in zip((1, -1), witnesses):
                            if x is not None:
                                v = actual(model, list(map(parse, x)), depth)
                                need(side*(dot(w, v)+bias) > 0, "crossing witness failed")
                        stats["unknown" if None in witnesses else "crossing"] += 1
                if sign != "open":
                    stats["eliminations"] += 1
                    stats["leaves"] += 1
                statuses[s][-1].append(sign)
    need(statuses == bundle["statuses"], "unjustified status")
    return statuses, stats


if __name__ == "__main__":
    for filename in sys.argv[1:] or sorted(Path("proofs").glob("*.json")):
        with open(filename, encoding="utf8") as f:
            print(filename, check(json.load(f))[1])
