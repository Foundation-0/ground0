# SPDX-License-Identifier: Apache-2.0
"""Compare the order of INT4 storage and addition, then differentiate a power."""
from fractions import Fraction as Q
import json
from math import comb


def store(v):
    peak = max(map(abs, v))
    return tuple(peak * round(7 * x / peak) / 7 for x in v) if peak else v


def total(rows):
    return tuple(map(sum, zip(*rows, strict=True)))


def errors(rows):
    target = total(rows)
    separate = total(map(store, rows))
    fused = store(target)
    return [str(max(abs(x - y) for x, y in zip(target, v, strict=True)))
            for v in (separate, fused)]


def derivative(i, j, depth):
    # W^a E_ij W^b is column i of W^a times row j of W^b.
    def power(k):
        return ((1, 2 * k), (0, 1))

    return [sum(power(a)[r][i] * power(depth - a - 1)[j][c]
                for a in range(depth)) for r in range(2) for c in range(2)]


cross = []
for t in range(1, 13):
    left, right = derivative(0, 1, t), derivative(1, 0, t)
    dot = sum(x * y for x, y in zip(left, right, strict=True))
    if dot != 4 * t * comb(t, 3):
        raise ValueError("cross Gram entry")
    cross.append(dot)

u = Q(1, 32)
one, zero = Q(1), Q(0)
print(json.dumps({
    "alternating_errors": [errors([(one, u), (-one, u)] * k) for k in range(1, 5)],
    "coherent_errors": errors([(one, u), (u, one)]),
    "cross_gram": cross,
    "disjoint_errors": errors([(one, zero), (zero, u)]),
    "expected_loss_at_one_third": str(180 + Q(1, 3) / Q(2, 3) * 184),
    "frozen_gap": str(14 - Q(49, 5)),
}, indent=2, sort_keys=True))
