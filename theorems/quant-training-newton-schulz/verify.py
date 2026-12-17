# SPDX-License-Identifier: Apache-2.0
"""Check stationary laws for unbiased rounding on a unit grid."""
from collections import defaultdict
from fractions import Fraction as Q
import json
from math import floor


target = Q(1, 4)


def step(x, h):
    return x + h * (target - x)


def mse(h, law):
    image = defaultdict(Q)
    for x, p in law.items():
        y = step(x, h)
        lo = floor(y)
        image[lo] += p * (lo + 1 - y)
        image[lo + 1] += p * (y - lo)
    if sum(law.values()) != 1 or image != law:
        raise ValueError("stationarity")
    fixed = round(step(1, h))
    if round(step(fixed, h)) != fixed:
        raise ValueError("nearest fixed point")
    return [str((fixed - target)**2),
            str(sum(p * (x - target)**2 for x, p in law.items()))]


def escape_polynomial(x):
    return (8126 * x**2 - 9550)**2 - 11746472


a, b = Q(126372, 100000), Q(126373, 100000)
if not (8126 * a**2 > 9550 and escape_polynomial(a) < 0 < escape_polynomial(b)):
    raise ValueError("outer escape root")

print(json.dumps({
    "escape_interval": [str(a), str(b)],
    "mse_at_1_over_4": mse(Q(1, 4), {0: Q(3, 4), 1: Q(1, 4)}),
    "mse_at_3_over_2": mse(Q(3, 2), {-1: Q(1, 28), 0: Q(19, 28), 1: Q(2, 7)}),
    "nearest_at_tie": round(step(1, Q(2, 3))),
    "zero_write_gain": str(1 + Q(10**8, 64)),
}, indent=2, sort_keys=True))
