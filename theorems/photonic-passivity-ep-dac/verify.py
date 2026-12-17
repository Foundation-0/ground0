# SPDX-License-Identifier: Apache-2.0
"""Cayley coefficients in the basis I, iX with X the port exchange."""
from fractions import Fraction as Q
import json


def cayley(y):
    return (1 - y*y) / (1 + y*y), -2 * y / (1 + y*y)


def norm2(pair):
    return sum(x*x for x in pair)


def error(pair, reference):
    return norm2([x - y for x, y in zip(pair, reference, strict=True)])


def stored_power(denominator):
    return norm2([Q(round(x * denominator), denominator) for x in exact])


exact = cayley(Q(3, 8))
large = cayley(Q(16))
if norm2(exact) != 1 or norm2(large) != 1:
    raise ValueError("lossless map")

e = Q(1, 4096)
cube_root = Q(1, 16)
if cube_root**3 != e or not e**2 < 2*e - e**2 < cube_root**2:
    raise ValueError("branch ordering")

print(json.dumps({
    "cayley": list(map(str, exact)),
    "dimer_magnitude_squared": str(2*e - e**2),
    "error_clipped_input": str(error(cayley(Q(1)), large)),
    "error_passive_output": str(error((-1, 0), large)),
    "power_int4_int8_binary16": [str(stored_power(d)) for d in (7, 127, 2048)],
    "trimer_magnitude": str(cube_root),
}, indent=2, sort_keys=True))
