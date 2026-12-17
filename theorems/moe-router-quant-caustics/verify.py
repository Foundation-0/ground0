# SPDX-License-Identifier: Apache-2.0
"""Interpolate the two three-byte loss tables and check the one-sided jump."""
from fractions import Fraction as Q
import json


def loss(mass, arm):
    split = (0, 35280000, 35280000)
    aligned = (491401, 10201, 1)
    return mass * split[arm] + (1 - mass) * aligned[arm]


def difference(mass):
    return loss(mass, 0) - loss(mass, 1)


cut = Q(difference(0), difference(0) - difference(1))
if not (difference(0) > difference(cut) == 0 > difference(1)):
    raise ValueError("strict crossover")

limit = Q(5, 3)
jumps = []
for k in range(13):
    t = Q(1, 2**k)
    jump = 5 * (2 + t) / (6 + 4 * t)
    if not (0 < limit - jump == 5 * t / (18 + 12 * t)):
        raise ValueError("finite jump")
    jumps.append(jump)

print(json.dumps({
    "jump_first_last": [str(jumps[0]), str(jumps[-1])],
    "jump_limit_squared": str(limit**2),
    "loss_at_tie": [str(loss(cut, i)) for i in range(3)],
    "split_mass_cut": str(cut),
}, indent=2, sort_keys=True))
