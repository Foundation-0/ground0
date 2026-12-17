# SPDX-License-Identifier: Apache-2.0
"""Scalar gains and a coupled second-moment determinant over the rationals."""
from fractions import Fraction as Q
from itertools import product
import json


def moment(f, k, p, s):
    return p * f**2 + (1 - p) * (f + s * k)**2


def det(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    return sum((-1)**j * x * det([row[:j] + row[j+1:] for row in matrix[1:]])
               for j, x in enumerate(matrix[0]))


def coupled(p):
    f = ((Q(1, 2), 1), (0, Q(1, 2)))
    k = ((0, 0), (Q(3, 8), Q(-1, 2)))
    pairs = list(product(range(2), repeat=2))
    g = [[f[i][j] + k[i][j] / (1 - p) for j in range(2)] for i in range(2)]
    return det([[int(a == c and b == d) - p * f[a][c] * f[b][d]
                 - (1 - p) * g[a][c] * g[b][d] for c, d in pairs] for a, b in pairs])


half = Q(1, 2)
f, k = Q(5, 4), -half
s = -f / k
cut = Q(11, 16)
if not coupled(half) > coupled(cut) == 0 > coupled(Q(3, 4)):
    raise ValueError("coupled boundary")

print(json.dumps({
    "coupled_determinant_at_3_over_4": str(coupled(Q(3, 4))),
    "coupled_root": str(cut),
    "fixed_and_optimal": [str(moment(f, k, half, gain)) for gain in (1, s)],
    "minimax_tie": [str(moment(1, j, half, Q(2, 3))) for j in (-2, -1)],
    "optimal_gain": str(s),
    "unbiased_at_quarter_and_half": [
        str(moment(1, Q(-3, 2), p, 1 / (1 - p))) for p in (Q(1, 4), half)
    ],
}, indent=2, sort_keys=True))
