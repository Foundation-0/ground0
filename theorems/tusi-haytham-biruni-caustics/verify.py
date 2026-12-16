# SPDX-License-Identifier: Apache-2.0
"""Count mirror roots by Sturm's rule and enclose the dip-angle ratio."""
from fractions import Fraction as Q
import json
from math import factorial


def mirror(eta):
    # Numerator of Im((A-z)(B-z)/z^2), z=(1+it)/(1-it).
    a, b, c, d = Q(1, 2), Q(3, 8), Q(1, 9), Q(-2, 3) + eta
    u, v = a*d + b*c, a*c - b*d
    p = [u-b-d, 2*(a+c)-4*v, -6*u, 2*(a+c)+4*v, u+b+d]
    if not p[-1]:
        raise ValueError("check the omitted point z=-1")
    chain = [p, [i * p[i] for i in range(1, len(p))]]
    while True:
        rem, divisor = chain[-2].copy(), chain[-1]
        while len(rem) >= len(divisor):
            ratio = rem[-1] / divisor[-1]
            for j, coeff in enumerate(reversed(divisor), 1):
                rem[-j] -= ratio * coeff
            while rem and not rem[-1]:
                rem.pop()
        if not rem:
            break
        chain.append([-x for x in rem])

    def variations(sign):
        signs = [row[-1] * sign**(len(row)-1) > 0 for row in chain]
        return sum(x != y for x, y in zip(signs, signs[1:]))

    return [variations(-1), variations(1)]


def atan_sum(n, terms):
    return sum(Q((-1)**k, (2*k+1) * n**(2*k+1)) for k in range(terms))


def cos_sum(x, terms):
    return sum((-1)**k * x**(2*k) / factorial(2*k) for k in range(terms))


# Alternating sums, with endpoints reversed for subtraction and cosine.
pi_lo = 16 * atan_sum(5, 16) - 4 * atan_sum(239, 5)
pi_hi = 16 * atan_sum(5, 17) - 4 * atan_sum(239, 4)
scale = Q(34, 60 * 180)
lo, hi = cos_sum(scale * pi_hi, 6), cos_sum(scale * pi_lo, 7)
lower, upper = Q("20445.711408039377"), Q("20445.711408039378")
if not lower < lo / (1 - lo) < hi / (1 - hi) < upper:
    raise ValueError("radius to height enclosure")

height = Q("652.05")
radius = [Q("13331626.123612"), Q("13331626.123613")]
if not radius[0] < height * lower < height * upper < radius[1]:
    raise ValueError("radius enclosure")

# Square the magnitude of the negative logarithmic slope to avoid roots.
slope = [Q("-202.228640434"), Q("-202.228640433")]
if not (slope[1]**2 < (1 + lo)**2 / ((1 - lo**2) * hi**2)
        <= (1 + hi)**2 / ((1 - hi**2) * lo**2) < slope[0]**2):
    raise ValueError("angular sensitivity")

a = 3
peak = Q(4*a**3, 27)
print(json.dumps({
    "reduced_discriminant": [27 * (peak-c) for c in (3, 4, 5)],
    "mirror_variations": [mirror(Q(i, 900)) for i in (-1, 0, 1)],
    "radius_bounds": radius,
    "log_slope_bounds": slope,
    "radius_over_height_bounds": [str(lower), str(upper)],
}, default=str, indent=2, sort_keys=True))
