# SPDX-License-Identifier: Apache-2.0
"""Replay fixed-budget exchanges, the two risk orderings and page counts."""
from fractions import Fraction as Q
import json
from math import ceil


def risk(m, u, w):
    key, value = Q(1, 4**u), Q(1, 4**w)
    return m * key + (1 + key) * value / 2


cases = 0
for b in range(2, 9):
    for r in range(1, b):
        for offset in (-1, 0, 1):
            m = Q(4**r + offset, 2)
            saving = risk(m, b, b) - risk(m, b + r, b - r)
            if saving != (1 - Q(1, 4**r)) * (m - Q(4**r, 2)) / 4**b:
                raise ValueError("exchange boundary")
            if (saving > 0) - (saving < 0) != offset:
                raise ValueError("strict comparison or tie")
            cases += 1

splits = [(2, 4), (3, 3), (4, 2)]
flat = [Q(n, 1024) for n in (1, 9, 49)]
merged = [Q(n, 9216) for n in (169, 49, 25)]
pages = Q(17, 16)
capacity = 3
admissions = [min(2, capacity // rule(pages)) for rule in (ceil, round, int)]


def winners(bits):
    stored = [score % 2**bits for score in (4, 4, 3)]
    return [i for i, score in enumerate(stored) if score == max(stored)]


print(json.dumps({
    "winners_three_two_bits": [winners(3), winners(2)],
    "admitted_whole_nearest_floor": admissions,
    "exchange_cases": cases,
    "flat_best_split": splits[flat.index(min(flat))],
    "merged_best_split": splits[merged.index(min(merged))],
    "slots_at_448_bytes": [448 // size for size in (256, 224)],
    "whole_pages_used": [n * ceil(pages) for n in admissions],
}, indent=2, sort_keys=True))
