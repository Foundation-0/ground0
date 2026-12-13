"""Exact, equal-rate SSE comparisons on a fixed dyadic outlier grid."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import oracle


BASE = tuple(Fraction(2 * j - 31, 64) for j in range(64))


def pearson(x):
    """Population fourth central moment divided by the squared variance."""
    center = sum(x, Fraction()) / len(x)
    squares = [(v - center) ** 2 for v in x]
    if not sum(squares):
        raise ValueError("constant sample")
    return len(x) * sum(s * s for s in squares) / sum(squares) ** 2


def sample(count, t):
    return BASE[:64 - count] + (Fraction(t, 64),) * count


def errors(x, bits):
    if not x or len(x) % 64:
        raise ValueError("need whole groups")
    losses = []
    wraps = 0
    for mode in (0, 3):
        sse = Fraction()
        for start in range(0, len(x), 64):
            group = x[start:start + 64]
            wire = oracle.encode(mode, bits, group)
            if 8 * len(wire) != 64 * bits + 32:
                raise RuntimeError("unmatched rate")
            y, coarse = oracle.decode(mode, bits, wire)
            wraps += sum(g != 0 for g in coarse)
            sse += sum((v - u) ** 2 for v, u in zip(group, y, strict=True))
        losses.append(sse)
    return dict(rtn=losses[0], wrap=losses[1], wraps=wraps)


def crossings(count, bits, grid=range(96, 257)):
    first_win, previous, last_win = None, None, False
    reversals, wins, ties = [], 0, 0
    for t in grid:
        x = sample(count, t)
        scores = errors(x, bits)
        win = scores["wrap"] < scores["rtn"]
        wins += win
        ties += scores["wrap"] == scores["rtn"]
        point = dict(amplitude=Fraction(t, 64), **scores)
        if first_win is None and win:
            first_win = dict(**point, kurtosis=pearson(x), previous=previous)
        elif first_win is not None and win != last_win:
            reversals.append(dict(**point, kurtosis=pearson(x)))
        previous, last_win = point, win
    return dict(bits=bits, outliers=count, wins=wins, ties=ties,
                first_win=first_win, reversals=reversals)


def permutation():
    # Exchange two spikes in the first group with two ordinary values
    # in the second. Every population moment stays exactly the same.
    spread = sample(2, 256) * 2
    clustered = BASE[:62] + BASE[60:62] + sample(4, 256)
    if sorted(spread) != sorted(clustered):
        raise RuntimeError("histograms differ")
    rows = [dict(bits=b, spread=errors(spread, b), clustered=errors(clustered, b))
            for b in (2, 3, 4)]
    return dict(kurtosis=pearson(spread), rows=rows)


def report():
    return dict(grid="t/64, t = 96,...,256", samples=161,
                comparisons=[crossings(k, b) for k in (1, 3, 4) for b in (2, 3, 4)],
                permutation=permutation())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(json.dumps(report(), default=str, indent=2) + "\n")
