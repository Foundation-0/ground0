#!/usr/bin/env python3
"""Standalone integer replay and adversarial tests for binary-gram-v1.

Rebuild the reference before reading any claims. Check all pairs of small
frames explicitly. For larger frames exhaust the local inner products and
projective differences, without allocating a quadratic-size Gram matrix.
"""
from hashlib import sha256
from itertools import combinations
from json import dumps, loads
from math import comb, isqrt
from pathlib import Path


class Invalid(ValueError):
    """An arithmetic, semantic, or encoding check failed."""


def require(ok, why):
    if not ok:
        raise Invalid(why)


def obstruction(n):
    """Two estimates for the same trace when there are n+2 rows."""
    m = n + 2
    # Equal parity among columns forces a square of at least 4.
    lower = n * m**2 + 8 * (2 * comb(n // 2, 2)) if n % 2 == 0 else None
    # For interpolation evaluate the polynomial continuation at odd n.
    polynomial = n * m**2 + 2 * n * (n - 2)
    require(lower is None or lower == polynomial, "column count")
    upper = m * n**2 + 2 * m**2
    return polynomial - upper


def gap():
    # Four values determine the difference of cubics, including cancellation
    # of the degree-three term. Check coefficients in the power basis.
    y = [obstruction(n) for n in range(8, 12)]
    second = y[2] - 2 * y[1] + y[0]
    require(second % 2 == 0, "nonintegral gap")
    coeffs = [y[0], y[1] - y[0] - second // 2, second // 2]
    require(min(coeffs) > 0, "gap positivity")
    for t, v in enumerate(y):
        require(sum(c * t**j for j, c in enumerate(coeffs)) == v, "gap interpolation")
    return coeffs


def paley(q):
    # Euler criterion for the printed character. Independently compute each
    # conference entry by testing whether its reciprocal has a square root.
    chi = []
    for x in range(q):
        residue = pow(x, (q - 1) // 2, q)
        require(residue in (0, 1, q - 1), "Euler residue")
        chi.append(-1 if residue == q - 1 else residue)
    c, w = [], []
    for h in range(q + 1):
        conference, truncated = [], []
        for j in range(q + 1):
            if j == h:
                entry = 0
            elif j == q:
                entry = 1
            elif h == q:
                entry = -1
            else:
                inv = pow(j - h, -1, q)
                root = any(t * t % q == inv for t in range(1, (q + 1) // 2))
                entry = 1 if root else -1
                require(entry == chi[(j - h) % q], "inverse character")
            conference.append(entry)
            if j < q:
                truncated.append(1 if j == h else entry)
        c.append(conference)
        w.append(truncated)
    return "".join({1: "+", -1: "-", 0: "0"}[x] for x in chi), c, w


def check_blocks(q, c, w):
    n = 2 * q * (q + 1)
    for h, row in enumerate(c):
        require(row[h] == 0 and sum(x * x for x in row) == q, "conference norm")
        require(all(abs(v) == (j != h) for j, v in enumerate(row)), "conference support")
    for r, row in enumerate(w):
        require(all(abs(x) == 1 for x in row), "truncated signs")
        if r < q:
            # Only block h survives in A against B. Its two copies give 2.
            require(2 * sum(row) == 2, "cross Gram")

    # With equal middle indices i, the two signs in a nonconstant B
    # block are (u,-u). Distinct B groups h,h' each have a constant
    # block facing a nonconstant block, hence both such terms are zero.
    for h, k in combinations(range(q + 1), 2):
        xy = sum(u * v for u, v in zip(c[h], c[k]))
        require(xy == 0, "conference Gram")
        for rowdot in (q, -1):
            require(2 * xy * rowdot == 0, "distinct B groups")
    for r, s in combinations(range(q + 1), 2):
        xy = sum(u * v for u, v in zip(w[r], w[s]))
        require(xy == -1, "truncated Gram")
        require(2 * q + 2 * q * xy == 0, "same B group")
    require(2 * q + 2 * q * q == n, "B norm")
    require(2 * (q + 1) * q == n, "A norm")


def check_directions(q, slopes):
    # Exhaust every nonzero difference in the plane. W[:q] has Gram
    # q on agreement and -1 on disagreement, with two copies per slope.
    for dx in range(q):
        for dy in range(q):
            if dx or dy:
                matches = (dy == 0) + sum((dx + j * dy) % q == 0 for j in slopes)
                dot = 2 * (matches * q - (q + 1 - matches))
                require(dot == 0, "A Gram")


def pack_frame(q, c, w):
    """Read signs in coordinate order, reversing only at base-2 conversion."""
    duplicate = {1: "00", -1: "11"}
    opposite = {1: "01", -1: "10"}
    rows = []
    for x in range(q):
        for y in range(q):
            levels = [(x + j * y) % q for j in range(q)] + [y]
            word = "".join(duplicate[s] for level in levels for s in w[level])
            rows.append(int(word[::-1], 2))
    for conference in c:
        for truncated in w:
            pieces = []
            for coefficient in conference:
                if coefficient == 0:
                    pieces.append("00" * q)
                else:
                    pieces.extend(opposite[coefficient * t] for t in truncated)
            rows.append(int("".join(pieces)[::-1], 2))
    return rows


def check_frame(q, rows):
    """Full signed pair check. No digest participates in the decision."""
    n, a = 2 * q * (q + 1), q**2
    require(len(rows) == n + 1, "row count")
    for i, x in enumerate(rows):
        require(0 <= x and x.bit_length() <= n, "row length")
        for j in range(i):
            actual = n - 2 * (x ^ rows[j]).bit_count()
            expected = 2 if j < a <= i else 0
            require(actual == expected, "packed Gram")


def reference_case(q):
    n, a, b = 2 * q * (q + 1), q**2, (q + 1)**2
    require(n % 8 == 0 and n >= 8 and a + b == n + 1, "parameters")
    character, c, w = paley(q)
    check_blocks(q, c, w)
    check_directions(q, range(q))
    pairs = [comb(a, 2), comb(b, 2), a * b]
    require(sum(pairs) == comb(n + 1, 2), "pair partition")
    # The sign array reaches the parity minimum on the column side.
    require((n + 1) * n**2 + 8 * a * b == n * (n + 1)**2 + n * (n - 1),
            "trace identity")
    digest = None
    if q <= 31:
        rows = pack_frame(q, c, w)
        check_frame(q, rows)
        hasher = sha256()
        for row in rows:
            hasher.update(row.to_bytes(n // 8, "little"))
        digest = hasher.hexdigest()
    return dict(q=q, n=n, a=a, b=b, character=character, gram_pairs=pairs,
                rows_sha256=digest)


def reference():
    primes = [q for q in range(3, 128, 4) if all(q % k for k in range(2, isqrt(q) + 1))]
    return dict(schema="binary-gram-v1", gap_coefficients=gap(),
                cases=[reference_case(q) for q in primes])


def encode(obj):
    return (dumps(obj, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("utf-8")


def invalid_number(_):
    raise Invalid("noninteger")


def unique(pairs):
    d = dict(pairs)
    require(len(d) == len(pairs), "duplicate key")
    return d


def compare(actual, expected, path="root"):
    require(type(actual) is type(expected), f"type at {path}")
    if isinstance(expected, dict):
        require(actual.keys() == expected.keys(), f"fields at {path}")
        for key in expected:
            compare(actual[key], expected[key], f"{path}.{key}")
    elif isinstance(expected, list):
        require(len(actual) == len(expected), f"length at {path}")
        for i, (x, y) in enumerate(zip(actual, expected)):
            compare(x, y, f"{path}[{i}]")
    else:
        require(actual == expected, f"value at {path}")


def verify(raw, expected):
    try:
        obj = loads(raw.decode("utf-8"), object_pairs_hook=unique,
                    parse_float=invalid_number, parse_constant=invalid_number)
    except (ValueError, RecursionError) as exc:
        raise Invalid("invalid JSON") from exc
    compare(obj, expected)
    require(encode(obj) == raw, "noncanonical encoding")
    return obj


def reject(fn, *args):
    try:
        fn(*args)
    except Invalid:
        return 1
    raise Invalid(f"surviving mutant in {fn.__name__}")


def leaf_tests(obj, raw_root, expected):
    killed = 0
    for key in (obj if isinstance(obj, dict) else range(len(obj))):
        old = obj[key]
        if isinstance(old, (list, dict)):
            killed += leaf_tests(old, raw_root, expected)
        else:
            if old is None:
                obj[key] = "0" * 64
            elif isinstance(old, str):
                obj[key] = ("1" if old[0] == "0" else "0") + old[1:]
            else:
                obj[key] = old + 1
            killed += reject(verify, encode(raw_root), expected)
            obj[key] = old
    return killed


def encoding_tests(raw, expected):
    cases = expected["cases"]
    bad = [raw + b" ", raw[:-1], b"\xff" + raw, b'{"schema": "binary-gram-v1",' + raw[1:],
           b"[NaN]", b"[Infinity]", b"[1.0]", b"[]",
           encode(dict(expected, extra=False)), encode(dict(expected, cases=cases[:-1])),
           encode(dict(expected, cases=cases[::-1])), encode(dict(expected, cases=cases + cases[:1])),
           encode(dict(expected, gap_coefficients=[False, 24, 2]))]
    return sum(reject(verify, data, expected) for data in bad)


def geometry_tests():
    q = 7
    _, c, w = paley(q)
    killed = reject(check_directions, q, [1, 1, 2, 3, 4, 5, 6])
    for matrix in (w, c):
        for row in matrix:
            for i, x in enumerate(row):
                if x:
                    row[i] = -x
                    killed += reject(check_blocks, q, c, w)
                    row[i] = x
    rows = pack_frame(q, c, w)
    for i in range(len(rows)):
        rows[i] ^= 1 << (i % (len(rows) - 1))
        killed += reject(check_frame, q, rows)
        rows[i] ^= 1 << (i % (len(rows) - 1))
    # A sign switch preserves absolute coherence but falsifies the claimed
    # cross signs. A repeated row spoils the within-group Gram condition.
    rows[0] ^= (1 << (len(rows) - 1)) - 1
    killed += reject(check_frame, q, rows)
    rows[0] = rows[1]
    killed += reject(check_frame, q, rows)
    return killed


def main():
    expected = reference()
    with Path(__file__).with_name("certificate.json").open("rb") as file:
        raw = file.read(65537)
    require(len(raw) <= 65536, "oversized certificate")
    obj = verify(raw, expected)
    cases = obj["cases"]
    explicit = sum(1 for c in cases if c["rows_sha256"] is not None)
    pairs = sum(sum(c["gram_pairs"]) for c in cases if c["rows_sha256"] is not None)
    print(f"VERIFY PASS cases={len(cases)} explicit={explicit} explicit_pairs={pairs}")
    leaves = leaf_tests(obj, obj, expected)
    wire = encoding_tests(raw, expected)
    math = geometry_tests()
    total = leaves + wire + math
    print(f"MUTATION PASS leaves={leaves} encoding={wire} geometry={math} killed={total}/{total}")


if __name__ == "__main__":
    main()
