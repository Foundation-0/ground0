"""Exact arithmetic consequences of Barba completion and explicit extremal sign frames."""
from math import isqrt, prod


def check(condition, label):
    if not condition:
        raise ValueError(label)


def candidate(n):
    """Necessary square test for the n+1 row branch, never an existence test."""
    check(n >= 8 and n % 4 == 0, "width")
    z = 2 * n + 1
    return isqrt(z) ** 2 == z


def count_candidates(limit):
    check(limit >= 8, "range")
    return (isqrt(2 * limit + 1) - 1) // 2 - 1


def prime_power_survives(t, p, a):
    """Assumes p odd prime, a positive, t >= 2."""
    return ((a == 1 and abs(p - (1 << (t - 1))) == 1)
            or (t, p, a) == (4, 3, 2))


def pell_widths(limit):
    r, w = 17, 12
    while w * w <= limit:
        yield w * w
        r, w = 3 * r + 4 * w, 2 * r + 3 * w


def arithmetic():
    limit = 100_000
    survivors = [n for n in range(8, limit + 1, 4) if candidate(n)]
    check(survivors == [2 * k * (k + 1) for k in range(2, 224)], "triangular")
    for n in survivors:
        low_bit = n & -n
        odd = n // low_bit
        check(odd >= low_bit // 2 - 1, "cutoff")
    for bound in (8, 11, 12, 13, 23, 24, limit):
        check(count_candidates(bound) == sum(n <= bound for n in survivors), "count")
    for t in range(2, 25):
        if t > 2:
            check(not candidate(1 << t), "dyadic")
        for p in (3, 5, 7, 11, 13, 17, 31, 127, 257, 8191):
            for a in range(1, 10):
                check(prime_power_survives(t, p, a) == candidate((1 << t) * p**a),
                      "prime power")
    for base in range(2, 100, 2):
        for d in range(2, 13):
            check(not candidate(2 * base**d), "perfect power")
    pell = list(pell_widths(limit**2))
    check(pell == [w*w for w in range(4, limit + 1, 2) if candidate(w*w)], "Pell")
    return len(survivors), pell


def character(q):
    squares = {i*i % q for i in range(q)}
    return [0] + [1 if x in squares else -1 for x in range(1, q)]


def orthogonal(q):
    """Explicit sign matrices for the two small inputs q = 11, 43."""
    chi = character(q)
    return [[1] * (q + 1)] + [
        [1] + [chi[(j - i) % q] or -1 for j in range(q)] for i in range(q)
    ]


def tensor(x, y):
    return [[a*b for a in u for b in v] for u in x for v in y]


def design(q):
    """Barba completion's two families, with q denoting the infinity index as well."""
    chi = character(q)
    finite, all_idx = range(q), range(q + 1)
    h = [[chi[(j - i) % q] for j in finite] + [1] for i in finite] + [[-1]*q + [0]]
    w = [[h[r][i] + int(r == i) for i in finite] for r in all_idx]
    coords = [(j, i, e) for j in all_idx for i in finite for e in (-1, 1)]
    a = [[w[(x + j*y) % q if j < q else y][i] for j, i, _ in coords]
         for x in finite for y in finite]
    b = [[1 if j == k else e*h[k][j]*w[r][i] for j, i, e in coords]
         for k in all_idx for r in all_idx]
    return a + b


def pair_dots(frame, m, n):
    """Pack sign vectors and compute inner products via Hamming distances."""
    check(len(frame) == m and all(len(x) == n and set(x) <= {-1, 1} for x in frame),
          "sign frame")
    words = [sum(1 << j for j, a in enumerate(x) if a < 0) for x in frame]
    return (n - 2 * (x ^ y).bit_count()
            for i, x in enumerate(words) for y in words[:i])


def complete(x, n):
    check(all(abs(z) <= 2 for z in pair_dots(x, n+1, n)), "packing")
    p = [prod(row) for row in x]
    v = [prod(col) for col in zip(*x)]
    r = sum(p)
    check(r*r == 2*n + 1, "row parity")
    s = [sum(a*b for a, b in zip(row, v)) for row in x]
    check(all(z*z == 2*(n+1) - 2*pi*r for z, pi in zip(s, p)), "scores")
    oriented = [[a*b for a, b in zip(row, v)] for row in x]
    check(all(z == 1 for z in pair_dots(list(zip(*oriented)), n, n+1)), "columns")
    y = [[a if z > 0 else -a for a in row] + [pi] for row, z, pi in zip(x, s, p)]
    check(all(z == 1 for z in pair_dots(y, n+1, n+1)), "completion")


def witnesses():
    cyclic = [[-1 if (i-j) % 13 in (0, 1, 3, 9) else 1 for j in range(12)]
              for i in range(13)]
    for n, x in ((12, cyclic), (24, design(3)), (112, design(7))):
        scrambled = [[-a if (i % 3 == 0) ^ (j % 5 == 0) else a
                      for j, a in enumerate(row)] for i, row in enumerate(x)]
        complete(scrambled, n)
    h2, h12, h44 = [[1, 1], [1, -1]], orthogonal(11), orthogonal(43)
    h4 = tensor(h2, h2)
    for n, h in ((8, tensor(h2, h4)), (44, h44), (48, tensor(h4, h12)),
                 (88, tensor(h2, h44)), (288, tensor(h2, tensor(h12, h12)))):
        check(not candidate(n), "excluded")
        check(all(z == 0 for z in pair_dots(h, n, n)), "orthogonality")
    cube = [[1] + [(-1)**((i >> j) & 1) for j in range(3)] for i in range(8)]
    check(all(abs(z) <= 2 for z in pair_dots(cube, 8, 4)), "cube")
    bad = [cube[i] for i in (0, 6, 4, 1, 5)]
    check(prod(sum(a*b for a, b in zip(u, v)) for u in bad[:2] for v in bad[2:4])
          == -16, "negative cycle")


def run():
    count, pell = arithmetic()
    witnesses()
    print(f"A arithmetic: {count}/24999 survive through 100000, Pell widths {pell}")
    print("A witnesses: n+1 at 12,24,112 | n at 8,44,48,88,288 | M(4)=8, cycle=-16")


MUTATIONS = (
    ("2 * n + 1", "2 * n - 1", "triangular"),
    ("1) - 1) // 2 - 1", "1) - 1) // 2", "count"),
    ("a == 1 and abs", "a <= 2 and abs", "prime power"),
    ("(4, 3, 2)", "(4, 3, 3)", "prime power"),
    ("3 * r + 4 * w", "3 * r + 3 * w", "Pell"),
    ("if x in squares", "if x+1 in squares", "packing"),
    ("(x + j*y) % q", "(x + j*x) % q", "packing"),
    ("e*h[k][j]", "h[k][j]", "packing"),
    ("(0, 1, 3, 9)", "(0, 1, 3, 8)", "packing"),
    ("p = [prod(row)", "p = [abs(prod(row))", "row parity"),
    ("v = [prod(col)", "v = [abs(prod(col))", "scores"),
    ("a if z > 0 else -a", "a if z != 0 else -a", "completion"),
    ("+ [pi] for row", "+ [1] for row", "completion"),
    ("or -1 for j", "or 1 for j", "orthogonality"),
    ("a*b for a in u", "a*a for a in u", "orthogonality"),
)


if __name__ == "__main__":
    run()
