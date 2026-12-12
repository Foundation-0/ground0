#!/usr/bin/env python3
"""Exact rational verifier for width-4 PTE collisions, parity collisions, and FL traces.

Stdlib-only, zero floats, zero bare asserts. Emits byte-identical JSON across
-I -B, -I -O -B, and -I -B -W error.
"""
from fractions import Fraction as F
import itertools as it
import json
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def power_sums(xs: tuple[int, ...], max_k: int = 4) -> list[int]:
    return [sum(x ** k for x in xs) for k in range(1, max_k + 1)]


def mat_mul(a: list[list[F]], b: list[list[F]]) -> list[list[F]]:
    cols = list(zip(*b, strict=True))
    return [
        [sum((x * y for x, y in zip(row, col, strict=True)), F(0)) for col in cols]
        for row in a
    ]


def mat_transpose(a: list[list[F]]) -> list[list[F]]:
    return [list(col) for col in zip(*a, strict=True)]


def mat_trace(a: list[list[F]]) -> F:
    return sum((a[i][i] for i in range(len(a))), F(0))


def mat_inverse(a: list[list[F]]) -> list[list[F]]:
    n = len(a)
    aug = [
        row[:] + [F(1) if i == j else F(0) for j in range(n)]
        for i, row in enumerate(a)
    ]
    for i in range(n):
        piv = next((r for r in range(i, n) if aug[r][i] != 0), None)
        require(piv is not None, "singular rational matrix")
        aug[i], aug[piv] = aug[piv], aug[i]
        scale = aug[i][i]
        aug[i] = [v / scale for v in aug[i]]
        for r in range(n):
            if r != i and aug[r][i] != 0:
                fac = aug[r][i]
                aug[r] = [u - fac * v for u, v in zip(aug[r], aug[i], strict=True)]
    return [row[n:] for row in aug]


def mat_det(a: list[list[F]]) -> F:
    n = len(a)
    if n == 0:
        return F(1)
    if n == 1:
        return a[0][0]
    total = F(0)
    for col in range(n):
        sub = [[a[r][c] for c in range(n) if c != col] for r in range(1, n)]
        sign = F(1) if col % 2 == 0 else F(-1)
        total += sign * a[0][col] * mat_det(sub)
    return total


def check_width4_pte() -> dict[str, object]:
    left = (1, 5, 8, 12)
    right = (2, 3, 10, 11)
    p_left = power_sums(left, 4)
    p_right = power_sums(right, 4)
    require(p_left[:3] == [26, 234, 2366], "unexpected degree 1..3 power sums (left)")
    require(p_right[:3] == [26, 234, 2366], "unexpected degree 1..3 power sums (right)")
    require(p_left[3] == 25458 and p_right[3] == 24738, "degree-4 split mismatch")
    require(p_left[3] != p_right[3], "degree-4 failed to separate")
    return {
        "left": list(left),
        "right": list(right),
        "shared_power_sums_1_to_3": p_left[:3],
        "degree_4_left": p_left[3],
        "degree_4_right": p_right[3],
    }


def check_width8_parity_collision() -> dict[str, object]:
    signs = list(it.product((1, -1), repeat=4))
    even_x = [row for row in signs if row[0] * row[1] * row[2] * row[3] == 1]
    odd_x = [(-row[0], row[1], row[2], row[3]) for row in even_x]
    require(len(even_x) == 8 and len(odd_x) == 8, "expected 8 vectors per parity")

    def gram(rows: list[tuple[int, ...]]) -> list[list[int]]:
        return [[sum(r[i] * r[j] for r in rows) for j in range(4)] for i in range(4)]

    eye8 = [[8 if i == j else 0 for j in range(4)] for i in range(4)]
    require(gram(even_x) == eye8 and gram(odd_x) == eye8, "incoming Gram mismatch")

    def relu_sum_ones(rows: list[tuple[int, ...]]) -> int:
        return sum(max(0, sum(r)) for r in rows)

    out_even = relu_sum_ones(even_x)
    out_odd = relu_sum_ones(odd_x)
    require(out_even == 4 and out_odd == 8, "unexpected ReLU output sum on ones")
    return {
        "shared_gram_diag": 8,
        "even_relu_ones": out_even,
        "odd_relu_ones": out_odd,
    }


def check_fl_and_gl_shear() -> dict[str, object]:
    z = [
        [F(1, 2), F(-1, 4), F(1, 8), F(0)],
        [F(0), F(3, 4), F(-1, 2), F(1, 4)],
        [F(-1, 4), F(1, 2), F(1, 4), F(-3, 8)],
        [F(1, 8), F(0), F(-1, 4), F(1, 2)],
    ]
    ztz = mat_mul(mat_transpose(z), z)
    h_a = [
        [F(1 if i == j else 0) + F(1, 8) * ztz[i][j] for j in range(4)]
        for i in range(4)
    ]
    h_inv = mat_inverse(h_a)

    q = [
        [F(2), F(1), F(0), F(-1)],
        [F(1), F(-1), F(2), F(0)],
        [F(0), F(1), F(1), F(2)],
        [F(-1), F(0), F(2), F(1)],
    ]
    k = [
        [F(1), F(0), F(-1), F(2)],
        [F(2), F(1), F(0), F(-1)],
        [F(-1), F(2), F(1), F(0)],
        [F(0), F(1), F(2), F(1)],
    ]
    u = [
        [F(1), F(0), F(0), F(0)],
        [F(0), F(1), F(2), F(0)],
        [F(0), F(0), F(1), F(0)],
        [F(0), F(0), F(0), F(1)],
    ]
    u_inv = mat_inverse(u)
    prod_orig = mat_mul(mat_transpose(q), k)
    prod_shear = mat_mul(mat_transpose(mat_mul(mat_transpose(u), q)), mat_mul(u_inv, k))
    require(prod_orig == prod_shear, "GL shear altered attention product")

    a_mat = mat_mul(mat_transpose(prod_orig), prod_orig)
    s_mat = mat_mul(h_inv, a_mat)
    p1 = mat_trace(s_mat)
    p2 = mat_trace(mat_mul(s_mat, s_mat))
    p3 = mat_trace(mat_mul(mat_mul(s_mat, s_mat), s_mat))
    c1 = -p1
    c2 = (p1 * p1 - p2) / 2
    c3 = -(p1**3 - 3 * p1 * p2 + 2 * p3) / 6

    require(2 * c2 == -(c1 * p1 + p2), "Newton relation 2 failed")
    require(3 * c3 == -(c2 * p1 + c1 * p2 + p3), "Newton relation 3 failed")

    minors = []
    for k_sz in (1, 2, 3):
        s_k = sum(
            mat_det([[s_mat[r][c] for c in idxs] for r in idxs])
            for idxs in it.combinations(range(4), k_sz)
        )
        minors.append((F(-1) ** k_sz) * s_k)
    require([c1, c2, c3] == minors, "FL coefficients disagree with principal minors")

    return {
        "gl_shear_product_exact": True,
        "fl_newton_and_minors_exact": True,
        "traces_Q": [str(p1), str(p2), str(p3)],
        "fl_coeffs_Q": [str(c1), str(c2), str(c3)],
    }


def main() -> int:
    report = {
        "width4_pte_collision": check_width4_pte(),
        "width8_parity_collision": check_width8_parity_collision(),
        "fl_and_gl_shear": check_fl_and_gl_shear(),
        "verdict": "PASS",
    }
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
