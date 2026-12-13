#!/usr/bin/env python3
"""Deterministic stdlib-only exact-Q verifier for PC-WSC-W + GT-Thorp-192 + Z10 braid invariants."""

from fractions import Fraction as Q
import json


HADAMARD_SIGNS = 0x96D312531335918F


def require(condition, message):
    if not condition:
        raise ValueError(message)


def _splitmix_word(i):
    mask = (1 << 64) - 1
    z = (71 + 0x9E3779B97F4A7C15 * (i + 1)) & mask
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & mask
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & mask
    return (z ^ (z >> 31)) & mask


def _multiply(a, b):
    cols = tuple(zip(*b, strict=True))
    return tuple(
        tuple(sum(x * y for x, y in zip(row, col, strict=True)) for col in cols)
        for row in a
    )


def check_z2_extrema():
    nodes = (Q(1, 4), Q(1, 2), Q(1))
    values = tuple(Q(10, 9) * x / (x * x + Q(1, 4)) for x in nodes)
    require(values == (Q(8, 9), Q(10, 9), Q(8, 9)), f"unexpected z2 extrema: {values}")
    return [str(v) for v in values]


def check_householder3():
    h = tuple(tuple(Q(1 if i == j else -2, 3) for j in range(3)) for i in range(3))
    require(h == tuple(zip(*h, strict=True)), "H3 not symmetric")
    sq = _multiply(h, h)
    for i in range(3):
        for j in range(3):
            require(sq[i][j] == (1 if i == j else 0), "H3^2 != I3")
    # Determinant via Sarrus rule.
    det = (
        h[0][0] * (h[1][1] * h[2][2] - h[1][2] * h[2][1])
        - h[0][1] * (h[1][0] * h[2][2] - h[1][2] * h[2][0])
        + h[0][2] * (h[1][0] * h[2][1] - h[1][1] * h[2][0])
    )
    require(det == -1, f"unexpected det(H3): {det}")
    # Uncorrelated head variance law: Var((H3 x)_i) = (v_i + 4 v_j + 4 v_k) / 9.
    v = (Q(2), Q(5), Q(11))
    out_var = tuple(sum(h[i][j] * h[i][j] * v[j] for j in range(3)) for i in range(3))
    expected_var = (
        (v[0] + 4 * v[1] + 4 * v[2]) / 9,
        (v[1] + 4 * v[0] + 4 * v[2]) / 9,
        (v[2] + 4 * v[0] + 4 * v[1]) / 9,
    )
    require(out_var == expected_var and sum(out_var) == sum(v), "H3 variance law mismatch")
    coherence = max(abs(h[i][j]) for i in range(3) for j in range(3) if i != j)
    require(coherence == Q(2, 3), f"unexpected coherence: {coherence}")
    return {"det": str(det), "off_diagonal_coherence": str(coherence)}


def gt_thorp192_apply(vec, sweeps=1, inverse=False):
    """Exact rational GT-Thorp-192 forward/inverse transform matching gt_thorp192.c."""
    require(len(vec) == 192 and sweeps in (1, 2), "invalid gt_thorp192 input")
    x = [Q(v) for v in vec]
    # H3 reflection commutes with identical per-head butterfly layers.
    for i in range(64):
        s = Q(2, 3) * (x[i] + x[i + 64] + x[i + 128])
        x[i] -= s
        x[i + 64] -= s
        x[i + 128] -= s
    layers = 6 * sweeps
    for l in range(layers):
        layer = layers - l - 1 if inverse else l
        gap = 1 << (layer % 6)
        signs = _splitmix_word(2 * layer)
        swaps = _splitmix_word(2 * layer + 1)
        norm = Q(1, 8) if l % 6 == 5 else Q(1)
        for p in range(32):
            a = p + (p & ~(gap - 1))
            b = a + gap
            swap = (swaps >> p) & 1
            u, v = (b, a) if swap else (a, b)
            sa = 1 if (signs >> a) & 1 else -1
            sb = 1 if (signs >> b) & 1 else -1
            for base in (0, 64, 128):
                if inverse:
                    f, g = x[base + u], x[base + v]
                    x[base + a] = (f + g) * sa * norm
                    x[base + b] = (f - g) * sb * norm
                else:
                    f, g = sa * x[base + a], sb * x[base + b]
                    x[base + u] = (f + g) * norm
                    x[base + v] = (f - g) * norm
    return tuple(x)


def check_gt_thorp192():
    # Verify exact invertibility, energy preservation, inner-product preservation, and basis max magnitude.
    probes = (
        tuple(Q(1 if i == k else 0) for i in range(192)) for k in (0, 1, 63, 64, 128, 191)
    )
    probe_list = list(probes)
    max_entry_s1 = Q(0)
    max_entry_s2_e0 = None
    for sweeps in (1, 2):
        imgs = [gt_thorp192_apply(e, sweeps=sweeps, inverse=False) for e in probe_list]
        for idx, (orig, img) in enumerate(zip(probe_list, imgs, strict=True)):
            back = gt_thorp192_apply(img, sweeps=sweeps, inverse=True)
            require(back == orig, f"GT-Thorp-{sweeps} inverse mismatch at probe {idx}")
            require(sum(v * v for v in img) == 1, f"GT-Thorp-{sweeps} norm not 1 at probe {idx}")
            if sweeps == 1:
                max_entry_s1 = max(max_entry_s1, max(abs(v) for v in img))
            elif idx == 0:
                max_entry_s2_e0 = max(abs(v) for v in img)
        for i in range(len(imgs)):
            for j in range(i + 1, len(imgs)):
                ip = sum(a * b for a, b in zip(imgs[i], imgs[j], strict=True))
                require(ip == 0, f"GT-Thorp-{sweeps} probes {i},{j} not orthogonal")
    require(max_entry_s1 == Q(1, 12), f"expected Thorp 1 max basis entry 1/12, got {max_entry_s1}")
    require(max_entry_s2_e0 == Q(7, 24), f"expected Thorp 2 e0 max entry 7/24, got {max_entry_s2_e0}")
    return {
        "probes_checked": len(probe_list),
        "sweeps_verified": [1, 2],
        "thorp1_max_entry": str(max_entry_s1),
        "thorp2_e0_max_entry": str(max_entry_s2_e0),
    }


def _spd_check(matrix):
    a = tuple(tuple(Q(x) for x in row) for row in matrix)
    if not a or any(len(row) != len(a) for row in a) or a != tuple(zip(*a, strict=True)):
        raise ValueError("expected nonempty square symmetric matrix")
    tail = a
    while tail:
        pivot, *u = tail[0]
        if pivot <= 0:
            raise ValueError("matrix is not positive definite")
        tail = tuple(
            tuple(x - row[0] * y / pivot for x, y in zip(row[1:], u, strict=True))
            for row in tail[1:]
        )
    return a


def whitening_error_squared(h, z):
    h, z = _spd_check(h), _spd_check(z)
    require(len(h) == len(z), "dimension mismatch")
    w = _spd_check(_multiply(_multiply(z, h), z))
    return sum((x - (1 if i == j else 0)) ** 2 for i, row in enumerate(w) for j, x in enumerate(row)) / len(w)


def check_spd_whitening_oracle():
    # Exact SPD matrix H = [[5, 2], [2, 2]] has rational square root R = [[2, 1], [1, 1]] (since R^2 = [[5, 3], [3, 2]] -> use R=[[2,1],[1,1]] => H=[[5,3],[3,2]]).
    r = ((Q(2), Q(1)), (Q(1), Q(1)))
    h = _multiply(r, r)
    z_exact = ((Q(1), Q(-1)), (Q(-1), Q(2)))
    err0 = whitening_error_squared(h, z_exact)
    require(err0 == 0, f"exact whitening residual nonzero: {err0}")
    # Perturbed SPD Z yields exact positive residual.
    z_pert = ((Q(1), Q(-1)), (Q(-1), Q(2) + Q(1, 8)))
    err_pert = whitening_error_squared(h, z_pert)
    require(err_pert > 0, "perturbed whitening residual should be positive")
    # Indefinite and zero-Gram negative controls must be rejected.
    rejected = []
    for label, mat in (("indefinite", ((1, 0), (0, -1))), ("zero_gram", ((0, 0), (0, 0)))):
        try:
            _spd_check(mat)
        except ValueError:
            rejected.append(label)
    require(rejected == ["indefinite", "zero_gram"], f"bad SPD negative controls: {rejected}")
    return {"exact_residual": str(err0), "perturbed_residual": str(err_pert), "rejected_controls": rejected}


def check_wire_and_condition_identities():
    record_bytes = 8 + 64 + 120 + 1008 + 12
    require(record_bytes == 1212, "record byte sum mismatch")
    sealed_bytes = 45 * record_bytes * 2
    require(sealed_bytes == 109080, "sealed bytes mismatch")
    sealed_elements = 960 * 192 * 2
    sealed_bpe = Q(sealed_bytes * 8, sealed_elements)
    require(sealed_bpe == Q(303, 128), f"sealed bpe mismatch: {sealed_bpe}")
    active_total_bpe = Q((sealed_bytes + 98304) * 8, 1024 * 192 * 2)
    require(active_total_bpe == Q(8641, 2048), f"active window bpe mismatch: {active_total_bpe}")
    q4k_bpw = Q(144 * 8, 256)
    q40_bpw = Q(18 * 8, 32)
    q3_bpw = Q(14 * 8, 32)
    require(q4k_bpw == Q(9, 2) and q40_bpw == Q(9, 2) and q3_bpw == Q(7, 2), "block bpw mismatch")
    kappa_cap = 1 + Q(1536, Q(1, 20))
    require(kappa_cap == 30721, f"kappa cap mismatch: {kappa_cap}")
    return {
        "sealed_bpe": str(sealed_bpe),
        "active_window_bpe": str(active_total_bpe),
        "q4k_q40_bpw": str(q4k_bpw),
        "q3_bpw": str(q3_bpw),
        "max_ridge_kappa_k1536_a005": str(kappa_cap),
    }


def main():
    out = {
        "z2_extrema": check_z2_extrema(),
        "householder3": check_householder3(),
        "gt_thorp192": check_gt_thorp192(),
        "spd_whitening_oracle": check_spd_whitening_oracle(),
        "wire_and_condition": check_wire_and_condition_identities(),
        "verdict": "PASS",
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
