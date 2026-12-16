"""Rational group codec and one-query attention reference. No native or tensor imports."""

from bisect import bisect_left
from decimal import Decimal, localcontext
from fractions import Fraction as Q


# Fixed signs in input order, from the existing signed transform (seed 71).
_SIGNS = "++++---++---+--++-+-++--++--+---++--+-+--+--+---++--+-++-++-+--+"
_RADII = tuple(Q(8 + i % 8, 2**19) * (1 << (i // 8)) for i in range(256))


def _stride(mode, bits):
    if mode not in (0, 1, 2, 3) or bits not in (2, 3, 4):
        raise ValueError("unknown format")
    return 8 * bits + (2 if mode == 1 else 4)


def _half(code):
    exp, frac = divmod(code & 32767, 1024)
    if exp == 31:
        raise ValueError("nonfinite endpoint")
    units = (1024 + frac) << (exp - 1) if exp else frac
    return Q(-units if code & 32768 else units, 2**24)


def _endpoint(x):
    """Round in units of the smallest subnormal, using ties to even."""
    if abs(x) > 65504:
        raise ValueError("endpoint overflow")
    units = abs(x) * 2**24
    shift = max(0, int(units).bit_length() - 11)
    code = shift * 1024 + round(units / (1 << shift))
    return code + (32768 if x < 0 else 0)


def _sign(x):
    return [v if s == "+" else -v for s, v in zip(_SIGNS, x, strict=True)]


def _walsh(x):
    # Direct matrix multiplication, independent of the butterfly implementation.
    return [sum(-v if (i & j).bit_count() % 2 else v for j, v in enumerate(x)) / 8
            for i in range(64)]


def _affine(x, levels):
    a, b = _endpoint(min(x)), _endpoint(max(x))
    lo, hi = _half(a), _half(b)
    codes = [0] * 64
    if lo < hi:
        codes = [min(levels, max(0, ((v - lo) * levels / (hi - lo) + Q(1, 2)) // 1))
                 for v in x]
    return a.to_bytes(2, "little") + b.to_bytes(2, "little"), codes


def _wrapped(x, width, slots, weights):
    magnitudes = sorted(map(abs, x), reverse=True)
    start = bisect_left(_RADII, max(magnitudes[slots], magnitudes[0] / 3))
    if start == 256:
        raise ValueError("group exceeds radius budget")
    n = 1 << width

    def quantize(i):
        s = _RADII[i]
        header = bytearray([i])
        codes, loss = [], Q()
        for j, (v, weight) in enumerate(zip(x, weights, strict=True)):
            if abs(v) > s:
                header.append((64 if v > 0 else 128) + j)
                v -= 2 * s if v > 0 else -2 * s
            code = min(n - 1, (v + s) * n // (2 * s))
            codes.append(code)
            loss += weight * (v - (2 * code + 1 - n) * s / n) ** 2
        return loss, bytes(header).ljust(1 + slots, b"\0"), codes

    _, header, codes = min(quantize(i) for i in range(start, min(start + 4, 256)))
    return header, codes


def encode(mode, bits, x, importance=None):
    """Pack exact values with optional nonnegative diagonal distortion weights."""
    _stride(mode, bits)
    x = list(map(Q, x))
    weights = list(map(Q, importance)) if importance is not None else [1] * 64
    if len(x) != 64 or len(weights) != 64 or min(weights) < 0:
        raise ValueError("invalid group")
    if mode in (1, 3):
        header, codes = _wrapped(x, bits, mode, weights)
    else:
        if importance is not None:
            raise ValueError("importance requires wrap")
        header, codes = _affine(_walsh(_sign(x)) if mode == 2 else x, (1 << bits) - 1)
    word = sum(c << (j * bits) for j, c in enumerate(codes))
    return header + word.to_bytes(bits * 8, "little")


def decode(mode, bits, wire):
    """Return the reconstruction and its coarse component in physical units."""
    if len(wire) != _stride(mode, bits):
        raise ValueError("wrong group length")
    n = 1 << bits
    word = int.from_bytes(wire[-bits * 8:], "little")
    codes = [(word >> (bits * j)) % n for j in range(64)]
    coarse = [Q()] * 64
    if mode in (1, 3):
        s, last = _RADII[wire[0]], -1
        for slot in wire[1:1 + mode]:
            if slot == 0:
                last = 64
                continue
            direction, index = divmod(slot, 64)
            if direction not in (1, 2) or index <= last:
                raise ValueError("noncanonical exception")
            coarse[index] = 2 * s if direction == 1 else -2 * s
            last = index
        values = [g + s * (2 * c + 1 - n) / n for c, g in zip(codes, coarse)]
    else:
        lo, hi = (_half(int.from_bytes(wire[j:j+2], "little")) for j in (0, 2))
        if lo > hi:
            raise ValueError("reversed endpoints")
        values = [lo + c * (hi - lo) / (n - 1) for c in codes]
        if mode == 2:
            values = _sign(_walsh(values))
    return values, coarse


def matvec(mode, bits, wire, vector):
    """Multiply a dense row-major packed matrix by an exact vector."""
    stride = _stride(mode, bits)
    v = list(map(Q, vector))
    if not wire or not v or len(v) % 64 or len(wire) % (stride * (len(v) // 64)):
        raise ValueError("inconsistent matrix shape")
    result = []
    for start in range(0, len(wire), stride):
        j = start // stride * 64 % len(v)
        if j == 0:
            result.append(Q())
        row, _ = decode(mode, bits, wire[start:start + stride])
        result[-1] += sum(a * b for a, b in zip(row, v[j:j + 64], strict=True))
    return result


def attention(mode, bits, keys, values, query):
    """Exact logits and tied-score means. Use 80-digit softmax for unequal scores."""
    if len(query) != 64 or len(keys) != len(values):
        raise ValueError("inconsistent attention dimensions")
    stride = _stride(mode, bits)
    scores = [v / 8 for v in matvec(mode, bits, keys, query)]
    rows = [decode(mode, bits, values[j:j + stride])[0]
            for j in range(0, len(values), stride)]
    columns = zip(*rows, strict=True)
    peak = max(scores)
    if min(scores) == peak:
        return [sum(column) / len(rows) for column in columns]

    def decimal(x):
        return Decimal(x.numerator) / x.denominator

    with localcontext() as ctx:
        ctx.prec = 80
        weights = [decimal(s - peak).exp() for s in scores]
        total = sum(weights)
        return [sum(w * decimal(x) for w, x in zip(weights, column, strict=True)) / total
                for column in columns]
