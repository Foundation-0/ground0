"""Binary64 reference paths. No data, probe, task, seed or gauge key arguments."""
from itertools import permutations
import numpy as np

import models as m
from merge import require

METHODS = ("linear", "relu", "cayley", "polar", "balanced", "rank2")
I = np.eye(2)


def transpose(x):
    return x.swapaxes(-2, -1)


def assignment(cost):
    """Primal-dual assignment with a dual feasibility certificate."""
    n = len(cost)
    u, v = np.zeros(n+1), np.zeros(n+1)
    parent, matched = np.zeros(n+1, int), np.zeros(n+1, int)
    for i in range(1, n+1):
        matched[0] = i
        seen, slack = np.zeros(n+1, bool), np.full(n+1, np.inf)
        col = 0
        while matched[col]:
            seen[col] = True
            row = matched[col]
            free = np.flatnonzero(~seen)
            reduced = cost[row-1, free-1] - u[row] - v[free]
            better = reduced < slack[free]
            parent[free[better]] = col
            slack[free[better]] = reduced[better]
            col = free[slack[free].argmin()]
            step = slack[col]
            u[matched[seen]] += step
            v[seen] -= step
            slack[free] -= step
        while col:
            matched[col] = matched[parent[col]]
            col = parent[col]
    order = matched[1:].argsort()
    gap = cost - u[1:, None] - v[None, 1:]
    require(gap.min() > -1e-10 and abs(gap[np.arange(n), order]).max() < 1e-10,
            "assignment dual certificate")
    return order


def joint(a, b):
    """Independent M6 Joint implementation, on the nonzero trained units."""
    def balanced_rows(theta):
        u, w, q, k, v, o, _ = m.unpack(theta)
        d = np.sqrt(np.linalg.norm(w, axis=1) / np.linalg.norm(u, axis=1))[:, None]
        return d, np.hstack((d*u, w/d)), np.stack((np.concatenate((q,k), -1),
                                                    np.concatenate((v,o), -1)))
    da, ua, x = balanced_rows(a)
    db, ub, y = balanced_rows(b)
    order = assignment(((ua[:, None] - ub[None, :])**2).sum(-1))
    out = b.copy()
    u, w, *blocks, _ = m.unpack(out)
    d = db[order] / da
    u[:] = u[order] * d
    w[:] = w[order] / d
    left, _, right = np.linalg.svd(x[:, :, None] @ transpose(y[:, None]))
    rotated = (left @ right) @ y[:, None]
    cost = ((rotated - x[:, :, None])**2).sum(axis=(0, 3, 4))
    p = min(permutations(range(m.HEADS)), key=lambda p: sum(cost[i, j] for i, j in enumerate(p)))
    for k, block in enumerate(blocks):
        block[:] = rotated[k//2, np.arange(m.HEADS), list(p), :, k%2*8:k%2*8+8]
    return out


def root(a):
    s, v = np.linalg.eigh(a)
    require(s.min() > 0, "positive definite Gram required")
    return (v*np.sqrt(s)[..., None, :]) @ transpose(v)


def frame(l, r):
    """G L and G^-T R have the same row Gram."""
    h = root(l @ transpose(l))
    inv = np.linalg.inv(h)
    g = root(inv @ root(h @ r @ transpose(r) @ h) @ inv)
    return g, np.concatenate((g @ l, np.linalg.solve(g, r)), axis=-1)


def relative(l0, r0, l1, r1):
    ga, a = frame(l0, r0)
    gb, b = frame(l1, r1)
    u, _, v = np.linalg.svd(a @ transpose(b))
    # Stay in the identity component after the initial O(2) match.
    u[..., :, -1] *= np.linalg.det(u @ v)[..., None]
    d = np.linalg.solve(gb, transpose(u @ v) @ ga)
    require(np.all(np.trace(d, axis1=-2, axis2=-1) > -2*np.sqrt(np.linalg.det(d))),
            "Cayley pole in closed interval")
    return d


def paired(l0, r0, l1, r1, t):
    d = relative(l0, r0, l1, r1)
    c = (d-I) @ np.linalg.inv(d+I)
    h = (I+t*c) @ np.linalg.inv(I-t*c)
    l = (1-t)*l0 + t*np.linalg.solve(d, l1)
    r = (1-t)*r0 + t*(transpose(d) @ r1)
    return h @ l, np.linalg.solve(transpose(h), r)


def polar(l0, r0, l1, r1, t):
    """Thin polar of each stack, ambient orthogonal Cayley and linear SPD."""
    a, b = (np.concatenate((l, r), -1) for l, r in ((l0, r0), (l1, r1)))
    p, q = root(a @ transpose(a)), root(b @ transpose(b))
    u, v = transpose(np.linalg.solve(p, a)), transpose(np.linalg.solve(q, b))
    x, y = u+v, v-u
    w = np.linalg.solve(transpose(x) @ x, transpose(x))
    k = y @ w - transpose(y @ w) - transpose(w) @ (transpose(x) @ y) @ w
    eye = np.eye(k.shape[-1])
    z = np.linalg.solve(eye-t*k, (eye+t*k) @ u)
    return np.split(((1-t)*p + t*q) @ transpose(z), 2, axis=-1)


def svd_pair(l0, r0, l1, r1, t, width):
    mbar = (1-t)*(transpose(l0) @ r0) + t*(transpose(l1) @ r1)
    u, s, v = np.linalg.svd(mbar, full_matrices=False)
    u, v = transpose(u)[..., :width, :], v[..., :width, :]
    scale = np.sqrt(np.where(s > 1e-12*s[..., :1], s, 0)[..., :width, None])
    pivot = np.take_along_axis(u, abs(u).argmax(-1, keepdims=True), axis=-1)
    scale *= np.where(pivot < 0, -1, 1)
    return scale*u, scale*v


def heads(method, a, b, t):
    if method not in METHODS or not 0 <= t <= 1:
        raise ValueError("method or alpha")
    if t == 0 or t == 1:
        return a if t == 0 else b
    if method in ("linear", "relu"):
        return tuple((1-t)*x + t*y for x, y in zip(a, b, strict=True))
    l0, r0 = np.stack(a[::2]), np.stack(a[1::2])
    l1, r1 = np.stack(b[::2]), np.stack(b[1::2])
    args = l0, r0, l1, r1, t
    if method == "cayley":
        l, r = paired(*args)
    elif method == "polar":
        l, r = polar(*args)
    else:
        l, r = svd_pair(*args, 4 if method == "balanced" else 2)
    return l[0], r[0], l[1], r[1]


def relu(a, w, b, v, t):
    def norm(x):
        n = np.linalg.norm(x, axis=1, keepdims=True)
        return np.where(n > 0, n, 1)
    x, y = norm(a), norm(b)
    z = np.exp((1-t)*np.log(x) + t*np.log(y))
    return z*((1-t)*(a/x) + t*(b/y)), ((1-t)*(x*w) + t*(y*v))/z


def path(method, a, b, t):
    """b is already Joint aligned. Return U,W,Q,K,V,O,bias."""
    if t == 0 or t == 1:
        return m.unpack(a if t == 0 else b)
    if method == "linear":
        return m.unpack((1-t)*a + t*b)
    x, y = m.unpack(a), m.unpack(b)
    u, w = relu(*x[:2], *y[:2], t)
    return u, w, *heads(method, x[2:6], y[2:6], t), (1-t)*x[-1] + t*y[-1]


def pack(parts):
    """Stable C wire layout, each head zero-padded to four channels."""
    u, w, *blocks, bias = parts
    h = np.zeros((4, 3, 4, 8))
    h[:, :, :blocks[0].shape[-2]] = blocks
    return np.concatenate((u.ravel(), w.ravel(), h.ravel(), bias))
