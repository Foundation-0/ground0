"""Small attention classifiers. All arrays and gradients use binary64 on the CPU."""

import numpy as np

WIDTH, HEADS, DIM = 32, 3, 8
SIZE = WIDTH * (DIM + 1 + 2) + 4 * HEADS * 2 * DIM + 2
STEPS, BATCH = 500, 96
_INV_SQRT2 = 1.0 / np.sqrt(2.0)


def data(task, split):
    """One common split per task and independent pseudorandom streams across splits."""
    n, index = {"train": (4096, 0), "dev": (1024, 1), "test": (1024, 2)}[split]
    rng = np.random.default_rng([81742, {"geometry": 0, "lookup": 1}[task], index])
    if task == "geometry":
        # Membership in a disc whose center is the mean of four context points.
        x = rng.normal(0, 0.08, (n, 5, DIM))
        x[:, 0, :2] = rng.uniform(-1, 1, (n, 2))
        x[:, 1:, :2] += rng.uniform(-0.5, 0.5, (n, 1, 2))
        delta = x[:, 0, :2] - x[:, 1:, :2].mean(axis=1)
        y = np.sum(delta**2, axis=1) < 0.82**2
    else:
        # One-hot addresses, four independently sampled bits in shuffled order.
        x = rng.normal(0, 0.05, (n, 5, DIM))
        address = rng.integers(4, size=n)
        keys = rng.permuted(np.broadcast_to(np.arange(4), (n, 4)), axis=1)
        bits = rng.integers(2, size=(n, 4))
        x[:, 0, :4] = np.eye(4)[address]
        x[:, 1:, :4] = np.eye(4)[keys]
        x[:, 1:, 4] = 2 * bits - 1
        y = bits[keys == address[:, None]]
    return x, y.astype(np.int64)


def unpack(theta):
    """Expose U (bias last), W, Q, K, V, O and final bias as writable views."""
    if theta.shape != (SIZE,):
        raise ValueError("Unexpected parameter vector shape")
    end = WIDTH * (DIM + 1)
    u = theta[:end].reshape(WIDTH, DIM + 1)
    w = theta[end:end + WIDTH * 2].reshape(WIDTH, 2)
    q, k, v, o = theta[end + WIDTH * 2:-2].reshape(4, HEADS, 2, DIM)
    return u, w, q, k, v, o, theta[-2:]


def initialize(rng):
    theta = rng.standard_normal(SIZE)
    u, w, _, _, _, _, bias = unpack(theta)
    u[:, :-1] *= np.sqrt(2 / DIM)
    u[:, -1] *= 0.05
    w /= np.sqrt(WIDTH)
    theta[WIDTH * (DIM + 3):-2] /= np.sqrt(DIM)
    bias.fill(0)
    return theta


def _softmax(a):
    z = np.exp(a - a.max(axis=-1, keepdims=True))
    return z / z.sum(axis=-1, keepdims=True)


def _forward(theta, x):
    u, _, Q, K, V, O, _ = unpack(theta)
    n, length, _ = x.shape
    query = x[:, 0]
    tokens = x[:, 1:].reshape(-1, DIM)
    q = (query @ Q.reshape(-1, DIM).T).reshape(n, HEADS, 2)
    k = (tokens @ K.reshape(-1, DIM).T).reshape(n, length - 1, HEADS, 2)
    v = (tokens @ V.reshape(-1, DIM).T).reshape(n, length - 1, HEADS, 2)
    a = _softmax(np.einsum("nhd,nthd->nht", q, k) * _INV_SQRT2)
    values = np.einsum("nht,nthd->nhd", a, v).reshape(n, -1)
    z = query + values @ O.reshape(-1, DIM)
    h = np.maximum(z @ u[:, :-1].T + u[:, -1], 0)
    return z, h, (query, tokens, q, k, v, a, values)


def features(theta, x):
    """Return the attention residual and hidden ReLU activations."""
    return _forward(theta, x)[:2]


def predict(theta, x):
    _, w, _, _, _, _, bias = unpack(theta)
    return features(theta, x)[1] @ w + bias


def _gradient(theta, x, y):
    n = len(y)
    u, w, _, _, _, O, bias = unpack(theta)
    z, h, (query, tokens, q, k, v, a, values) = _forward(theta, x)
    grad = np.empty_like(theta)
    du, dw, dQ, dK, dV, dO, dbias = unpack(grad)
    dl = _softmax(h @ w + bias)
    dl[np.arange(n), y] -= 1
    dl /= n
    dbias[:] = dl.sum(axis=0)
    dw[:] = h.T @ dl
    dh = (dl @ w.T) * (h > 0)
    du[:, -1] = dh.sum(axis=0)
    du[:, :-1] = dh.T @ z
    dz = dh @ u[:, :-1]
    dO[:] = (values.T @ dz).reshape(O.shape)
    dvalues = (dz @ O.reshape(-1, DIM).T).reshape(n, HEADS, 2)
    dv = np.einsum("nht,nhd->nthd", a, dvalues)
    da = np.einsum("nhd,nthd->nht", dvalues, v)
    ds = a * (da - (a * da).sum(axis=2, keepdims=True)) * _INV_SQRT2
    dq = np.einsum("nht,nthd->nhd", ds, k)
    dk = np.einsum("nht,nhd->nthd", ds, q)
    dQ[:] = (dq.reshape(n, -1).T @ query).reshape(O.shape)
    dK[:] = (dk.reshape(len(tokens), -1).T @ tokens).reshape(O.shape)
    dV[:] = (dv.reshape(len(tokens), -1).T @ tokens).reshape(O.shape)
    return grad


def train(x, y, seed):
    """Fixed-schedule Adam with replacement. No evaluation or calibration arguments."""
    rng = np.random.default_rng(seed)
    theta = initialize(rng)
    m, v = np.zeros_like(theta), np.zeros_like(theta)
    for step in range(1, STEPS + 1):
        sample = rng.integers(len(y), size=BATCH)
        g = _gradient(theta, x[sample], y[sample])
        m = 0.9 * m + 0.1 * g
        v = 0.999 * v + 0.001 * g**2
        rate = 0.01 * min(1, (STEPS + 1 - step) / 100)
        theta -= rate * (m / (1 - 0.9**step)) / (np.sqrt(v / (1 - 0.999**step)) + 1e-8)
    if not np.isfinite(theta).all():
        raise RuntimeError("Nonfinite trained parameters")
    return theta


def check_grad():
    """Central differences in one independent direction per parameter block per task."""
    rng = np.random.default_rng(54729)
    errors = []
    for task in ("geometry", "lookup"):
        x, y = data(task, "train")
        x, y = x[:17], y[:17]
        theta = initialize(rng)
        g = _gradient(theta, x, y)

        def objective(t):
            logits = predict(t, x)
            return np.mean(np.logaddexp.reduce(logits, axis=1) - logits[np.arange(len(y)), y])

        for i in range(7):
            direction = np.zeros(SIZE)
            block = unpack(direction)[i]
            block[:] = rng.standard_normal(block.shape)
            direction /= np.linalg.norm(direction)
            eps = 1e-6
            estimate = (objective(theta + eps * direction) - objective(theta - eps * direction)) / (2 * eps)
            errors.append(abs(estimate - direction @ g))
    if not np.isfinite(errors).all() or max(errors) > 2e-8:
        raise RuntimeError(f"Gradient check failed: {errors}")
    return float(max(errors))
