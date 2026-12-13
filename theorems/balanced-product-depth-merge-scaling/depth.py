"""M6 attention with two to four trainable affine layers in the ReLU readout."""
import csv
import hashlib
import json
import sys
from collections import defaultdict
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import models as m
from paths import heads
from merge import (GRID, ROOT, TASKS, Kernel, adversary, load_checkpoints,
                   require, seeds)

WIDTH = m.WIDTH
METHODS = ("raw", "perm", "linear", "cayley", "balanced")
METRICS = ("mid_ce", "drop_pp", "area_pos", "max_ce", "mid_logit_rmse")


def initialize(rng, seed, depth):
    """Keep the M6 minibatches and shared initial blocks fixed across depths."""
    base = m.initialize(rng)
    extra = np.random.default_rng([seed, 1927]).standard_normal((depth-2, WIDTH, WIDTH+1))
    extra[:, :, :-1] *= np.sqrt(2 / WIDTH)
    extra[:, :, -1] *= 0.05
    return np.concatenate((base, extra.ravel()))


def unpack(theta):
    u, w, q, k, v, o, bias = m.unpack(theta[:m.SIZE])
    extra = theta[m.SIZE:].reshape(-1, WIDTH, WIDTH+1)
    return [u, *extra], w.T, (q, k, v, o), bias


def hidden(layers, z):
    states = [z]
    for layer in layers:
        states.append(np.maximum(states[-1] @ layer[:, :-1].T + layer[:, -1], 0))
    return states


def predict(params, x):
    layers, out, (q, k, v, o), bias = params
    # SVD fits may change the latent width. The score scale is the trained 1/sqrt(2).
    n, length, d = x.shape
    heads, rank, _ = q.shape
    query = x[:, 0]
    tokens = x[:, 1:].reshape(-1, d)
    qx = (query @ q.reshape(-1, d).T).reshape(n, heads, rank)
    kx = (tokens @ k.reshape(-1, d).T).reshape(n, length-1, heads, rank)
    vx = (tokens @ v.reshape(-1, d).T).reshape(n, length-1, heads, rank)
    prob = m._softmax(np.einsum("nhd,nthd->nht", qx, kx) * m._INV_SQRT2)
    value = np.einsum("nht,nthd->nhd", prob, vx).reshape(n, -1)
    z = query + value @ o.reshape(-1, d)
    return hidden(layers, z)[-1] @ out.T + bias


def gradient(theta, x, y):
    """Extend the M6 reverse pass by backpropagating through all hidden layers."""
    n = len(y)
    layers, out, (_, _, _, o), bias = unpack(theta)
    z, first, (query, tokens, q, k, v, p, values) = m._forward(theta[:m.SIZE], x)
    states = [z, *hidden(layers[1:], first)]
    grad = np.empty_like(theta)
    du, dout, (dq, dk, dv, do), dbias = unpack(grad)
    dl = m._softmax(states[-1] @ out.T + bias)
    dl[np.arange(n), y] -= 1
    dl /= n
    dbias[:] = dl.sum(axis=0)
    dout[:] = dl.T @ states[-1]
    dz = dl @ out
    for i in reversed(range(len(layers))):
        dz *= states[i+1] > 0
        du[i][:, -1] = dz.sum(axis=0)
        du[i][:, :-1] = dz.T @ states[i]
        dz = dz @ layers[i][:, :-1]
    do[:] = (values.T @ dz).reshape(o.shape)
    dvalues = (dz @ o.reshape(-1, m.DIM).T).reshape(n, m.HEADS, 2)
    dvx = np.einsum("nht,nhd->nthd", p, dvalues)
    dp = np.einsum("nhd,nthd->nht", dvalues, v)
    ds = p * (dp - (p*dp).sum(axis=2, keepdims=True)) * m._INV_SQRT2
    dqx = np.einsum("nht,nthd->nhd", ds, k)
    dkx = np.einsum("nht,nhd->nthd", ds, q)
    dq[:] = (dqx.reshape(n, -1).T @ query).reshape(o.shape)
    dk[:] = (dkx.reshape(len(tokens), -1).T @ tokens).reshape(o.shape)
    dv[:] = (dvx.reshape(len(tokens), -1).T @ tokens).reshape(o.shape)
    return grad


def check_gradient(x, y, depth):
    rng = np.random.default_rng(544)
    theta = initialize(rng, 544, depth)
    g = gradient(theta, x, y)
    if depth == 2:
        require(np.allclose(g, m._gradient(theta, x, y), atol=1e-13, rtol=0), "M6 gradient")

    def loss(point):
        z = predict(unpack(point), x)
        return (np.logaddexp.reduce(z, axis=1)-z[np.arange(len(y)), y]).mean()

    errors = []
    for i in range(depth+5):
        d = np.zeros_like(theta)
        layers, w, heads, bias = unpack(d)
        block = (*layers, w, *heads, bias)[i]
        block[:] = rng.normal(size=block.shape)
        d /= np.linalg.norm(d)
        h = 1e-6
        slope = (loss(theta+h*d)-loss(theta-h*d))/(2*h)
        errors.append(abs(slope - g@d))
    require(np.isfinite(errors).all() and max(errors) < 1e-7, "depth gradient")
    return max(errors)


def train(x, y, seed, depth):
    rng = np.random.default_rng(seed)
    theta = initialize(rng, seed, depth)
    moment, second = np.zeros_like(theta), np.zeros_like(theta)
    for step in range(1, m.STEPS+1):
        idx = rng.integers(len(y), size=m.BATCH)
        g = gradient(theta, x[idx], y[idx])
        moment = .9*moment + .1*g
        second = .999*second + .001*g**2
        rate = .01*min(1., (m.STEPS+1-step)/100)
        theta -= rate * (moment/(1-.9**step)) / (np.sqrt(second/(1-.999**step))+1e-8)
    require(np.isfinite(theta).all(), "nonfinite training")
    return theta


def incident(params):
    layers, out = params[:2]
    return [*(layer[:, :-1] for layer in layers[1:]), out]


def transform(params, i, scale=1., perm=slice(None)):
    row, col = params[0][i], incident(params)[i]
    row[:] = row[perm] * scale
    col[:] = col[:, perm] / np.asarray(scale).T


def pdo(theta, seed):
    """Reuse the M6 rotations, then independently derange and rescale each hidden layer."""
    if len(theta) == m.SIZE:
        return adversary(theta, seed, 2.)
    result = theta.copy()
    params = unpack(result)
    for target, source in zip(params[2], unpack(adversary(theta[:m.SIZE], seed, 2.))[2], strict=True):
        target[:] = source
    g = np.random.default_rng(seed)
    for i in range(len(params[0])):
        while True:
            perm = g.permutation(WIDTH)
            if (perm != np.arange(WIDTH)).all():
                break
        z = g.normal(size=WIDTH)
        d = np.exp(2 * (z-z.mean()) / z.std())[:, None]
        transform(params, i, d, perm)
    return result


def normalize(params, balance=False):
    scales = []
    for i, row in enumerate(params[0]):
        lengths = np.linalg.norm(row, axis=1, keepdims=True)
        d = 1 / np.where(lengths > 0, lengths, 1.)
        scales.append(d)
        transform(params, i, d)
    if balance:
        for i in reversed(range(len(scales))):
            incoming = np.linalg.norm(params[0][i], axis=1)
            outgoing = np.linalg.norm(incident(params)[i], axis=0)
            require((incoming > 0).all() and (outgoing > 0).all(), "degenerate deep unit")
            d = np.sqrt(outgoing / incoming)[:, None]
            scales[i] *= d
            transform(params, i, d)
    return scales


def hungarian(kernel, a, b):
    """Use M6's C Hungarian routine on rows, with zero outputs and one dummy head."""
    if kernel is None:
        from paths import assignment
        return assignment(((a[:,None] - b[None,:])**2).sum(-1))
    n, features = a.shape
    x, y = [np.concatenate((p.ravel(), np.zeros(n+8+1))) for p in (a, b)]
    out = np.empty_like(x)
    status = kernel.fn(1, 1, n, features, 1, 1, 1, 0, x.ctypes.data, y.ctypes.data,
                       None, None, out.ctypes.data)
    require(status == 0, "incident assignment")
    ids = {row.tobytes(): j for j, row in enumerate(b)}
    require(len(ids) == n, "ambiguous incident rows")
    selected = out[:n*features].reshape(n, features)
    return np.array([ids[row.tobytes()] for row in selected])


def align(kernel, a, b, joint):
    mode = "joint" if joint else "perm"
    if kernel is None:
        from paths import joint as python_joint
        require(joint, "pure Python oracle expects Joint")
        m6 = python_joint(a[:m.SIZE], b[:m.SIZE])
    else:
        m6 = kernel.prepare(mode, a[None, :m.SIZE], b[None, :m.SIZE])()[0]
    if len(a) == m.SIZE:
        return m6
    ref, result = unpack(a.copy()), b.copy()
    other = unpack(result)
    for dst, src in zip(other[2], unpack(m6)[2], strict=True):
        dst[:] = src
    if joint:
        lift = normalize(ref, balance=True)
        normalize(other, balance=True)
        # A forward pass starts at a zero-residual assignment on generic orbit copies.
        for i, (x, y) in enumerate(zip(ref[0], other[0], strict=True)):
            transform(other, i, perm=hungarian(kernel, x, y))

    def features(params, i):
        return np.hstack((params[0][i], incident(params)[i].T))

    for _ in range(100):
        changed = False
        for i in range(len(ref[0])):
            x, y = features(ref, i), features(other, i)
            perm = hungarian(kernel, x, y)
            if np.sum((x-y[perm])**2) < np.sum((x-y)**2):
                transform(other, i, perm=perm)
                changed = True
        if not changed:
            break
    else:
        raise RuntimeError("weight matching did not converge")
    if joint:
        for i, d in enumerate(lift):
            transform(other, i, 1/d)
    return result


def interpolate(a, b, method, t):
    if t == 0 or t == 1:
        return unpack(a if t == 0 else b)
    if method in ("raw", "perm", "linear"):
        return unpack((1-t)*a + t*b)
    x, y = a.copy(), b.copy()
    ca, cb = normalize(unpack(x)), normalize(unpack(y))
    params = unpack((1-t)*x + t*y)
    for i, (u, v) in enumerate(zip(ca, cb, strict=True)):
        transform(params, i, np.exp(-((1-t)*np.log(u) + t*np.log(v))))
    return params[0], params[1], heads(method, unpack(a)[2], unpack(b)[2], t), params[3]


def evaluate(a, b, method, x, y, start, finish, same, maxima):
    scores = []
    for t in GRID:
        logits = predict(interpolate(a, b, method, t), x)
        require(np.isfinite(logits).all(), "nonfinite depth logits")
        if t == 0. or t == 1. or (same and method in METHODS[2:]):
            target = start if t == 0. else finish
            err = np.abs(logits-target).max()
            field = "endpoint_logit" if t in (0., 1.) else "orbit_logit"
            maxima[field] = max(maxima[field], err)
            require(err < 1e-9 and np.array_equal(logits.argmax(1), target.argmax(1)),
                    "deep gauge changed function")
        sign = 1 - 2*y
        loss = np.logaddexp(0, (logits[:, 1]-logits[:, 0])*sign).mean()
        rmse = np.sqrt(np.mean((logits-((1-t)*start+t*finish))**2))
        scores.append((loss, (logits.argmax(1) == y).mean(), rmse))
    s = np.array(scores)
    ts = np.array(GRID)[:, None]
    delta = s - ((1-ts)*s[0] + ts*s[-1])
    ce, drop = delta[:, 0], -100*delta[:, 1]
    summary = (ce[5], drop[5], np.trapezoid(np.maximum(ce, 0), dx=.1), ce.max(), s[5, 2])
    if same and method in METHODS[2:]:
        maxima["orbit_barrier"] = max(maxima["orbit_barrier"], abs(ce).max())
        require(abs(ce).max() < 1e-10 and (abs(drop) < 1e-10).all(), "orbit metrics")
    return np.column_stack((ts, s, ce, drop)), summary


def write(path, header, rows):
    with path.open("w") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


def check_m6(curves):
    """Match every L2 Raw, Perm and Joint Linear point to the frozen M6 data."""
    def key(row):
        fields = ("task", "family", "shift", "pair", "alpha")
        return (*[row[k] for k in fields], row["method"].replace("linear", "joint"))

    def obs(row):
        return np.array([float(row[k]) for k in ("ce", "accuracy", "barrier", "drop_pp")])

    with (ROOT / "data/m6.csv").open() as stream:
        reference = {key(row): obs(row) for row in csv.DictReader(stream)
                     if row["method"] in ("raw", "perm", "joint") and row["shift"] != "PDO.5"}
    require(len(reference) == 1980, "M6 coverage")
    with curves.open() as stream:
        errors = [abs(obs(row) - reference.pop(key(row))).max() for row in csv.DictReader(stream)
                  if row["depth"] == "2" and row["method"] in METHODS[:3]]
    require(not reference and np.isfinite(errors).all() and max(errors) < 1e-10, "M6 scores")
    return max(errors)


def run(directory):
    kernel = Kernel()
    base = load_checkpoints(ROOT / "data")
    maxima = defaultdict(float)
    trained, pairs, groups, means, effects = [], [], defaultdict(list), [], []
    keys = ("task", "depth", "family", "shift", "method")
    details = (*keys, "pair", "seed_a", "seed_b")
    with (directory / "depth_curves.csv").open("w") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow((*details, "alpha", "ce", "accuracy", "logit_rmse", "barrier", "drop_pp"))
        for ti, task in enumerate(TASKS):
            train_x, train_y = m.data(task, "train")
            x, y = m.data(task, "test")
            for depth in range(2, 5):
                err = check_gradient(train_x[:17], train_y[:17], depth)
                maxima["gradient"] = max(maxima["gradient"], err)
                checkpoints = []
                for pair, ref in enumerate(base[ti]):
                    sa, sb = seeds(ti, pair)
                    seed = 8000 + ti*100 + pair
                    a, b = ref if depth == 2 else (train(train_x, train_y, s, depth) for s in (sa, sb))
                    checkpoints.extend((a, b))
                    configs = [("independent", "clean", b),
                               ("independent", "PDO2", pdo(b, seed)),
                               ("orbit", "PDO2", pdo(a, seed))]
                    fixed = [(fam, shift, partner, align(kernel, a, partner, False),
                              align(kernel, a, partner, True)) for fam, shift, partner in configs]
                    for i, target, field in ((1, fixed[0][-1], "regauge_param"),
                                             (2, a, "orbit_param")):
                        err = np.abs(fixed[i][-1]-target).max()
                        maxima[field] = max(maxima[field], err)
                        require(err < 1e-10, field)
                    start, end = (predict(unpack(p), x) for p in (a, b))
                    for s, theta, prediction in ((sa, a, start), (sb, b, end)):
                        trained.append((task, depth, pair, s, (prediction.argmax(1) == y).mean(),
                                        hashlib.sha256(theta.tobytes()).hexdigest()))
                    for family, shift, raw, perm, joint in fixed:
                        same = family == "orbit"
                        for method in METHODS:
                            endpoint = {"raw": raw, "perm": perm}.get(method, joint)
                            key = (task, depth, family, shift, method)
                            row = (*key, pair, sa, sa if same else sb)
                            points, metrics = evaluate(a, endpoint, method, x, y, start,
                                                       start if same else end, same, maxima)
                            writer.writerows((*row, *point) for point in points)
                            groups[key].append(metrics)
                            pairs.append((*row, *metrics))
                if depth != 2:
                    np.save(directory / f"depth_{task}_{depth}.npy", np.array(checkpoints))
    maxima["M6_score"] = check_m6(directory / "depth_curves.csv")
    require(len(pairs) == 900 and len(trained) == 120, "depth coverage")
    require(len({r[-1] for r in trained}) == 120, "duplicate depth checkpoint")
    for key, rows in groups.items():
        require(len(rows) == 10, "depth pairs")
        means.append((*key, *np.mean(rows, axis=0)))
        if key[-1] in ("cayley", "balanced"):
            delta = np.array(groups[(*key[:-1], "linear")]) - np.array(rows)
            ref = (key[0], 2, *key[2:-1])
            base_gap = np.array(groups[(*ref, "linear")]) - np.array(groups[(*ref, key[-1])])
            for metric, values, change in zip(METRICS, delta.T, (delta-base_gap).T, strict=True):
                wins = int((values > 1e-10).sum())
                losses = int((values < -1e-10).sum())
                effects.append((*key, metric, values.mean(), values.std(ddof=1)/np.sqrt(10),
                                wins, 10-wins-losses, losses, change.mean(),
                                change.std(ddof=1)/np.sqrt(10)))
    write(directory / "depth_training.csv", ("task", "depth", "pair", "seed", "test_accuracy",
          "model_sha256"), trained)
    write(directory / "depth_pairs.csv", (*details, *METRICS), pairs)
    write(directory / "depth_means.csv", (*keys, *METRICS), means)
    write(directory / "depth_effects.csv", (*keys, "metric", "linear_minus_method",
          "paired_se", "wins", "ties", "losses", "gain_minus_L2", "change_se"), effects)
    (directory / "depth_checks.json").write_text(json.dumps(maxima, sort_keys=True, indent=2)+"\n")


if __name__ == "__main__":
    run(Path(sys.argv[1]))
