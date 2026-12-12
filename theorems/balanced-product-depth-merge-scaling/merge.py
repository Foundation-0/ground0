"""One-sided alignment, shared conventions and predeclared gauge stressors."""
import ctypes as ct
from pathlib import Path

import numpy as np

import models as m

ROOT = Path(__file__).resolve().parent
TASKS = ("geometry", "lookup")
PAIRS = 10
MODES = ("raw", "perm", "path", "joint", "act")
MLP = m.WIDTH * (m.DIM + 1 + 2)
PROBES = 128
GRID = tuple(i / 10 for i in range(11))
SHIFTS = (("clean", 0.), ("PDO.5", .5), ("PDO2", 2.))
FILES = ("checkpoints.npy", "training.csv", "curves.csv", "pairs.csv", "means.csv",
         "effects.csv", "checks.json")


def require(ok, what):
    if not ok:
        raise ValueError(what)


def seeds(task_number, pair):
    start = 6000 + 100 * task_number + 2 * pair
    return start, start + 1


def load_checkpoints(directory):
    theta = np.load(directory / FILES[0], allow_pickle=False)
    require(theta.shape == (len(TASKS), PAIRS, 2, m.SIZE) and theta.dtype == 'float64'
            and np.isfinite(theta).all(), "checkpoint layout")
    rows = theta.reshape(-1, m.SIZE)
    require(len(set(map(bytes, rows))) == len(rows), "duplicate checkpoints")
    return theta


def calibrate(train_x):
    """Only the input portion of the training split is accepted."""
    return train_x[:PROBES].copy()


def activation(theta, cal):
    require(cal.shape == (PROBES, 5, m.DIM), "calibration shape")
    _, hidden = m.features(theta, cal)
    # The last eight columns make the projected factors injective.
    tokens = np.vstack((cal.reshape(-1, m.DIM)[:PROBES-m.DIM], np.eye(m.DIM)))
    projected = [x @ tokens.T for x in m.unpack(theta)[2:6]]
    return np.concatenate([hidden.T.ravel(), *(x.ravel() for x in projected)])


def adversary(theta, seed, sigma):
    """Fixed challenge for both nonzero severities, chosen without paths or labels."""
    if sigma == 0:
        return theta.copy()
    g = np.random.default_rng(seed)
    out = theta.copy()
    u, w, q, k, v, o, _ = m.unpack(out)
    for blocks, n in (((u, w), m.WIDTH), ((q, k, v, o), m.HEADS)):
        while True:
            p = g.permutation(n)
            if np.all(p != np.arange(n)):
                break
        for block in blocks:
            block[:] = block[p]
    z = g.normal(size=m.WIDTH)
    d = np.exp(sigma * (z-z.mean()) / z.std())[:, None]
    u *= d
    w /= d
    # For each pair choose the largest Frobenius displacement among four
    # O(2) draws in the same slot. Never use labels or alignment results.
    for left, right in ((q, k), (v, o)):
        for a, b in zip(left, right, strict=True):
            t = g.uniform(0., 2*np.pi, 4)
            c, s = np.cos(t), np.sin(t)
            sign = g.choice([-1., 1.], 4)
            rotations = np.stack([c, -sign*s, s, sign*c], axis=1).reshape(4, 2, 2)
            stacked = np.hstack((a, b))
            scores = np.sum((rotations @ stacked - stacked)**2, axis=(1, 2))
            r = rotations[np.argmax(scores)]
            a[:] = r @ a
            b[:] = r @ b
    return out


def scenarios(theta):
    """Emit only parameters and metadata. No gauge keys go to the matcher."""
    for ti, task in enumerate(TASKS):
        for pair, (a, b) in enumerate(theta[ti]):
            for family, other in (("orbit", a), ("independent", b)):
                for tag, sigma in SHIFTS:
                    if family == "orbit" and not sigma:
                        continue
                    z = adversary(other, 8000 + ti*100 + pair, sigma)
                    yield (task, pair, family, tag), a, other, z


class Kernel:
    """The Python boundary checks shapes before passing pointers into C."""
    def __init__(self, library="align.so"):
        lib = ct.CDLL(str(ROOT / library))
        self.fn = lib.align_batch
        self.fn.argtypes = [ct.c_int]*8 + [ct.c_void_p]*5
        self.fn.restype = ct.c_int

    def prepare(self, mode, a, b, ca=None, cb=None):
        n = len(a)
        use = mode == "act"
        p = PROBES if use else 0
        out = np.empty((n, m.SIZE))
        def address(x, length):
            require(x.shape == (n, length) and x.dtype == 'float64' and
                    x.flags.c_contiguous and x.flags.aligned, "invalid C array")
            return x.ctypes.data
        length = (m.WIDTH + 4*m.HEADS*2)*p
        args = (n, MODES.index(mode), m.WIDTH, m.DIM+1, 2, m.HEADS, m.DIM, p,
                address(a, m.SIZE), address(b, m.SIZE),
                address(ca, length) if use else None, address(cb, length) if use else None,
                out.ctypes.data)
        # Keep buffers alive even if the caller only retains this closure.
        def execute(keep=(a, b, ca, cb, out)):
            require(self.fn(*args) == 0, "C alignment failed")
            return out
        return execute

    def all(self, a, b, cal):
        ca, cb = (activation(x, cal)[None] for x in (a, b))
        return {key: self.prepare(key, a[None], b[None], ca, cb)()[0] for key in MODES}
