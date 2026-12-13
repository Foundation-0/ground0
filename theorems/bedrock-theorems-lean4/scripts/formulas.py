"""Closed forms under test. All matrix and sampling routines live in the oracle."""
from fractions import Fraction as F
from math import prod


def survives(t, p, a):
    q = 2 ** (t - 1)
    return (a == 1 and p in (q - 1, q + 1)) or (t, p, a) == (4, 3, 2)


def bound(n):
    return n**n * (2*n + 1)


def cofactor(n, i, j):
    return n**(n-1) * ((2*n + 1) * (i == j) - 1)


def lift(h, d):
    n = 2 * h**d
    return n, n**n


def tensor(u, v):
    return [[a*b for a in x for b in y] for x in u for y in v]


def cycle(diag, edges):
    a, b, c = diag
    x, y, z = edges
    return (x*x == a*b and y*y == a*c and z*z == b*c and x*y*z == a*b*c)


def residual_det(diag, edges):
    a, b, c = diag
    x, y, z = edges
    return a*b*c + 2*x*y*z - a*z*z - b*y*y - c*x*x


def switch(edges, signs):
    x, y, z = edges
    i, j, k = signs
    return i*j*x, i*k*y, j*k*z


def branches(mu, h):
    return {mu - 2*h, mu + 2*h}


def weights(nodes):
    return [F(1, prod(x-y for y in nodes if x != y)) for x in nodes]


def project(xs, ys):
    w = weights(xs)
    c = sum(a*b for a, b in zip(w, ys))
    a = [y-x for x, y in zip(xs, xs[1:])]
    g = [-sum(w[:i+1]) for i in range(len(a))]
    b = sum(h*u*u for h, u in zip(a, g))
    return c, c*c/b, [F(v-u,h) - c*t/b for u, v, h, t in zip(ys, ys[1:], a, g)]


def gap(p, x, m):
    q = sum((i+1)*m**i*x**(p-2-i) for i in range(p-1))
    return (x-m)**2 * q


def mixed(p, q, x, m):
    a = sum((q*(p-1-j) - p*max(0,q-1-j))*x**j*m**(p-2-j) for j in range(p-1))
    return (x-m)**2 * a


def threshold(p, q, a, b, c):
    return (p*c)**(p-q)*(p*a)**q - ((p-q)*b)**(p-q)*(q*b)**q


def vand(xs):
    return prod(b-a for i, a in enumerate(xs) for b in xs[i+1:])


def hankel(z, w):
    return prod(w)*vand(z)**2


def loewner(z, w, x, y):
    grid = prod(t+a for t in x+y for a in z)
    return F(prod(w)*vand(z)**2*vand(x)*vand(y), grid)


def active(z, w):
    return all(w) and len(set(z)) == len(z)


def two(t):
    return F(3*t+4, (t+1)*(t+2))


def chart(t):
    a = F(1-t*t, 1+t*t)
    b = F(2*t, 1+t*t)
    return ((a, -b), (b, a))


def defect(t, degree):
    return -t*(1-t)*sum(t**k for k in range(degree-1))


def reversed_entry(t):
    return t*(1-t)


def scalar(t):
    return 1-4*t+4*t*t
