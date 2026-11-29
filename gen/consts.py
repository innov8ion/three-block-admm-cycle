"""The rational data of the counterexample of Xu and Wang (arXiv:2608.14396), equations (2.3)-(2.5),
and the periodic point of Theorem 2.1, in exact arithmetic. Imported by the generators."""
from fractions import Fraction as F

eps, mu, nu = F(1, 1000), F(8957, 10000), F(999, 1000)
d1, d2 = [F(-1), F(20)], [F(-1), F(10)]


def comb(e, m, d):
    n = d[0] * d[0] + d[1] * d[1]
    return [[e * (i == j) + (m - e) * d[i] * d[j] / n for j in range(2)] for i in range(2)]


def inv2(A):
    det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
    return [[A[1][1] / det, -A[0][1] / det], [-A[1][0] / det, A[0][0] / det]]


def mv(A, v):
    return [A[0][0] * v[0] + A[0][1] * v[1], A[1][0] * v[0] + A[1][1] * v[1]]


M, N = comb(eps, mu, d1), comb(eps, nu, d2)          # M = (Q1 + I)^-1, N = (Q2 + I)^-1
Q1 = [[inv2(M)[i][j] - (i == j) for j in range(2)] for i in range(2)]
Q2 = [[inv2(N)[i][j] - (i == j) for j in range(2)] for i in range(2)]
zs, ls = [F(0), F(1)], [F(-1), F(0)]                 # the prescribed KKT point
xs, ys = mv(inv2(Q1), ls), mv(inv2(Q2), ls)
b = [xs[i] + ys[i] + zs[i] for i in range(2)]


def step(w):
    """One sweep of direct three-block ADMM, x -> y -> z -> lambda, with penalty 1."""
    x, y, z, l = w
    x1 = mv(M, [b[i] - y[i] - z[i] + l[i] for i in range(2)])
    y1 = mv(N, [b[i] - x1[i] - z[i] + l[i] for i in range(2)])
    q = [b[i] - x1[i] - y1[i] + l[i] for i in range(2)]
    z1 = [max(t, F(0)) for t in q]
    return (x1, y1, z1, [l[i] - (x1[i] + y1[i] + z1[i] - b[i]) for i in range(2)])


def periodic_point():
    """The fixed point of the 66-sweep return map along the sign word (00)^2 (01)^64."""
    def affine(pat):
        def f(s):
            y, q = s[:2], s[2:]
            z = [q[i] if pat[i] else F(0) for i in range(2)]
            l = [F(0) if pat[i] else q[i] for i in range(2)]
            x1 = mv(M, [b[i] - y[i] - z[i] + l[i] for i in range(2)])
            y1 = mv(N, [b[i] - x1[i] - z[i] + l[i] for i in range(2)])
            return y1 + [b[i] - x1[i] - y1[i] + l[i] for i in range(2)]
        h = f([F(0)] * 4)
        return [[f([F(int(i == j)) for i in range(4)])[r] - h[r] for j in range(4)] for r in range(4)], h
    P = [[F(int(i == j)) for j in range(4)] for i in range(4)]
    a = [F(0)] * 4
    for pat in [(0, 0)] * 2 + [(0, 1)] * 64:
        T, h = affine(pat)
        P = [[sum(T[i][k] * P[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
        a = [sum(T[i][k] * a[k] for k in range(4)) + h[i] for i in range(4)]
    A = [[F(int(i == j)) - P[i][j] for j in range(4)] + [a[i]] for i in range(4)]
    for c in range(4):
        p = next(r for r in range(c, 4) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        A[c] = [v / A[c][c] for v in A[c]]
        for r in range(4):
            if r != c:
                A[r] = [vr - A[r][c] * vc for vr, vc in zip(A[r], A[c])]
    s0 = [A[i][4] for i in range(4)]
    w = ([F(0), F(0)], s0[:2], [max(t, F(0)) for t in s0[2:]], [min(t, F(0)) for t in s0[2:]])
    for _ in range(66):                               # one period fixes the x-component as well
        w = step(w)
    return w


def q(t):
    return f"{t.numerator} / {t.denominator}" if t.denominator != 1 else f"{t.numerator}"
