"""Finite regression tests for Grid Section 22, using the standard library."""
from fractions import Fraction as F
from itertools import product
from random import Random


def cubic(limit):
    pairs = penalties = 0
    for w, x, y in product(range(limit + 1), repeat=3):
        for c in range(min(x, y) + 1):
            h = min(c, w)
            rhs = 3*w*w*(x+y-c) - 4*w**3 + 3*(w*w-h*h)*c + 2*h**3
            assert x**3 + y**3 - c**3 >= rhs
            pairs += 1
        if max(x, y) <= w:
            v, g = x, y
            assert w*(w-g)**2 <= 6*w*w*(w-v) + 2*(v+2*g)*(v-g)**2
            penalties += 1
    print(pairs, "cubic and", penalties, "quadratic comparisons with integers")


def quantiles(rng):
    n = 8
    for _ in range(120):
        a = [rng.randint(1, 8) for _ in range(n)]
        w = [F(x, sum(a)) for x in a]
        lines = [[i for i in range(n) if rng.randrange(2)] for _ in range(8)]
        def masses(x):
            return [sum((x[i] for i in line), F(0)) for line in lines]
        W = masses(w)
        g = [x * F(rng.randrange(9), 8) for x in W]
        V = [sum(W[j]**2 for j, line in enumerate(lines) if i in line)
             for i in range(n)]
        T = [3*sum(W[j]**2-g[j]**2 for j, line in enumerate(lines) if i in line)
             for i in range(n)]
        good = [rng.randrange(6) != 0 for i in range(n)]
        f = [T[i] if good[i] else 0 for i in range(n)]
        order = sorted(range(n), key=f.__getitem__)
        for z in range(n+1):
            alpha = F(z, n)
            left = alpha
            v = [F(0)]*n
            for i in order:
                v[i] = min(w[i], left)
                left -= v[i]
                y = f[i]
                if left == 0:
                    break
            pos = [max(y-x, 0) for x in f]
            R = [x if 2*z <= n else x-y for x in pos]
            assert sum(x*r for x, r in zip(v, f)) == alpha*y-sum(x*r for x, r in zip(w, pos))
            assert sum(sorted(f)[:z], F(0))/n >= alpha*y-sum(pos, F(0))/n
            assert sum((F(1, n)-x)*r for x, r in zip(w, R)) == sum(
                (F(1, n)-x)*r for x, r in zip(w, pos))
            m = masses(v)
            Q = sum((x-y)**2*(x+2*y) for x, y in zip(m, g))
            assert sum(x*t for x, t in zip(v, T)) + 2*sum(t**3 for t in g) == (
                3*sum(x*t for x, t in zip(v, V)) - sum(t**3 for t in m) + Q)
            second = sum(x*r*r for x, r in zip(w, R))
            if 2*z <= n:
                assert second <= alpha * max(f)**2
            else:
                assert second <= 36*max(V)*sum(x*(x-y)**2 for x, y in zip(W, g))
    print(120*(n+1), "exact quantile, tangent and second moment tests including endpoints")


if __name__ == "__main__":
    cubic(32)
    quantiles(Random(226))
