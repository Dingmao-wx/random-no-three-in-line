"""Exact finite checks for reports/grid-sampling.md, Python 3.10+."""
from itertools import combinations
from math import gcd, comb
from fractions import Fraction as Q


def grid(n):
    N = n*n
    E = []
    for i, j, k in combinations(range(N), 3):
        x, y = divmod(i, n)
        a, b = divmod(j, n)
        c, d = divmod(k, n)
        if (a-x)*(d-y) == (b-y)*(c-x):
            E.append((i, j, k))
    return E


def check(n):
    N = n*n
    V = range(N)
    E = grid(n)
    bits = [1 << v for v in V]
    edges = [sum(bits[v] for v in e) for e in E]
    links = [[(i, j) for i, j in combinations(V, 2)
              if tuple(sorted((i, j, z))) in E] for z in V]
    pair = [[sum(v in e for e in links[z]) for v in V] for z in V]
    L = max(map(max, pair))
    lines = []
    for v in V:
        d = {}
        x, y = divmod(v, n)
        for i in V:
            if i == v:
                continue
            a, b = divmod(i, n)
            u, w = a-x, b-y
            g = gcd(u, w)
            h = max((u//g, w//g), (-u//g, -w//g))
            d[h] = d.get(h, 0) + 1
        assert sum(comb(M, 2) for M in d.values()) == len(links[v])
        lines.append(list(d.values()))

    weights = [1 if x % 3 == 0 else -1 if x % 3 == 1 else 0 for x in V]
    masks = range(1 << N)
    F, iso = [], []
    for s in masks:
        I = s
        for e in edges:
            if s & e == e:
                I &= ~e
        iso.append(I)
        F.append(sum(weights[v] for v in V if bits[v] & I))
    H = [sum(F[s | b] - F[s] for b in bits) for s in masks]
    hlevel, flevel = [0]*(N+1), [0]*(N+1)
    steps = 0
    for s in masks:
        hlevel[s.bit_count()] += H[s]
        flevel[s.bit_count()] += F[s]
        X = [int(bool(s & b)) for b in bits]
        A = [1 + sum(c*x for c, x in zip(row, X)) for row in pair]
        gain, loss = 0, 0
        for z in V:
            if X[z]:
                continue
            hit = [(i,j) for i,j in links[z] if X[i] and X[j]]
            t = s | bits[z]
            assert abs(F[t]-F[s]) <= 1+2*len(hit)
            assert abs(H[t]-H[s]) <= 3*A[z]+sum(A[i]+A[j] for i,j in hit)
            gain += 0 if hit else weights[z]
            loss += sum(weights[v] for v in V if iso[s] & bits[v]
                        and any(v in e for e in hit))
            steps += 1
        assert gain-loss == H[s]
    for j in V:
        assert hlevel[j] == (j+1)*flevel[j+1]-(N-j)*flevel[j]
    for m in range(1, N//2+1):
        p = Q(m, N)
        q = 1-p
        mass = [p**j*q**(N-j) for j in range(N+1)]
        mean_H = sum(h*a for h,a in zip(hlevel, mass))
        derivative = sum(f*a*(j/p-(N-j)/q) for j,(f,a)
                         in enumerate(zip(flevel,mass)))
        assert mean_H == q*derivative
        b = 0
        for v in V:
            alpha, da = Q(1), Q(0)
            for M in lines[v]:
                f = q**M + M*p*q**(M-1)
                df = -M*(M-1)*p*q**(M-2)
                alpha, da = alpha*f, da*f+alpha*df
            d = len(links[v])
            assert abs(da+2*p*d*alpha) <= 5*p*p*L*d
            b += weights[v]*(alpha+p*da)
        assert b == derivative
    print(n, len(E), len(masks), steps, N//2, len(links[0]), len(links[(n//2)*(n+1)]))


if __name__ == '__main__':
    print('side triples subsets increments biases corner-degree central-degree')
    for side in [3,4]:
        check(side)
