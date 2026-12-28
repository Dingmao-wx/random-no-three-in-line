"""Exact finite checks for Grid Section 23. Python 3.10+, standard library."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random


def residual(x, w):
    return (x-w)**2*(x+2*w)


def identities():
    signs = set()
    for v, z, w in product(range(31), repeat=3):
        x = v+z
        P = 3*v*w*w-v**3
        R = x*x-w*w
        mix = v*z*(x+v)
        signs.add((R > 0)-(R < 0))
        assert P == 2*v*w*w-v*R+mix
        assert P == 2*w**3-residual(x, w)-2*z*w*w+z*R+mix
        assert mix >= v*z*x
    assert len(signs) == 3
    print(31**3, "line triples with all signs of the potential correction")


def histograms(rng):
    for _ in range(160):
        n, bins = rng.randint(4, 20), 4
        def label():
            return rng.randrange(bins)
        whole = [label() for _ in range(n)]
        selected = [i for i in whole if rng.randrange(2)]
        # A mixture of random subhistograms from the same histogram class.
        kept = [[i for i in whole if rng.randrange(3)] for _ in range(7)]
        x = [F(sum(row.count(i) for row in kept), n*len(kept)) for i in range(bins)]
        c = [F(selected.count(i), n) for i in range(bins)]
        v = list(map(min, x, c))
        assert 0 <= sum(c)-sum(v) <= 1-sum(x)
        assert sum(v[i]*(i+1) for i in range(bins)) <= sum(i for i in selected)/F(n)+1
    print("160 histogram mixtures including partial bins")


def shifts(rng):
    for _ in range(180):
        n = 12
        def distribution():
            t = [rng.randrange(10) for _ in range(n)]
            return [F(i, sum(t)) for i in t]
        w = distribution()
        x = [i*F(rng.randrange(1, 11), 10) for i in distribution()]
        v = [i*F(rng.randrange(9), 8) for i in x]
        z = [i-j for i, j in zip(x, v)]
        lines = [[i for i in range(n) if rng.randrange(2)] for _ in range(20)]
        def loads(m):
            return [sum((m[i] for i in line), F()) for line in lines]
        X, W = loads(x), loads(w)
        E = sum(map(residual, X, W))
        for mass in (v, z):
            B = loads(mass)
            delta = sum(a*abs(b*b-c*c) for a,b,c in zip(B, X, W))
            cost = sum(a*c*c for a,c in zip(B, W))
            assert max(0, delta-E)**2 <= 4*cost*E
            for scale in (F(1, 31), F(1, 2), F(3)):
                assert scale*delta <= scale**2*cost+(1+scale)*E
    print("360 potential shifts and 1080 scaled bounds on finite incidence systems")


def planting():
    # Triples in a 3 by 3 grid, with an asymmetric prior proportional to
    # integer weights. Verify the posterior entropy inequality without logs
    # via the products of positive rationals on the exact atom space.
    sites = range(9)
    def legal(i, j, k):
        return (j%3-i%3)*(k//3-i//3) != (j//3-i//3)*(k%3-i%3)
    edges = [frozenset(e) for e in combinations(sites, 3) if legal(*e)]
    assert len(edges) == 76
    weights = [1+(sum(e)%3) for e in edges]
    for sizes in (range(10), [5]):
        obs = [frozenset(r) for s in sizes for r in combinations(sites, s)]
        ext = sum(comb(6, s-3) for s in sizes if s >= 3)
        count = [sum(e <= r for e in edges) for r in obs]
        assert sum(count) == ext*len(edges)
        # t=1/2, check the size-biased bound and change of prior using a rational
        # upper bound on sqrt(Z), with entropy on the left exact.
        from math import isqrt
        root = lambda z: F(isqrt(z*10**12-1)+1, 10**6) if z else F()
        avg = sum(z*root(z) for z in count)/sum(count)
        atom_weights = [[w for e, w in zip(edges, weights) if e <= r] for r in obs]
        total = ext*sum(weights)
        lhs = prod(z**sum(ws) for z, ws in zip(count, atom_weights) if z)
        posterior = prod(F(sum(ws)**sum(ws), prod(w**w for w in ws))
                         for ws in atom_weights if ws)
        entropy = prod(F(w*len(edges), sum(weights))**(ext*w) for w in weights)
        assert posterior <= lhs <= (avg**total*entropy)**2
    print("Prior change on 76 legal triples in both sampling models")


if __name__ == "__main__":
    rng = Random(14279)
    identities()
    histograms(rng)
    shifts(rng)
    planting()
