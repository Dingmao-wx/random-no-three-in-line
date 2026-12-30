"""Rooted hypertree coefficients (Section 12) and exact finite checks.

Call rooted_mass(weights, edges, order) with exact Fraction weights for all
vertices. Entry j >= 1 includes repeated-label terms, as in Proposition 12.2.
To test avoidance of A, set weights outside A to zero. No numerical results
on finite hosts certify the asymptotic error estimate.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial, prod


def rooted_mass(weights, edges, order):
    """Return the relaxed tree sums, indexed from 0 (total root weight)."""
    weights = [F(x) for x in weights]
    edges = [tuple(e) for e in edges]
    if order < 0 or not edges or any(x < 0 for x in weights):
        raise ValueError("need nonnegative weights and order, and a nonempty host")
    q = len(edges[0])-1
    if q < 2 or any(len(set(e)) != q+1 or len(e) != q+1 for e in edges):
        raise ValueError("need uniform edges of size at least three")
    if len(set(map(frozenset, edges))) != len(edges):
        raise ValueError("duplicate edges")
    if any(min(e) < 0 or max(e) >= len(weights) for e in edges):
        raise ValueError("labels must index the weights")
    # r[x] includes the weight of its root. g[x] is the exponent.
    g = [[F(0)] for _ in weights]
    r = [[x] for x in weights]
    mass = [sum(weights)]
    for k in range(1, order+1):
        for a in g:
            a.append(F(0))
        for e in edges:
            for x in e:
                poly = [F(1)] + [F(0)]*(k-1)
                for y in e:
                    if y != x:
                        poly = [sum(poly[i]*r[y][t-i] for i in range(t+1))
                                for t in range(k)]
                g[x][k] += poly[-1]
        for x, a in enumerate(r):
            a.append(sum(i*g[x][i]*a[k-i] for i in range(1, k+1))/k)
        mass.append(sum(a[k] for a in r)/(q*k+1))
    return mass


def connected(edges):
    if not edges:
        return False
    reached = set(edges[0])
    while True:
        before = len(reached)
        for e in edges:
            if reached.intersection(e):
                reached.update(e)
        if len(reached) == before:
            return reached == set().union(*edges)


def exact_mass(weights, edges, k):
    # Connected incidence graph with exactly (vertices minus one) links.
    q = len(edges[0])-1
    total = F(0)
    for family in combinations(edges, k):
        labels = set().union(*family)
        if len(labels) == q*k+1 and connected(family):
            total += prod(weights[i] for i in labels)
    return total


def check_moments():
    total = 0
    for n in range(3, 36):
        for m in range(1, n):
            p = F(m, n)
            mu = [F(1), F(0)]
            for h in range(1, min(n, 12)):
                mu.append(-h*((1-p)*mu[-2]+(1-2*p)*mu[-1])/(m-h*p))
                k = h+1
                exact = sum(comb(k, i)*(-1)**(k-i)*F(comb(m, i), comb(n, i))/p**i
                            for i in range(k+1))
                assert mu[k] == exact
                total += 1
    print("Centred coefficient identities:", total)


def check_trees():
    # An incidence cycle, a loose tree with branches, and a nonlinear pair.
    hosts = [[(0, 1, 2), (2, 3, 4), (4, 0, 5), (3, 6, 7), (0, 1, 8)],
             [(0, 1, 2, 3), (3, 4, 5, 6), (3, 7, 8, 9), (8, 9, 10, 11)],
             [(0, 1, 2, 3, 4), (4, 5, 6, 7, 8), (8, 9, 10, 11, 12)]]
    checks = 0
    for edges in hosts:
        n = 1+max(max(e) for e in edges)
        for mask in [set(), {0, 1}, {3}, {n-1}, set(range(n))]:
            w = [F(0) if i in mask else F(i+1, 2*n) for i in range(n)]
            mass = rooted_mass(w, edges, 4)
            for k in range(1, 5):
                exact = exact_mass(w, edges, k)
                assert mass[k] >= exact
                if k == 1:
                    assert mass[k] == exact
                if k == 2:
                    # Choose the shared root. Count and remove all collisions.
                    collision = F(0)
                    for x in range(n):
                        incident = [e for e in edges if x in e]
                        for e in incident:
                            for f in incident:
                                if len(set(e).intersection(f)) > 1:
                                    collision += w[x]*prod(w[i] for i in e+f if i != x)/2
                    assert mass[2]-exact == collision
                checks += 1
    print("Weighted comparisons with injective tree sums:", checks)


def check_series():
    # At equal weights on one edge the recursion is R = exp(u R^q).
    for q in range(2, 7):
        a = rooted_mass([1]*(q+1), [tuple(range(q+1))], 9)
        for k in range(1, 10):
            assert a[k] == F((q+1)*(q*k+1)**(k-1), (q*k+1)*factorial(k))
    print("Lagrange coefficient identities:", 5*9)


if __name__ == "__main__":
    check_moments()
    check_trees()
    check_series()
