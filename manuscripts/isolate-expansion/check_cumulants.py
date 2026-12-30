"""Finite audits of the factorial cumulant and connected-family calculations."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod


def subsets(items):
    a = tuple(items)
    for k in range(len(a)+1):
        yield from combinations(a, k)


@cache
def partitions(a):
    if not a:
        return ((),)
    out = []
    for p in partitions(a[1:]):
        out.append(((a[0],),)+p)
        for i, block in enumerate(p):
            out.append(p[:i]+((a[0],)+block,)+p[i+1:])
    return tuple(out)


def cumulant(a, moment):
    return sum((-1)**(len(p)-1)*factorial(len(p)-1)*prod(moment(b) for b in p)
               for p in partitions(a))


def check_moments(n, q, edges, fixed):
    V = tuple(range(n))
    m = n//2
    p = F(m, n)
    prob = defaultdict(F)
    for s in subsets(V):
        if fixed and len(s) != m:
            continue
        mass = F(1, comb(n, m)) if fixed else p**len(s)*(1-p)**(n-len(s))
        iso = set(s).difference(*(e for e in edges if set(e) <= set(s)))
        for x in subsets(sorted(iso)):
            prob[x] += mass
    assert prob[()] == 1
    # Compare log of the multivariate factorial generating function with
    # partition inversion, at all monomials including repeated labels.
    term = {(): F(1)}
    log = defaultdict(F)
    for k in range(1, q+2):
        nxt = defaultdict(F)
        for a, w in term.items():
            for b, y in prob.items():
                if b and len(a)+len(b) <= q+1:
                    nxt[tuple(sorted(a+b))] += w*y
        term = nxt
        for a, w in term.items():
            log[a] += (-1)**(k-1)*w/k
    for k in range(1, q+2):
        for x in combinations_with_replacement(V, k):
            mult = prod(factorial(v) for v in Counter(x).values())
            assert log[x]*mult == cumulant(x, lambda b: prob.get(b, F(0)))
    # Toggle just the impossible full-edge moments from 0 to the product.
    # This tests the sign and coefficient of the last order, not its error.
    altered = prob.copy()
    for e in edges:
        assert altered[e] == 0
        altered[e] = prod(prob[i,] for i in e)
        assert cumulant(e, altered.__getitem__) - cumulant(e, prob.__getitem__) == altered[e]
    return len(log)


def check_greedy(n):
    all_slots = frozenset(range(n))
    edges = [frozenset(x) for x in subsets(range(n)) if len(x) in (2, 3)]
    # A negative hard constraint, repulsion, and positive factors.
    f = [F(-1) if i == 0 else F((-1)**i, i+2) for i in range(len(edges))]
    def moment(x):
        return prod(1+v for e, v in zip(edges, f) if e <= set(x))

    def trace(family):
        reached = {0}
        picked = []
        while reached != all_slots:
            for i in family:
                if reached & edges[i] and edges[i]-reached:
                    reached.update(edges[i])
                    picked.append(i)
                    break
            else:
                return None
        return tuple(picked)

    weights = defaultdict(F)
    size = Counter()
    for family in subsets(range(len(edges))):
        picked = trace(family)
        if picked is not None:
            weights[picked] += prod(f[i] for i in family)
            size[picked] += 1
    assert sum(weights.values()) == cumulant(tuple(range(n)), moment)
    for picked, weight in weights.items():
        reached = {0}
        forbidden = set()
        for i in picked:
            forbidden.update(j for j in range(i)
                             if reached & edges[j] and edges[j]-reached)
            reached.update(edges[i])
        free = set(range(len(edges)))-set(picked)-forbidden
        assert not forbidden.intersection(picked)
        assert size[picked] == 2**len(free)
        assert weight == prod(f[i] for i in picked)*prod(1+f[i] for i in free)
    print("Connected families:", sum(size.values()), "greedy classes:", len(size))


def check_coefficients():
    count = 0
    for n in range(3, 81):
        for m in range(1, n):
            p = F(m, n)
            third = sum(comb(3, i)*(-p)**(3-i)*F(comb(m, i), comb(n, i))
                        for i in range(4))
            assert third == 2*p*(1-p)*(1-2*p)/((n-1)*(n-2))
            count += 1
    print("Cubic slice moments:", count)


if __name__ == "__main__":
    check_coefficients()
    check_greedy(4)
    for q in [2, 3, 4]:
        edges = [tuple(range(q+1)), tuple(range(1, q+2)), (0,)+tuple(range(2, q+2))]
        # Includes three overlapping edges and two degree-zero vertices.
        print("q =", q, "Bernoulli and fixed-size monomials:",
              *(check_moments(q+4, q, edges, fixed) for fixed in [False, True]))
