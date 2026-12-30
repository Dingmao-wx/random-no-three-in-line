"""Exact finite audits of Beyond the Poisson limit. Run with Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from collections import Counter


def subsets(a):
    for k in range(len(a)+1):
        for b in combinations(sorted(a), k):
            yield frozenset(b)


def log_coefficients(w, r):
    # Coefficient comparison in W' = W (log W)'.
    assert w[0] == 1
    a = [F(0)]
    for k in range(1, r+1):
        a.append(w[k] - sum(F(i, k)*a[i]*w[k-i] for i in range(1, k)))
    return a


def check_host(n, q, edges):
    vertices = frozenset(range(n))
    edges = set(map(frozenset, edges))
    assert all(len(e) == q+1 for e in edges)
    exact = Counter()
    for sample in subsets(vertices):
        isolated = sample.difference(*(e for e in edges if e <= sample))
        for a in subsets(isolated):
            if len(a) <= q:
                exact[a, len(sample)] += 1
    checks = 0
    for a in subsets(vertices):
        s = len(a)
        if not 1 <= s <= q:
            continue
        family = {e-a for e in edges if e & a}
        w = Counter()
        for d in subsets(family):
            w[len(frozenset().union(*d))] += (-1)**len(d)
        for m in range(s, n+1):
            # Exact binomial coefficient extraction on the power basis.
            actual = F(exact[a, m], comb(n, m))
            answer = sum(F(c*comb(m, s+i), comb(n, s+i)) for i, c in w.items())
            assert actual == answer
            checks += 1
        # First coefficient is the number of shortest constraints with a minus sign.
        if family:
            k = min(map(len, family))
            assert log_coefficients(w, k)[k] == -sum(len(e) == k for e in family)
    print(f"q={q}, N={n}, {len(edges)} edges, {checks} exact slice probabilities")


def check_local():
    for q in range(2, 9):
        a, b = frozenset(range(q)), frozenset(range(q-1, 2*q-1))
        w = Counter()
        for d in subsets({a, b}):
            w[len(frozenset().union(*d))] += (-1)**len(d)
        assert log_coefficients(w, 2*q-1)[2*q-1] == 1
        # Two forbidden sets in one of the higher-order mixed patterns.
        for overlap in range(2, q):
            w = Counter({0: 1, q: -2, 2*q-overlap: 1})
            assert log_coefficients(w, 2*q-overlap)[2*q-overlap] == 1
    for n in range(4, 24):
        for m in range(1, n):
            p = F(m, n)
            assert F(comb(m, 2), comb(n, 2))-p*p == -p*(1-p)/(n-1)
    print("mixed log coefficients through q=8 and exact second centred moment through N=23")


def check_classes():
    for n in range(2, 9):
        v = list(product(range(3), range(n)))
        N = len(v)
        edges = [((0,i), (1,j), (2,(i+j)%n)) for i, j in product(range(n), repeat=2)]
        adj = {(x,y): sum(x in e and y in e for e in edges) if x != y else 0
               for x,y in product(v, repeat=2)}
        rho = F(2,3)
        for t in [F(1,3), F(4), F(17,2)]:
            beta = excess = 0
            for x,y in product(v, repeat=2):
                c = F(sum(adj[x,z]*adj[y,z] for z in v), N)
                r = c-rho*rho
                beta += abs(r)
                independent = t*t*c-t*adj[x,y]
                fixed = independent-(1-t*rho)**2
                interaction = t*t*r-t*(adj[x,y]-rho)
                assert fixed == interaction + t*rho-1
                assert independent == interaction + (t*rho)**2-t*rho
                if x[0] == y[0]:
                    excess += interaction
            assert beta / N**2 == F(4,27)
            assert excess / N**2 == 2*t*t/27+2*t/9
    print("three-class matrix, beta, and both corrections for 8 orders at 3 rates")


def check_copies():
    for q, n in [(2,3),(3,5),(4,5)]:
        links = {x: set() for x in product(range(q+1),range(n),range(q))}
        for a,b in product(range(n),repeat=2):
            for labels in product(range(q),repeat=q+1):
                e = frozenset((i,(a+b*i)%n,k) for i,k in enumerate(labels))
                for x in e:
                    links[x].add(e-{x})
        assert all(len(u)==n*q**q for u in links.values())
        # Every residual set has exactly the q extensions of one copy class.
        owners = {}
        for x, link in links.items():
            for residual in link:
                owners.setdefault(residual, set()).add(x)
        assert all(len(s)==q and len({x[:2] for x in s})==1 for s in owners.values())
        print(f"q={q} lift, {len(links)} sites, {len(owners)} distinct residual sets")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check_host(9, 2, [(i,3+j,6+(i+j)%3) for i,j in product(range(3),repeat=2)])
    check_host(9, 2, [(0,2,3),(1,2,3),(2,4,5),(0,6,7),(1,6,7),(0,1,8)])
    check_host(10, 3, [(0,2,3,4),(1,2,3,4),(0,2,5,6),(0,1,7,8),(1,3,5,9)])
    check_local()
    check_classes()
    check_copies()
