"""Exact checks for the transfer manuscript. Run with assertions enabled."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, prod
from demand_density import ratio, solve, verify


def subsets(n):
    return [set(i for i in range(n) if b >> i & 1) for b in range(1 << n)]


def check_dual(a, blocks, r, sets, density):
    def data(U):
        m = sum((a[i] for i in U), Q(0))
        z = [sum((a[i] for i in U.intersection(F)), Q(0)) for F in blocks]
        G = sum(x**r for x in z)/(factorial(r)*m) if m else Q(0)
        return G, z

    power, z = max(map(data, sets))
    J = max(sum(len(F)**(r-2) for F in blocks if x in F) for x in range(len(a)))
    assert 0 <= power-density <= Q(comb(r, 2)*J, factorial(r))
    if power:
        # In (5.1) take block prices z/G, where power = G^(r-1).
        # Clear denominators to check attainment without taking roots.
        lhs = sum(ax*max(0, r*sum(y**(r-1) for y, F in zip(z, blocks) if x in F)
                         - factorial(r)*power) for x, ax in enumerate(a))
        assert lhs == (r-1)*sum(x**r for x in z)


def check():
    cases = ((5, 2, ((0, 1, 2), (2, 3), (1, 4))),
             (6, 3, ((0, 1, 2, 3), (3, 4, 5))),
             (7, 4, ((0, 1, 2, 3), (3, 4, 5, 6))))
    total = 0
    for n, r, blocks in cases:
        edges = [e for F in blocks for e in combinations(F, r)]
        sets = subsets(n)
        for a in product((Q(0), Q(1, 2), Q(1)), repeat=n):
            cert = solve(a, edges)
            value = Q(cert["density"])
            assert verify(a, edges, cert)
            assert value == max(ratio(a, edges, U) for U in sets)
            check_dual(a, blocks, r, sets, value)
            total += 1
    print(f"certified optima, subset enumeration and power duality: {total}")
    edges = [(0, 1, 2), (1, 2, 3)]
    a = [Q(1), Q(2, 3), Q(1, 2), Q(1, 10)]
    cert = solve(a, edges)
    print("overlapping triples:", cert)
    assert Q(cert["density"]) == Q(11, 68)
    for key in ("subset", "density", "costs"):
        bad = deepcopy(cert)
        bad[key] = {"subset": [], "density": "0", "costs": []}[key]
        assert not verify(a, edges, bad)
    print("rejected modified certificates: 3")
    count = 0
    for M in range(1, 150):
        for t in range(2, 25):
            c = max(1, M//t)
            k = (M+c-1)//c
            assert k <= 2*t and M <= k*c <= M+Q(M, t)
            for w in range(M+1):
                j = (w+c-1)//c
                assert 0 <= j <= k and w <= j*c <= w+Q(M, t)
                assert abs(Q(j, k)-Q(w, M)) <= Q(1, t)
                count += 1
    print(f"palette rounding checks: {count}")
    print("Finite checks only. The probabilistic estimates use the manuscript proofs.")


if __name__ == "__main__":
    check()
