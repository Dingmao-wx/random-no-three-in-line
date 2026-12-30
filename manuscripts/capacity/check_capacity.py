"""Independent small-instance subset checks and one larger cut run."""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from random import Random
from capacity import enlarge


def mass(x, a):
    return sum(x[i] for i in a)


def energy(x, a, edges):
    return sum(c*prod(x[i] for i in e) for e, c in edges if e <= a)


def check(x, edges, rank):
    v = frozenset(range(len(x)))
    subsets = [frozenset(a) for k in range(1, len(v)+1) for a in combinations(v, k)]
    start = {a: energy(x, a, edges) for a in [frozenset()]+subsets}
    peak = max(start[a]/mass(x, a) for a in subsets)
    try:
        y, err, chain = enlarge(x, edges, rank, bits=15)
    except ValueError:
        assert peak > 1
        return 0, 0
    assert peak <= 1
    prefix = frozenset()
    for b, q in chain:
        assert not prefix & b and b
        assert q*mass(x, b) == start[prefix | b]-start[prefix]
        assert all(start[prefix | u]-start[prefix] <= q*mass(x, u)
                   for u in subsets if not u & prefix)
        prefix = prefix | b
    assert prefix == v
    assert all(a <= b for a, b in zip(x, y))
    for a in subsets:
        assert energy(y, a, edges) <= mass(y, a)
    if start[v]:
        assert (sum(y)+err)**(rank-1)*start[v] >= sum(x)**rank
    return 1, len(subsets)


if __name__ == "__main__":
    sample = [((0, 1, 2), 3), ((2, 3, 4), F(1, 2))]
    out, err, chain = enlarge([1]*5, sample, 3)
    assert out == [1, 1, 1, 2, 2]
    assert [q for b, q in chain] == [1, F(1, 4)]
    print("Two triples, starting mass 5, energy 7/2. Final masses:", *out)
    rng = Random(202612)
    checks = []
    for rank in range(2, 6):
        for _ in range(40):
            n = rng.randint(rank, 8)
            x = [F(rng.randint(1, 5), rng.randint(1, 4)) for _ in range(n)]
            edges = [(frozenset(e), F(rng.randint(1, 6), 8))
                     for e in combinations(range(n), rank) if rng.random() < .28]
            if edges:
                v = frozenset(range(n))
                s = max(energy(x, frozenset(a), edges)/mass(x, a)
                        for k in range(1, n+1) for a in combinations(v, k))
                for target in (F(9, 8), F(1), F(1, 9)):
                    checks.append(check(x, [(e, target*c/s) for e, c in edges], rank))
            else:
                checks.append(check(x, edges, rank))
    good = sum(i for i, j in checks)
    print("Feasible cases:", good, "infeasible cases rejected:", len(checks)-good)
    print("Nonempty output subsets checked:", sum(j for i, j in checks))
    # No subset enumeration for this instance.
    groups = 40
    large = [((3*i, 3*i+1, 3*i+2), F(3, (i+1)**2)) for i in range(groups)]
    m, err, chain = enlarge([1]*(3*groups), large, 3)
    assert [q for b, q in chain] == [F(1, i*i) for i in range(1, groups+1)]
    assert m == [F(i//3+1) for i in range(3*groups)]
    print("120 vertices, price blocks:", len(chain), "final mass:", sum(m))
