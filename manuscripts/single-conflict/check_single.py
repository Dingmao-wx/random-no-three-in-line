"""Exact small checks for the single-conflict supplement, Python 3.10+."""
from collections import Counter
from itertools import combinations, product


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit


def progression_edges(n, copies=1):
    for x in range(n):
        for d in range(1, (n - 1 - x) // 2 + 1):
            for labels in product(range(copies), repeat=3):
                yield sum(1 << ((x + i*d)*copies + labels[i]) for i in range(3))


def audit(n, edges):
    """Return numbers of subsets, reset comparisons and conditional checks."""
    full = (1 << n) - 1
    vertices = list(bits(full))
    links = {y: {z: 0 for z in vertices} for y in vertices}
    edges = tuple(edges)
    assert len(set(edges)) == len(edges)
    for e in edges:
        assert e.bit_count() == 3 and e <= full
        for y in bits(e):
            for z in bits(e ^ y):
                links[y][z] |= e ^ y ^ z
    k = max(1, max(mask.bit_count() for row in links.values() for mask in row.values()))
    free, single, best, rank = [], [], [], []
    states = range(1 << n)
    # An insertion score uses the same test when the vertex is already present.
    for s in states:
        count = {x: sum((e & x) != 0 and (e & (s | x)) == e for e in edges)
                 for x in vertices}
        free.append(sum(x for x in vertices if count[x] == 0))
        single.append(sum(x for x in vertices if count[x] <= 1))
        best.append(s if s & free[s] == s else
                    max((best[s ^ x] for x in bits(s)), key=int.bit_count))
        rank.append(best[-1].bit_count())
    left = right = comparisons = checks = 0
    levels = [Counter() for _ in range(n+1)]
    cut = (1 << (n//2)) - 1
    for s in states:
        isolated = free[s] & s
        inc = single[s] & (full ^ s)
        loads = {y: sum((links[y][z] & single[s]).bit_count() for z in bits(s))
                 for y in bits(s)}
        failure = sum(rank[s | x] == rank[s] for x in bits(inc))
        damage = sum((isolated & ~free[s | x]).bit_count() for x in bits(inc))
        assert failure <= sum(loads[y] for y in bits(best[s]))
        assert damage <= sum(loads[y] for y in bits(isolated))
        for y in bits(full ^ s):
            assert single[s | y] & ~single[s] == 0
            if free[s] & y:
                assert rank[s | y] == rank[s]+1
                assert (free[s | y] & (s | y)) == (isolated | y)
            for z in bits(s):
                affected = links[y][z] & single[s | y]
                assert affected & ~free[s] == 0
                comparisons += links[y][z].bit_count()
        # At p=1/3 the probability numerator has denominator 3**n.
        # Compare the square load with T/(1-p) times E[A_u**2 + A_u].
        weight = 2**(n - s.bit_count())
        left += weight * sum(load**2 for load in loads.values())
        f = free[s].bit_count()
        right += weight * (f*f + 3*f)
        v = ((isolated & cut).bit_count(), (isolated & ~cut).bit_count(), 0)
        levels[s.bit_count()][rank[s], v] += 1
    assert 18*left <= k*k*n*right
    for level in levels:
        # Use an exact rational reference law, the empirical count marginal.
        # Check the TV convention independently of a Poisson approximation.
        labels, counts = Counter(), Counter()
        for (i, v), mass in level.items():
            labels[i] += mass
            counts[v] += mass
        total = sum(labels.values())
        joint = sum(abs(total*level[i, v] - labels[i]*counts[v])
                    for i in labels for v in counts)
        conditional = sum(sum(max(0, total*level[i, v] - labels[i]*counts[v])
                              for v in counts) for i in labels)
        assert joint == 2*conditional
        checks += 1
    return len(states), comparisons, checks


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    possible = [sum(1 << x for x in e) for e in combinations(range(5), 3)]
    totals = [0, 0, 0]
    for mask in range(1 << len(possible)):
        edges = [e for i, e in enumerate(possible) if mask & (1 << i)]
        result = audit(5, edges)
        totals = [x+y for x, y in zip(totals, result)]
    print("Each row gives subsets, linked comparisons, size levels")
    print("All 1024 labelled triple systems on 5 vertices", *totals)
    print("Progressions on [11]", *audit(11, progression_edges(11)))
    print("Two copies per integer on [5]", *audit(10, progression_edges(5, 2)))
    print("All checks passed")


if __name__ == "__main__":
    main()
