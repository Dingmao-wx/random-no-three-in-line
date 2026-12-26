"""Exact local identities for the mixed-edge supplement. Run with Python 3.10+."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement as multisets, product
from math import comb, factorial


def relations(n, h):
    edges = set()
    for size in range(2, h + 1):
        buckets = defaultdict(list)
        for a in multisets(range(1, n + 1), size):
            support = frozenset(a)
            for b in buckets[sum(a)]:
                if support.isdisjoint(b):
                    edges.add(support | b)
            buckets[sum(a)].append(support)
    assert all(3 <= len(e) <= 2*h for e in edges)
    return edges


def check(n, edges, h=None):
    v = frozenset(range(1, n + 1))
    samples = [frozenset(a) for k in range(n+1) for a in combinations(sorted(v), k)]
    opt, iso = {}, {}
    for s in samples:
        active = [e for e in edges if e <= s]
        if h:
            sums = [sum(a) for a in multisets(sorted(s), h)]
            assert (not active) == (len(sums) == len(set(sums)))
        opt[s] = max((opt[s-{x}] for x in s), key=len) if active else s
        iso[s] = s.difference(*active)
        assert iso[s] <= opt[s] <= s
    free, reverse = Counter(), Counter()
    moves = hits = square = 0
    for s in samples:
        reverse[len(s)] += len(iso[s])
        loads = Counter()
        charged = []
        failures = losses = 0
        for x in v-s:
            moves += 1
            t = s | {x}
            new = [e for e in edges if x in e and e <= t]
            gain = len(opt[t]) - len(opt[s])
            assert gain in (0, 1)
            assert (not new) == (x in iso[t])
            assert iso[s] - iso[t] == iso[s].intersection(set().union(*new))
            if not new:
                free[len(t)] += 1
                assert gain == 1
            if len(new) != 1:
                continue
            hits += 1
            old = new[0] - {x}
            for y in old:
                assert x in iso[t-{y}]
            if not gain:
                assert old <= opt[s]
            failures += 1 - gain
            losses += len(iso[s] - iso[t])
            charged.append(old)
            loads.update(old)
        assert failures <= sum(loads[y] for y in opt[s])
        assert losses == sum(loads[y] for y in iso[s])
        energy = sum(j*j for j in loads.values())
        assert energy == sum(len(a & b) for a in charged for b in charged)
        square += energy
    assert all(free[k] == reverse[k] for k in range(n+1))
    return len(samples), moves, hits, square


def check_profile(n, h, edges):
    d = 2*h-1
    counts = Counter(map(sum, product(range(1, n+1), repeat=d)))
    for x in range(1, n+1):
        total = x+(h-1)*(n+1)
        exact = sum((-1)**j * comb(d, j) * comb(total-1-j*n, d-1)
                    for j in range(d+1) if total-j*n >= d)
        assert counts[total] == exact
        # Count distinct-entry partitions with the anchor on the left.
        others = set(range(1, n+1)) - {x}
        supports = {frozenset((x,)+a+b) for a in combinations(others, h-1)
                    for b in combinations(others-set(a), h) if x+sum(a) == sum(b)}
        assert supports == {e for e in edges if len(e) == d+1 and x in e}
        assert len(supports)*factorial(h-1)*factorial(h) <= exact


def constants(h):
    d = 2*h-1

    def value(k):
        numerator = sum((-1)**j * comb(d, j) * (h-1-j)**k for j in range(h))
        return Fraction(numerator, factorial(k)*factorial(h-1)*factorial(h))

    return value(d-1), value(d-2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    print("samples, insertions, single conflicts, total squared load")
    for n, h in ((10, 2), (9, 3)):
        edges = relations(n, h)
        check_profile(n, h, edges)
        print(f"B_{h} on [1,{n}], {len(edges)} supports:", *check(n, edges, h))
    # All subfamilies of the 3-, 4- and 5-sets containing vertex 1 on [5].
    family = [frozenset((1,)+a) for k in range(2, 5) for a in combinations(range(2, 6), k)]
    cases = [check(5, edges) for k in range(len(family)+1) for edges in combinations(family, k)]
    print(f"{len(cases)} mixed families with a common vertex:", *map(sum, zip(*cases)))
    for h in range(2, 7):
        c, slope = constants(h)
        assert c > 0 and slope > 0
        if h == 2:
            assert (c, slope) == (Fraction(1, 4), Fraction(1, 2))
        print(f"h={h} c={c} slope={slope}")
    print("All finite checks passed. No asymptotic assertion tested.")
