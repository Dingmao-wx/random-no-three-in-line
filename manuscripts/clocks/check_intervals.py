"""Direct ordered-suffix audits for the isolation-interval supplement."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations
from math import prod
from random import Random

from check_clocks import isolated, square, subsets
from site_intervals import draw, linear_intervals, square_intervals


def tv(p, q):
    return sum((abs(p.get(x, 0)-q.get(x, 0)) for x in p.keys() | q.keys()), F(0))/2


def audit(v, edges, s, horizon, laws, stats):
    # All true trajectories by explicit arrival orders, independently of
    # the coefficients used in site_intervals.py.
    site = tuple(sorted(v))
    records = {}
    for order in permutations(v-s, horizon):
        state = s
        history = [isolated(edges, state)]
        for z in order:
            state = state | {z}
            history.append(isolated(edges, state))
        row = []
        for x in site:
            times = [t for t, a in enumerate(history) if x in a]
            if times:
                assert times == list(range(times[0], times[-1]+1))
                row.append((times[0], times[-1]))
            else:
                row.append(None)
        records[order] = tuple(row)
    total = len(records)
    stats["prefixes"] += 1
    stats["ordered_continuations"] += total
    assert set(laws) == set(site)
    for x, law in laws.items():
        assert sum(law.values()) == 1 and min(law.values()) > 0
    assert all(a in laws[x] for x, a in draw(laws, Random(144)).items())

    # Compute every conditional marginal at each node of the reveal tree.
    rhs = F(0)
    for depth in range(horizon+1):
        nodes = defaultdict(list)
        for order, row in records.items():
            nodes[order[:depth]].append(row)
        marginals = {}
        for key, rows in nodes.items():
            marginal = [{a: F(m, len(rows)) for a, m in Counter(values).items()}
                        for values in zip(*rows)]
            marginals[key] = marginal
            if depth == 0:
                assert marginal == [laws[x] for x in site]
                stats["site_laws"] += len(site)
            else:
                delta = [tv(u, w) for u, w in zip(marginal, parent[key[:-1]])]
                rhs += F(len(rows), total)*(sum(delta)**2-sum(x*x for x in delta))
                stats["updates"] += 1
        parent = marginals
    overlap = F(0)
    for row, count in Counter(records.values()).items():
        possible = prod(laws[x][a] for x, a in zip(site, row))
        overlap += min(F(count, total), possible)
    distance = 1-overlap
    assert 0 <= distance <= rhs
    stats["strictly_informative"] += int(0 < distance <= rhs < 1)

    # Under the product law different sites can start at the same rank.
    # Sum the collision-free mass by a bit mask of occupied ranks.
    mass = {0: F(1)}
    singles = [F(1)]*horizon
    exactly_one = [F(0)]*horizon
    for x in v-s:
        marks = Counter()
        for interval, p in laws[x].items():
            marks[0 if interval is None else 1 << (interval[0]-1)] += p
        updated = Counter()
        for mask, p in mass.items():
            for bit, q in marks.items():
                if not mask & bit:
                    updated[mask | bit] += p*q
        mass = updated
        for j in range(horizon):
            q = marks[1 << j]
            exactly_one[j] = exactly_one[j]*(1-q)+singles[j]*q
            singles[j] *= 1-q
    no_collision = sum(mass.values())
    assert no_collision <= prod(u+w for u, w in zip(singles, exactly_one))
    assert 1-no_collision <= distance
    stats["positive_collision"] += int(no_collision < 1)


def main():
    total = Counter()
    v = frozenset(range(9))
    edges = set(square(3))
    for m in (2, 3, 4):
        for s in subsets(v, m):
            laws = square_intervals(3, (divmod(x, 3) for x in s), 3)
            audit(v, edges, s, 3, {3*a+b: value for (a, b), value in laws.items()}, total)
    print("Square, three steps", dict(total))
    short = Counter()
    for m in (5, 6, 7):
        for s in subsets(v, m):
            laws = square_intervals(3, (divmod(x, 3) for x in s), 1)
            audit(v, edges, s, 1, {3*a+b: value for (a, b), value in laws.items()}, short)
    print("Square, one step", dict(short))
    total.update(short)
    for name, n, E in [
        ("Fano", 7, {frozenset((a-1, b-1, (a ^ b)-1))
                     for a, b in combinations(range(1, 8), 2)}),
        ("Four-uniform", 9, {frozenset(e) for e in [(0, 1, 2, 3), (3, 4, 5, 6), (0, 4, 7, 8)]}),
        ("Mixed", 7, {frozenset(e) for e in [(0, 1), (1, 2, 3), (0, 2, 4, 5)]}),
        ("Empty", 5, set())]:
        v = frozenset(range(n))
        stats = Counter()
        for s in subsets(v, 2):
            audit(v, E, s, 3, linear_intervals(v, E, s, 3), stats)
        print(name, dict(stats))
        total.update(stats)
    lines = [{0, 1, 2, 3}, {1, 4, 5}, {3, 5, 6}]
    edges = {e for line in lines for e in subsets(line, 3)}
    v = frozenset(range(7))
    for s in subsets(v, 3):
        audit(v, edges, s, 3, linear_intervals(v, lines, s, 3, lines=True), total)
    assert square_intervals(1, [], 1) == {(0, 0): {(1, 1): F(1)}}
    assert linear_intervals([0], [], [0], 0) == {0: {(0, 0): F(1)}}
    # Sparse active set. All but two vertices are already covered or unavailable.
    # Only arrival of one of the two remaining candidates can change the path.
    sparse = Counter()
    v = frozenset(range(13))
    for m in (5, 6, 7):
        s = frozenset(range(m))
        lines = [set(range(11))]
        E = set(subsets(range(11), 3))
        audit(v, E, s, 3, linear_intervals(v, lines, s, 3, lines=True), sparse)
    print("Two active sites, three steps", dict(sparse))
    total.update(sparse)
    assert total["positive_collision"] > 0 and total["strictly_informative"] > 0
    print("Total including unequal lines", dict(total))


if __name__ == "__main__":
    main()
