"""Exact finite checks for Section 22. Run with python -B check_completion.py.
These tests exercise counting steps. They do not prove asymptotic bounds.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def subsets(v):
    return [frozenset(s) for i in range(len(v)+1) for s in combinations(v, i)]


def links():
    # Check all simple uniform systems of ranks 3 and 4 on five sites.
    v = set(range(5))
    sets = subsets(v)
    comparisons = strict = charges = 0
    for r in [3, 4]:
        for edges in subsets([frozenset(e) for e in combinations(v, r)]):
            # Clear p^(r-j+1) in the seed bound, p in the charge count.
            for u in sets:
                sizes = [len(e & u) for e in edges]
                for j in range(2, r+1):
                    lhs = sum((r-k)*comb(k, j-1) for k in sizes)
                    rhs = (r-j+1)*sum(comb(k, j-1) for k in sizes)
                    assert lhs <= rhs
                    comparisons += 1
                    strict += lhs < rhs
                for x in u:
                    actual = sum(1 for e in edges if x in e for y in e-{x}
                                 if e-{y} <= u)
                    upper = sum(sum(j <= e for e in edges)
                                for a in combinations(u-{x}, r-2)
                                for j in [frozenset(a) | {x}])
                    assert actual == upper
                    charges += 1
    print('link inequalities, strict, charge identities:', comparisons, strict, charges)


def histories():
    # Adversarial one-colour partial choices on each exact priority.
    # Keep first appearances for the final domain, but record all omissions.
    v = set(range(5))
    layers = subsets(v)
    triples = [frozenset(e) for e in combinations(v, 3)]
    paths = mixed = repeated = delayed = promoted = backward = jumps = 0
    for graph in [triples, [e for e in triples if sum(e) % 2]]:
        for seq in product(layers, repeat=3):
            paths += 1
            level = [0]*5
            omitted = [set() for _ in range(4)]
            missed = {}
            seen = set()
            for i, layer in enumerate(seq):
                ranks = level.copy()
                fresh_edges = [e for e in graph if e <= layer]
                # Delete the least site of every monochromatic within-class edge.
                lost = {min(e) for e in fresh_edges if len({ranks[x] for x in e}) == 1}
                cross = [e for e in fresh_edges if not e & lost]
                for e in cross:
                    x = min(e, key=lambda a: (ranks[a], a))
                    assert ranks[x] < max(ranks[y] for y in e)
                    lost.add(x)
                    mixed += 1
                assert all(e & lost for e in fresh_edges)
                repeated += len(seen & lost)
                for x in lost:
                    if x not in seen:
                        missed[x] = (ranks[x], i)
                    for j in range(ranks[x]+1):
                        omitted[j].add(x)
                seen.update(layer)
                for j in range(1, i+2):
                    roots = set()
                    total = 0
                    for y in v:
                        count = sum(1 for e in graph if y in e and e-{y} <= seen
                                    and (e-{y}) & omitted[j-1])
                        total += count
                        if count > 1:
                            roots.add(y)
                            level[y] = max(level[y], j)
                    assert roots == {x for x in v if level[x] >= j}
                    charge = sum(len(e & omitted[j-1]) - int(y in omitted[j-1])
                                 for e in graph for y in e if e-{y} <= seen)
                    assert 2*len(roots) <= total <= charge
                promoted += sum(level[x] > ranks[x] for x in v)
                jumps += sum(level[x] > ranks[x]+1 for x in v)
                delayed += sum(level[x] > ranks[x] and x not in seen for x in v)
            for x, (j, i) in missed.items():
                earlier = {y for y, (a, k) in missed.items() if a == j and k < i}
                assert sum(x in e and e-{x} <= earlier for e in graph) <= 1
                backward += 1
    print('histories, mixed edges, repeated losses, unseen promotions, all promotions, backward checks, jumps:',
          paths, mixed, repeated, delayed, promoted, backward, jumps)


def lists():
    # Exact agreement probabilities for arbitrary 2- or 3-element lists.
    pool = [s for s in subsets(range(4)) if 2 <= len(s) <= 3]
    checks = 0
    for j in range(1, 5):
        for ls in product(pool, repeat=j):
            denom = 1
            for l in ls:
                denom *= len(l)
            meet = frozenset.intersection(*ls)
            assert F(len(meet), denom) <= F(1, 2)**(j-1)
            for target in range(4):
                assert F(int(target in meet), denom) <= F(1, 2)**j
            checks += 5
    print('agreement inequalities:', checks)


if __name__ == '__main__':
    links()
    histories()
    lists()
