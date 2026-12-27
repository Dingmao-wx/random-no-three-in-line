"""Exact finite checks of the clocks supplement, Sections 8 to 10.

Run with Python 3.10 or later. All probabilities, costs and distances
in these checks are rational. Finer limits need separate paper proofs.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations
from math import perm, prod
from random import Random

from check_clocks import isolated, square, subsets
from line_clocks import clocks_from_lines, square_clocks, predict


def groups(vertices, edges, x):
    """Build the clique partition of the punctured link, including singletons."""
    block = {}
    for y in vertices - {x}:
        block[y] = frozenset({y}).union(*(e - {x} for e in edges if {x, y} <= e))
    for y, a in block.items():
        assert all(block[z] == a for z in a)
    return block


def coefficients(block, start, x, M, k, stats):
    m = len(start)
    lengths = [len(a) for a in set(block.values()) if not a & start]
    K = sum(len(block[y])-1 for y in start-{x})
    assert M == K + sum(lengths)
    T = sum((F(l*(l-1), M+k*l) for l in lengths), F(0))
    raw = K+k*T
    q = min(F(1), raw/(M-k))
    center = F(0)
    for a in set(block.values()):
        l = len(a)
        center -= (l-1)*(F(l, M)+F(1, m))*(bool(a & start)-F(m*l, M+m*l))
    assert center == F(sum(l*(l-1) for l in lengths), M)-F(K, m)
    for j in (2, 3, 4, 5):
        approx = sum(F(l*(l-1), M)*sum(F(-k*l, M)**s for s in range(j-1))
                     for l in lengths)
        rem = sum(F(l*(l-1), M+k*l)*F(-k*l, M)**(j-1) for l in lengths)
        assert T-approx == rem
        stats["nonzero_remainders"] += bool(rem)
    return K, raw, q


def audit(v, edges, starts, steps):
    lookup = {}

    def iso(s):
        if s not in lookup:
            lookup[s] = isolated(edges, s)
        return lookup[s]

    stats = Counter()
    blocks = {x: groups(v, edges, x) for x in v}
    for start in starts:
        initial = iso(start)
        if not initial:
            continue
        J = initial
        M = len(v-start)
        b = min(steps, M)
        lines = {group | {x} for x in v for group in blocks[x].values() if len(group) >= 2}
        actual = clocks_from_lines(v, lines, start)
        assert actual.keys() == J
        path = list(predict(actual, b, Random(9)))
        assert len(path) == b+1 and path[0] == J and all(y <= x for x, y in zip(path, path[1:]))
        if len(v) in (9, 16):
            n = 3 if len(v) == 9 else 4
            if edges == set(square(n)):
                grid = square_clocks(n, (divmod(y, n) for y in start))
                assert grid == {divmod(y, n): actual[y] for y in J}
                stats["grid_calls"] += 1
        stats["prefixes"] += 1
        kernels = []
        hist = {(): (J,)}
        bound = F(0)
        for k in range(b):
            count = perm(M, k)
            assert len(hist) == count
            coeff = {x: coefficients(blocks[x], start, x, M, k, stats) for x in J}
            kernels.append({x: coeff[x][2] for x in J})
            assert kernels[-1] == {x: actual[x].risk(k) for x in J}
            stats["risk_checks"] += len(J)
            residual, changed, collisions, squares = F(0), F(0), 0, F(0)
            visible = defaultdict(F)
            nxt = {}
            for u, history in hist.items():
                live = history[-1]
                s = start.union(u)
                vacant = v-s
                squares += sum(kernels[k][x] for x in live)**2
                killers = Counter()
                for z in vacant:
                    survivors = iso(s | {z}) & J
                    assert survivors <= live
                    dead = live-survivors
                    killers.update(dead)
                    collisions += len(dead)*(len(dead)-1)
                    nxt[u+(z,)] = history+(survivors,)
                for x in live:
                    K0, raw, q = coeff[x]
                    K = killers[x]
                    visible[x, history] += K-(M-k)*q
                    block = blocks[x]
                    assert K == K0+sum(len(block[y])-1 for y in u)
                    drift, rem = F(0), F(0)
                    for r, y in enumerate(u):
                        l = len(block[y])
                        w = F(l-1, M+k*l)
                        rem += (K+k)*w
                        for z in vacant | {y}:
                            new = u[:r]+(z,)+u[r+1:]
                            if x not in hist[new][-1]:
                                continue
                            a = len(block[z])
                            drift += w-F(a-1, M+k*a)
                            if history != hist[new]:
                                changed += w
                                stats["positive_changed_moves"] += bool(w)
                    assert K-raw == drift+rem
                    assert 0 <= rem <= F((K+k)**2, M)
                    residual += rem
                    stats["drifts"] += 1
            assert sum(map(abs, visible.values())) <= residual+2*changed
            stats["record_bounds"] += 1
            bound += (residual+2*changed+collisions)/(count*(M-k)) + squares/count
            hist = nxt

        # Sum the overlap only over the true support. A path outside it
        # has zero contribution to the overlap, even under the predictor.
        total = perm(M, b)
        overlap = F(0)
        for path, multiplicity in Counter(hist.values()).items():
            prob = F(1)
            for a, c, q in zip(path, path[1:], kernels):
                prob *= prod(1-q[x] if x in c else q[x] for x in a)
            overlap += min(F(multiplicity, total), prob)
        assert 0 <= 1-overlap <= bound
        stats["nontrivial_bounds"] += int(0 < 1-overlap <= bound < 1)
    return dict(sorted(stats.items()))


def main():
    assert clocks_from_lines(range(4), [(0, 1, 2)], [0, 1, 2]).keys() == set()
    try:
        clocks_from_lines(range(4), [(0, 1, 2), (0, 1, 3)], [0])
    except ValueError:
        pass
    else:
        raise AssertionError("repeated pair accepted")
    v = frozenset(range(9))
    tests = [
        ("3x3 square", v, set(square(3)), list(subsets(v, 4)), 3),
        ("unequal lines", v, {e for a in ({0, 1, 2, 3}, {0, 4, 5}, {2, 4, 6, 7}, {1, 7, 8})
                              for e in subsets(a, 3)}, list(subsets(v, 3)), 3),
        ("4x4 square", frozenset(range(16)), set(square(4)),
         [frozenset(s) for s in ((0, 1, 6, 11), (0, 5, 7, 12, 14), (2, 4, 9, 11, 15))], 2),
        ("one long line", v, set(subsets({0, 1, 2, 3, 4}, 3)), list(subsets(v, 2)), 3),
    ]
    total = Counter()
    for name, vertices, edges, starts, steps in tests:
        result = audit(vertices, edges, starts, steps)
        total.update(result)
        print(name, result)
    assert total["positive_changed_moves"] and total["nontrivial_bounds"]
    assert total["nonzero_remainders"]
    print("All checks passed", dict(sorted(total.items())))


if __name__ == "__main__":
    main()
