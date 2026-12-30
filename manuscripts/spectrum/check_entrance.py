"""Exhaustive rational checks for the finite bounds in Section 6.

Presence bits at the early time are fair. A currently absent vertex
rings independently with probability 1/2 over the next interval.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import prod


def mean(values):
    return sum(values, Q(0))/len(values)


def variance(values):
    return mean([x*x for x in values]) - mean(values)**2


def energy(values, bits):
    # The positive squared difference is averaged over the other bits only.
    return sum(mean([max(values[s | v] - x, 0)**2
                     for s, x in enumerate(values) if not s & v])
               for v in bits)/4


def check(edges, bits):
    size = 2**len(bits)
    live = []
    for s in range(size):
        current = s
        for e in edges:
            if e & s == e:
                current &= ~e
        live.append(current)
    weights = []
    products = []
    for s, roots in enumerate(live):
        row = []
        for i in bits:
            if not (roots & i):
                row.append(Q(0))
                continue
            d = sum(1 for v in bits if not s & v and not (live[s | v] & i))
            row.append(Q(1, 2**d))
        weights.append(row)
        # Conditional void for old isolates in a graph, allowing for new births.
        old_void = mean([int(not (live[s | u] & roots)) for u in range(size)])
        product_void = prod(1-x for x in row)
        assert old_void >= product_void
        products.append(product_void)

    later = Q(sum(3**s.bit_count() for s in range(size) if not live[s]), 4**len(bits))
    births = mean([mean([(live[s | u] & ~s).bit_count() for u in range(size)])
                   for s in range(size)])
    assert later + births >= mean(products)
    X = [sum(row) for row in weights]
    a = mean(X)
    q = mean([sum(y*y for y in row) for row in weights])
    dev = mean([abs(x-a) for x in X])
    for mask in (3, 5, 14):
        F, G = [], []
        for row, x in zip(weights, X):
            f = sum(y for y, v in zip(row, bits) if mask & v)
            F.append(min(f, a))
            G.append(min(x-f, a))
        ef, eg = energy(F, bits), energy(G, bits)
        vf, vg = variance(F), variance(G)
        cov = mean([x*y for x, y in zip(F, G)]) - mean(F)*mean(G)
        assert ef+eg <= q
        # Squared form of the two-square-root covariance estimate.
        if cov < 0:
            assert max(0, cov**2-ef*vg-eg*vf)**2 <= 4*ef*vg*eg*vf
        assert vf+vg <= 2*a*dev + 4*q


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    bits = [1 << i for i in range(5)]
    universe = [i+j for i, j in combinations(bits, 2)]
    for code in range(1 << len(universe)):
        check([e for j, e in enumerate(universe) if code & (1 << j)], bits)
    print("graphs: 1024")
    print("early samples: 32768")
    print("marked variance checks: 3072")
