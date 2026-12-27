"""Exact one-site interval laws from Sections 11 and 12 of clocks.tex.

Python 3.10+. Endpoints are inclusive rank increments from the observed
prefix. None denotes no isolation during the requested horizon.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb, gcd, lcm


def _distribution(vacant, old, steps, groups):
    """groups lists (number of unexposed sites, remaining capacity)."""
    if not isinstance(steps, int) or not 0 <= steps <= vacant:
        raise ValueError("horizon outside the remaining ordering")
    size = vacant - int(not old)
    limit = steps if old else steps-1
    if limit < 0:
        return {None: F(1)}
    coeff = [1] + [0]*limit
    unused = size
    for length, cap in groups:
        if cap < 0:
            return {None: F(1)}
        if length == cap:
            continue
        unused -= length
        if cap == 0:
            continue
        for h in range(limit, 0, -1):
            coeff[h] += sum(comb(length, j)*coeff[h-j] for j in range(1, min(cap, h)+1))
    if unused < 0:
        raise ValueError("the groups overlap")
    # Sites in no active constraint are a single unrestricted block.
    s = [F(sum(comb(unused, j)*coeff[h-j] for j in range(min(unused, h)+1)),
           comb(size, h)) for h in range(limit+1)] + [F(0)]
    law = {}
    for first in ([0] if old else range(1, steps+1)):
        for last in range(first, steps+1):
            h = last - int(not old)
            mass = (s[h]-s[h+1])/(1 if old else vacant)
            if mass:
                law[first, last] = mass
    empty = 1-sum(law.values(), F(0))
    if empty:
        law[None] = empty
    return law


def linear_intervals(vertices, edges, prefix, steps, *, lines=False):
    """Use linear hyperedges, or lines forbidding all triples if lines=True."""
    host, sample = frozenset(vertices), frozenset(prefix)
    if not sample <= host:
        raise ValueError("unknown prefix vertex")
    groups = defaultdict(list)
    seen = set()
    for edge in edges:
        edge = frozenset(edge)
        if not edge <= host or len(edge) < (3 if lines else 2):
            raise ValueError("invalid edge")
        for a, b in combinations(edge, 2):
            pair = frozenset((a, b))
            if pair in seen:
                raise ValueError("the input is not linear")
            seen.add(pair)
        for x in edge:
            used = len((edge-{x}) & sample)
            groups[x].append((len(edge)-1-used, (1 if lines else len(edge)-2)-used))
    return {x: _distribution(len(host-sample), x in sample, steps, groups[x]) for x in host}


def square_intervals(n, prefix, steps):
    """Exact one-site laws for every point on a zero-based square."""
    sample = frozenset(prefix)
    if not isinstance(n, int) or n < 1 or not all(
            isinstance(a, int) and isinstance(b, int) and 0 <= a < n and 0 <= b < n
            for a, b in sample):
        raise ValueError("invalid side length or coordinates")
    laws = {}
    for x in range(n):
        for y in range(n):
            groups = defaultdict(lambda: [0, 1])
            for a in range(n):
                for b in range(n):
                    u, v = a-x, b-y
                    if u == v == 0:
                        continue
                    g = gcd(u, v)
                    if u < 0 or (u == 0 and v < 0):
                        g = -g
                    group = groups[u//g, v//g]
                    if (a, b) in sample:
                        group[1] -= 1
                    else:
                        group[0] += 1
            laws[x, y] = _distribution(n*n-len(sample), (x, y) in sample, steps, groups.values())
    return laws


def draw(laws, rng):
    """Draw independently with exact rational probabilities using random.Random."""
    sample = {}
    for site, law in laws.items():
        denominator = lcm(*(p.denominator for p in law.values()))
        ticket = rng.randrange(denominator)
        for interval, p in law.items():
            ticket -= p.numerator*(denominator//p.denominator)
            if ticket < 0:
                sample[site] = interval
                break
        else:
            raise ValueError("incomplete law")
    return sample
