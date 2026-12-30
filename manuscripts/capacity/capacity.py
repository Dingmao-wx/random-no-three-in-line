"""Exact block prices and feasible rational enlargements of weighted hypergraphs.

Input: a positive starting mass per vertex, one nonnegative coefficient for
each uniform edge (duplicates add). Pass ints or fractions.Fraction values.
The price solver uses minimum cuts. It never enumerates vertex subsets.
"""
from collections import deque
from fractions import Fraction as F
from math import prod


def _cut(residual, remaining, mass, q):
    # Vertices 0..n-1, then profit nodes, then source and sink.
    n = len(mass)
    src = n + len(residual)
    sink = src+1
    graph = [{} for _ in range(sink+1)]

    def arc(i, j, value):
        graph[i][j] = value
        graph[j][i] = F(0)

    infinity = 1 + sum(value for edge, value in residual)
    for i in remaining:
        arc(i, sink, q*mass[i])
    for j, (edge, value) in enumerate(residual, n):
        arc(src, j, value)
        for i in edge:
            arc(j, i, infinity)
    while True:
        queue, parent = deque([src]), {src: src}
        while queue and sink not in parent:
            u = queue.popleft()
            for v, cap in graph[u].items():
                if cap > 0 and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            return remaining.intersection(parent)
        v, bottleneck = sink, infinity
        while v != src:
            u = parent[v]
            bottleneck = min(bottleneck, graph[u][v])
            v = u
        v = sink
        while v != src:
            u = parent[v]
            graph[u][v] -= bottleneck
            graph[v][u] += bottleneck
            v = u


def _block(residual, remaining, mass):
    q, best = F(0), remaining
    for _ in range(len(remaining)+1):
        chosen = _cut(residual, remaining, mass, q)
        value = sum(c for e, c in residual if e <= chosen)
        size = sum(mass[i] for i in chosen)
        if value == q*size:
            return best, q
        assert value > q*size and chosen <= best
        best, q = chosen, value / size
    raise AssertionError("non-nested source sides")


def price_chain(masses, edges, rank):
    """Return (block of vertex indices, rational price) pairs in decreasing order.

    Raise ValueError if the initial vector violates any submeasure bound.
    Each positive price q specifies the exact multiplier q**(-1/(rank-1)).
    A zero price represents arbitrarily large final multipliers.
    """
    mass = tuple(map(F, masses))
    if not mass or any(x <= 0 for x in mass) or not isinstance(rank, int) or rank < 2:
        raise ValueError("need positive masses and integral rank at least two")
    remaining = frozenset(range(len(mass)))
    residual = []
    for ids, coefficient in edges:
        ids, c = tuple(ids), F(coefficient)
        edge = frozenset(ids)
        if len(edge) != rank or len(ids) != rank or not edge <= remaining or c < 0:
            raise ValueError("invalid edge")
        if c:
            residual.append((edge, c*prod(mass[i] for i in edge)))
    chain = []
    while remaining:
        b, q = _block(residual, remaining, mass)
        if q > 1:
            raise ValueError("starting mass is infeasible")
        assert b and (not chain or q <= chain[-1][1])
        chain.append((b, q))
        remaining = remaining - b
        residual = [(e-b, c) for e, c in residual if not e <= b]
    return chain


def _floor_root(q, power, bits):
    scale = 1 << bits
    target = scale**power * q.denominator // q.numerator
    lo, hi = scale, 2*scale
    while hi**power <= target:
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**power <= target:
            lo = mid
        else:
            hi = mid
    return F(lo, scale)


def enlarge(masses, edges, rank, bits=32):
    """Return rational masses, total additive error bound, and exact price chain.

    The mass guarantee of Theorem 1.1 holds up to the returned rounding error.
    For zero total energy an arbitrary doubling is used.
    """
    mass = tuple(map(F, masses))
    chain = price_chain(mass, edges, rank)
    if not isinstance(bits, int) or bits < 0:
        raise ValueError("bits must be a nonnegative integer")
    total = sum(mass)
    energy = sum(q*sum(mass[i] for i in b) for b, q in chain)
    out = list(mass)
    for b, q in chain:
        if q:
            t = _floor_root(q, rank-1, bits)
        elif not energy:
            t = F(2)
        else:
            # This block is free even if enlarged on its own.
            t = max(total**2 / (energy*sum(mass[i] for i in b)),
                    max(x/y for x, y in zip(out, mass)))
        for i in b:
            out[i] *= t
    return out, total/(1 << bits), chain
