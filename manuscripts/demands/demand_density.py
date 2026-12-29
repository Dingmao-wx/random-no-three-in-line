"""Exact induced density and independently checkable flow certificates.

Input JSON contains a list of rational strings 'means' and zero-based 'edges'.
Numbers should be integers or strings such as "3/5". No third-party modules.
"""
from collections import deque
from fractions import Fraction as Q
from math import prod
from pathlib import Path
import json
import sys


def canonical(means, edges):
    if any(isinstance(x, float) for x in means):
        raise ValueError("use rational strings in place of floats")
    a = tuple(map(Q, means))
    edges = tuple(tuple(sorted(e)) for e in edges)
    if not a or min(a) < 0 or len(set(edges)) != len(edges):
        raise ValueError("invalid profile or duplicate edge")
    if any(len(e) < 2 or len(e) != len(edges[0]) or len(set(e)) != len(e)
           or any(type(x) is not int or not 0 <= x < len(a) for x in e)
           for e in edges):
        raise ValueError("expected a simple uniform hypergraph")
    return a, edges


def ratio(a, edges, U):
    mass = sum((a[i] for i in U), Q(0))
    value = sum((prod(a[i] for i in e) for e in edges if set(e) <= U), Q(0))
    return value/mass if mass else Q(0)


def verify(means, edges, cert):
    """Check an exact lower witness and an upper allocation, without max flow."""
    a, edges = canonical(means, edges)
    price = Q(cert["density"])
    U = set(cert["subset"])
    loads = [Q(0)]*len(a)
    if not U <= set(range(len(a))) or ratio(a, edges, U) != price:
        return False
    if len(cert["costs"]) != len(edges):
        return False
    for e, row in zip(edges, cert["costs"]):
        vals = tuple(map(Q, row))
        if (len(vals) != len(e) or min(vals) < 0 or
                sum(vals) != prod(a[i] for i in e)):
            return False
        for i, amount in zip(e, vals):
            loads[i] += amount
    return all(load <= price*x for x, load in zip(a, loads))


def _cut(a, edges, price):
    n = len(a)
    source, sink = n+len(edges), n+len(edges)+1
    graph = [{} for _ in range(sink+1)]

    def arc(x, y, capacity):
        graph[x][y] = capacity
        graph[y][x] = Q(0)

    for x, v in enumerate(a):
        arc(x, sink, price*v)
    for i, e in enumerate(edges, n):
        cost = prod(a[x] for x in e)
        arc(source, i, cost)
        for x in e:
            arc(i, x, cost+1)
    while True:
        parent, queue = {source: None}, deque([source])
        while queue and sink not in parent:
            x = queue.popleft()
            for y, c in graph[x].items():
                if c > 0 and y not in parent:
                    parent[y] = x
                    queue.append(y)
        if sink not in parent:
            return ({x for x in parent if x < n},
                    [[str(graph[x][i]) for x in e] for i, e in enumerate(edges, n)])
        y, path = sink, []
        while y != source:
            x = parent[y]
            path.append((x, y))
            y = x
        amount = min(graph[x][y] for x, y in path)
        for x, y in path:
            graph[x][y] -= amount
            graph[y][x] += amount


def solve(means, edges):
    a, edges = canonical(means, edges)
    price, best = Q(0), set(range(len(a)))
    while True:
        chosen, costs = _cut(a, edges, price)
        new = ratio(a, edges, chosen)
        if new <= price:
            cert = dict(density=str(price), subset=sorted(best), costs=costs)
            if not verify(a, edges, cert):
                raise ArithmeticError("invalid flow certificate")
            return cert
        price, best = new, chosen


if __name__ == "__main__":
    data = json.loads(Path(sys.argv[1]).read_text("utf8"))
    print(json.dumps(solve(data["means"], data["edges"]), indent=2))
