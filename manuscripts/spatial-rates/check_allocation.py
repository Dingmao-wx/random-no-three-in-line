"""Exact finite allocation checks for Section 2, using only Python's stdlib."""
from collections import defaultdict, deque
from itertools import product
from random import Random


def check(edges, budget):
    """Integer capacities, signed vertex budgets, ordered tuples with repetitions."""
    n, m = len(budget), len(edges)
    src, sink = n + m, n + m + 1
    cap = [defaultdict(int) for _ in range(sink + 1)]

    def arc(u, v, w):
        cap[u][v] = w
        cap[v][u] = 0

    total = sum(w for _, w in edges)
    for i, (e, w) in enumerate(edges):
        arc(src, n + i, w)
        for x in set(e):
            arc(n + i, x, total + 1)
    for x, b in enumerate(budget):
        arc(x, sink, max(0, b))

    while True:
        pred = {src: None}
        todo = deque([src])
        while todo and sink not in pred:
            u = todo.popleft()
            for v, w in cap[u].items():
                if w and v not in pred:
                    pred[v] = u
                    todo.append(v)
        if sink not in pred:
            break
        path, v = [], sink
        while v != src:
            path.append((pred[v], v))
            v = pred[v]
        delta = min(cap[u][v] for u, v in path)
        for u, v in path:
            cap[u][v] -= delta
            cap[v][u] += delta

    load = [0] * n
    for i, (e, w) in enumerate(edges):
        unsent = cap[src][n + i]
        assert sum(cap[x][n + i] for x in set(e)) + unsent == w
        for x in set(e):
            load[x] += cap[x][n + i]
        load[e[0]] += unsent
    assert sum(load) == total
    cost = sum(max(0, h - b) for h, b in zip(load, budget))
    worst = max(sum(w for e, w in edges if all(inc[x] for x in e))
                - sum(b for x, b in enumerate(budget) if inc[x])
                for inc in product(range(2), repeat=n))
    assert cost == worst
    return cost


def main():
    # Two vertices, eight ordered triples. Whole surplus 4; first-vertex deficit 2.
    edges = [(e, 5 if e == (0, 0, 0) else 1)
             for e in product(range(2), repeat=3)]
    assert check(edges, [3, 13]) == 2
    print("Two-cell example: F = 4, I = 2, F + I = 6")
    rng = Random(314159)
    cases = 0
    for r in range(1, 6):
        for n in range(1, 9):
            for _ in range(32):
                edges = [(tuple(rng.randrange(n) for _ in range(r)), rng.randrange(8))
                         for _ in range(rng.randrange(1, 24))]
                check(edges, [rng.randrange(-6, 19) for _ in range(n)])
                cases += 1
    print(f"{cases} allocation costs equal the exhaustive signed cut maxima.")


if __name__ == "__main__":
    main()
