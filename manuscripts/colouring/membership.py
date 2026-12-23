"""Exact ray calculation for the membership region (16.3), Python 3.10+.

Example for two arcs sharing half their sites:
    python -B membership.py --r 3 1=1/2 2=1/2 3=1/2
An integer mask names a nonempty set of solution indices. For example
5 = 1 + 4 denotes membership in solutions one and three only.
Supply nonnegative rational relative masses. Output is the (r-1)-st
power of the largest limiting multiplier and a tight subset of masks.
This computes the limiting formula, not a finite-sample optimum.
"""
from argparse import ArgumentParser
from collections import defaultdict, deque
from fractions import Fraction as Q
from math import factorial


def _supplies(weights, r):
    # Aggregate ordered words by support. Repetitions are allowed.
    states = {frozenset(): Q(1)}
    for _ in range(r):
        after = defaultdict(Q)
        for support, mass in states.items():
            common = -1
            for label in support:
                common &= label
            for label, x in weights.items():
                if common & label:
                    after[support | {label}] += x * mass
        states = after
    return states


def _max_excess(weights, supplies, price):
    # Maximum closure via a rational residual network.
    source, sink = -1, 0
    capacity = defaultdict(lambda: defaultdict(Q))

    def connect(u, v, c):
        capacity[u][v] += c
        capacity[v][u] += 0

    infinity = 1 + sum(supplies.values())
    for support, mass in supplies.items():
        connect(source, support, mass)
        for label in support:
            connect(support, label, infinity)
    for label, x in weights.items():
        connect(label, sink, price*x)
    while True:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, residual in capacity[u].items():
                if residual > 0 and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            return frozenset(a for a in weights if a in parent)
        u, path = sink, []
        while u != source:
            path.append((parent[u], u))
            u = parent[u]
        step = min(capacity[u][v] for u, v in path)
        for u, v in path:
            capacity[u][v] -= step
            capacity[v][u] += step


def limiting_power(weights, r=3):
    """Return (maximum multiplier ** (r-1), one tight subset of labels).

    The coefficient of a support is the total mass of ordered forbidden
    words on it. At each price the cut maximizes supply minus price
    times vertex mass. A positive excess increases the price strictly
    to a subset ratio. Only finitely many ratios are possible.
    """
    if type(r) is not int or r < 3:
        raise ValueError("r must be an integer at least three")
    if any(type(a) is not int or a <= 0 for a in weights):
        raise ValueError("use positive integer membership masks")
    x = {a: Q(w) for a, w in weights.items()}
    if any(w < 0 for w in x.values()) or not any(x.values()):
        raise ValueError("use nonnegative masses with positive sum")
    x = {a: w for a, w in x.items() if w}
    supplies = _supplies(x, r)
    price, best = Q(0), None
    while True:
        side = _max_excess(x, supplies, price)
        amount = sum(w for support, w in supplies.items() if support <= side)
        total = sum(x[a] for a in side)
        if amount <= price * total:
            assert price > 0 and best
            return Q(factorial(r))/price, tuple(sorted(best))
        price, best = amount / total, side


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--r", type=int, default=3, help="forbidden size")
    parser.add_argument("weights", nargs="+", metavar="MASK=MASS")
    args = parser.parse_args()
    weights = {}
    try:
        for field in args.weights:
            label, value = field.split("=")
            label = int(label)
            if label in weights:
                raise ValueError("duplicate mask")
            weights[label] = Q(value)
        power, side = limiting_power(weights, args.r)
    except (ValueError, ZeroDivisionError) as e:
        parser.error(str(e))
    print(f"multiplier^{args.r-1} = {power}")
    print("tight masks =", *side)


if __name__ == "__main__":
    main()
