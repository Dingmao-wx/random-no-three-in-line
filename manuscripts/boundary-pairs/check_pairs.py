"""Exact checks on tiny squares. No limit is tested here. Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod, gcd


def line_data(n):
    xy = list(product(range(n), repeat=2))
    edges = {}
    lines = set()
    for i, j in combinations(range(n*n), 2):
        x, y = xy[i]
        a, b = xy[j]
        dx, dy = a-x, b-y
        height = max(abs(dx), abs(dy)) // gcd(dx, dy)
        line = tuple(k for k, (u, v) in enumerate(xy) if dx*(v-y) == dy*(u-x))
        edges[i, j] = (dx*dy == 0, height, len(line))
        lines.add(line)
    # Independently partition by primitive step and line origin.
    counts = Counter()
    for dx in range(n):
        for dy in range(1-n, n):
            if (dx == 0 and dy <= 0) or gcd(dx, dy) != 1:
                continue
            for x, y in xy:
                if 0 <= x-dx < n and 0 <= y-dy < n:
                    continue
                a, b, k = x, y, 0
                while 0 <= a < n and 0 <= b < n:
                    k += 1
                    a, b = a+dx, b+dy
                if k >= 2:
                    counts[dx*dy == 0, max(dx, abs(dy)), k] += comb(k, 2)
    assert counts == Counter(edges.values())
    return lines, edges


def check(n):
    N = n*n
    sites = range(N)
    lines, edges = line_data(n)
    triples = [sum(1 << i for i in T) for line in lines for T in combinations(line, 3)]
    pi = []
    p = F(1, n)
    for i in sites:
        pi.append(p*prod((1-p)**(len(t)-2)*(1+p*(len(t)-2))
                         for t in lines if i in t))
    # Integer masses for the true Bernoulli sampling, fixed size and product law.
    bs, fs, null = [Counter() for _ in range(3)]
    axial = {}
    bad = {}
    for S in range(1 << N):
        occupied = [i for i in sites if S >> i & 1]
        mask = S
        for T in triples:
            if T & S == T:
                mask &= ~T
        bs[mask] += (n-1)**(N-len(occupied))
        if len(occupied) == n:
            fs[mask] += 1
        null[S] = prod(q.numerator if S >> i & 1 else q.denominator-q.numerator
                       for i, q in enumerate(pi))
        axial[S] = tuple(e for e in combinations(occupied, 2) if edges[e][0])
        bad[S] = mask
    assert sum(bs.values()) == n**N and sum(fs.values()) == comb(N, n)
    for i in sites:
        assert F(sum(w for S, w in bs.items() if S >> i & 1), n**N) == pi[i]
    # Palm signed approximation projected on each past. Exact L1 inequality.
    if n == 3:
        palm_projection(bs, pi)
    # A change of a deletion status across a square needs one mixed label.
    squares = 0
    for S in range(1 << N):
        for i, j in combinations([i for i in sites if S >> i & 1], 2):
            a, b = S ^ (1 << i), S ^ (1 << j)
            c = a ^ (1 << j)
            x, y, z, w = (bad[k] for k in (S, a, b, c))
            if ((x != y) != (z != w)) or ((x != z) != (y != w)):
                assert ((x ^ y) | (z ^ w)) & ((x ^ z) | (y ^ w))
            squares += 1
    print(f"{n}x{n}, m={n}, {len(bs)} patterns, {squares} deletion squares")
    for label, dist in (("Bernoulli", bs), ("fixed", fs)):
        mass, total = sum(dist.values()), sum(null.values())
        diff = {S: dist[S]*total-null[S]*mass for S in null}
        assert sum(diff.values()) == 0
        projected = Counter()
        for S, weight in diff.items():
            projected[axial[S]] += weight
        event = abs(projected[()])
        listed = sum(abs(x) for x in projected.values())//2
        full = sum(abs(x) for x in diff.values())//2
        assert 0 <= event <= listed <= full
        print(label, "TV full / axial list / axial event",
              *(f"{x/(mass*total):.8f}" for x in (full, listed, event)))


def palm_projection(bs, pi):
    N, total = len(pi), sum(bs.values())
    law = {s: F(w, total) for s, w in bs.items()}
    rho = list(range(N))
    palms = [{s ^ (1 << x): w/pi[x] for s, w in law.items() if (s >> x) & 1}
             for x in rho]
    beta = [[sum(w for s, w in palms[x].items() if s >> y & 1)/pi[y]-1
             if x != y else F(0) for y in rho] for x in rho]
    l1 = lambda q: sum(map(abs, q.values()))
    diff = lambda a, b: Counter({s: a.get(s, 0)-b.get(s, 0) for s in a.keys() | b.keys()})
    for x, px in enumerate(palms):
        gap = diff(px, law)
        # Encode vectors of multiplicities in base three for signed shifts.
        code = lambda s: sum(3**i for i in rho if s >> i & 1)
        signed = Counter({code(s): w for s, w in gap.items()})
        correction = Counter()
        for y in rho:
            if not beta[x][y]:
                continue
            for s, w in law.items():
                d = pi[y]*beta[x][y]*w
                signed[code(s)+3**y] -= d
                signed[code(s)] += d
                if y < x:
                    correction[s & ((1 << x)-1)] += beta[x][y]*(((s >> y) & 1)-pi[y])*w
        for s, w in gap.items():
            correction[s & ((1 << x)-1)] -= w
        assert l1(correction) <= l1(signed)+sum(abs(beta[x][y])*pi[y]*l1(diff(palms[y], law))
                                               for y in range(x))
    print("Exact past projection inequalities:", N)


if __name__ == "__main__":
    for k in [3, 4]:
        check(k)
    for k in [5, 6, 9]:
        line_data(k)
    print("Primitive direction grouping, marginals and finite comparisons: OK")
