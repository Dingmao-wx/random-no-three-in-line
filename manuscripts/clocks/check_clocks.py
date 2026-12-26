"""Finite audits for clocks.tex. Python 3.10+, no third-party packages."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, log, prod


def subsets(s, k):
    return map(frozenset, combinations(sorted(s), k))


def isolated(edges, s):
    return s.difference(*(e for e in edges if e <= s))


def check_host(n, edges, steiner=False):
    v = frozenset(range(n))
    iso = {s: isolated(edges, s) for i in range(n + 1) for s in subsets(v, i)}
    stats = Counter()
    for i in range(2, n):
        for s in subsets(v, i):
            old = iso[s]
            deaths = Counter(old - iso[s | {z}] for z in v - s)
            if not old:
                continue
            stats["kernels"] += 1
            stats["collisions"] += int(any(len(a) > 1 for a in deaths))
            witness = {x: {z: frozenset(y for y in s - {x}
                                         if frozenset((x, y, z)) in edges)
                           for z in v - s} for x in old}
            killers = {x: {z for z, t in witness[x].items() if t} for x in old}
            for z in v - s:
                assert {x for x in old if z in killers[x]} == old - iso[s | {z}]
            ordered = sum(k * len(a) * (len(a)-1) for a, k in deaths.items())
            assert ordered == sum(len(killers[x] & killers[y])
                                  for x, y in permutations(old, 2))
            # Use the full joint distribution to compute KL, without using
            # the marginal expansion from the proof. Only logs use floats.
            q = {x: min(0.5, max(1/(2*n), len(killers[x])/(n-i))) for x in old}
            kl = sum(k/(n-i)*log(k/(n-i)/prod(q[x] if x in a else 1-q[x]
                                               for x in old))
                     for a, k in deaths.items())
            e = sum((len(killers[x])/(n-i)-q[x])**2/q[x] for x in old)
            assert -1e-12 <= kl <= 6*sum(q.values())**2 + 3*e + (1+log(n))*ordered/(n-i) + 1e-12
            for x in old:
                targets = witness[x]
                r = sum(len(t) > 1 for t in targets.values())
                stats["redundant"] += int(r > 0)
                g = sum(sum(y in t for t in targets.values())**2 for y in s-{x})
                k = len(killers[x])
                if steiner:
                    assert (k, g, r) == (i-1, i-1, 0)
                for m in range(2, i + 1):
                    # Directly count all killing additions at the earlier size.
                    vals = []
                    for a in subsets(s-{x}, m-1):
                        t = a | {x}
                        val = sum(x not in iso[t | {z}] for z in v-t)
                        assert val == sum(bool(a & w) for w in targets.values())
                        vals.append(val)
                    size = comb(i-1, m-1)
                    assert len(vals) == size
                    # Clear the denominators in the bias and variance bounds.
                    b = sum(vals)
                    assert 0 <= (i-1)*b - size*(m-1)*k <= size*(i-m)*r
                    assert (i-1)*(size*sum(u*u for u in vals)-b*b) <= size**2*(i-m)*g
                    stats["reverse"] += 1
    return stats


def square(n):
    pts = list((x, y) for x in range(n) for y in range(n))
    for t in combinations(range(n*n), 3):
        (a, b), (u, v), (r, s) = [pts[j] for j in t]
        if (u-a)*(s-b) == (v-b)*(r-a):
            yield frozenset(t)


def paths():
    # Compare every path for each starting set on the 3 by 3 board.
    # Prefix order has no effect on the conditional suffix law.
    v = frozenset(range(9))
    edges = set(square(3))
    iso = {s: isolated(edges, s) for i in range(10) for s in subsets(v, i)}
    total = 0
    strict = 0
    for m in (4, 5, 6):
        for s in subsets(v, m):
            real, original = Counter(), Counter()
            births = 0
            for order in permutations(v-s):
                t = s
                path = []
                for z in order:
                    t = t | {z}
                    path.append(iso[t])
                real[tuple(path)] += 1
                old = tuple(a & iso[s] for a in path)
                original[old] += 1
                births += int(tuple(path) != old)
            count = real.total()
            # Independent clocks of parameter 1/3 serve as a finite test law.
            def distance(law):
                overlap = F(0)
                for path, freq in law.items():
                    live, prob = iso[s], F(1)
                    for a in path:
                        if not a <= live:
                            prob = F(0)
                            break
                        prob *= F(2**len(a), 3**len(live))
                        live = a
                    overlap += min(prob, F(freq, count))
                return 1-overlap
            dx, dy = distance(real), distance(original)
            birth = F(births, count)
            assert birth <= dx <= birth + dy
            strict += int(0 < birth < 1)
            total += 1
    assert strict > 0
    print(f"3x3 full suffix laws: {total} prefixes, {strict} nontrivial birth probabilities")


def main():
    stats = Counter()
    triples = list(subsets(range(5), 3))
    for mask in range(1 << len(triples)):
        edges = {t for j, t in enumerate(triples) if mask & (1 << j)}
        stats.update(check_host(5, edges))
    assert stats["redundant"] and stats["collisions"]
    fano = {frozenset((a-1, b-1, (a ^ b)-1)) for a, b in combinations(range(1, 8), 2)}
    for label, ctr in [("1024 labelled triple systems on five sites", stats),
                       ("Fano plane", check_host(7, fano, True)),
                       ("3x3 grid", check_host(9, set(square(3))))]:
        print(label, dict(sorted(ctr.items())))
    paths()
    print("Finite checks passed. The path limits require the paper proofs.")


if __name__ == "__main__":
    main()
