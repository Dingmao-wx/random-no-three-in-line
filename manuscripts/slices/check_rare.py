"""Exact finite tests for Section 12. No third-party packages required."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from collections import Counter


def submasks(full):
    mask = full
    while True:
        yield mask
        if not mask:
            break
        mask = (mask - 1) & full


def grid(n):
    pts = [divmod(i, n) for i in range(n*n)]
    lines = set()
    for (x, y), (u, v) in combinations(pts, 2):
        lines.add(sum(1 << i for i, (a, b) in enumerate(pts)
                      if (u-x)*(b-y) == (a-x)*(v-y)))
    return sorted(lines)


def counts(n):
    N = n*n
    lines = [line for line in grid(n) if line.bit_count() >= 3]
    joint = [Counter() for _ in range(N+1)]
    exact = [Counter() for _ in range(N+1)]
    laws = [Counter() for _ in range(N+1)]
    for mask in range(1 << N):
        k = mask.bit_count()
        obs = mask
        for line in lines:
            if (line & mask).bit_count() >= 3:
                obs &= ~line
        exact[k][obs] += 1
        laws[k][obs.bit_count()] += 1
        subs = list(submasks(obs))
        assert len(set(subs)) == 2**obs.bit_count()
        joint[k].update(subs)
    checked = 0
    for b in range(5):
        for sites in combinations(range(N), b):
            a = sum(1 << x for x in sites)
            prev = F(1)
            for k in range(b, N+1):
                value = F(joint[k][a], comb(N-b, k-b))
                assert value <= prev
                prev = value
                checked += 1
    for k in range(N+1):
        for b in range(k+1):
            mass = 0
            for j in range(k-b+1):
                term = sum(freq*comb(size,b)*comb(size-b,j)
                           for size, freq in laws[k].items() if size >= b)
                assert abs(mass-laws[k][b]) <= term
                mass += (-1)**j*term
            assert mass == laws[k][b]
        for a in joint[k]:
            assert exact[k][a] == sum((-1)**((t^a).bit_count())*v
                                       for t,v in joint[k].items() if t & a == a)
    # A rational odds multiplier avoids rounding in the tilt identity.
    p, r = F(2,7), F(5,3)
    t = 1-p+p*r
    for k in range(N+1):
        assert (p*r/t)**k*(1-p*r/t)**(N-k) == p**k*(1-p)**(N-k)*r**k/t**N
    print("Side, samples, normalized joint checks, exact marked strata",
          n, 1 << N, checked, sum(map(len, joint)))


def merge():
    # Test all residual simple graphs on four neighbours and all
    # disjoint, nonempty neighbourhoods of the two copies.
    possible = [2**i+2**j for i,j in combinations(range(4),2)]
    count = 0
    for graph in range(64):
        edges = [e for i,e in enumerate(possible) if graph >> i & 1]
        for p in [F(1,5), F(1,2), F(2,3)]:
            law = {s:p**s.bit_count()*(1-p)**(4-s.bit_count())
                   for s in range(16) if all(s & e != e for e in edges)}
            total = sum(law.values())
            for x, y in combinations(range(1,16),2):
                if x & y:
                    continue
                before = sum(v*(1-p)**(bool(s&x)+bool(s&y)) for s,v in law.items())
                after = sum(v*(1-p)**bool(s&(x|y)) for s,v in law.items())
                both = sum(v for s,v in law.items() if s&x and s&y)
                assert after-before == p*(1-p)*both
                assert before >= total*(1-p)**2
                assert both <= total*p**2*x.bit_count()*y.bit_count()
                for i in range(4):
                    for j in range(4):
                        pair = (1 << i) | (1 << j)
                        if not (x >> i & 1 and y >> j & 1) or pair in edges:
                            continue
                        occupied = sum(v for s,v in law.items() if s & (x|y) == pair)
                        d = sum((e & pair) != 0 for e in edges)
                        assert occupied >= total*p**2*(1-p*(d+(x|y).bit_count()))
                count += 1
    print("Merge identities with both probability bounds", count)


if __name__ == "__main__":
    merge()
    for n in [3,4]:
        counts(n)
