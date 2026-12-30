"""Finite identities and stress tests for moves.tex. Python 3.10+, no -O."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def sites(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def run(n, edges, totals, depth):
    bits = tuple(1 << i for i in range(n))
    masks = range(1 << n)
    all_bits = (1 << n) - 1
    degree = max([2] + [e.bit_count() for e in edges])
    links = {x: [e ^ x for e in edges if x & e] for x in bits}
    I, H, up, down = [], [], [], []
    for s in masks:
        iso = s
        for e in edges:
            if e & s == e:
                iso &= ~e
        I.append(iso)

    for s in masks:
        up.append([s | x for x in sites(s ^ all_bits) if I[s] == I[s | x]])
        down.append([s ^ x for x in sites(s) if I[s] == I[s ^ x]])
        H.append([sum(bool(I[s | x] & v) - bool(I[s] & v)
                      for x in sites(s ^ all_bits)) for v in bits])
    totals['hosts'] += 1
    totals['sets'] += len(I)
    flows = Counter()
    for s in masks:
        j = s.bit_count()
        if j < n:
            flows[j,I[s]] += Q(len(up[s]), (n-j)*comb(n,j))
        if j:
            flows[j-1,I[s]] -= Q(len(down[s]), j*comb(n,j))
        for z in sites(s ^ all_bits):
            t = s | z
            # U_z = const + p*slope. All tests below are linear in p.
            # The endpoints prove the bound for the full interval.
            const, slope = 1, 0
            for ez in links[z]:
                for x in sites(ez):
                    rest = ez ^ x
                    if rest & s == rest:
                        const += bool(x & s)
                        slope += 1
            for fz in links[z]:
                if fz & s != fz:
                    continue
                for v in sites(fz):
                    for ev in links[v]:
                        for x in sites(ev & ~z):
                            rest = ev & ~(x | z)
                            if rest & s == rest:
                                const += bool(x & s)
                                slope += 1
            assert abs(len(up[s])-len(up[t])) <= const+slope
            assert abs(len(down[s])-len(down[t])) <= const
            # This is the maximum over all weight vectors in [-1,1]^n.
            assert sum(abs(a-b) for a,b in zip(H[s],H[t])) <= degree*(const+slope)
            totals['derivatives'] += 1
    assert not any(flows.values())

    for forward,reverse in [(up,down),(down,up)]:
        def frac(s, direct):
            k = s.bit_count()
            return Q(len(direct[s]), max(1, n-k if direct is up else k))

        def explore(s, fwd, rev, ratio, length, change, diff0):
            k = s.bit_count()
            if length:
                assert fwd == rev*ratio/comb(n,k)
                totals['prefixes'] += 1
                if ratio != 1:
                    totals['nonunit'] += 1
                if not forward[s] or not reverse[s]:
                    totals['bad_end'] += 1
                    return
            if length == depth or not forward[s] or not reverse[s]:
                return
            for t in forward[s]:
                assert s in reverse[t] and I[s] == I[t]
                f,g = frac(s,forward),frac(s,reverse)
                ft,gt = frac(t,forward),frac(t,reverse)
                cost = change + abs(ft-f) + abs(gt-g)
                assert gt-f <= diff0 + cost
                explore(t, fwd/len(forward[s]), rev/len(reverse[t]),
                        ratio*gt/f, length+1, cost, diff0)
        for s in masks:
            explore(s, Q(1,comb(n,s.bit_count())), Q(1), Q(1),
                    0, Q(0), frac(s,reverse)-frac(s,forward))


def grid():
    for i,j,k in combinations(range(9),3):
        a,b = divmod(i,3)
        c,d = divmod(j,3)
        e,f = divmod(k,3)
        if (c-a)*(f-b) == (d-b)*(e-a):
            yield (1<<i)+(1<<j)+(1<<k)


if __name__ == '__main__':
    assert __debug__
    edges = [s for s in range(16) if s.bit_count() >= 2]
    totals = Counter()
    for host in range(1 << len(edges)):
        run(4,[e for i,e in enumerate(edges) if host & (1<<i)],totals,3)
    print('All mixed hosts on four vertices:', sorted(totals.items()))
    for title,family in [('3x3 grid',list(grid())),
                         ('Two cliques', [e for e in range(512)
                          if e.bit_count()==2 and (e < 16 or not e & 15)]),
                         ('Mixed layers',list(grid())+[3,7,15,240,480])]:
        stats = Counter()
        run(9, sorted(set(family)),stats,3)
        print(title,sorted(stats.items()))
        totals.update(stats)
    print('Total',sorted(totals.items()))
