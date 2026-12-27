"""Deterministic checks of finite identities. Run without -O."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from pair_score import Host, phi

if not __debug__:
    raise RuntimeError("enable assertions")


def live(G, S):
    return S.difference(*(e for e in G.edges if e <= S))


def auxiliary(G, x, y, b, counts):
    """Exhaust the auxiliary independent indicators, one per distinct edge."""
    assert sum(counts.values()) + b == len(G.B[x] & G.B[y])
    assert all(len(e) == 2 and e.isdisjoint({x, y}) for e in counts)
    deg = Counter(u for e, n in counts.items() for u in e for _ in range(n))
    assert max(deg.values(), default=0) <= 2
    for m in (2, G.N // 2, G.N - 1):
        par = G.parameters(m)
        t, k = par["p"]**2, par["kappa"]
        mean = G.A[x, y] + b * (1-t)/k
        m1 = m2 = m3 = 0
        for bits in product((0, 1), repeat=len(counts)):
            mass = t**sum(bits) * (1-t)**(len(bits)-sum(bits))
            z = b + sum(i*n for i, n in zip(bits, counts.values()))
            v = z/k - mean
            m1 += mass*v
            m2 += mass*v**2
            m3 += mass*v**3
        assert m1 == 0
        assert m2 == sum(n*n for n in counts.values())*t*(1-t)/k**2
        assert m3 == sum(n**3 for n in counts.values())*t*(1-t)*(1-2*t)/k**3


def examine(name, G):
    graphs = {}
    if G.q == 2:
        for x, y in G.A:
            graphs[x, y] = G.witnesses(x, y)
            auxiliary(G, x, y, *graphs[x, y])
    doubled = sum(n == 2 for _, c in graphs.values() for n in c.values())
    if name == "Fano":
        assert doubled == 42
    if name in ("Fano", "Affine"):
        assert G.beta == phi(1 - F(1, (G.N - 1)**2))
    if name == "Latin":
        assert G.beta == (phi(F(3, 2)) + 3*phi(F(3, 4))) / 4
    prefixes = pairs = choices = 0
    for m in range(1, G.N):
        par = G.parameters(m)
        assert par["s"] == par["mu"]**2 * par["h"] * par["zeta"]
        for pref in combinations(range(G.N), m):
            S = frozenset(pref)
            prefixes += 1
            I = live(G, S)
            K = G.killers(S)
            assert I == K.keys()
            deaths = {z: I - live(G, S | {z}) for z in G.V - S}
            choices += len(deaths)
            for x in I:
                assert K[x] == {z for z, D in deaths.items() if x in D}
            M = T = E = count = 0
            for (x, y), (c, u, g, f) in G.observed(S):
                pairs += 1
                count += 1
                assert c == sum({x, y} <= D for D in deaths.values())
                if graphs:
                    b, graph = graphs[x, y]
                    assert c == b + sum(n for e, n in graph.items() if e <= S)
                assert abs(g) <= 1 and g*(u-1) == f == g*g*(1+u)
                a = G.A[x, y]
                assert f <= 4*(phi(a) + (u-a)**2/(1+a))
                M += (u-1)**2/(1+a)
                T += (u-1)**2*(1+u)/(1+a)**2
                E += f
            assert 2*count == len(I)*(len(I)-1)
            assert M*M <= E*T
    assert prefixes == 2**G.N - 2
    print(f"{name:10s} N={G.N:2d} beta={str(G.beta):10s} prefixes={prefixes:4d} "
          f"next={choices:5d} live_pairs={pairs:5d} doubled={doubled if graphs else '-'}")
    return prefixes, choices, pairs


def main():
    fano = [(x-1, y-1, (x ^ y)-1) for x, y in combinations(range(1, 8), 2)
            if y < (x ^ y)]
    affine = [e for e in combinations(range(9), 3)
              if sum(x//3 for x in e) % 3 == sum(x % 3 for x in e) % 3 == 0]
    latin = [(x, y+3, (x+y) % 3 + 6) for x, y in product(range(3), repeat=2)]
    td4 = [e + ((e[0]+2*e[1]) % 3 + 9,) for e in latin]
    cases = [("Fano", Host(7, fano)), ("Affine", Host(9, affine)),
             ("Latin", Host(9, latin)), ("Matching", Host(9, [(0,1,2),(3,4,5),(6,7,8)])),
             ("TD4", Host(12, td4))]
    results = [examine(*row) for row in cases]
    print("Totals (prefixes, next arrivals, live pairs)", *map(sum, zip(*results)))
    bad = [[(0,1,2),(0,1,3)], [(0,1,2)], [(0,0,2)], [(0,1,2),(3,4,5,6)], []]
    for edges in bad:
        try:
            Host(7, edges)
        except ValueError:
            continue
        raise AssertionError(edges)
    print("All finite checks passed. Invalid hosts rejected:", len(bad))


if __name__ == "__main__":
    main()
