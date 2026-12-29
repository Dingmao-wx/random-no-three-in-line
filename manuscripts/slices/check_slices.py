"""Exact finite checks for slices.tex. Run with Python 3.10+."""
from fractions import Fraction as F
from math import comb, factorial
from itertools import combinations
from collections import Counter


def subsets(vertices, k):
    return tuple(frozenset(c) for c in combinations(sorted(vertices), k))


def powerset(vertices):
    return sum((subsets(vertices, k) for k in range(len(vertices)+1)), ())


def queries(edges, q):
    # Branch on the first surviving witness in a deterministic order.
    if not edges or not q:
        return frozenset()
    e = edges[0]
    return e.union(*(queries([a for a in edges if x not in a], q-1) for x in e))


def test_tree():
    # Include all possible witnesses, even empty and redundant edges.
    v = frozenset(range(4))
    ws = [a for a in powerset(v) if len(a) <= 2]
    families = count = 0
    for mask in range(1 << len(ws)):
        w = [a for i,a in enumerate(ws) if (mask >> i) & 1]
        hits = {d: all(e & d for e in w) for d in powerset(v)}
        for q in range(1,5):
            u = queries(w, q)
            assert len(u) <= sum(2**j for j in range(1,q+1))
            for d in hits:
                if hits[d] and len(d) <= q:
                    for y in d:
                        if not hits[d-{y}]:
                            assert y in u
                            count += 1
        families += 1
    print(f"Hitting families {families}, indispensable deletions {count}")


def test_pool():
    v = frozenset(range(7))
    edges = [frozenset(e) for e in [(0,1,3),(0,2,4),(1,2),(4,5,6),(1,5,6),(0,3,6)]]
    labels = [(frozenset([x]), [e-{x} for e in edges if x in e]) for x in v]
    labels += [(frozenset([0,2]), [frozenset([4,5]),frozenset([3])]),
               (frozenset([3,6]), [frozenset([0,2]),frozenset([1,2])])]
    ds = powerset(v)
    states = {d: frozenset(i for i,(a,w) in enumerate(labels)
                           if not a & d and all(e & d for e in w)) for d in ds}
    pools = cubes = cancelled = 0
    for q in range(1,5):
        trees = [a | queries(w,q) for a,w in labels]
        for a in range(q,6):
            for size in range(a+2,8):
                rho = F(comb(size-q-2,a-q),comb(size,a))
                for r in subsets(v,size):
                    pools += 1
                    attainable = frozenset().union(*(states[d] for d in ds if d <= r and len(d)<=q))
                    u = frozenset().union(*(trees[i] for i in attainable))
                    moment = F(sum(len(states[d])**q for d in subsets(r,a)),comb(size,a))
                    assert moment >= (rho*len(attainable))**q
                    for group in subsets(r,q):
                        cubes += 1
                        signed = Counter()
                        relevant = set()
                        for d in powerset(group):
                            signed[states[d]] += (-1)**len(d)
                            relevant.update(y for y in d if states[d] != states[d-{y}])
                        assert relevant <= u
                        if len(relevant)<q:
                            assert not any(signed.values())
                            cancelled += 1
    print(f"Pools {pools}, cubes {cubes}, forced cancellations {cancelled}")


def choose(n, k):
    return comb(n,k) if 0 <= k <= n else 0


def coefficient(n, m, k, j):
    p = F(m,n)
    return sum(choose(k,a)*choose(n-k,j-a)*(1-p)**a*(-p)**(j-a)
               for a in range(j+1))


def test_projection():
    # Scalar basis P_k = 1{k=i}. Differentiate the binomial monomial
    # independently by expanding in t rather than using a likelihood ratio.
    count = reproductions = 0
    for n in range(2,12):
        for m in range(1,n):
            p = F(m,n)
            h = [[coefficient(n,m,i,j) for j in range(n+1)] for i in range(n+1)]
            assert h[m][1] == 0 and h[m][2] == -m*(1-p)/2
            weights = [F(0)]*(n+1)
            for j in range(n+1):
                for i in range(n+1):
                    deriv = F(comb(n,i),n**n)*sum(
                        (-1)**a*comb(n-i,a)*n**(n-i-a)*comb(i+a,j)*factorial(j)*m**(i+a-j)
                        for a in range(max(0,j-i),n-i+1))
                    c = deriv*F(n**j*factorial(n-j),factorial(n))
                    prob = comb(n,i)*p**i*(1-p)**(n-i)
                    assert c*comb(n,j)*(p*(1-p))**j == h[i][j]*prob
                    weights[i] += h[m][j]*c
                    count += 1
                for power in range(j+1):
                    assert sum(w*i**power for i,w in enumerate(weights)) == m**power
                    reproductions += 1
            assert weights == [int(i==m) for i in range(n+1)]
    print(f"Projection coefficients {count}, polynomial reproductions {reproductions}")


def test_example():
    level = [((3+y-3)**2-5, F(comb(3,y),8)) for y in range(4)]
    mean = sum(s*w for s,w in level)
    assert mean == -2
    assert sum(abs(s-mean)*w for s,w in level)/2 == F(9,8)
    gap = (sum(abs(s)*w for s,w in level)-abs(mean))/2 * F(8,6)
    assert gap == F(4,6)
    # Exact coupling after inflating the graph edges and before the connector.
    graph = [(0,1),(1,2),(2,3),(3,0)]
    steiner = [(4,5,6)]
    extra = frozenset(range(7,12))
    expanded = steiner + list(combinations(extra,3)) + [(x,y,z) for x,y in graph for z in extra]

    def isolates(s, edges):
        return s.difference(*(e for e in edges if s.issuperset(e)))

    coupled = 0
    for s in powerset(range(12)):
        if len(s & extra)>=3:
            assert isolates(s,expanded) == isolates(s-extra,graph+steiner)
            coupled += 1
    print(f"J=3 conditional coefficient 9/8, gap at least {gap} times exp(-2), coupled subsets {coupled}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    test_tree()
    test_pool()
    test_projection()
    test_example()
