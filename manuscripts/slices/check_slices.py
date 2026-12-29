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


def test_thinning():
    # Check the one-sided inequality for actual isolate counts and several
    # choices of the mixing distribution, including an endpoint atom.
    v = frozenset(range(7))
    edges = [frozenset(e) for e in [(0,1,3),(0,2,4),(1,2),(4,5,6),(1,5,6),(0,3,6)]]
    def j(s):
        return len(s.difference(*(e for e in edges if e <= s)))
    layers = [subsets(v,k) for k in range(8)]
    mixtures = [[F(1,8)]*8, [F(i,28) for i in range(8)], [F(int(i==7)) for i in range(8)]]
    for p in (F(1,3),F(1,2),F(3,4)):
        mixtures.append([comb(7,k)*p**k*(1-p)**(7-k) for k in range(8)])
    checks = 0
    for q in range(1,7):
        a = [F(sum(j(s)**q for s in level), len(level)) for level in layers]
        for m in range(1,8):
            for i in range(m+1):
                assert F(i,m)**q*a[m] <= a[i]
            for law in mixtures:
                assert sum(law)==1
                factor = sum(law[i]*F(i,m) for i in range(m+1))
                assert factor**q*a[m] <= sum(x*y for x,y in zip(a,law))
                checks += 1
    print(f"One-sided mixture bounds {checks}")


def test_scores():
    # Compare the recurrence to the exponential generating function
    # exp(-j*z + x*(1-exp(-z))) by truncated formal series.
    Q = 8
    checks = 0
    for j in range(10):
        for x in [F(1,5), F(1), F(7,3), F(4), F(11,2)]:
            log_ratio = [F(0)] + [x*(-1)**(i+1)/factorial(i) - (j if i==1 else 0)
                                   for i in range(1,Q+1)]
            term = [F(1)] + [F(0)]*Q
            series = term.copy()
            for i in range(1,Q+1):
                term = [sum(term[k]*log_ratio[t-k] for k in range(t+1))/i
                        for t in range(Q+1)]
                series = [a+b for a,b in zip(series,term)]
            coeff = [1]
            for q in range(1,Q+1):
                coeff = [a-(j+i)*b for i,(a,b) in
                         enumerate(zip([0]+coeff,coeff+[0]))]
                assert sum(c*x**i for i,c in enumerate(coeff)) == factorial(q)*series[q]
                checks += 1
    # A strict decrease of the signed norm requires cancellation in at
    # least one atom. Thinning to zero captures both signs for every
    # nonzero, finitely supported signed vector of mass zero.
    vecs = 0
    for a in range(-3,4):
        for b in range(-3,4):
            if a==b==0:
                continue
            vec = [a,b,-a-b]
            for p in (F(1,5), F(2,3), F(9,10)):
                out = [sum(vec[k]*comb(k,i)*p**i*(1-p)**(k-i)
                           for k in range(i,3)) for i in range(3)]
                assert sum(out)==0 and sum(map(abs,out)) < sum(map(abs,vec))
                vecs += 1
    print(f"Poisson score coefficients {checks}, strict contractions {vecs}")


def test_step():
    # The telescoping identity for every admissible origin, with signed
    # vector entries obtained from the paired-label terminal example.
    n = 12
    v = frozenset(range(n))
    pairs = [frozenset((i,i+1)) for i in range(0,n,2)]
    law = []
    for k in range(n+1):
        counts = Counter(sum(a<=s for a in pairs) for s in subsets(v,k))
        law.append([F(counts[i],comb(n,k)) for i in range(n//2+1)])
    def diff(k,q,w,i):
        return sum((-1)**(q-z)*comb(q,z)*law[k+w*z][i] for z in range(q+1))
    assert sum(abs(diff(n-1,1,1,i)) for i in range(n//2+1)) == 2
    checked = 0
    for q in range(1,6):
        for w in range(1,n//q+1):
            shifts = Counter({0:1})
            for _ in range(q):
                step = Counter()
                for u,c in shifts.items():
                    for v0 in range(w):
                        step[u+v0] += c
                shifts = step
            for k in range(n-q*w+1):
                for i in range(n//2+1):
                    assert diff(k,q,w,i)==sum(c*diff(k+u,q,1,i) for u,c in shifts.items())
                    checked += 1
    print(f"Coarse differences {checked}, last paired-label norm 2")


def test_peak():
    """Exact finite tests of the chord, overlap and root arguments."""
    from itertools import product
    chords = merges = roots = 0
    for z in range(1, 6):
        for a in product((-1, 0, 1), repeat=z+2):
            b = max(abs(a[i+2]-2*a[i+1]+a[i]) for i in range(z))
            assert z*(abs(a[1])-abs(a[0])) <= abs(a[z])-abs(a[0])+comb(z, 2)*b
            chords += 1
    for a in product((-1, 0, 1), repeat=5):
        for p in (F(1, 4), F(1, 2), F(3, 4)):
            out = [sum(a[i]*comb(i, y)*p**y*(1-p)**(i-y)
                       for i in range(y, len(a))) for y in range(len(a))]
            loss = sum(map(abs, a)) - sum(map(abs, out))
            for j in range(len(a)-1):
                if a[j]*a[j+1] < 0:
                    assert loss >= 2*p**j*min(abs(a[j]), (j+1)*(1-p)*abs(a[j+1]))
                    merges += 1
    # At retention 1/2 write y=exp(-x/2^q). After removing x^j
    # the difference is a polynomial in y. Use integer signs on a
    # geometric mesh of rationals. Check separation via squaring.
    for q in range(1, 6):
        for j in range(9):
            data = [(2**(q-i), (-1)**i*comb(q, i)*2**((q-i)*j))
                    for i in range(q+1)]
            signs = []
            for k in range(0, 2305):
                d = 2**(12 + k//32)
                n = 4096 - 64*(k % 32)
                if k == 0:
                    n, d = 2**24 - 1, 2**24
                y = F(n, d)
                value = sum(c*n**m*d**(2**q-m) for m, c in data)
                if value:
                    signs.append((y, value > 0))
            changes = [(u, v) for (u, s), (v, t) in zip(signs, signs[1:]) if s != t]
            assert len(changes) == q - (j == 0), (q, j, changes)
            assert all(v*v > w for (_, v), (w, _) in zip(changes, changes[1:]))
            roots += len(changes)
    print(f"Chord inequalities {chords}, adjacent losses {merges}, separated roots {roots}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    test_tree()
    test_pool()
    test_projection()
    test_example()
    test_thinning()
    test_scores()
    test_step()
    test_peak()
