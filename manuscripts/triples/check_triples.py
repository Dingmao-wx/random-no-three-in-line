"""Local exact checks for the small-codegree triple-system manuscript.

Run with python -B check_triples.py (standard library only).
These identities are finite. There are no global stops, retirement,
test restrictions or limiting probability estimates in the scan here.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod, comb, isqrt
from collections import Counter

FANO = [(a-1, b-1, c-1) for a,b,c in combinations(range(1,8),3) if a^b^c == 0]


def scan(edges, n, colours=2):
    theta = F(colours**2, colours**2-1)
    mu = F(1, 16)
    link = [[] for _ in range(n)]
    for y,i,x in edges:
        link[i].append((y,x))
    assert len(set(edges))==len(edges) and all(0<=y<i<x<n for y,i,x in edges)
    counts = dict(assignments=0, terminal=0, simultaneous=0, multiple=0, extra_failures=0, first_update=0, trims=0, signed=0, nonzero=0)
    for labels in product(range(colours), repeat=n):
        counts['assignments'] += 1
        total = F(0)
        marginal = [F(0)]*n
        signed = [F(0)]*len(edges)
        compensator = [F(0)]*len(edges)

        def step(i, q, X, prob, energy, posted):
            nonlocal total
            if i == n:
                counts['terminal'] += 1
                total += prob
                complete = [e for e in edges if all(X[x] for x in e)]
                assert all(len({labels[x] for x in e})>1 for e in complete)
                assert energy == theta**len(complete)
                bad = [set(e)&set(f) for e,f in combinations(complete,2)
                       if len(set(e)&set(f))==2]
                deleted = {min(pair) for pair in bad}
                counts['trims'] += bool(deleted)
                rest = [e for e in complete if deleted.isdisjoint(e)]
                assert len({p for e in rest for p in combinations(e,2)})==3*len(rest)
                for x, flag in enumerate(X):
                    marginal[x] += prob*flag
                for j,(y,k,x) in enumerate(edges):
                    signed[j] += prob*X[y]*q[k]*q[x]
                return
            assert 0 <= q[i] < 1/theta
            success = {}
            if q[i]:
                for y,x in link[i]:
                    if X[y] and q[x]:
                        if x in success:
                            counts['multiple'] += 1
                            success[x] = 0
                        else:
                            success[x] = 0 if labels[y]==labels[i]==labels[x] else theta
            failure = {x:(1-q[i]*v)/(1-q[i]) for x,v in success.items()}
            for x,v in failure.items():
                witnesses = [y for y,z in link[i] if z==x and X[y]]
                mono = sum(labels[y]==labels[i]==labels[x] for y in witnesses)
                if v>1:
                    assert mono+comb(len(witnesses),2)>=1
                    assert v-1<=2*q[i]*(mono+comb(len(witnesses),2))
                    counts['extra_failures'] += mono==0
            counts['simultaneous'] += len(success)>1
            for x in success:
                assert q[i]*success[x]+(1-q[i])*failure[x] == 1
            # Direct conditional drift for each tracked triple. In the
            # signed product only the first site becomes an indicator.
            for j,(y,k,x) in enumerate(edges):
                if i==y:
                    changed = [a for a in (k,x) if a in success]
                    if changed:
                        counts['first_update'] += 1
                        compensator[j] += prob*q[y]*q[k]*q[x]*(prod(success[a] for a in changed)-1)
                    continue
                if len(success)<2:
                    continue
                tracked = [a for a in (y,k,x) if a in success]
                if len(tracked)<2:
                    continue
                old = (X[y] if y<i else q[y])*q[k]*q[x]
                factor = q[i]*prod(success[a] for a in tracked)
                factor += (1-q[i])*prod(failure[a] for a in tracked)
                compensator[j] += prob*old*(factor-1)
            for choose, chance, factors in [(0,1-q[i],failure),(1,q[i],success)]:
                if chance == 0:
                    continue
                after = q[:]
                for x,v in factors.items():
                    after[x] *= v
                # Compare posted success multipliers with the count at
                # the last vertex. No counting of edges is used to post.
                credits = posted[:]
                if choose:
                    for x,v in success.items():
                        credits[x] *= v
                    assert credits[i] == theta**sum(x==i and X[y] and X[k] for y,k,x in edges)
                step(i+1, after, X+[choose], prob*chance,
                     energy*(credits[i] if choose else 1), credits)
        step(0, [mu]*n, [], F(1), F(1), [F(1)]*n)
        assert total==1 and marginal==[mu]*n
        for value, drift in zip(signed,compensator):
            assert value == mu**3+drift
            counts['signed'] += 1
            counts['nonzero'] += drift!=0
    return counts


def weighted_pairs():
    # Check entrywise inclusion-exclusion, including equal labels.
    checked = 0
    for b in (2,3,4,5):
        theta = F(b*b,b*b-1)
        total = F(0)
        for a,c,d in product(product(range(b),repeat=2),repeat=3):
            row = a[0]==c[0]==d[0]
            col = a[1]==c[1]==d[1]
            cell = a==c==d
            weight = 0 if row or col else theta**2
            assert weight-1 == theta**2-1-theta**2*(row+col-cell)
            total += weight
            checked += 1
        assert total==b**6
        assert theta**2-1-2*theta**2/b**2 == -theta**2/b**4
    return checked


def prefixes():
    count = 0
    for order in permutations(range(7)):
        earlier = set()
        charge = 0
        for i,x in enumerate(order):
            # Expected number of eligible next partners multiplied by
            # the number of later positions is their actual count.
            for y in order[i+1:]:
                m = sum(x in e and y in e and len(set(e)&earlier)==1 for e in FANO)
                assert m<=1
                charge += m
            earlier.add(x)
        assert charge==len(FANO)
        count += 1
    return count


def rounding():
    # Integer version of T(v) <= rho * mean(v), tested on a grid.
    total = 0
    for edges in (FANO, FANO[:4], FANO[:2], FANO[::2]):
        rho = max(F(3*sum(set(e)<=set(S) for e in edges),len(S))
                  for k in range(1,8) for S in combinations(range(7),k))
        for v in product(range(4), repeat=7):
            lhs = 3*sum(prod(v[x] for x in e) for e in edges)
            assert lhs*rho.denominator<=rho.numerator*sum(v)*9
            total += 1
    return total


def regular_hosts():
    tests = 0
    for n in (11,13,17,23,31):
        d0 = isqrt(3*n)
        base = {(x,n+(x+i)%n,2*n+(x+2*i)%n)
                for i in range(d0) for x in range(n)}
        assert len(base)==d0*n
        for m in range(3,n//2+1):
            local = {tuple(sorted(e)) for offset in (0,n,2*n) for a in range(n)
                     for e in combinations([offset+(a+j)%n for j in range(m)],3)}
            assert len(local)==3*n*comb(m-1,2)
            edges = base | local
            degree = Counter(x for e in edges for x in e)
            pairs = Counter(p for e in edges for p in combinations(e,2))
            assert len(degree)==3*n and set(degree.values())=={d0+3*comb(m-1,2)}
            assert max(pairs.values())<=2*m
            neighbours = [set() for _ in range(3*n)]
            for x,y in pairs:
                neighbours[x].add(y)
                neighbours[y].add(x)
            reached, todo = {0}, [0]
            while todo:
                for x in neighbours[todo.pop()] - reached:
                    reached.add(x)
                    todo.append(x)
            assert len(reached)==3*n
            tests += 1
    return tests


if __name__=='__main__':
    print('Pair label arrays:', weighted_pairs())
    print('Exposure orders:', prefixes())
    print('Fractional density checks:', rounding())
    print('Fano scan:', scan(FANO,7))
    print('Loose triangle scan:', scan([(0,1,2),(0,3,4),(2,4,5)],6,3))
    shared = scan([(0,1,3),(1,2,3),(0,2,3),(0,3,4),(1,3,4),(1,2,4)],5)
    assert min(shared[key] for key in ('multiple','extra_failures','first_update','trims'))>0
    print('Shared pair scan:', shared)
    print('Connected regular hosts:', regular_hosts())
