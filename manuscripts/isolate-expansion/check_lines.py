"""Exact checks for the long-line expansion. Python 3.10+, standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def bin_le_one(k,p):
    return (1-p)**k * (1+k*p/(1-p))


def subsets(items):
    items = sorted(items)
    for k in range(len(items)+1):
        for t in combinations(items,k):
            yield frozenset(t)


def geometry(n):
    points = set(product(range(n),repeat=2))
    lines = {}
    for x,y in combinations(sorted(points),2):
        i,j=x
        a,b=y
        line = frozenset((u,v) for u,v in points if (u-i)*(b-j)==(v-j)*(a-i))
        lines[x,y] = lines[y,x] = line
    return points, lines, {l for l in lines.values() if len(l)>2}


def patterns(n):
    points,lines,blocks = geometry(n)
    N = n*n
    p = F(2,5)
    atoms = [p**i*(1-p)**(N-i) for i in range(N+1)]
    joint,price = Counter(),Counter()
    # First method: sample every subset. Record consecutive sample slices.
    for sample in subsets(points):
        occupied = [l & sample for l in blocks]
        isolated = sample.difference(*(b for b in occupied if len(b)>=3))
        for a in subsets(isolated):
            if 1<=len(a)<=3:
                joint[a,len(sample)] += 1
        for k in (1,2,3):
            for anchors in combinations(sample,k):
                if all(len(lines[x,y]&sample)==2 for x,y in combinations(anchors,2)):
                    price[frozenset(anchors),len(sample)] += 1
    pi = {x:p*prod(bin_le_one(len(l)-1,p) for l in blocks if x in l) for x in points}
    checks = pairs = shortened = 0
    for k in (1,2,3):
        for sites in combinations(sorted(points),k):
            s = frozenset(sites)
            if any(len(l&s)>=3 for l in blocks):
                assert not any(joint[s,i] for i in range(N+1))
                continue
            w = set().union(*(lines[x,y]-s for x,y in combinations(s,2)))
            free = points-s-w
            retained = [l-s for l in blocks if len(l&s)==1]
            residual = [e-w for e in retained]
            shortened += int(residual != retained)
            # Second method: exact covering of the forbidden events on free sites.
            actual = F(0)
            by_size = Counter()
            for t in subsets(free):
                if all(len(e&t)<=1 for e in residual):
                    by_size[len(t)+k] += 1
            for m in range(k,N+1):
                assert price[s,m] == comb(len(free),m-k)
                assert joint[s,m] == by_size[m]
                actual += atoms[m]*joint[s,m]
                checks += 1
            lower = p**k*(1-p)**len(w)*prod(bin_le_one(len(e),p) for e in residual)
            upper = p**k*prod(bin_le_one(len(e),p) for e in retained)
            # The lower is the cleared product. The uncleared product before
            # merging equals the one-site products divided by the joining costs.
            assert actual >= lower > 0
            assert upper == prod(pi[x] for x in s)/prod(
                bin_le_one(len(lines[x,y])-1,p)**2 for x,y in combinations(s,2))
            if k==2:
                a = len(lines[sites])-2
                assert lower == prod(pi[x] for x in s)*(1-p)**(-a)/(1+p*a)**2
                pairs += 1
    print(f"{n}x{n}  {checks} slice counts and clearing prices, {pairs} pair factors, {shortened} patterns with shortened lines")


def merge():
    checks = 0
    for p in (F(1,11),F(1,3),F(2,3)):
        for law in product(range(4),repeat=6):
            total = sum(law)
            if not total:
                continue
            before = sum(w*(1-p)**z for z,w in enumerate(law))
            after = total-p*sum(law[1:])
            pairs = sum(w*comb(z,2) for z,w in enumerate(law))
            triples = sum(w*comb(z,3) for z,w in enumerate(law))
            assert before <= after
            assert p*(pairs-triples) - p*p*pairs <= after-before <= p*pairs
            checks += 1
    print(f"merge  {checks} flag laws and rates, including simultaneous triple hits")


def score():
    for p in (F(1,11), F(1,3), F(2,3)):
        for k in range(1,26):
            b = bin_le_one(k,p)
            derivative = sum(F(comb(k,i))*p**i*(1-p)**(k-i)*(i-p*(k-i)/(1-p))
                             for i in (0,1))
            r = p*(k-1)/(1+p*(k-1))
            assert derivative/b == -p*k*r/(1-p)
    print("score  75 logarithmic derivatives by direct binomial differentiation")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for n in (3,4):
        patterns(n)
    merge()
    score()
