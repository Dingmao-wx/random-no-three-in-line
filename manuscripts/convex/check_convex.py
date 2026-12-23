"""Finite checks for Boundary layers for isolated points in convex lattice domains.
Python 3.10+, standard library. Run python -B check_convex.py.
Small exact checks of identities, not tests of asymptotic independence.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product, permutations
from math import gcd, comb, prod, factorial, pi, sqrt, atan


def check(ok, *where):
    if not ok:
        raise AssertionError(where)


def collinear(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) == (b[1]-a[1])*(c[0]-a[0])


def direction(a, b):
    i, j = b[0]-a[0], b[1]-a[1]
    d = gcd(i, j)
    e = 1 if (i, j) > (0, 0) else -1
    return (e*i//d, e*j//d), e, d


def families(n):
    box = list(product(range(-n, n+1), repeat=2))
    yield [(i,j) for i,j in box if 0 <= i and 0 <= j and i+j <= n]
    yield [(i,j) for i,j in box if i*i+j*j <= n*n]
    yield [(i,j) for i,j in box if abs(2*i+j) <= n and abs(i-j) <= n]
    yield [(i,j) for i,j in box if i >= 0 and j >= 0]


def lines():
    sites = exact = 0
    for n in range(1, 6):
        for G in families(n):
            for a in G:
                sites += 1
                others = [b for b in G if a != b]
                rays = defaultdict(Counter)
                for b in others:
                    v, e, _ = direction(a, b)
                    rays[v][e] += 1
                pairs = [(b,c) for b,c in combinations(others,2)
                         if collinear(a,b,c)]
                opp = sum(sum((b[i]-a[i])*(c[i]-a[i])
                              for i in range(2)) < 0 for b,c in pairs)
                same = sum(comb(t,2) for line in rays.values() for t in line.values())
                via_phi = sum(sum(gcd(i,d)==1 for i in range(1,d+1)) *
                              sum(all((b[i]-a[i]) % d == 0 for i in range(2))
                                  for b in others) for d in range(2,2*n+1))
                check(opp == sum(t[1]*t[-1] for t in rays.values()), 'B', n,a)
                check(same == via_phi == len(pairs)-opp, 'S', n,a)
                if len(G)>13:
                    continue
                for p in [Q(1,5), Q(2,3)]:
                    formula = prod((1-p)**(m-1)*(1+(m-1)*p)
                                   for m in map(lambda t:sum(t.values()),rays.values()))
                    counts = Counter()
                    for bits in product((0,1), repeat=len(others)):
                        S = set(b for b,f in zip(others,bits) if f)
                        if not any(b in S and c in S for b,c in pairs):
                            counts[len(S)] += 1
                    truth = sum(t*p**k*(1-p)**(len(others)-k)
                                for k,t in counts.items())
                    check(formula == truth, 'product', a, p)
                    exact += 1
    print('sites, exact one-site probabilities:', sites, exact)


def temporal():
    # 3 by 2 grid plus a seventh site, giving several intersecting triples.
    G = list(product(range(3), range(2))) + [(0,2)]
    triples = [t for t in combinations(range(len(G)),3)
               if collinear(*(G[i] for i in t))]
    def isolates(S):
        return S-set().union(*(set(t) for t in triples if set(t)<=S))
    mixed = Counter()
    laws = [Counter(),Counter()]
    for labels in product(range(3), repeat=len(G)):
        S,T = [{i for i,l in enumerate(labels) if l<=h} for h in (0,1)]
        X,Y = isolates(S), isolates(T)
        key = tuple((a,int(a in Y)) for a in sorted(X))
        laws[0][key] += 1
        if (len(S),len(T)) == (3,5):
            laws[1][key] += 1
        for a,b in permutations(X,2):
            if b in Y:
                mixed[a,b] += 1
    for a,b in permutations(range(len(G)),2):
        # Direct conditioned count using forces on joining lines and other blocks.
        rest = [i for i in range(len(G)) if i not in (a,b)]
        clear = {i for i in rest if collinear(G[i],G[a],G[b])}
        blocks = {}
        for x in (a,b):
            blocks[x] = defaultdict(list)
            for i in set(rest)-clear:
                blocks[x][direction(G[x],G[i])[0]].append(i)
        count = 0
        for word in product(range(3),repeat=len(rest)):
            l = dict(zip(rest,word))
            if all(l[i]==2 for i in clear) and all(
                    sum(l[i]<=h for i in line)<=1
                    for h,x in enumerate((a,b)) for line in blocks[x].values()):
                count += 1
        check(count==mixed[a,b], 'mixed cutoffs', a,b)
    direct = Counter()
    for order in permutations(range(len(G))):
        X,Y = [isolates(set(order[:j])) for j in (3,5)]
        direct[tuple((a,int(a in Y)) for a in sorted(X))] += 1
    check(direct==Counter({k:v*factorial(3)*factorial(2)**2
                           for k,v in laws[1].items()}), 'uniform order')
    checks = 0
    for law in laws:
        # Ordered factorial moment inversion, including every truncation error.
        max_size = max(map(len,law))
        arr = Counter()
        for config, weight in law.items():
            for k in range(len(config)+1):
                for ordered in permutations(config,k):
                    arr[ordered] += weight
        for k in range(max_size+1):
            terms = [Counter() for j in range(max_size-k+2)]
            for tup,w in arr.items():
                if len(tup)>=k:
                    terms[len(tup)-k][tup[:k]] += w
            for ordered in terms[0]:
                true = law[tuple(sorted(ordered))]
                approx = Q(0)
                for j in range(len(terms)-1):
                    approx += Q((-1)**j*terms[j][ordered],factorial(j))
                    check(0 <= (approx-true)*(-1)**j <=
                          Q(terms[j+1][ordered],factorial(j+1)), 'inversion',ordered,j)
                    checks += 1
    print('label states, permutations, mixed targets, inversion bounds:',
          3**len(G), factorial(len(G)), len(G)*(len(G)-1), checks)


def geometry():
    # Check the reverse-extension integral for two rational radii.
    checks = 0
    for i,j in product(range(1,21), repeat=2):
        a,b = sorted((Q(i,7),Q(j,11)))
        def piece(x,y):
            m = min(x,y)
            return m*m/2+(x-m)*m
        check(piece(a,b)+piece(b,a)==a*b, 'T', a,b)
        checks += 1
    # Test the intersection with the side in a triangle under rational shear.
    trials = 0
    for h,k,l,j in product(range(1,6),range(1,10),range(11),range(1,10)):
        z,zp,s,d = Q(k,10),Q(l,10),Q(j*h,10),Q(h,100)
        eta = min(z,1-z)
        if s < 2*d/eta:
            continue
        x = (1-d/h)*z+d/h*3
        y = (1-s/h)*zp+s/h*3
        hit = x+d/(s-d)*(x-y)
        check(0<=hit<=1 and hit==z+d*(1-s/h)/(s-d)*(z-zp),'edge')
        trials += 1
    # Disk section integral, desingularized by s=2t^2.
    m = 100000
    disk = sum(8*sqrt(1-((i+0.5)/m)**2) for i in range(m))/m
    check(abs(disk-2*pi)<1e-6, 'disk integral',disk)
    # alpha=2, normalized sum: 1/h sum 1/(1+(j/h)^2).
    for h in (5,50,500):
        stop = 100*h
        v = sum(h/(h*h+j*j) for j in range(1,stop+1))
        check(v+pi/2-atan((stop+1)/h) <= pi/2 <=
              v+pi/2-atan(stop/h)+1/h, 'tail integral',h)
    print('radii, triangle intersections, disk integral, power sums:',
          checks, trials, round(disk,9),3)


if __name__=='__main__':
    lines()
    temporal()
    geometry()
