"""Exact and finite checks for conditioning.tex. Python >= 3.10, standard library."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import comb, gcd
from random import Random
from sample_grid import classify, sample, sample_path


def check(ok, *context):
    if not ok:
        raise AssertionError(context)


def masks(s, k):
    for part in combinations([1 << i for i in range(s.bit_length()) if s >> i & 1], k):
        yield sum(part)


def tables(n, edges):
    core, avail = [], []
    V = (1 << n)-1
    for S in range(V+1):
        D = forbidden = 0
        for e in edges:
            missing = e & ~S
            if not missing:
                D |= e
            elif missing.bit_count()==1:
                forbidden |= missing
        core.append(D)
        avail.append(V & ~(S | forbidden))
    return core, avail


def balance():
    # Identity (5) multiplied by (j+1)*binom(N,j+1). Check every atom.
    atoms = configurations = 0
    for family in range(1<<15):
        edges = [i+1 for i in range(15) if family >> i & 1]
        D, U = tables(4,edges)
        left, right = Counter(), Counter()
        for S in range(16):
            configurations += 1
            k = (S ^ D[S]).bit_count()
            if k:
                left[D[S],k-1] += k
            right[D[S],k] += U[S].bit_count()
        check(left==right,'balance',family)
        atoms += len(left)
    print('All four-site systems, configurations, nonzero joint recursion entries:',
          1<<15,configurations,atoms)


def grid_edges(n):
    edges = []
    for i,j,k in combinations(range(n*n),3):
        (x,y),(a,b),(u,v) = [divmod(t,n) for t in (i,j,k)]
        if (x-a)*(y-v)==(x-u)*(y-b):
            edges.append((1<<i)|(1<<j)|(1<<k))
    return edges


def optima(S, edges):
    for k in range(S.bit_count(),-1,-1):
        family = {T for T in masks(S,k) if not any(T & e == e for e in edges)}
        if family:
            return k,family


def check_density(n,edges):
    V = (1<<n)-1
    D,U = tables(n,edges)
    seen = Counter()
    for S in range(V+1):
        X = S ^ D[S]
        check(X & U[D[S]] == X, 'available')
        seen[D[S],X.bit_count()] += 1
        a, fam = optima(S,edges)
        b, old = optima(D[S],edges)
        check(a == b+X.bit_count() and fam == {T | X for T in old},'optimum')
    hits = bad = 0
    for core in range(V+1):
        if D[core]!=core:
            continue
        for k in range(n-core.bit_count()+1):
            # a_k in (9) by a second enumeration, including incompatible choices.
            compatible = sum(D[core|X]==core for X in masks(U[core],k))
            check(compatible==seen[core,k], 'core fibres',core,k)
            hits += 1
            bad += comb(U[core].bit_count(),k)-compatible
    return hits,bad


def small_sampler(n,m,k,edges):
    # Enumerate the entire two-rule kernel, retaining complete output identities.
    V = (1<<n)-1
    D,U = tables(n,edges)
    base = Counter()
    for S in masks(V,m-k):
        missing = (S ^ D[S]).bit_count()
        complement = V ^ D[S]
        for Y in masks(complement,missing):
            base[Y|D[S]] += Q(1,comb(n,m-k)*comb(complement.bit_count(),missing))
    check(sum(base.values())==1, 'fill kernel')
    output = Counter()
    for T,prob in base.items():
        if T!=D[T] or U[T].bit_count()<k:
            output[None] += prob
            continue
        for X in masks(U[T],k):
            key = (T|X,X) if D[T|X]==T else None
            output[key] += prob/comb(U[T].bit_count(),k)
    check(sum(output.values())==1,'insert kernel')
    target = {(S,S^D[S]) for S in masks(V,m) if (S^D[S]).bit_count()==k}
    check(target and set(output)-{None} <= target, 'support')
    tv = 1-sum(min(Q(1,len(target)),output[pair]) for pair in target)
    check(output[None] <= tv <= 1, 'total variation')
    return len(target),output[None],tv


def common_paths(n,m,b,edges):
    # Sum over old sets, suffix orders and ordered lists of new sites.
    # Only the suffix of the old ordering matters.
    D,U = tables(n,edges)
    V = (1<<n)-1
    bases = [S for S in masks(V,m) if S==D[S] and U[S].bit_count()>=b]
    check(bases,'path support')
    least = min(U[T].bit_count() for T in bases)
    bm = sum(T==D[T] for T in masks(V,m))
    mass = [Counter() for _ in range(b+1)]
    count = 0
    sizes = {}
    for T in bases:
        for tail in permutations(list(masks(T,1)),b):
            for X in permutations(list(masks(U[T],1)),b):
                if D[T|sum(X)]!=T or any(D[T^sum(tail[:k])]!=T^sum(tail[:k])
                                         for k in range(b+1)):
                    continue
                count += 1
                weight = Q(1,bm)
                for i in range(b):
                    weight /= (m-i)*(U[T].bit_count()-i)
                previous = None
                for k in range(b+1):
                    S = (T ^ sum(tail[:k])) | sum(X[:k])
                    check(S.bit_count()==m and S^D[S]==sum(X[:k]),'nested')
                    if S not in sizes:
                        sizes[S] = optima(S,edges)[0]
                    M = sizes[S]
                    if previous is not None:
                        check(M-previous in (0,1),'one step')
                    previous = M
                    mass[k][S] += weight
    check(count>0,'positive common path')
    for k,row in enumerate(mass):
        check(sum(row.values())==sum(mass[0].values()),'mass across k')
        limit = Q(comb(n,m),bm*comb(n,m-k)*comb(least,k))
        check(max(row.values()) <= limit,'simultaneous domination')
    return count,sum(mass[0].values())


def changes(n,edges):
    # Product weights with denominator 3 or 2. A_x ignores membership at x.
    V = (1<<n)-1
    D,U = tables(n,edges)
    A = [U[S] | (S^D[S]) for S in range(V+1)]
    tests = 0
    for i,j in [(1,3),(1,2),(2,3)]:
        weights = [i**S.bit_count() * (j-i)**(n-S.bit_count()) for S in range(V+1)]
        for h in (2,3,4):
            u_power = Q(max(sum(weights[S] for S in range(V+1) if A[S]&T==T)
                            for T in masks(V,h)),j**n)
            for y in masks(V,1):
                lsum = rsum = 0
                for S in range(V+1):
                    if S&y:
                        continue
                    partners = 0
                    for e in edges:
                        if e&y:
                            for z in masks(e&S,1):
                                partners |= e^y^z
                    loss = (A[S]&partners).bit_count()
                    change = U[S].bit_count()-U[S|y].bit_count()
                    check(0<=change<=1+loss,'single change',S,y)
                    lsum += weights[S]*comb(loss,h)
                    rsum += weights[S]*comb(partners.bit_count(),h)
                check(lsum*(j-i)<=u_power*rsum*j,'joint loss',i,j,h,y)
                tests += 1
    return tests


def transverse():
    # Direct degrees versus the two-height intersection bound, including
    # collinear centres. Each retained directed ray spans a clique.
    count = 0
    for n in range(3,10):
        points = [divmod(k,n) for k in range(n*n)]
        for centres in [(points[0],points[-1]),tuple(points[0:n]),
                        tuple(points[::n+1]),tuple(points[::max(1,n-1)])]:
            H = 1
            while H*H<len(centres):
                H += 1
            graphs = []
            for a,b in centres:
                rays = {}
                for i,j in points:
                    if (i,j)==(a,b):
                        continue
                    g = gcd(i-a,j-b)
                    v = ((i-a)//g,(j-b)//g)
                    if max(map(abs,v))<H:
                        continue
                    if any((x,y)!=(a,b) and (x-a)*v[1]==(y-b)*v[0]
                           for x,y in centres):
                        continue
                    rays.setdefault(v,[]).append((i,j))
                graphs.append({z:(v,len(line)-1) for v,line in rays.items() for z in line})
            for X,Y in combinations(graphs,2):
                used = set()
                for z in X.keys()&Y.keys():
                    v,d = X[z]
                    w,e = Y[z]
                    check(v[0]*w[1]!=v[1]*w[0] and (v,w) not in used,'intersection')
                    used.add((v,w))
                    check(d*e*max(map(abs,v))*max(map(abs,w))<=n*n,'degree product')
                count += 1
    return count


def geometry():
    cases = 0
    for n in range(2,11):
        for x in range(n*n):
            a,b = divmod(x,n)
            rays = Counter()
            for z in range(n*n):
                if z==x:
                    continue
                i,j = divmod(z,n)
                g = gcd(i-a,j-b)
                rays[(i-a)//g,(j-b)//g] += 1
            for h in range(1,n+1):
                truncated = direct = 0
                for v,l in rays.items():
                    if max(map(abs,v))<h:
                        continue
                    direct += comb(l,2)
                    for j in range(1,l+1):
                        truncated += sum(sum(gcd(d,z)==1 for z in range(1,d+1))
                                         for d in range(1,n//h+1) if not j%d)-1
                check(direct==truncated,'truncated rays')
                cases += 1
    print('Exact ray cutoffs:',cases)
    for N in [5,7,11,13,17,19,23,29,31]:
        AP = {frozenset((x,(x+d)%N,(x+2*d)%N)) for x in range(N) for d in range(1,N)}
        links = [{e-{i} for e in AP if i in e} for i in range(N)]
        check(all(len(J)==3*(N-1)//2 for J in links),'degree')
        for i,j in combinations(range(N),2):
            check(len(links[i] & links[j])<=6 and sum({i,j}<=e for e in AP)==3,'pairs')
    print('Progression systems:',9)


def classifier():
    edges = grid_edges(3)
    D,U = tables(9,edges)
    for S in range(512):
        X,free = classify(3,{divmod(i,3) for i in range(9) if S>>i&1})
        mask = lambda A:sum(1<<(3*x+y) for x,y in A)
        check(mask(X)==S^D[S] and mask(free)==U[S],'grid implementation')
    rng = Random(819)
    successes = 0
    for i in range(100):
        result = sample(9,11,i%4,rng)
        if result is None:
            continue
        S,X = result
        isolated = S.copy()
        for (a,b),(x,y),(u,v) in combinations(S,3):
            if (a-x)*(b-v)==(a-u)*(b-y):
                isolated.difference_update([(a,b),(x,y),(u,v)])
        check(X==isolated and len(S)==11 and len(X)==i%4,'sampler')
        successes += 1
    check(0<successes<100,'both outcomes')
    print('Grid classification states, successful smoke trials out of 100:',512,successes)


def paths():
    rng = Random(410)
    count = 0
    for _ in range(100):
        path = sample_path(16,19,2,rng)
        if path is None:
            continue
        count += 1
        check(len(path)==3,'levels')
        for k,(S,X) in enumerate(path):
            isolated = S.copy()
            for (a,b),(x,y),(u,v) in combinations(S,3):
                if (a-x)*(b-v)==(a-u)*(b-y):
                    isolated.difference_update([(a,b),(x,y),(u,v)])
            check(len(S)==19 and isolated==X and len(X)==k,'path identities')
            if k:
                T,Y = path[k-1]
                check(Y<X and (S-X)<(T-Y) and X.isdisjoint(path[0][0])
                      and len(S^T)==2,'prefix')
    check(0<count<100,'path outcomes')
    print('Valid paths out of 100:',count)


if __name__=='__main__':
    balance()
    edges = grid_edges(3)
    print('Core/count fibres, incompatible choices:',check_density(9,edges))
    D,U = tables(9,edges)
    check(not any((S^D[S]).bit_count()==2 for S in masks(511,6)), 'empty fibre')
    fano = [sum(1<<((t+i)%7) for i in (0,1,3)) for t in range(7)]
    ap = list({sum(1<<((t+i*d)%7) for i in range(3)) for t in range(7) for d in range(1,7)})
    print('Loss inequalities, transverse graph pairs:',changes(9,edges)+changes(7,fano)+changes(7,ap),transverse())
    for m,k in [(6,0),(6,1),(5,2),(7,1),(7,2)]:
        size,fail,tv=small_sampler(9,m,k,edges)
        if (m,k)==(6,0):
            check((size,fail,tv)==(22,Q(3893,8820),Q(3893,8820)), 'exact law')
        print('Grid m,k, support, failure, TV:',m,k,size,fail,tv)
    print('Common paths and unscaled mass:',common_paths(16,7,2,grid_edges(4)))
    geometry()
    classifier()
    paths()
