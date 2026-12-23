"""Finite rational checks for transfer.tex. Python 3.10+, no dependencies.
Finite identities use rationals. Spatial quadrature uses floats. Neither proves limits.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, prod


def check(ok, *args):
    if not ok:
        raise ArithmeticError(args)


def subsets(seq):
    seq = tuple(seq)
    for k in range(len(seq)+1):
        yield from map(frozenset, combinations(seq, k))


def props(edges, p, a):
    n = len(p)
    r = len(edges[0])
    lam = lambda h: prod((p[x] for x in h), start=F(1))
    d, c = Counter(), Counter()
    for e, k in zip(edges, a):
        for h in subsets(e):
            if h and h != e:
                d[h] += lam(e-h)
                c[h] += k*lam(e)
    gamma = sum(lam(h)*v*v for h, v in d.items())
    variance = sum(v*v/lam(h) for h, v in c.items())
    check(variance <= max(abs(k) for k in a)**2*gamma, 'mixed terms')
    # This three-atom law exactly matches Poisson factorial moments 0,1,2.
    probs = [[1-u+u*u/2, u-u*u, u*u/2] for u in p]
    overlap = square = F(0)
    good = bad = signs = 0
    masks = list(subsets(range(len(edges))))
    for counts in product(range(3), repeat=n):
        pr = prod(probs[i][u] for i, u in enumerate(counts))
        units = [{(i, j) for j in range(u)} for i, u in enumerate(counts)]
        copies = [frozenset(z) for e in edges for z in product(*(units[i] for i in e))]
        pairs = 2*sum(bool(x & y) for x, y in combinations(copies, 2))
        overlap += pr*pairs
        coeff = sum(v*prod(counts[x]/p[x]-1 for x in h) for h, v in c.items())
        square += pr*coeff*coeff
        active = [i for i,e in enumerate(edges) if all(counts[x] for x in e)]
        match = all(counts[x] == 1 for i in active for x in edges[i]) and all(
            not edges[i] & edges[j] for i,j in combinations(active, 2))
        check(match == (pairs == 0), 'matching criterion', counts)
        if not match:
            bad += 1
            continue
        # Compute the mass by reversing every possible insertion. On a
        # matching no insertion can be repeated. Common exponentials cancel.
        if not active:
            continue
        ref = prod(p[i]**v/factorial(v) for i,v in enumerate(counts))
        mass = F(0)
        posterior = {}
        pos = [abs(k) for k in a]
        norm = ref*prod(1+pos[i] for i in active)
        for ids in masks:
            if not ids.issubset(active):
                continue
            left = [u-sum(i in edges[j] for j in ids) for i,u in enumerate(counts)]
            base = prod(p[i]**v/factorial(v) for i,v in enumerate(left))
            mass += prod(a[j]*lam(edges[j]) for j in ids)*base
            w = prod(pos[j]*lam(edges[j]) for j in ids)*base/norm
            posterior[ids] = w
            check(w==prod((pos[i] if i in ids else 1)/(1+pos[i])
                          for i in active), 'posterior factorization',counts,ids)
        check(sum(posterior.values())==1, 'posterior normalization')
        check(max(posterior.values())==prod(max(pos[i],1)/(1+pos[i])
                                           for i in active), 'optimal recovery')
        check(mass == ref*prod(1+a[i] for i in active), 'density', counts)
        good += 1
        signs += mass == 0
    check(overlap == gamma and square == variance, 'factorial moments', edges)
    return 3**n, good, bad, signs


def partitions(items):
    if not items:
        yield ()
        return
    x, rest = items[0], items[1:]
    for part in partitions(rest):
        yield ((x,),)+part
        for i, h in enumerate(part):
            yield part[:i]+((x,)+h,)+part[i+1:]


def spurious(edges, p, a):
    # Exact expectation for independent absolute Poisson insertions.
    # Compare the vertex-to-source map and the insertion-instance partition.
    intensity = [abs(t)*prod(p[x] for x in e) for t,e in zip(a,edges)]
    def moment(order, rate):
        return sum(rate**len(part) for part in partitions(list(range(order))))
    cases = split = 0
    for edge in edges:
        e = sorted(edge)
        direct = F(0)
        for source in product(*[[-1]+[i for i,h in enumerate(edges) if x in h] for x in e]):
            old = prod(p[x] for x,s in zip(e,source) if s == -1)
            mult = Counter(s for s in source if s >= 0)
            direct += old*prod(moment(k, intensity[i]) for i,k in mult.items())
            cases += 1
        direct -= prod(p[x] for x in e)+intensity[edges.index(edge)]
        grouped = F(0)
        for new in subsets(e):
            if not new:
                continue
            for blocks in partitions(sorted(new)):
                if len(blocks) == 1 and len(new) == len(e):
                    continue
                grouped += prod(p[x] for x in edge-new)*prod(
                    sum(u for u,h in zip(intensity,edges) if set(b) <= h) for b in blocks)
                split += 1
        check(direct == grouped, 'spurious expectation', e, direct, grouped)
    return cases, split


def fano():
    edges = [frozenset(t) for t in combinations(range(7),3)
             if ((t[0]+1) ^ (t[1]+1) ^ (t[2]+1)) == 0]
    check(len(edges)==7 and all(sum(set(z)<=h for h in edges)==1
                                for z in combinations(range(7),2)), 'Fano')
    # Two independent descriptions of the union of base and planted sets.
    p, q = F(1,5), F(1,7)
    pm = {}
    for x in subsets(range(7)):
        pm[x] = p**len(x)*(1-p)**(7-len(x))
    law = Counter()
    for z in subsets(range(7)):
        h = frozenset().union(*(edges[i] for i in z))
        weight = q**len(z)*(1-q)**(7-len(z))
        for x,v in pm.items():
            law[h | x] += weight*v
    for h in subsets(range(7)):
        cdf = (1-p)**(7-len(h))*(1-q)**sum(not e<=h for e in edges)
        check(sum(law[x] for x in subsets(h))==cdf, 'union', h)
    check(sum(law.values())==1, 'total')
    return len(law)


def check_planting():
    """Independent union convolution versus the disjoint-prior identities."""
    from math import comb
    totals = Counter()
    for n,r,items,k in [(8,2,[(0,1),(1,2),(2,3),(3,4),(4,5),(1,4),(5,6),(6,7)],3),
                         (9,3,[(0,1,2),(0,1,3),(2,3,4),(1,4,6),(3,5,6),(6,7,8)],2)]:
        edges = [frozenset(e) for e in items]
        w = {e:F(i+1,3) for i,e in enumerate(edges)}
        box = list(subsets(range(n)))
        match = Counter()
        for h in subsets(edges):
            union = frozenset().union(*h)
            if len(union)==len(h)*r:
                match[(union,len(h))] += prod(w[e] for e in h)
        # Every ordered disjoint list is counted by permuting a matching.
        for m in [None]+list(range(r*k,n)):
            p = [F(i+1,n+2) if m is None else F(m,n) for i in range(n)]
            pe = lambda e: prod(p[i] for i in e)
            v = sum(w[e]*pe(e) for e in edges)
            raw = {s:pe(s)*prod(1-p[i] for i in range(n) if i not in s)
                   for s in box}
            weights = {e:w[e]*pe(e)/v for e in edges}
            null = raw if m is None else {s:F(1,comb(n,m)) for s in box if len(s)==m}
            for j in range(1,k+1):
                # Include repeated labels and triple intersections in the
                # full prior. The two constructions sum over different spaces.
                prior,reverse,soft = Counter(),Counter(),Counter()
                for seq in product(edges,repeat=j):
                    U = frozenset().union(*seq)
                    prior[U] += prod(weights[e] for e in seq)
                    sweight = prod(w[e] for e in seq)
                    reverse[U] += sweight*prod(pe(e) for e in seq)/pe(U)
                    soft[U] += sweight*prod(pe(e&f) for e,f in combinations(seq,2))
                full = Counter()
                for U,prob in prior.items():
                    if m is None:
                        for h,pr in null.items():
                            full[U|h] += pr*prob
                    else:
                        for h in combinations(set(range(n))-U,m-len(U)):
                            full[U|set(h)] += prob/comb(n-len(U),m-len(U))
                check(sum(full.values())==1,'full mass',m,r,j)
                for s,pr in null.items():
                    val = F(0)
                    for U,mass in reverse.items():
                        if U<=s:
                            if m is not None:
                                mass *= F(m,n)**len(U)*comb(n,len(U))/comb(m,len(U))
                            val += mass
                    check(full[s]==pr*val/v**j,'soft likelihood',s,m,r,j)
                    totals['full_independent' if m is None else 'full_fixed'] += 1
                    if j==3:
                        gap = sum(reverse[U]-soft[U] for U in reverse if U<=s)
                        active = [e for e in edges if e<=s]
                        third = sum(w[e]*sum(w[f] for f in active if f&e)**2 for e in active)
                        check(0<=gap<=third,'triple gap',s)
                        totals['triple'] += 1
                        totals['strict'] += int(gap>0)
                    else:
                        check(soft==reverse,'two draws')
                target = Counter()
                norm = F(0)
                for seq in product(edges,repeat=j):
                    union = frozenset().union(*seq)
                    if len(union)!=j*r:
                        continue
                    mass = prod(weights[e] for e in seq)
                    norm += mass
                    if m is None:
                        for s,pr in null.items():
                            target[union|s] += pr*mass
                    else:
                        for h in combinations(set(range(n))-union,m-j*r):
                            target[union|set(h)] += mass/comb(n-j*r,m-j*r)
                check(norm>0 and sum(target.values())==norm,'normalization')
                for s,pr in null.items():
                    rhs = sum(mass for (u,h),mass in match.items() if h==j and u<=s)
                    rhs *= factorial(j)/v**j
                    if m is not None:
                        rhs *= F(m,n)**(r*j)*comb(n,r*j)/comb(m,r*j)
                    check(target[s]==pr*rhs,'likelihood',s,m,r,j)
                    totals['independent' if m is None else 'fixed'] += 1
            if m is not None:
                continue
            R = sum(w[e]*w[f]*pe(e|f) for e,f in product(edges,repeat=2) if e&f)
            T = sum(w[e]*w[f]*w[g]*pe(e|f|g)
                    for e,f,g in product(edges,repeat=3) if e&f and e&g)
            eb = ec = F(0)
            for s,pr in null.items():
                u = {e:w[e] for e in edges if e<=s}
                d = {e:sum(u[f] for f in u if e&f) for e in u}
                B = sum(u[e]*d[e] for e in u)
                C = sum(u[e]*d[e]**2 for e in u)
                eb += pr*B
                ec += pr*C
                # Check the differential inequalities used for the void bound.
                # F(tX)=exp(-tX)*A(t), where A is the matching polynomial.
                coeff = Counter()
                for (h,j),mass in match.items():
                    if h<=s:
                        coeff[j] += mass
                X = sum(u.values())
                for t in [F(1,11),F(1,2),F(2)]:
                    poly = sum(a*t**j for j,a in coeff.items())
                    diff = sum(a*j*t**(j-1) for j,a in coeff.items() if j)
                    err = diff+(t*B-X)*poly
                    # A stronger finite check replaces exp(tX) by its
                    # lower Taylor polynomial of degree 16 in the upper bound.
                    lower = sum((t*X)**h/factorial(h) for h in range(17))
                    check(0<=err<=F(3,2)*t*t*C*lower,'void',t,s)
                    check(poly<=prod(1+t*val for val in u.values()),'posterior',s)
                    totals['void'] += 1
            check(eb==R and ec==T,'overlap moments')
    print('Likelihood and collision checks:',dict(totals))


def check_grid_variance():
    from math import gcd
    states = sites = 0
    for n in range(2,11):
        grid = list(product(range(n),repeat=2))
        edges = [frozenset((x,y,z)) for x,y,z in combinations(grid,3)
                 if (y[0]-x[0])*(z[1]-x[1])==(y[1]-x[1])*(z[0]-x[0])]
        deg,pairs = Counter(),Counter()
        for e in edges:
            deg.update(e)
            pairs.update(combinations(sorted(e),2))
        raysum = 0
        for x in grid:
            rays = Counter()
            same = 0
            for y in grid:
                if y!=x:
                    a,b = x[0]-y[0],x[1]-y[1]
                    h = gcd(a,b)
                    same += h-1
                    rays[a//h,b//h] += 1
            across = sum(c*rays[-a,-b] for (a,b),c in rays.items() if (a,b)>(0,0))
            check(same+across==deg[x],'degree',n,x)
            raysum += same
            sites += 1
        check(raysum==2*len(edges),'endpoints')
        if n>4:
            continue
        p = F(1,n)
        count = Counter()
        for s in subsets(grid):
            count[len(s),sum(e<=s for e in edges)] += 1
            states += 1
        v = len(edges)*p**3
        actual = sum(c*(h-v)**2*p**j*(1-p)**(n*n-j) for (j,h),c in count.items())
        predicted = (p**5*(1-p)*sum(d*d for d in deg.values())+
                     p**4*(1-p)**2*sum(d*d for d in pairs.values())+v*(1-p)**3)
        check(actual==predicted,'variance',n)
    print('Grid profile sites:',sites,'variance states:',states)


def spatial_weight():
    """Numerical cross-check only. No quadrature value enters the theorem."""
    from math import log
    def f(x,y):
        return 1+x*(2+log((1-x)/x)-(1-2*y)*log((1-y)/y))
    def length(x,y,u,v):
        return min((1-x)/u if u>0 else -x/u,(1-y)/v if v>0 else -y/v)
    tests = 0
    for i in range(1,7):
        for j in range(i,7):
            x,y = i/12,j/12
            val = 1.
            steps = 4096
            for k in range(steps):
                t = (2*k+1)/steps-1
                for u,v in [(1,t),(t,1)]:
                    val += length(x,y,u,v)*length(x,y,-u,-v)*2/steps
            check(abs(val-f(x,y))<2e-6,'angular integral',x,y,val,f(x,y))
            tests += 1
    print('Numerical angular checks:',tests)
    for n in (400,1600):
        grid = [(i+.5)/(2*n) for i in range(n)]
        second = sum((1 if j==i else 2)*f(grid[j],y)**2
                     for i,y in enumerate(grid) for j in range(i+1))/n**2
        print(f'Midpoint n={n} c2/a^2={second:.8f} I={1-2.25/second:.8f}')


def relative_loss():
    """Union DP, then exact disjoint replication at fixed draw counts."""
    from math import comb
    counts = Counter()
    for n,es in [(4,[(0,1),(1,2),(2,3)]),
                 (6,[(0,1,2),(0,1,3),(1,4,5),(3,4,5)]),
                 (7,[t for t in combinations(range(7),3)
                     if (t[0]+1)^(t[1]+1)^(t[2]+1)==0])]:
        edges = [frozenset(e) for e in es]
        r = len(edges[0])
        for weights in ([1]*len(es), list(range(1,len(es)+1))):
            for p in ([F(1,3)]*n, [F(i+1,n+2) for i in range(n)]):
                freq = {e:F(w,sum(weights)) for e,w in zip(edges,weights)}
                beta = sum(freq[e]*freq[f]*(1-prod(p[x] for x in e&f))
                           for e,f in product(edges,repeat=2))
                deg = {e:sum(freq[f] for f in edges if f&e) for e in edges}
                zero = sum(freq[e]*deg[e] for e in edges)
                gamma = sum(freq[e]*deg[e]**2 for e in edges)
                u = {frozenset():F(1)}
                A,loss = [F(1)],[F(0)]
                k = 12
                for j in range(1,k+1):
                    out = Counter()
                    for old,v in u.items():
                        for e,w in freq.items():
                            out[old|e] += w*v*prod(p[x] for x in old&e)
                    u = out
                    A.append(sum(u.values()))
                    loss.append(sum((r*j-len(h))*v for h,v in u.items()))
                check(A[2]==1-beta,'one-step')
                for copies in [1,2,4,8,16,32,64]:
                    b,base,c = beta/copies,zero/copies,gamma/copies**2
                    for j in range(2,k):
                        gap = j*b*A[j-1]-A[j]+A[j+1]
                        check(0<=gap<=3*comb(j,2)*c*A[j-2],'ratio',j,copies)
                        counts['ratios'] += 1
                    for j in range(2,k+1):
                        if j*base>F(1,4):
                            continue
                        check(loss[j]<=4*r*comb(j,2)*base*A[j],'deficit')
                        # Certify -log A by two rational bounds for its
                        # Taylor series at 1. Every tested A lies in (0,1].
                        h = 1-A[j]
                        lo = sum(h**i/i for i in range(1,25))
                        hi = lo+h**25/(25*A[j])
                        check(comb(j,2)*b-12*j**3*c<=lo<=hi<=comb(j,2)*b+12*j**3*c,
                              'log loss',j,copies)
                        counts['log_and_deficit'] += 1
                    # Two independent copies with each draw allocated by a fair bit.
                    L = [sum(F(comb(j,i),2**j)*(loss[i]*A[j-i]+loss[j-i]*A[i])
                             for i in range(j+1)) for j in range(k+1)]
                    A = [sum(F(comb(j,i),2**j)*A[i]*A[j-i] for i in range(j+1))
                         for j in range(k+1)]
                    loss = L
    print('Relative error checks:',dict(counts))


def residual_scale():
    """All vertex states, re-centering and variance on regular linear systems."""
    from math import comb
    fano = [t for t in combinations(range(7),3) if (t[0]+1)^(t[1]+1)^(t[2]+1)==0]
    pairs = list(combinations(range(5),2))
    triangles = [tuple(i for i,e in enumerate(pairs) if set(e)<=set(t))
                 for t in combinations(range(5),3)]
    counts = Counter()
    for n,es in [(7,fano),(10,triangles),(6,[(i,(i+1)%6) for i in range(6)])]:
        edges = [frozenset(e) for e in es]
        M,r = len(es),len(es[0])
        d = M*r//n
        check(all(sum(x in e for e in edges)==d for x in range(n)) and
              all(len(e&f)<=1 for e,f in combinations(edges,2)), 'regular linear')
        law = Counter()
        for S in subsets(range(n)):
            X = sum(e<=S for e in edges)
            law[len(S),X] += 1
            for x in range(n):
                grad = sum(e-{x}<=S for e in edges if x in e)
                check(grad==sum(e<=S|{x} for e in edges)-sum(e<=S-{x} for e in edges),
                      'gradient')
                counts['site_differences'] += 1
            for e in edges:
                change = sum(f<=S|e for f in edges)-X
                first = sum(e2-{x}<=S for x in e-S for e2 in edges if x in e2)
                check(0<=change-first<=1,'activation change')
                counts['edge_differences'] += 1
            for p in (F(1,3),F(3,5)):
                B = sum((1-p**len(e&f)) for e,f in product(edges,repeat=2) if e|f<=S)
                loads = Counter(a for e in edges if e<=S for a in subsets(e) if a)
                alt = sum((-1)**(len(a)+1)*(1-p)**len(a)*t*t for a,t in loads.items())
                check(B==alt,'inclusion-exclusion')
                counts['pair_expansions'] += 1
        for m in range(1,n):
            p = F(m,n)
            v = M*p**r
            lam = d*p**(r-1)
            val = sum(c*p**j*(1-p)**(n-j)*(x-v-lam*(j-m))**2
                      for (j,x),c in law.items())
            check(val==v*(1-p**r-r*p**(r-1)*(1-p)),'residual',m)
            counts['variances'] += 1
        # Include all ordered samples of k labels with replacement by union DP.
        for m in range(r,n):
            weights = {frozenset():1}
            for k in range(1,m//r+1):
                nxt = Counter()
                for u,c in weights.items():
                    for e in edges:
                        nxt[u|e] += c
                weights = nxt
                alt = Counter()
                for u,c in weights.items():
                    mass = F(c,M**k*comb(n-len(u),m-len(u)))
                    for tail in combinations(set(range(n))-u,m-len(u)):
                        alt[u|set(tail)] += mass
                check(sum(alt.values())==1,'slice normalization')
                projected = Counter()
                full = F(0)
                for S in combinations(range(n),m):
                    S = frozenset(S)
                    gap = alt[S]-F(1,comb(n,m))
                    full += abs(gap)
                    projected[sum(e<=S for e in edges)] += gap
                reduced = sum(map(abs,projected.values()))
                check(reduced<=full,'projection')
                if (n,r,m,k)==(10,3,6,2):
                    check((full/2,reduced/2)==(F(178,525),F(166,525)),'G(5,6)')
                    for S in map(frozenset,combinations(range(n),m)):
                        ts = [e for e in edges if e<=S]
                        h = len(ts)
                        shared = sum(bool(e&f) for e,f in combinations(ts,2))
                        pr = (F(h,35)+F(2*shared,5)+2*(comb(h,2)-shared))/100
                        check(alt[S]==pr,'finite likelihood',S)
                        counts['G56'] += 1
                if (n,r,m,k)==(10,3,7,2):
                    check((full/2,reduced/2)==(F(197,1050),F(121,700)),'G(5,7)')
                counts['distances'] += 1
                counts['strict'] += int(reduced<full)
    print('Second scale checks:',dict(counts))


def shared_subsets():
    """Check the residual variance, restoration and gradients without linearity."""
    counts = Counter()
    for n,r in [(5,3),(6,4)]:
        items = list(map(frozenset,combinations(range(n),r)))
        family = items[:4]+items[-2:]
        states = list(subsets(range(n)))
        for idx in subsets(range(len(family))):
            if len(idx)<2:
                continue
            w = {family[i]:i+1 for i in sorted(idx)}
            M = sum(w.values())
            d = F(M*r,n)
            deg = [sum(w[e] for e in w if i in e) for i in range(n)]
            V = sum((z/d-1)**2 for z in deg)/n
            p = F(1,3)
            v = M*p**r
            lam = d*p**(r-1)
            load = Counter()
            for e,weight in w.items():
                for A in subsets(e):
                    if len(A)>=2:
                        load[A] += weight
            chi = r*(1-p)*lam*V+sum(
                u*u*p**(r-len(A))*(1-p)**len(A) for A,u in load.items())/M
            kap = max(t*p**(r-len(A)) for A,t in load.items())
            val = F(0)
            for S in states:
                X = sum(w[e] for e in w if e<=S)
                val += p**len(S)*(1-p)**(n-len(S))*(X-v-lam*(len(S)-n*p))**2
                counts['vertex_sets'] += 1
                for f in w:
                    for x in f:
                        old = sum(w[e] for e in w if x in e and e-{x}<=S)
                        new = sum(w[e] for e in w if x in e and e-{x}<=S|f)
                        bound = sum(w[e] for e in w if x in e and
                                    len(e&f)>=2 and e-f<=S)
                        check(0<=new-old<=bound,'forced gradient',x,f,S)
                        counts['gradient_bounds'] += 1
            check(val==v*chi,'projected variance',n,idx)
            counts['families'] += 1
            # The common Poisson time is chosen so exp(-time/M)=1-u.
            u = F(1,200)
            t = {e:1-(1-u)**w[e] for e in w}
            q = 1-n*(1-p)/sum((1-u)**z for z in deg)
            z = [1-(1-q)*(1-u)**j for j in deg]
            check(0<q<p and sum(z)==n*p,'calibration')
            check(sum(w[e]*prod(z[i] for i in e) for e in w)>=v,'degree gain')
            # Restore common sources one by one. Inclusion-exclusion over
            # missing sites also works at intermediate, partially split laws.
            def coverage(A,j):
                return sum((-1)**len(B)*(1-q)**len(B)*prod(
                    (1-t[e])**(int(bool(e&B)) if h<j else len(e&B))
                    for h,e in enumerate(w)) for B in subsets(A))
            # A second method assigns the active labels explicitly by union.
            union = Counter({frozenset():F(1)})
            for f in w:
                nxt = Counter()
                for U,pr in union.items():
                    nxt[U] += pr*(1-t[f])
                    nxt[U|f] += pr*t[f]
                union = nxt
            for e in w:
                prev = coverage(e,0)
                check(prev==prod(z[i] for i in e),'split')
                for j,f in enumerate(w,1):
                    actual = coverage(e,j)
                    check(actual>=prev,'restore')
                    check((actual>prev)==(len(f&e)>=2),'strict restore')
                    prev = actual
                    counts['restorations'] += 1
                check(prev==sum(pr*q**len(e-U) for U,pr in union.items()),'union')
            # Count each candidate with its exact weight. The lower bound
            # is only tested when the mass condition used in the proof holds.
            if lam*V*r*(1-p)<=chi/2:
                heavy = {A for A,j in load.items() if j*p**(r-len(A))>=chi/2**(r+2)}
                hit = sum(w[e] for e in w if any(A<=e for A in heavy))
                check(4*2**r*kap*hit>=M*chi,'heavy mass')
                counts['heavy_mass'] += 1
    print('Shared subsets:',dict(counts))


def clique_projection():
    """Independently enumerate labeled graph states and their joint moments."""
    from math import comb
    counts = Counter()
    for n in (4,5,6):
        pairs = list(combinations(range(n),2))
        N = len(pairs)
        masks = {j:[sum(1<<i for i,e in enumerate(pairs) if set(e)<=set(S))
                    for S in combinations(range(n),j)] for j in (3,4)}
        freq = Counter()
        for S in range(1<<N):
            x,y = (sum(S&h==h for h in masks[j]) for j in (3,4))
            freq[S.bit_count(),x,y] += 1
            counts['graphs'] += 1
        for m in range(1,N):
            p = F(m,N)
            v3,v4 = comb(n,3)*p**3,comb(n,4)*p**6
            l3,l4 = (n-2)*p**2,comb(n-2,2)*p**5
            s3,s4,cov = F(0),F(0),F(0)
            for (j,x,y),c in freq.items():
                pr = c*p**j*(1-p)**(N-j)
                u,w = x-v3-l3*(j-m),y-v4-l4*(j-m)
                s3 += pr*u*u
                s4 += pr*w*w
                cov += pr*u*w
            term = 1-p**3-3*p**2*(1-p)
            chi = 1-p**6-6*p**5*(1-p)+4*(n-4)*p**3*term
            check(s4==v4*chi and s3==v3*term,'four-clique variance')
            check(cov==s3*(n-3)*p**3,'projection')
            check(cov**2/(s3*s4)==4*(n-3)*p**3*term/chi,'fraction')
            counts['projections'] += 1
    print('Clique projection:',dict(counts))


def alternative_scores():
    """Independent score differences versus subset norms, with exact arithmetic."""
    counts = Counter()
    for kind,n in [('clique',4),('clique',5),('clique',6),('grid',3),('grid',4)]:
        if kind=='clique':
            points = list(combinations(range(n),2))
            h = {}
            for j in (3,4):
                h[j] = {frozenset(i for i,e in enumerate(points) if set(e)<=set(A)):1
                        for A in combinations(range(n),j)}
            w1,w2,k = h[4],h[3],4
        else:
            points = list(product(range(n),repeat=2))
            w1 = {}
            for i,j,l in combinations(range(len(points)),3):
                x,y,z = points[i],points[j],points[l]
                if (y[0]-x[0])*(z[1]-x[1])==(y[1]-x[1])*(z[0]-x[0]):
                    w1[frozenset([i,j,l])] = 1
            w2 = Counter(frozenset([i]) for e in w1 for i in e)
            k = 3
        N = len(points)
        cols = Counter()
        for sign,weights in ((1,w1),(-k,w2)):
            for e,w in weights.items():
                for A in subsets(e):
                    if A:
                        cols[A] += F(sign*w,sum(weights.values()))
            for i in range(N):
                cols[frozenset([i])] -= F(sign*len(next(iter(weights))),N)
        check(all(not c for A,c in cols.items() if len(A)==1),'singleton')
        if kind=='clique':
            check(all(not c for A,c in cols.items()
                      if len(set().union(*(points[i] for i in A)))<=3),'triple cancellation')
        counts[kind+'_coordinates'] += len(cols)
        masks = [[(sum(1<<x for x in e),w) for e,w in W.items()] for W in (w1,w2)]
        hist = Counter()
        for z in range(1<<N):
            x,y = (sum(w for e,w in row if z&e==e) for row in masks)
            hist[z.bit_count(),x,y] += 1
        counts[kind+'_states'] += sum(hist.values())
        for m in range(1,N):
            p = F(m,N)
            r1,r2 = (len(next(iter(w))) for w in (w1,w2))
            v1,v2 = sum(w1.values())*p**r1,sum(w2.values())*p**r2
            actual = sum(c*p**j*(1-p)**(N-j)*
                         ((x/v1-1-F(r1*(j-m),m))-k*(y/v2-1-F(r2*(j-m),m)))**2
                         for (j,x,y),c in hist.items())
            norm = sum(c*c*((1-p)/p)**len(A) for A,c in cols.items())
            check(norm==actual,'alternative difference',kind,n,m)
            counts[kind+'_norms'] += 1
    print('Alternative scores:',dict(counts))


if __name__ == '__main__':
    alternative_scores()
    shared_subsets()
    clique_projection()
    relative_loss()
    residual_scale()
    spatial_weight()
    check_planting()
    check_grid_variance()
    totals = [0]*6
    runs = 0
    for r,n in ((2,4),(3,5),(4,6)):
        complete = [frozenset(t) for t in combinations(range(n), r)]
        # Keep a mixture of shared and disjoint pairs and repeated labels.
        family = complete[:4]+complete[-2:]
        p = [F(2,3+i) for i in range(n)]
        for ids in subsets(range(len(family))):
            if not ids:
                continue
            h = [family[i] for i in sorted(ids)]
            a = [(F(-1),F(1,2),F(-2,3),F(2),F(-1,3),F(1))[i] for i in sorted(ids)]
            results = props(h,p,a)+spurious(h,p,a)
            totals = [x+y for x,y in zip(totals,results)]
            runs += 1
    print('families, states, active matchings, overlaps, zeros, source maps, partitions:',
          runs,*totals)
    print('Fano union identities:', fano())
