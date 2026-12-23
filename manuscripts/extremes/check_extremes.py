"""Finite checks for extremes.tex, Python 3.10+, standard library.
No asymptotic assertion is tested by a finite enumeration.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb


def require(ok, *case):
    if not ok:
        raise ArithmeticError(case)


def swap_check():
    # Two bijections on disjoint slots. Force three prescribed matches.
    spaces = [list(permutations(range(4))),list(permutations(range(4,8)))]
    words = [a+b for a,b in product(*spaces)]
    forced = preserved = 0
    for targets in product(permutations(range(4),2),range(4,8)):
        slots = targets[0]+(targets[1],)
        vertices = (0,2,5)
        counts = Counter()
        for word in words:
            w = list(word)
            safe = [x for x in range(8) if x not in vertices and word[x] not in slots]
            for x,s in zip(vertices,slots):
                y = w.index(s)
                w[x],w[y] = w[y],w[x]
            require(all(w[x]==word[x] for x in safe),word,slots)
            preserved += len(safe)
            counts[tuple(w)] += 1
            forced += 1
        target = {w for w in words if all(w[x]==s for x,s in zip(vertices,slots))}
        require(set(counts)==target and len(set(counts.values()))==1,slots)
    print('Forced bijection pairs',forced,'preserved assignments',preserved)


def groups_check():
    # Realise intersection graphs of at most four large blocks,
    # with a distinct vertex per intersecting pair. Test capacity bounds
    # over entire slot supports, without sampling a particular assignment.
    tests = Counter()
    for h in (2,3,4):
        q = 16*h
        s = q//(4*h)
        sizes = (1,3,q//2,q, h*q//2, h*q-q//2-1, h*q-q//2, h*q)
        for b in range(1,5):
            pairs = list(combinations(range(b),2))
            for flags in product((0,1),repeat=len(pairs)):
                edges = [e for e,f in zip(pairs,flags) if f]
                reached = {0}
                for _ in range(b):
                    for i,j in edges:
                        if i in reached or j in reached:
                            reached.update((i,j))
                if len(reached)<b or len(edges)>s:
                    continue
                deg = Counter(x for pair in edges for x in pair)
                for ns in product(sizes,repeat=b):
                    union = sum(ns)-len(edges)
                    if 4*union>(4*h+1)*q or any(ns[i]<deg[i] for i in range(b)):
                        continue
                    j = ns.index(max(ns))
                    if ns[j]>=h*q-q//2:
                        require(union-ns[j]<=q and ns[j]<=h*q,ns,edges)
                        for i in range(b):
                            if i!=j:
                                overlap = int(tuple(sorted((i,j))) in edges)
                                require(overlap+min(1,ns[i]-overlap)<=h,ns,i)
                        tests['dominant'] += 1
                    else:
                        require(all(ns[i]-deg[i]<=h*(q-s) for i in range(b)),ns)
                        require(len(edges)<=s and s>=q/(8*h),edges)
                        tests['separate'] += 1
    print('Slot allocations',dict(tests))


def lines(n):
    pts = list(product(range(n),repeat=2))
    out = set()
    for (a,b),(c,d) in combinations(pts,2):
        out.add(sum(1<<i for i,(x,y) in enumerate(pts)
                    if (x-a)*(d-b)==(y-b)*(c-a)))
    return sorted(out)


def occupancy():
    tested = total = 0
    for n in (3,4):
        blocks = lines(n)
        N = n*n
        hist = Counter()
        for mask in range(1<<N):
            hits = [(mask&line).bit_count() for line in blocks]
            for t in range(2,n+1):
                hist[t,mask.bit_count(),sum(j>=t for j in hits)] += 1
            total += 1
        for t in range(2,n+1):
            # Conditional on the size, hits in a block are hypergeometric.
            for k in range(N+1):
                lhs = sum(w*c for (j,m,w),c in hist.items() if (j,m)==(t,k))
                rhs = 0
                for block in blocks:
                    f = block.bit_count()
                    rhs += sum(comb(f,i)*comb(N-f,k-i) for i in range(t,min(k,f)+1))
                require(lhs==rhs,n,k,t,lhs,rhs)
                tested += 1
            for p in (Q(1,5),Q(1,2),Q(2,3)):
                mu = sum(w*c*p**k*(1-p)**(N-k)
                         for (j,k,w),c in hist.items() if j==t)
                tails = {}
                for m in range(2,n+1):
                    terms = {k:comb(m,k)*p**k*(1-p)**(m-k) for k in range(t,m+1)}
                    tails[m] = sum(terms.values())
                    deriv = sum(val*(k/p-(m-k)/(1-p)) for k,val in terms.items())
                    require(p*deriv==t*terms.get(t,0),n,m,t,p)
                require(mu==sum(tails[f.bit_count()] for f in blocks),n,p,t)
                tested += 1
    print('Grid samples',total,'occupancy comparisons',tested)


def colour_check():
    # Independent covering check on every subset of two small grids.
    for n in (3,4):
        rows = lines(n)
        N = n*n
        full = (1<<N)-1
        for h in range(2,n+1):
            counts = Counter()
            maxima = [max((m&f).bit_count() for f in rows) for m in range(1<<N)]
            legal = [m for m in range(1<<N) if maxima[m]<=h]
            # Both complete grids admit a partition into two legal parts.
            first = next(m for m in legal if maxima[full^m]<=h)
            for m,k in enumerate(maxima):
                parts = (m&first,m&(full^first))
                require(all(maxima[x]<=h for x in parts),n,m)
                exact = 0 if not m else 1 if k<=h else 2
                require(exact==(k+h-1)//h,n,h,m)
                counts[exact]+=1
            print('Small grid',n,'capacity',h,'colour histogram',dict(counts))


def obstruction():
    deleted = {0,6,12,19,23}
    retained = sorted(set(range(25))-deleted)
    blocks = {sum(1<<i for i,v in enumerate(retained) if f>>v&1) for f in lines(5)}
    constraints = {f for f in blocks if f.bit_count()>=3}
    require(len(constraints)==24 and max(map(int.bit_count,blocks))==4,'lines')
    pairs = [sum(1<<i for i in a) for a in combinations(range(4),2)]
    possible = 0
    for pattern in product(pairs,repeat=5):
        red = sum(mask<<(4*i) for i,mask in enumerate(pattern))
        possible += all(f.bit_count()-2<=(red&f).bit_count()<=2 for f in constraints)
    require(possible==0,'two-colouring')
    print('Five by five obstruction:',len(constraints),'lines,',len(pairs)**5,
          'balanced assignments,',possible,'valid')


def line_geometry():
    from math import gcd
    checked = cross = 0
    for n in range(2,14):
        fs = lines(n)
        lhs = sum(comb(f.bit_count(),3) for f in fs)
        rhs = 2*n*comb(n,3)+2*sum((n-i)*(n-j)*(gcd(i,j)-1)
                                   for i in range(1,n) for j in range(1,n))
        tot = 2*n*comb(n,3)+2*sum(
            sum(gcd(k,d)==1 for k in range(1,d+1))*sum(range(n-d,0,-d))**2
            for d in range(2,n))
        require(lhs==rhs==tot,'cube',n,lhs,rhs,tot)
        checked += 1
        if n>7:
            continue
        for x in range(n*n):
            pencil = [f for f in fs if (f>>x)&1]
            sq = sum(f.bit_count()**2 for f in pencil)
            for f in fs:
                if (f>>x)&1:
                    continue
                used = [g for g in pencil if g&f]
                require(len(used)==f.bit_count() and
                        all((g&f).bit_count()==1 for g in used),x,f)
                require(sum(g.bit_count() for g in used)**2<=f.bit_count()*sq,x,f)
                cross += 1
    print('Line cube identities',checked,'transversal bounds',cross)


def prediction():
    # Predict after each unordered prefix of a positively weighted legal set.
    # Integer numerators with a common denominator on each prefix.
    from collections import defaultdict
    from itertools import permutations
    from math import prod
    pts = range(9)
    masks = [f for f in lines(3) if f.bit_count()>=3]
    line = {(x,y):next((f for f in masks if f>>x&1 and f>>y&1),0)
            for x,y in permutations(pts,2)}
    anchors = terms = badterms = 0
    for size in (3,4,5,6):
        mass = defaultdict(Counter)
        for subset in combinations(pts,size):
            bits = sum(1<<x for x in subset)
            if any((bits&f).bit_count()>2 for f in masks):
                continue
            weight = prod(1+(x%4) for x in subset)
            for j in range(size):
                for selected in combinations(subset,j):
                    a = frozenset(selected)
                    for x in set(subset)-a:
                        mass[a][x] += weight
        for a,p in mass.items():
            if len(a)>size-2:
                continue
            total = sum(p.values())
            prefix = sum(1<<x for x in a)
            bad = set()
            for x,y in permutations(p,2):
                after = mass[a|{x}]
                require(after[y]==mass[a|{y}][x],a,x,y)
                den = sum(after.values())*p[y]
                if 3*abs(after[y]*total-den)>den:
                    bad.add((x,y))
                f = line[x,y]
                if f&prefix:
                    require((f&prefix).bit_count()==1 and after[y]==0,'anchor',a,x,y)
                    anchors += 1
            require(bad=={(y,x) for x,y in bad},'symmetry',a)
            for f in masks:
                v = [x for x in p if f>>x&1]
                m = sum(p[x] for x in v)
                M = max([p[x] for x in v]+[0])
                cost = sum(p[x]*p[y] for x,y in permutations(v,2) if (x,y) in bad)
                Y = sum(p[x]*p[y]*p[z] for x,y,z in permutations(v,3)
                        if (x,y) not in bad and (y,z) not in bad and (x,z) not in bad)
                # Also split each atom into disjoint equal-mass clones.
                # Within-clone-group pairs are allowed, count by multiplicity.
                for scale in (1,128):
                    if scale==1:
                        exact,maximum = Y,M
                    else:
                        maximum = Q(M,scale)
                        exact = Y+3*Q(scale-1,scale)*sum(
                            p[x]**2*p[y] for x,y in permutations(v,2) if (x,y) not in bad)
                        exact += Q((scale-1)*(scale-2),scale**2)*sum(p[x]**3 for x in v)
                    for u in (0,m//6,m//3,m,2*m):
                        rhs = 3*u*u*m-2*u**3-48*(maximum*u*u+u*cost)
                        require(exact>=rhs,'tangent',a,f,u)
                        terms += 1
                        badterms += int(rhs>0)
    print('Anchor exclusions',anchors,'tangent checks',terms,'positive bounds',badterms)


def scoring():
    # Exact signed-score mean on a restriction of a fixed-size sample.
    # For the finite score identity, beta and the additive cost are rational.
    cases = subsets = 0
    full = lines(3)
    for size in range(4,10):
        nmask = (1<<size)-1
        for minimum in (2,3):
            blocks = [f&nmask for f in full if (f&nmask).bit_count()>=minimum]
            for s in (Q(1,2),Q(2)):
                z = {f:s*f.bit_count()/size for f in blocks}
                V = [sum((v*v/2 for f,v in z.items() if f>>x&1),Q(0))
                     for x in range(size)]
                T = sum((v**3/6 for v in z.values()),Q(0))
                require(sum(V)==3*size*T/s,'cubic score',size,s,minimum)
                for beta in (Q(3,4),Q(1)):
                    weights = [beta*v-Q(1,3) for v in V]
                    best = {}
                    for mask in range(1<<size):
                        if all((f&mask).bit_count()<=2 for f in blocks):
                            score = sum(w for x,w in enumerate(weights) if mask>>x&1)
                            positive = sum(max(w,0) for x,w in enumerate(weights) if mask>>x&1)
                            sub = sum(1<<x for x,w in enumerate(weights) if mask>>x&1 and w>0)
                            require(sub==mask and positive==score or
                                    sub<mask and best[sub]==positive,'deletion',size,mask)
                            best[mask] = score
                            subsets += 1
                    for k in range(10):
                        total = sum(sum(weights[x] for x in a if x<size)
                                    for a in combinations(range(9),k))
                        require(total==Q(k,9)*comb(9,k)*sum(weights),'restriction',size,k)
                        cases += 1
    print('Restricted score means',cases,'deletion checks',subsets)


def endpoints():
    from math import gcd
    sites = displacements = charges = 0
    for n in range(2,11):
        pts = list(product(range(n),repeat=2))
        table = [0]*len(pts)
        kernel = {}
        for a,b in product(range(-n,n+1),repeat=2):
            if gcd(a,b)!=1:
                continue
            h=max(abs(a),abs(b))
            for j in range(1,n//h+1):
                key=(a*j%(8*n),b*j%(8*n))
                require(key not in kernel,'primitive collision',key)
                kernel[key]=Q(2*n,h)
                displacements+=1
        for mask in lines(n):
            ids=[i for i in range(n*n) if mask>>i&1]
            for x,y in combinations(ids,2):
                a,b=pts[x]
                c,d=pts[y]
                require(kernel[(a-c)%(8*n),(b-d)%(8*n)]>=len(ids),'majorant')
            for x,y,z in combinations(ids,3):
                table[x]+=1
                table[z]+=1
            # Upper bound on the contribution to one cell cube
            # with endpoint factor charged at the actual mass.
            for J in (1,2,3,5):
                widths=[len(ids)//J+(i<len(ids)%J) for i in range(J)]
                mass=[(i+2)*w%(w+1) for i,w in enumerate(widths)]
                cost=sum(3*u*(sum(widths[:i+1])**2+sum(widths[i:])**2)
                         for i,u in enumerate(mass))
                require(2*sum(mass)**3<=cost,'endpoint charging',widths,mass)
                charges+=1
        for i,(x,y) in enumerate(pts):
            value=sum(gcd(abs(x-a),abs(y-b))-1 for a,b in pts if (x,y)!=(a,b))
            require(table[i]==value,'endpoint count',n,x,y)
            sites+=1
    print('Endpoint sites',sites,'torus shifts',displacements,'piece charges',charges)


def overlap():
    # Integer cell masses, with arbitrary imbalance and old predictions.
    from random import Random
    rng=Random(71)
    def rc(v):
        return [sum(v[:2]),sum(v[2:]),v[0]+v[2],v[1]+v[3]]
    def cubic(v):
        return sum(x**3 for x in rc(v))-sum(x**3 for x in v)
    for v in product(range(4),repeat=4):
        direct=sum(v[i]*v[j]*v[k] for i,j,k in product(range(4),repeat=3)
                   if i//2==j//2==k//2 or i%2==j%2==k%2)
        require(cubic(v)==direct,'union cubic',v)
    nonzero=0
    for step in range(10000):
        u=20
        v=[rng.randrange(6,14) for _ in range(4)]
        old=[max(0,z+rng.randrange(-1,2)) for z in v]
        seen=[min(a,b) for a,b in zip(v,old)]
        error=sum(abs(a-b) for a,b in zip(v,old))+sum(abs(a-u) for a in rc(v))
        for pair in [(0,1),(2,3),(0,2),(1,3)]:
            i,j=pair
            excess=max(0,seen[i]+seen[j]-u)
            paid=min(seen[i],excess)
            seen[i]-=paid
            seen[j]-=excess-paid
        cold=2
        heavy=[min(z,max(0,a-rng.randrange(cold+1))) for z,a in zip(seen,old)]
        bound=4*u**3-9*u**2*error-3*cold*2*u**2-sum(z**3 for z in heavy)
        require(sum(v)-sum(seen)<=error and max(rc(seen))<=u,'loss')
        require(cubic(v)>=cubic(seen)>=bound,'clipped cube',v,seen,bound)
        nonzero+=bound>0
    require(nonzero>0,'vacuous lower bounds')
    print('Union cubics',4**4,'clipping inequalities',10000,'positive',nonzero)


def palette():
    edges=[(0,1,2),(1,2,3),(2,3,4),(0,3,4)]
    owners=[0,1,2,0]
    count=0
    for word in product(range(2),repeat=10):
        good=[[0,1] for _ in range(5)]
        for e,x in zip(edges,owners):
            for t in range(2):
                if len({word[5*t+i] for i in e})==1 and t in good[x]:
                    good[x].remove(t)
        for kept in product(*good):
            cols=[(t,word[5*t+i]) for i,t in enumerate(kept)]
            require(all(len({cols[i] for i in e})>1 for e in edges),'palette')
            count+=1
    print('Successful palette choices',count)


def scan_check():
    # Exhaust both outcomes of each active trial on two intersecting triples.
    # A retirement cutoff exercises the skipped-site accounting.
    from collections import defaultdict
    mu=Q(1,4)
    lines0=[(0,1,3),(2,3,4)]
    for limit in [Q(5,4),Q(2)]:
        total=defaultdict(Q)
        def walk(i,w,selected,prob):
            if i==5:
                require(all(len(set(f)&selected)<=2 for f in lines0),'scan')
                total['paths']+=1
                total['mass']+=prob
                for j,a in enumerate(w):
                    total[j]+=a*prob
                return
            if not 0<w[i]<limit:
                walk(i+1,w,selected,prob)
                return
            q=mu*w[i]
            for bit in (0,1):
                new=w[:]
                for f in lines0:
                    if i in f and len(set(f)&selected)==1:
                        for j in f:
                            if j>i and 0<w[j]<limit:
                                new[j]*=(1-bit)/(1-q)
                walk(i+1,new,selected|({i} if bit else set()),prob*(q if bit else 1-q))
        walk(0,[Q(1)]*5,set(),Q(1))
        require(total['mass']==1 and all(total[j]==1 for j in range(5)),'weights')
        print('Scan cutoff',limit,'paths',total['paths'],'all frozen means one')


if __name__=='__main__':
    endpoints()
    overlap()
    palette()
    scan_check()
    scoring()
    line_geometry()
    prediction()
    obstruction()
    swap_check()
    groups_check()
    occupancy()
    colour_check()
