"""Exact finite checks for Sections 6--8. Run with Python 3.10 or later.
These examples test identities and one-sided bounds, not asymptotic claims.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations, permutations
from math import gcd, factorial
from check_convex import check, collinear, direction, families


def grid_edges(points):
    return [frozenset(e) for e in combinations(range(len(points)),3)
            if collinear(*(points[i] for i in e))]


def rank_records(edges, n, m):
    # Compare the first event in a growing prefix with direct enumeration
    # at the prescribed ranks of the three vertices of the completed edge.
    V = set(range(n))
    links = [[e for e in edges if a in e] for a in range(n)]
    direct = Counter()
    ambiguous = later_partner = successful = 0
    for order in permutations(range(n)):
        rank = {x:i+1 for i,x in enumerate(order)}
        seen = set(order[:m])
        alive = {a for a in seen if not any(e<=seen for e in links[a])}
        for y in order[m:]:
            seen.add(y)
            for a in list(alive):
                made = [e for e in links[a] if e<=seen]
                if not made:
                    continue
                alive.remove(a)
                check(all(y in e for e in made),'first completion')
                if len(made)>1:
                    ambiguous+=1
                    continue
                b, = made[0]-{a,y}
                if rank[b]>m:
                    later_partner+=1
                    continue
                successful+=1
                direct[a,b,y,rank[a],rank[b],rank[y]]+=1
    predicted = Counter()
    for e in edges:
        for a,b,y in permutations(e):
            for j in range(m+1,n+1):
                # j-3 other vertices precede y, each subset equally likely.
                count = sum(not any(f<=e.union(S) for f in links[a] if f!=e)
                            for S in combinations(V-e,j-3))
                for i,h in permutations(range(1,m+1),2):
                    predicted[a,b,y,i,h,j]=count*factorial(j-3)*factorial(n-j)
    check(direct==predicted,'rank records')
    print('Permutations, rank cells, successes, ties, later companions:',
          factorial(n),len(predicted),successful,ambiguous,later_partner)


def forced():
    # Two specified disjoint triples in the 3 by 3 grid. The first cutoff
    # precedes the second. Force every prescribed vertex present in the
    # conservative test, including the second arrival at the first cutoff.
    V=set(range(9))
    E=grid_edges(list(product(range(3),repeat=2)))
    denom=17
    rates=(Q(1,denom),Q(2,denom))
    avoided={}
    for e in E:
        for a in e:
            for p in rates:
                tot=Q(0)
                for bits in product((0,1),repeat=8):
                    S={i for i,t in zip(sorted(V-{a}),bits) if t}|{a}
                    if not any(f<=S for f in E if a in f and f!=e):
                        tot+=p**sum(bits)*(1-p)**(8-sum(bits))
                avoided[a,e,p]=tot
    count=positive=strict=0
    for e,f in permutations(E,2):
        if e&f:
            continue
        W=e|f
        rest=sorted(V-W)
        for a,b in product(e,f):
            links=[[g for g in E if x in g and g!=h] for x,h in ((a,e),(b,f))]
            risk=sum(rates[i]**len(g-W) for i,x in enumerate((a,b))
                     for g in links[i] if len(g&W)>1)
            bound=max(0,1-risk)*avoided[a,e,rates[0]]*avoided[b,f,rates[1]]
            safe=loose=0
            # The ordinary test leaves the second arriving vertex absent
            # until cutoff two. Use a fixed valid choice for this vertex.
            y=min(f-{b})
            for lab in product(range(3),repeat=len(rest)):
                S=[W|{j for j,t in zip(rest,lab) if t<=i} for i in (0,1)]
                def success():
                    return not any(g<=S[i] for i in (0,1) for g in links[i])
                weight=(denom-2)**lab.count(2)
                safe+=weight*success()
                S[0]=S[0]-{y}
                loose+=weight*success()
            check(bound<=Q(safe,denom**len(rest))<=Q(loose,denom**len(rest)),
                  'forced lower bound',a,b)
            count+=1
            positive+=bound>0
            strict+=safe<loose
    check(positive and strict,'vacuous bound')
    print('Pairs of records, positive bounds, strict restrictions:',count,positive,strict)


def geometry():
    centres=atoms=0
    for n in range(2,7):
        for points in families(n):
            for a in points:
                direct=Counter()
                rays=Counter()
                for b in points:
                    if b!=a:
                        v,s,g=direction(a,b)
                        rays[v,s]+=1
                        check(tuple(a[i]+s*g*v[i] for i in range(2))==b,'direction')
                same=opp=0
                for b,y in permutations(points,2):
                    if a in (b,y) or not collinear(a,b,y):
                        continue
                    direct[y]+=1
                    v,s,g=direction(a,y)
                    if direction(a,b)[1]==s:
                        same+=1
                    else:
                        opp+=1
                check(same==sum(m*(m-1) for m in rays.values()),'same ray')
                check(opp==sum(m*rays[v,-s] for (v,s),m in rays.items()),'opposite')
                for y in points:
                    if y==a:
                        continue
                    v,s,g=direction(a,y)
                    check(direct[y]==rays[v,1]+rays[v,-1]-1,'marginal')
                    check(g==gcd(y[0]-a[0],y[1]-a[1]),'gcd')
                    atoms+=1
                centres+=1
    print('Centres and incoming-site marginal counts:',centres,atoms)


def groups():
    # Dual of K4, dual of K3,3, Fano plane, and a perfect matching.
    systems=[]
    for graph in (list(combinations(range(4),2)),
                  list(product(range(3),range(3,6)))):
        stars=[frozenset(i for i,e in enumerate(graph) if x in e)
               for x in sorted(set().union(*graph))]
        systems.append((len(graph),stars))
    systems.append((7,[frozenset((i,(i+1)%7,(i+3)%7)) for i in range(7)]))
    systems.append((6,[frozenset((0,1,2)),frozenset((3,4,5))]))
    tests=clean=paths=joint=0
    for index,(n,E) in enumerate(systems):
        V=set(range(n))
        links=[[f-{a} for f in E if a in f] for a in range(n)]
        d=len(links[0])
        groups={}
        for a,L in enumerate(links):
            check(len(L)==d and len(set().union(*L))==2*d,'regular')
            for sel in product(*L):
                groups.setdefault(frozenset(sel),set()).add(a)
        check(sum(map(len,groups.values()))==n*2**d,'mass')
        if index==0:
            check(Counter(map(len,groups.values()))=={1:12,4:3},'K4 dual')
        for size in range(n+1):
            for subset in combinations(V,size):
                tests+=1
                missing=set(subset)
                active=[C for C in groups if C<=missing]
                if any((missing-C)&({a}|set().union(*links[a]))
                       for C in active for a in groups[C]):
                    continue
                clean+=1
                for order in permutations(subset):
                    paths+=1
                    unseen=missing.copy()
                    for j in range(size+1):
                        present=V-unseen
                        truth=present-set().union(*(f for f in E if f<=present))
                        living=[C for C in active if C<=unseen]
                        predicted=set().union(*(groups[C] for C in living))
                        check(predicted==truth and len(truth)==sum(len(groups[C]) for C in living),
                              'cluster process',index,order,j)
                        if j<size:
                            y=order[j]
                            for C in living:
                                if y in C:
                                    joint+=len(groups[C])>1
                                    for a in groups[C]:
                                        check(sum(a in f and y in f and f<=(present|{y})
                                                  for f in E)==1,'unique completion')
                            unseen.remove(y)
    check(joint>0,'simultaneous deaths')
    print('Missing sets, clean sets, suffix orders, group losses:',tests,clean,paths,joint)


def conditional_missing():
    # Uniformity after forcing C, and the bound on loss of disjoint D.
    from math import comb
    cases=losses=nonzero=0
    for n in range(4,10):
        V=set(range(n))
        for d in (1,2):
            for m in range(2*d,n+1):
                for j in range(1,d+1):
                    C=frozenset(range(j))
                    sets=[frozenset(a) for a in combinations(V,m)]
                    mass=Counter()
                    D=[frozenset(range(j,j+h)) for h in range(1,d+1)]
                    loss=Counter()
                    for A in sets:
                        k=len(C-A)
                        weight=Q(1,len(sets)*comb(len(A-C),k))
                        for gone in combinations(A-C,k):
                            B=(A|C)-set(gone)
                            mass[B]+=weight
                            for F in D:
                                check(not F<=B or F<=A,'disjoint gain')
                                if F<=A and not F<=B:
                                    loss[F]+=weight
                    expected={A:Q(1,comb(n-j,m-j)) for A in sets if C<=A}
                    check(dict(mass)==expected,'conditional distribution')
                    cases+=1
                    for F in D:
                        a=Q(comb(m,len(F)),comb(n,len(F)))
                        check(loss[F]<=a*Q(d*d,m-d),'deletion cost')
                        nonzero+=loss[F]>0
                        losses+=1
    print('Conditional laws, loss bounds, nonzero losses:',cases,losses,nonzero)


if __name__=='__main__':
    conditional_missing()
    groups()
    rank_records(grid_edges(list(product(range(3),range(2)))+[(0,2)]),7,4)
    # Fano plane and two partially disjoint triples sharing a pair.
    rank_records([frozenset((i,(i+1)%7,(i+3)%7)) for i in range(7)],7,3)
    rank_records(list(map(frozenset,[(0,1,2),(0,1,3),(0,4,5),(2,4,6)])),7,3)
    forced()
    geometry()
