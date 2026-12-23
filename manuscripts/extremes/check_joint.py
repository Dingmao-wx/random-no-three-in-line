"""Exact finite checks of the joint counting argument (standard library).
No asymptotic statement is inferred from these small instances.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb
from random import Random


def check(ok,*where):
    if not ok:
        raise AssertionError(where)


def anchors():
    # Uniform unordered labelled objects on a six-site linear system.
    # All positions of a prefix compete to be the unique anchor.
    blocks = [{0,1,2,3},{0,4,5}]
    m = 5
    rng = Random(730)
    prefixes = contributions = collisions = multiple = 0
    for h in (1,2,3):
        family=set()
        for support in combinations(range(6),m):
            rows=[dict(zip(support,colors)) for colors in product(range(2),repeat=m)]
            good=[row for row in rows if all(
                sum(row[x]==a for x in line.intersection(support))<=2
                for line in blocks for a in (0,1))]
            for _ in range(33):
                selected=[rng.choice(good) for _ in range(h)]
                family.add(tuple((x,tuple(r[x] for r in selected)) for x in support))
        occ=[Counter() for _ in range(m+1)]
        for obj in family:
            for j in range(m+1):
                occ[j].update(combinations(obj,j))

        def law(prefix):
            j=len(prefix)
            answer={}
            for x in range(6):
                if any(a==x for a,_ in prefix):
                    continue
                for z in product(range(2),repeat=h):
                    key=tuple(sorted((*prefix,(x,z))))
                    count=occ[j+1][key]
                    if count:
                        answer[x,z]=Q(count,(m-j)*occ[j][prefix])
            check(sum(answer.values())==1,'prediction',prefix)
            return answer
        for i in range(1,m-1):
            total=last=Q(0)
            for pre,npre in occ[i].items():
                prefixes+=1
                weight=Q(npre,len(family)*comb(m,i))
                p=law(pre)
                for y,z in permutations(p,2):
                    if y[0]==z[0]:
                        continue
                    line=next((F for F in blocks if {y[0],z[0]}<=F),set())
                    old=[x for x in pre if x[0] in line]
                    if len(old)!=1:
                        collisions+=len(old)>1
                        continue
                    x=old[0]
                    count=sum(a==b==c for a,b,c in zip(x[1],y[1],z[1]))
                    if count:
                        check(not occ[i+2][tuple(sorted((*pre,y,z)))],'failed exclusion')
                        contributions+=1
                        multiple+=count>1
                        total+=weight*p[y]*p[z]
            for pre,npre in occ[i-1].items():
                weight=Q(npre,len(family)*comb(m,i-1))
                for x,px in law(pre).items():
                    p=law(tuple(sorted((*pre,x))))
                    for y,z in permutations(p,2):
                        sites={x[0],y[0],z[0]}
                        if len(sites)!=3:
                            continue
                        if not any(sites<=F and all(a not in F for a,_ in pre) for F in blocks):
                            continue
                        if any(a==b==c for a,b,c in zip(x[1],y[1],z[1])):
                            last+=weight*px*p[y]*p[z]
            check(total==i*last,'anchor symmetry',h,i,total,last)
    check(multiple>0 and collisions>0,'no competing labels')
    print('Prefixes, charged pairs, multiple matches, rejected old-block pairs:',
          prefixes,contributions,multiple,collisions)


def correction():
    # Weights on (site, label vector) need not form a probability law:
    # all terms in the correction are homogeneous of degree three.
    rng=Random(117)
    cases=charged=mixed=allheavy=0
    for b,h in ((2,2),(2,3),(2,4),(3,3),(3,5)):
        for _ in range(30):
            start=Counter()
            for i in range(17):
                start[(rng.randrange(4),tuple(rng.randrange(b) for _ in range(h)))]+=rng.randrange(1,21)
            reduced={x:rng.randrange(v+1) for x,v in start.items()}
            delta=rng.choice([Q(1,3),Q(2,3),Q(3,4),Q(4,5)])
            u=max(sum(v for (_,z),v in reduced.items() if z[j]==c)
                  for j in range(h) for c in range(b))
            earlier=Counter()
            pair=Counter()
            for (site,z),v in start.items():
                for j in range(h):
                    earlier[site,j,z[j]]+=v
                    for l in range(j):
                        pair[site,l,z[l],j,z[j]]+=v
            heavy=set()
            for site,z in start:
                for j in range(1,h):
                    if any(pair[site,l,z[l],j,z[j]]>=delta*earlier[site,l,z[l]] for l in range(j)):
                        heavy.add(((site,z),j))
            loss=Counter()
            for x,y,z in product(reduced,repeat=3):
                w=reduced[x]*reduced[y]*reduced[z]
                if not w:
                    continue
                hits=[j for j,(a,b1,c) in enumerate(zip(x[1],y[1],z[1])) if a==b1==c]
                for j in hits[1:]:
                    charged+=1
                    loss[j]+=w
                    H=sum((a,j) in heavy for a in (x,y,z))
                    mixed+=0<H<3
                    allheavy+=H==3
            for j in range(1,h):
                heavy_cube=sum(sum(v for x,v in reduced.items() if
                                         (x,j) in heavy and x[1][j]==a)**3 for a in range(b))
                check(loss[j]<=heavy_cube+3*j*delta*u*u*sum(start.values()),'heavy correction')
                cases+=1
    check(mixed and allheavy,'heavy branch')
    print('Corrections, charged matches, mixed, all heavy:',cases,charged,mixed,allheavy)


def partitions():
    # Check the division by q! and the best-permutation bound independently.
    points=list(product(range(3),repeat=2))
    lines=[t for t in combinations(range(9),3)
           if sum(points[t[i]][0]*(points[t[(i+1)%3]][1]-points[t[(i+2)%3]][1])
                  for i in range(3))==0]
    groups=pairs=0
    for s in range(3,10):
        for S in combinations(range(9),s):
            rows=[t for t in lines if set(t)<=set(S)]
            if not rows:
                continue
            legal=[z for z in product(range(2),repeat=s)
                   if all(len({z[S.index(i)] for i in t})>1 for t in rows)]
            rep={tuple(a^z[0] for a in z) for z in legal}
            check(legal and 2*len(rep)==len(legal),'orbit')
            groups+=1
            for x,y in combinations(rep,2):
                count=Counter(zip(x,y))
                diag=sum(a==b for a,b in zip(x,y))
                err=sum(abs(4*count[c]-s) for c in product(range(2),repeat=2))
                check(4*max(diag,s-diag)<=2*s+err,'permutation')
                pairs+=1
    print('Two-colour supports, distinct partition pairs:',groups,pairs)


if __name__=='__main__':
    anchors()
    correction()
    partitions()
