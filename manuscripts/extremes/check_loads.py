"""Independent finite checks of the density, charge and plane identities."""
from collections import Counter
from itertools import combinations, product
from fractions import Fraction as Q
from math import comb
from random import Random
from grid_density import density, grid_lines, verify


def check(ok,*where):
    if not ok:
        raise AssertionError(where)


def brute(points):
    # Enumerate via determinants instead of the primitive direction code.
    n=len(points)
    masks=[]
    for i,j,k in combinations(range(n),3):
        (a,b),(c,d),(e,f)=(points[x] for x in (i,j,k))
        if (a-c)*(b-f)==(a-e)*(b-d):
            masks.append((1<<i)|(1<<j)|(1<<k))
    best=Q(0)
    for w in range(1,1<<n):
        total=sum(w&m==m for m in masks)
        if total>best*w.bit_count():
            best=Q(total,w.bit_count())
    return best,len(masks)


def grids():
    square=list(product(range(3),repeat=2))
    cases=[[x for i,x in enumerate(square) if m>>i&1] for m in range(1,512)]
    rng=Random(98578)
    cases.extend(rng.sample(list(product(range(-2,3),repeat=2)),rng.randint(6,13))
                 for _ in range(75))
    cases.append(list(product(range(4),repeat=2)))
    proper=tests=0
    for points in cases:
        blocks=list(grid_lines(points))
        n=len(points)
        z,w,flow=density(n,blocks)
        direct,count=brute(points)
        check(z==direct,'density',points,z,direct)
        check(sum(comb(len(F),3) for F in blocks)==count,'line total')
        proper+=z*n>count
        tests+=(1<<n)-1
        if z>0:
            corrupt=flow.copy()
            corrupt[0]=-1
            try:
                verify(n,blocks,z,w,corrupt)
            except ValueError:
                pass
            else:
                raise AssertionError('invalid flow accepted')
    check(proper>0,'proper subset')
    print('Domains, nonempty subsets, strict density gains:',len(cases),tests,proper)


def charges():
    # Arbitrary allocations, asymmetric pieces, and nonuniform mass.
    count=mixed=0
    rng=Random(107)
    for n in range(3,15):
        for trial in range(35):
            load=[0]*n
            for edge in combinations(range(n),3):
                x,y=sorted([rng.randrange(13),rng.randrange(13)])
                for i,share in zip(edge,[x,y-x,12-y]):
                    load[i]+=share
            J=rng.randrange(1,14)
            buckets={}
            for i,w in enumerate(load):
                buckets.setdefault(w*J//(12*n*n),[]).append(i)
            u=6
            z=left=right=0
            for P in buckets.values():
                mean=Q(sum(load[x] for x in P),12*len(P))
                check(all(abs(Q(load[x],12)-mean)<=Q(n*n,J) for x in P),'bin')
                h=sum(rng.randrange(15) for x in P)
                value=min(u*len(P),h)
                z+=value
                left+=6*mean*value
                right+=(6*mean+3*n)*h
            check(z**3<=u*u*(left+3*n*z)<=u*u*right,'ordered cube')
            count+=1
            mixed+=len(buckets)>1
    print('Load allocations, nontrivial partitions:',count,mixed)


def planes():
    # F_{q^2}=F_q[u]/(u^2-D) with an odd prime q and nonsquare D.
    modes=cosets=0
    for q,D in ((3,2),(5,2),(7,3)):
        check(all(i*i%q!=D for i in range(q)),'nonsquare')
        scalars=list(product(range(q),repeat=2))
        nonzero=scalars[1:]
        dirs=[(1,j) for j in range(q)]+[(0,1)]
        used=set()
        selected=scalars[:min(q*q,2*q+1)]
        for a,b in scalars:
            def embed(x,y):
                return x,y,(a*x+D*b*y)%q,(a*y+b*x)%q
            vectors={embed(x,y) for x,y in nonzero}
            check(not used.intersection(vectors),'directions meet')
            used.update(vectors)
            generated={embed(i*x%q,i*y%q) for x,y in dirs for i in range(1,q)}
            check(vectors==generated and all(v[:2]!=(0,0) for v in vectors),'line count')
            cosets+=len(vectors)
        # Each plane contributes q^2-1 on trivial characters and -1 otherwise.
        # Count zero dot products directly without complex floating point.
        kernel=[(x,y,(a*x+D*b*y)%q,(a*y+b*x)%q)
                for a,b in selected for x,y in nonzero]
        for i,j,k,l in product(range(q),repeat=4):
            if not any((i,j,k,l)):
                continue
            hist=Counter((i*x+j*y+k*z+l*w)%q for x,y,z,w in kernel)
            check(len({hist[t] for t in range(1,q)})==1,'nonzero residues')
            check(hist[0]-hist[1] in (-len(selected),q*q-len(selected)),'character')
            modes+=1
    print('Nonzero plane vectors, nonconstant modes:',cosets,modes)


if __name__=='__main__':
    grids()
    charges()
    planes()
