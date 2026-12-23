"""Independent finite checks of the revision 2 arguments. Standard library only."""
from collections import Counter
from fractions import Fraction as Q
from math import comb, exp, fsum, isqrt, log1p, prod
from pathlib import Path
import sys

if not Path(__file__).with_name('check_conditioning.py').exists():
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from check_conditioning import check, grid_edges, masks, tables


def fibres(n, edges, r):
    # p=1/(r+1), w=1/r. All d_x below are multiplied by scale.
    scale = r**n
    vertices = (1<<n)-1
    core, avail = tables(n, edges)
    kept, d, groups = {}, {}, {}
    rank = max(map(int.bit_count, edges), default=1)
    for s in range(1<<n):
        groups.setdefault(core[s], []).append(s)
        kept[s] = [e & ~s for e in edges if e & ~s and not (e & ~s & ~avail[s])]
        check(all(f.bit_count()>=2 for f in kept[s]), 'residual singleton')
        d[s] = max((scale//r + sum(scale//r**(f.bit_count()-1)
                                  for f in kept[s] if f & x)
                    for x in masks(avail[s],1)),default=scale//r)
    repeated = 0
    for D, samples in groups.items():
        v = avail[D]
        F = kept[D]
        repeated += len(F)!=len(set(F))
        x = v
        allowed = set()
        while True:
            if not any(f & x == f for f in F):
                allowed.add(D|x)
            if x==0:
                break
            x = (x-1) & v
        check(allowed==set(samples),'compatible sets',D)
        law = {s:r**(v.bit_count()-(s^D).bit_count()) for s in samples}
        Z = sum(law.values())
        # Harris lower bound for acceptance, with multiplicities.
        den = [(1+r)**f.bit_count() for f in F]
        check(Z*prod(den)>=(1+r)**v.bit_count()*prod(t-1 for t in den),'partition')
        for y in masks(v,1):
            dy = scale//r + sum(scale//r**(f.bit_count()-1) for f in F if f & y)
            loss = sum(weight for s,weight in law.items() if not avail[s] & y)
            check(loss*scale<=Z*dy,'loss probability')
        decline = sum(weight*max(0,d[D]-d[s]) for s,weight in law.items())
        check(decline*scale<=rank*Z*d[D]**2,'lost weight')
        if 8*rank*d[D]<=scale:
            success = sum(weight for s,weight in law.items()
                          if 2*d[s]>=d[D] and
                          (v.bit_count()-avail[s].bit_count())*scale<=4*v.bit_count()*d[D])
            check(2*success>=Z,'simultaneous persistence')
    return len(groups),repeated


def mixed_moments(n, edges, q):
    # Exact integer comparison, p=1/4, marks of mean u=b/64.
    # x may be occupied in A_x. All factors for a common x share one mark.
    V=(1<<n)-1
    core, avail=tables(n,edges)
    bits=list(masks(V,1))
    states=range(V+1)
    wt=[3**(n-s.bit_count()) for s in states]
    ok=[avail[s] | (s^core[s]) for s in states]
    bound=[]
    for k in range(1,min(q,n)+1):
        largest=max(sum(wt[s] for s in states if ok[s]&t==t) for t in masks(V,k))
        bound.append(next(b for b in range(65) if b**k*4**n>=largest*64**k))
    b=max(bound)
    marks=[b**s.bit_count() * (64-b)**(n-s.bit_count()) for s in states]
    actual=thinned=0
    for s in states:
        rows=[]
        L=[]
        for y in bits:
            row=0
            for e in edges:
                if e&y:
                    for z in masks(e&s&~y,1):
                        row |= e^y^z
            rows.append(row)
            L.append((row&ok[s&~y]).bit_count())
        actual+=wt[s]*sum(t*t for t in L)**(q//2)
        thinned+=wt[s]*sum(marks[v]*sum((row&v).bit_count()**2 for row in rows)**(q//2)
                          for v in states)
    check(actual*64**n*3**q<=4**q*thinned,'thinning cost')
    check(actual>0 and thinned>0,'nonvacuous')
    return b,Q(actual*64**n,thinned)


def variance_check(n, edges):
    # Tensorization step before Holder, for both signs, centered U times 4^n.
    _,avail=tables(n,edges)
    states=range(1<<n)
    values=[a.bit_count() for a in avail]
    mass=[3**(n-s.bit_count()) for s in states]
    den=4**n
    mean=sum(v*m for v,m in zip(values,mass))
    bits=list(masks((1<<n)-1,1))
    delta=[[abs(values[s]-values[s^x])*den for x in bits] for s in states]
    V4=[sum(t*t for t in row) for row in delta]
    J=[max(row) for row in delta]
    for sign in (1,-1):
        X=[max(0,sign*(v*den-mean)) for v in values]
        for q in range(3,9):
            lhs=sum(mass[s]*X[s]**q for s in states)
            rhs4=q*sum(mass[s]*(X[s]+J[s])**(q-2)*V4[s] for s in states)
            old=sum(mass[s]*X[s]**(q-1) for s in states)
            check(max(0,4*lhs-rhs4)**(q-1)*den<=4**(q-1)*old**q,'entropy',q)
    return 12


def multiplicity():
    # Two available sites, both remaining sites present.
    edges=[0b0111,0b1011]
    s=0b1100
    core,avail=tables(4,edges)
    check(avail[s]==0b0011,'witness')
    W=sum(bool(e&1 and e&2) for e in edges)
    L=int(any(e&s for e in edges))
    T=sum(sum(bool((e&1) and (e&x)) for e in edges)
          for x in masks((s^core[s]) | avail[s],1) if x!=1)
    w=Q(1,8)
    exact=w+W*w
    naive=w+w*L+w*w*T
    check(naive<exact<=w+W*w*L+w*w*T,'multiplicity correction')
    return naive,exact


def barrier():
    # Exact finite comparison of both no-singleton bounds, including
    # arrangements where a single main vertex supports a bridge.
    cases=0
    for main,g in [(5,1),(5,2),(6,2),(7,3)]:
        n=main+3*g
        edges=list(masks((1<<main)-1,3))
        for i in range(main,n,3):
            edges.extend((7<<i, (3<<i)|1))
        D,_=tables(n,edges)
        w=Q(1,5)
        raw=sum(w**s.bit_count() for s in range(1<<n) if s==D[s])
        check((1+w)**main-1-main*w-comb(main,2)*w**2<=raw<=
              (1+w)**main*(1+3*w*w+w**3)**g, 'independent bound')
        for m in range(3,main):
            count=sum(s==D[s] for s in masks((1<<n)-1,m))
            z=Q(m,main-m)
            check(comb(main,m)<=count<=comb(main,m)*(1+3*z*z+z**3)**g,'fixed bound')
            cases+=1
    print('Fixed-size bound cases:',cases)
    # theta=1. Collapse the no-hit product in log space.
    # These values concern the no-hit event, not the entire target.
    for m in (100,1000,10000,100000):
        n=m*m
        s=3*(isqrt(m**3)//3)
        log0=fsum(log1p(-s/(n-i)) for i in range(m))
        a=exp(log0+s/m)
        k=round(s/m)
        refill=exp(fsum(log1p(-s/(n-m+k-i)) for i in range(k)))
        print('m, normalized no-hit probability, no-hit refill at rounded mean:',
              m,round(a,7),round(refill,7))
    check(abs(a-exp(-0.5))<0.01 and abs(refill-exp(-1))<0.01,'scale')


if __name__=='__main__':
    barrier()
    count=duplicates=0
    for mask in range(1<<15):
        k,b=fibres(4,[i+1 for i in range(15) if mask>>i&1],3)
        count+=k
        duplicates+=b
    print('Four sites: covered parts, with repeated residual sets:',count,duplicates)
    check(duplicates>0,'test includes repeated sets')
    print('Multiplicity witness, naive upper bound and actual weight:',multiplicity())
    grid=grid_edges(3)
    fano=[sum(1<<((t+i)%7) for i in (0,1,3)) for t in range(7)]
    for n,edges in [(9,grid),(7,fano),(4,[7,11]),(6,[1,6,28,60,54,63])]:
        print('Sites, small-activity fibres, entropy checks:',n,fibres(n,edges,256),variance_check(n,edges))
    for n,edges in [(9,grid),(7,fano),(4,[7,11])]:
        for q in (2,4,6):
            print('Sites, moment, mark numerator, moment ratio:',n,q,*mixed_moments(n,edges,q))
