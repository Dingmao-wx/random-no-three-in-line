"""Finite checks for Sections 9 and 10 of the convex-domain draft.
Python 3.10+, no packages. These do not test the passage to a limit.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, gcd, log1p, sin, pi


def require(ok, *key):
    if not ok:
        raise AssertionError(key)


def triples(points):
    for i,j,k in combinations(range(len(points)),3):
        (a,b),(c,d),(e,f) = (points[x] for x in (i,j,k))
        if (a-c)*(b-f)==(a-e)*(b-d):
            yield i,j,k


def check_lists(table, n):
    total = sum(table.values())
    result = []
    for observation in (lambda z,b,y,t:y,lambda z,b,y,t:(b,y),
                        lambda z,b,y,t:(y,t),lambda z,b,y,t:(b,y,t)):
        mass = defaultdict(Counter)
        for record,v in table.items():
            mass[observation(*record)][record[0]]+=v
        success = []
        for m in range(1,n+1):
            best = low = high = 0
            for row in mass.values():
                weight = sum(row.values())
                chosen = sum(sorted(row.values(),reverse=True)[:m])
                if n<=9:
                    # Compare the top-m rule with arbitrary lists including
                    # zero-probability candidates.
                    exhaustive=max(sum(row[i] for i in A) for A in combinations(range(n),m))
                    require(chosen==exhaustive,'optimal',row,m)
                best += chosen
                low += sum(v for v in row.values() if v*m>=weight)
                high += sum(v for v in row.values() if v*m*4>=weight)
            require(low<=best and 4*best<=4*high+total,'list bound')
            success.append(Q(best,total))
        result.append(success)
    for a,b in ((0,1),(0,2),(1,3),(2,3)):
        require(all(x<=y for x,y in zip(result[a],result[b])),'more information')
    return result


def actual():
    points=list(product(range(3),repeat=2))
    edges=list(triples(points))
    n=len(points)
    free={}
    for mask in range(1<<n):
        marked=0
        for e in edges:
            bits=sum(1<<x for x in e)
            if mask&bits==bits:
                marked|=bits
        free[mask]=mask&~marked
    tab=Counter()
    for perm in permutations(range(n)):
        mask=last=rank=0
        for i,v in enumerate(perm,1):
            mask|=1<<v
            if free[mask]:
                last,rank=mask,i
        isolates=free[last]
        if isolates.bit_count()!=1 or rank==n:
            continue
        z=isolates.bit_length()-1
        y=perm[rank]
        partners=[b for b in perm[:rank] if b!=z and tuple(sorted((z,b,y))) in edges]
        if len(partners)==1:
            tab[z,partners[0],y,rank+1]+=1
    require(tab and sum(tab.values())<=factorial(n),'last')
    require((sum(tab.values()),len(tab))==(230400,100),'3x3 record counts')
    success=check_lists(tab,n)
    require([x[0] for x in success]==[Q(13,24),1,Q(133,240),1],'3x3 success')
    print('3x3 permutations, unique last records, record types:',
          factorial(n),sum(tab.values()),len(tab))
    print('Conditional exact one-guess probabilities (y, by, yt, byt):',
          ' '.join(str(x[0]) for x in success))


def reference():
    nrec=cuts=0
    for n in (3,4,5,6):
        points=list(product(range(n),repeat=2))
        all_orders=[t for e in triples(points) for t in permutations(e)]
        d=Counter((x,y) for x,_,y in all_orders)
        deg=Counter(x for x,_,_ in all_orders)
        sums=Counter()
        for z,b,y in all_orders:
            nrec+=1
            require(d[z,y]==d[b,y],'same line')
            require(Q(d[z,y],deg[y]) == Q(d[z,y],sum(d[i,y] for i in deg)),'one')
            require(sum(d[i,y]>=d[z,y] for i in deg)*d[z,y]<=deg[y],'rank')
            # Statistical experiment with a nonuniform prior on centres.
            sums[z,b,y]=(z+1)*2
        row=Counter()
        pair=Counter()
        for z,b,y in sums:
            row[z,y]+=1
            pair[b,y]+=1
        for z,b,y in sums:
            require(row[z,y]==d[z,y] and pair[b,y]==d[b,y],'reference posterior')
        # One mark independent of the triple, with two unequal masses.
        table={(z,b,y,t):w*t for (z,b,y),w in sums.items() for t in (1,3)}
        s=check_lists(table,len(points))
        require(s[:2]==s[2:],'independent mark')
        cuts+=4*len(points)
    print('Ordered reference triples, list sizes across experiments:',nrec,cuts)


def divisors():
    cases=shifts=0
    for n in (4,6,8):
        points=list(product(range(n),repeat=2))
        weight={x:(1+2*x[0]+x[1]) for x in points}
        def phi(d):
            return sum(gcd(d,i)==1 for i in range(1,d+1))
        for x,y in permutations(points,2):
            a,b=x[0]-y[0],x[1]-y[1]
            require(gcd(a,b)==sum(phi(d) for d in range(1,n)
                                  if a%d==0 and b%d==0),'gcd')
            cases+=1
        for d in range(1,n+1):
            residues=Counter()
            for (a,b),w in weight.items():
                residues[a%d,b%d]+=w
            for i,j in product(range(d),repeat=2):
                new=Counter()
                for (a,b),w in weight.items():
                    new[a+i,b+j]=w
                loss=sum(abs(weight.get(x,0)-new[x]) for x in set(weight)|set(new))
                change=sum(abs(residues[a%d,b%d]-residues[(a-i)%d,(b-j)%d])
                           for a,b in points)
                require(change<=((n+d-1)//d)**2*loss,'shift norm')
                shifts+=1
            for a,b in points:
                value=sum(residues[(a+i)%d,(b+j)%d] for i,j in product(range(d),repeat=2))
                require(value==sum(weight.values()),'residue average')
    print('Gcd expansions, translated residue bounds:',cases,shifts)


def disk():
    tests=0
    for x,y in product(range(-8,9),repeat=2):
        if x*x+y*y>=81:
            continue
        for a,b in ((1,0),(0,-1),(Q(3,5),Q(4,5))):
            u,v=Q(x,9),Q(y,9)
            den=(u-a)**2+(v-b)**2
            require(2*(1-u*a-v*b)/den==1+(1-u*u-v*v)/den,'Poisson')
            tests+=1
    # Third right derivative minus the left one for the one tangent term.
    # Passing to the full series requires the domination argument in Section 10.
    c=pi/(6*pi)**0.5
    def G(t):
        u=2*c*abs(sin(t))
        return log1p(u)-u+u*u/2
    errors=[]
    for h in (.01,.005,.0025,.00125):
        jump=sum(((-1)**(3-i))*comb(3,i)*(G(i*h)+G(-i*h)) for i in range(4))/h**3
        errors.append(abs(jump-4*(2*c)**3))
    require(all(a>b for a,b in zip(errors,errors[1:])) and errors[-1]<0.5,'third jump')
    print('Disk identities, last finite-difference absolute error:',tests,round(errors[-1],6))


if __name__=='__main__':
    actual()
    reference()
    divisors()
    disk()
