"""Check the variance example of Section 9 independently by enumeration."""
from fractions import Fraction as Q
from decimal import Decimal, localcontext
from itertools import combinations


def check(l):
    n = 2**l-1
    edges = [sum(1 << (v-1) for v in (x,y,x^y))
             for x,y in combinations(range(1,n+1),2) if x^y > y]
    assert len(edges)*6 == n*(n-1)
    counts = [0]*(n+1)
    sq = [0]*(n+1)
    for mask in range(1<<n):
        isolated = mask
        for e in edges:
            if mask & e == e:
                isolated &= ~e
        j = mask.bit_count()
        counts[j] += isolated.bit_count()
        sq[j] += isolated.bit_count()**2
    # Both identities are polynomial in p of degree at most n.
    for k in range(1,n+2):
        p = Q(k,n+2)
        a = (1-p*p)**((n-1)//2)
        q = (1-p)*(1-4*p*p+4*p**3-p**4)**((n-3)//4)
        law = [p**i*(1-p)**(n-i) for i in range(n+1)]
        mean = sum(x*y for x,y in zip(law,counts))
        var = sum(x*y for x,y in zip(law,sq))-mean**2
        assert mean == n*p*a
        assert var == n*p*(a-p*a*a+(n-1)*p*(q-a*a))
    print('Host',n,'sites,',len(edges),'triples,',1<<n,'subsets,',n+1,'biases passed')


def show():
    with localcontext() as ctx:
        ctx.prec = 55
        print('z   exact normalized variances at l = 10, 20, 30   limit')
        for z in map(Decimal,['0.5','1.0','1.5']):
            values = []
            for l in [10,20,30]:
                n = 2**l-1
                m = round(z*Decimal(n).sqrt())
                p = Decimal(m)/n
                a = (1-p*p)**((n-1)//2)
                q = (1-p)*(1-4*p*p+4*p**3-p**4)**((n-3)//4)
                values.append(a-p*a*a+(n-1)*p*(q-a*a))
            alpha = (-z*z/2).exp()
            values.append(alpha+(z**4-z**2)*alpha**2)
            print(z,*(format(v,'.9f') for v in values))


if __name__ == '__main__':
    for l in range(2,5):
        check(l)
    show()
