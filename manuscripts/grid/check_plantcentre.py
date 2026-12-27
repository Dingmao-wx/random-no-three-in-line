"""Finite checks for Section 18. Python 3.11+ uses Decimal.ln."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import combinations
from math import comb


def decimal(a):
    return D(a.numerator)/D(a.denominator)


def subsets(s):
    for j in range(len(s)+1):
        yield from map(frozenset,combinations(s,j))


def check(n,k,weights):
    pop = frozenset(range(n))
    total = sum(weights.values())
    h = [F(2*i+1,n) for i in range(n)]
    w = [decimal(a*F(k,n)) for a in h]
    counts = [0]*5
    mass, logmass, decision = {}, {}, {}
    tol = D('1e-49')
    for s in subsets(pop):
        z = sum(v for x,v in weights.items() if x<=s)
        mass[s] = z
        if not z:
            continue
        counts[0] += 1
        logmass[s] = D(z).ln()
        mu = {i:F(sum(v for x,v in weights.items() if x<=s and i in x),z) for i in s}
        q = sum(a*a for a in mu.values())/k
        decision[s] = int(q>F(1,2))
        drift = second = cost = D(0)
        for i in s:
            a = decimal(1-mu[i])
            if a:
                counts[1] += 1
                loss = logmass[s]-logmass[s-{i}]
                assert abs(loss+a.ln()) < tol
                drift += a*loss
                second += a*loss**2
                cost += decimal(mu[i])+a*a.ln()
            else:
                cost += 1
                counts[2] += 1
                assert not mass[s-{i}]
        assert second <= decimal(k*q)+tol
        assert abs(drift+cost-k)<tol
    for p in [F(1,9),F(2,5),F(4,5)]:
        for fixed in [False,True]:
            mean = second = pair = F(0)
            res = {}
            for x,weight in weights.items():
                a = pop-x
                probs = {}
                for noise in subsets(a):
                    j = len(noise)
                    if fixed:
                        if j != (n-k+1)//2:
                            continue
                        probs[noise] = F(1,comb(n-k,j))
                    else:
                        probs[noise] = p**j*(1-p)**(n-k-j)
                    y = k+(n-k)*p
                    assert y+sum(h[i]*((i in noise)-p) for i in a) == (
                        k+j+sum(h[i]-1 for i in noise)-p*sum(h[i]-1 for i in a))
                assert sum(probs.values()) == 1
                success = {b:prob for b,prob in probs.items() if decision[b|x]}
                r = sum(success.values(),F(0))
                pi = F(weight,total)
                mean += pi*r
                second += pi*r*r
                pair += pi*sum((u*v for u in success.values() for v in success.values()),F(0))
                res[x] = r
                counts[3] += 1
                if fixed:
                    continue
                for c in [0,1]:
                    # Test variance over noise conditional on the plant.
                    fun = {b:logmass[x|b]-c*sum(w[i] for i in b) for b in probs}
                    avg = sum(decimal(u)*fun[b] for b,u in probs.items())
                    var = sum(decimal(u)*(fun[b]-avg)**2 for b,u in probs.items())
                    energy = sum(decimal(u)*sum((fun[b]-fun[b-{i}])**2 for i in b)
                                 for b,u in probs.items())
                    assert var <= decimal(1-p)*energy+tol
                    counts[4] += 1
            assert pair == second
            assert second-mean*mean == sum(F(weights[x],total)*(r-mean)**2 for x,r in res.items())
            assert second-mean+F(1,4) == sum(F(weights[x],total)*(r-F(1,2))**2 for x,r in res.items())
            # The fixed-size calculation does not depend on p except for the score identity.
    return counts


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    trials = 0
    counts = [0]*5
    with localcontext() as ctx:
        ctx.prec = 65
        for n,k in [(4,1),(5,2),(6,3),(7,3),(8,5)]:
            edges = list(map(frozenset,combinations(range(n),k)))
            for kind in range(3):
                weights = {x:(1 if not kind else 1+(j*j+5*j)%13)
                           for j,x in enumerate(edges) if kind<2 or j%3==0}
                counts = [a+b for a,b in zip(counts,check(n,k,weights))]
                trials += 1
    print(trials,"priors with fixed-size and independent noise.")
    print(*counts,"(observations, deletion costs, forced rows, plant trials, variance bounds).")
    print("Score conversion and two-observation identities passed in exact rational arithmetic.")
    print("Log costs, reverse drift, second moments and conditional variance bounds passed using 65 digits and tolerance 1e-49.")


if __name__ == "__main__":
    main()
