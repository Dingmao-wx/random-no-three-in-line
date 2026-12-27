"""Independent, exact finite tests for the transversal manuscript."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, exp, fsum, log, prod, isqrt
from windows import Tilt, centre


def subsets(n):
    return [s for d in range(n+1) for s in combinations(range(n), d)]


def discrepancy(words, q):
    """Least allowed delta from the projection criterion."""
    n, k = len(words), len(words[0])
    gap = F(0)
    for S in subsets(k):
        counts = Counter(tuple(x[i] for i in S) for x in words)
        sq = sum(c*c for c in counts.values())
        gap = max(gap, F(q**len(S)*(sq-n), n*n)-1)
    return gap


def direct(words, q):
    """All positive row-size vectors. Enumerate samples, not pairs of words."""
    k = len(words[0])
    law = defaultdict(Counter)
    choices = [set(s) for s in subsets(q) if s]
    for R in product(choices, repeat=k):
        z = sum(all(x[i] in R[i] for i in range(k)) for x in words)
        law[tuple(map(len, R))][z] += 1
    gap = F(0)
    for lengths, counts in law.items():
        M = F(len(words)*prod(lengths), q**k)
        mean = F(sum(z*n for z, n in counts.items()), counts.total())
        fac = F(sum(z*(z-1)*n for z, n in counts.items()), counts.total())
        assert mean == M
        gap = max(gap, fac/M**2-1)
    return gap


def prefixes():
    for q, k in [(2,2), (3,3), (5,3)]:
        words = []
        for coeff in product(range(q), repeat=k):
            vals = tuple(sum(a*x**i for i,a in enumerate(reversed(coeff))) % q
                         for x in range(k))
            words.append(vals)
            assert discrepancy(words,q)==0
        assert len(set(words)) == q**k
        if q <= 3:
            assert all(direct(words[:j],q)==0 for j in range(1,len(words)+1))


def budget_check():
    # Arbitrary correlated law outside the row. Each vector counts the
    # multiplicities at the row before exposure. Compare with enumeration.
    cases = 0
    for q in range(4,10):
        for l in range(2, q//2+1):
            r = F(l,q)
            gam = F(q-l,l*(q-1))
            for a in range(1,9):
                outcomes = [tuple((i*h+a) % (1+a%4) for i in range(q)) for h in [1,2,3]]
                N = [sum(ns) for ns in outcomes]
                C = F(sum(x*(x-1) for ns in outcomes for x in ns), len(outcomes))
                M = r*F(sum(N),len(N))
                V = sum((r*t-M)**2 for t in N)/len(N)
                zs = [sum(ns[i] for i in S) for ns in outcomes
                      for S in combinations(range(q),l)]
                fac = F(sum(x*(x-1) for x in zs), len(zs))
                assert (1-gam)*(M*M+V-r*M)+(r-r*r*(1-gam))*C==fac
                Delta = r*M+max(0,fac-M*M)+M*M/l
                assert V+r*C<=2*Delta
                cases += 1
    print(cases, "one-row factorial identities and budgets checked.")


def tilts():
    for q in [5,11,41]:
        k = q
        for p in [.12,.42,.91]:
            a = ((q-1)//2)*log(q)
            law = Tilt(k,q,a,p)
            for t in [0,.25,.5,1,2]:
                wt = [(i,comb(q,i)*p**i*(1-p)**(q-i)*(i/(q*p))**t)
                      for i in range(1,q+1)]
                b = fsum(v for i,v in wt)
                mu = fsum(log(i)*v for i,v in wt)/b
                V = fsum((log(i)-mu)**2*v for i,v in wt)/b
                ref = (t*law.log_m+k*log(b), a+k*(mu-log(q)), k*V)
                assert max(abs(x-y) for x,y in zip(ref,law.cumulants(t)))<1e-10
        for j in [0,1]:
            pc = centre(k,q,a,j)
            assert abs(Tilt(k,q,a,pc).cumulants(j)[1]) < 1e-9
    print("45 tilt comparisons and 6 centre equations checked.")


if __name__ == "__main__":
    words = list(product(range(2),repeat=3))
    positive = 0
    for S in subsets(8)[1:]:
        family = [words[i] for i in S]
        gap = discrepancy(family, 2)
        assert gap == direct(family, 2)
        positive += int(gap>0)
    print(f"255 binary families checked, {positive} need a positive discrepancy.")
    prefixes()
    print("156 polynomial prefixes pass the projection test.")
    budget_check()
    tilts()
    for q in [101, 401, 1601, 64007]:
        assert all(q % i for i in range(2,isqrt(q)+1))
