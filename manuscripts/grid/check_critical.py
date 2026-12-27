"""Critical-grid exponent calculator and exact finite checks (Python 3.10+).

Inputs A and C are the log count at a typical profile and the score
variance parameter in (14.1). The calculator returns leading LOG terms.
It does not solve for the variational minimizer or give finite-size bounds.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
import argparse
import sys


def quadratic(A, C, r=0, offset=0):
    """Minimize x*A + x*x*C/2 + (1-x)*offset on [r,1]."""
    A, C, r, offset = map(Q, (A, C, r, offset))
    if C <= 0 or not 0 <= r <= 1:
        raise ValueError("need C > 0 and 0 <= r <= 1")
    x = max(r, min(Q(1), (offset-A)/C))
    return x, x*A+x*x*C/2+(1-x)*offset


def rates(A, C, order=0, log_cost=0):
    A, C, log_cost = map(Q, (A, C, log_cost))
    G = A+C/2
    x, hit = quadratic(A,C)
    y, moment = quadratic(A,C,order)
    cap = G+log_cost
    test = (quadratic(A,C,0,cap)[1] if cap >= 0 else cap+hit)-G
    return dict(hit_arg=x, log_hit=hit, moment_arg=y, log_moment=moment,
                log_risk=test, log_exact_recovery=hit-G, planted_log_count=max(0,A+C))


def check_algebra():
    cases = 0
    for A,C,r,l in product([Q(i,4) for i in range(-20,21)],
                           [Q(1,2),Q(1),Q(2),Q(4)],
                           [Q(i,8) for i in range(9)], [0,Q(1,3),1,5]):
        x,value = quadratic(A,C,r)
        a = A+x*C
        assert value == a-x*x*C/2-(1-r)*max(a,0)
        y,cap = quadratic(A,C,0,l)
        b = A+y*C
        assert cap == b-y*y*C/2-max(b-l,0)
        g = A+C/2
        z = rates(A,C,r)
        assert z['log_hit'] == (0 if A >= 0 else g if A <= -C else -A*A/(2*C))
        assert z['log_risk'] == (-C/8 if g >= 0 else z['log_hit'])
        assert z['log_exact_recovery'] <= 0
        for bit in [0,1]:
            B = Q(1,3)
            chi = C/B+bit
            F = A+chi*B/2
            assert 2*F-2*bit*B+chi*B-(2-x)**2*C/2 == 2*a-x*x*C/2
            assert g-(1-x)**2*C/2 == a-x*x*C/2
        cases += 1
    print(cases, "rational saddle, cap, penalty and risk comparisons passed.")


def legal(X):
    for i,j,k in combinations(sorted(X),3):
        a,b = divmod(i,3)
        c,d = divmod(j,3)
        e,f = divmod(k,3)
        if (a-c)*(b-f) == (a-e)*(b-d):
            return False
    return True


def check_grid():
    v = range(9)
    allsets = [frozenset(i for i in v if m >> i & 1) for m in range(512)]
    cases = 0
    for k in [2,3,4,5,6]:
        fam = [s for s in allsets if len(s)==k and legal(s)]
        assert fam
        counts = {s:[x for x in fam if x<=s] for s in allsets}
        for size in range(k,10):
            for fixed in [False, True]:
                p = Q(size,9)
                law = {s:(Q(1,comb(9,size)) if fixed else p**len(s)*(1-p)**(9-len(s)))
                       for s in allsets if (not fixed or len(s)==size)}
                assert sum(law.values()) == 1
                m = sum(prob * len(counts[s]) for s,prob in law.items())
                pi = Q(comb(size,k),comb(9,k)) if fixed else p**k
                assert m == len(fam)*pi
                hit = sum(prob for s,prob in law.items() if counts[s])
                recovery = Q(0)
                for s,prob in law.items():
                    edges = counts[s]
                    if not edges:
                        continue
                    z = len(edges)
                    recovery += prob*z/m * Q(1,z)
                    freq = [sum(i in e for e in edges) for i in v]
                    pair = sum(len(x&y) for x in edges for y in edges)
                    assert pair == sum(f*f for f in freq)
                    assert k-Q(pair,z*z)==sum(Q(f,z)*(1-Q(f,z)) for f in freq)
                assert recovery == hit/m
                for cost in [Q(1,5),Q(1),Q(9,2)]:
                    risk = sum(prob*min(cost,len(counts[s])/m) for s,prob in law.items())
                    assert risk == sum(prob*min(cost*m,len(counts[s])) for s,prob in law.items())/m
                    # A count restricted to one band and to a proper subfamily.
                    for threshold in [1,4,7]:
                        u = {s:sum(0 not in e for e in counts[s]) if len(s)>=threshold
                             else 0 for s in law}
                        first = sum(prob*u[s] for s,prob in law.items())
                        second = sum(prob*u[s]**2 for s,prob in law.items())
                        assert risk*m*(first+second/(cost*m)) >= first**2
                cases += 1
    print(cases, "exact 3x3 sampling laws passed, including posterior and capped-count identities.")


def check_tilt():
    # Conditional fixed-size law on remaining sites after forcing a set.
    # Check each ordered inclusion via the largest/smallest weight ratio.
    n = 7
    weights = [Q(10+i,10) for i in range(n)]
    cases = 0
    for k in range(1,n+1):
        mass = {frozenset(s):prod(weights[i] for i in s) for s in combinations(range(n),k)}
        for a in range(k):
            for tail in combinations(range(n),a):
                rows = [(s,w) for s,w in mass.items() if s.issuperset(tail)]
                den = sum(w for s,w in rows)
                for i in set(range(n))-set(tail):
                    prob = sum(w for s,w in rows if i in s)/den
                    assert prob <= Q(k-a,n-a)*max(weights)/min(weights)
                    cases += 1
    print(cases, "fixed-size tilted inclusion comparisons passed.")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--parameters', type=Q, nargs=2, metavar=('A','C'))
    parser.add_argument('--order', type=Q, default=0)
    parser.add_argument('--log-cost', type=Q, default=0)
    # argparse treats a negative fraction such as -3/4 as an option.
    argv = [' '+s if s.startswith('-') and '/' in s and s[1:2].isdigit()
            else s for s in sys.argv[1:]]
    args = parser.parse_args(argv)
    if args.parameters is not None:
        for key,val in rates(*args.parameters, args.order, args.log_cost).items():
            print(key,val)
    else:
        check_algebra()
        check_grid()
        check_tilt()
        print("Illustrative log exponents in units of C. These are not observed rates.")
        print(" A/C       hit     testing   recovery  planted-count")
        for A in [Q(-5,4), -1, Q(-3,4), Q(-1,2), Q(-1,4), 0, Q(1,4)]:
            result = rates(A,1)
            print(f"{float(A):5.2f}",*(f"{float(result[n]):9.5f}" for n in
                  ['log_hit','log_risk','log_exact_recovery','planted_log_count']))
