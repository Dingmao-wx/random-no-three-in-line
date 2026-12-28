"""Exact finite certificates for Section 20. Python 3.10+, no dependencies."""
from fractions import Fraction as F
from itertools import combinations
from math import exp, erf, pi, sqrt


def bits(s):
    while s:
        i = s & -s
        yield i
        s -= i


def observation_chain(n, weights, p):
    """Use positive rational weights keyed by nonempty n-bit edge masks."""
    p = F(p)
    if not (0 < p < 1 and weights and n > 0):
        raise ValueError("use a nonempty family and 0 < p < 1")
    k = next(iter(weights)).bit_count()
    if not all(0 < x < 2**n and x.bit_count() == k and w > 0
               for x, w in weights.items()):
        raise ValueError("positive weights on a uniform family are required")
    z = [F(weights.get(s, 0)) for s in range(2**n)]
    for j in range(n):
        i = 1 << j
        for s in range(2**n):
            if s & i:
                z[s] += z[s-i]
    law, rate, overlap = {}, {}, {}
    for s, mass in enumerate(z):
        if not mass:
            continue
        law[s] = mass/z[-1]*p**(s.bit_count()-k)*(1-p)**(n-s.bit_count())
        q = {i: z[s-i]/mass for i in bits(s)}
        overlap[s] = sum((1-u)**2 for u in q.values())/k
        rate[s] = {s+i: p for i in bits((2**n-1)^s)}
        rate[s].update({s-i: (1-p)*u for i, u in q.items() if u})
    return law, rate, overlap


def certificates(law, rate, b, steps):
    """Yield best lower and upper values, with their respective witnesses."""
    b = {s: F(b[s]) for s in law}
    d = {s: sum(rate[s].values(), F(0)) for s in law}
    A = {s: d[s]+abs(b[s])+1 for s in law}
    v = {s: F(1) for s in law}
    lower, upper = F(0), None
    primal = {s: F(0) for s in law}
    for j in range(1, steps+1):
        w = {s: (b[s]-d[s])*v[s] + sum(a*v[t] for t, a in rate[s].items())
             for s in law}
        lo = sum(law[s]*v[s]*w[s] for s in law)
        hi = sum((law[s]*max(F(0), w[s]/v[s]) for s in law), F(0))
        if lo >= lower:
            lower, primal = lo, v
        if upper is None or hi <= upper:
            upper, dual = hi, v
        yield lower, upper, primal, dual
        new = {s: min(F(1), v[s]+w[s]/A[s]) for s in law}
        assert all(0 < new[s] <= v[s] for s in law)
        assert hi-lo <= sum(law[s]*A[s]*(v[s]-new[s]) for s in law)
        v = new


def verify(n, weights, p, K, steps):
    law, rate, q = observation_chain(n, weights, p)
    assert sum(law.values()) == 1
    k = next(iter(weights)).bit_count()
    assert sum(law[s]*sum(rate[s].values()) for s in law) == 2*p*(1-p)*(n-k)
    for s in law:
        marginal = [sum(F(w) for x, w in weights.items() if x & s == x and x & i)
                    for i in bits(s)]
        assert q[s] == k*sum(x*x for x in marginal)/sum(marginal)**2
        for t, a in rate[s].items():
            assert law[s]*a == law[t]*rate[t][s]
    b = {s: 1-K*(1-q[s]) for s in law}
    bound = sum(law[s]*(sum(rate[s].values())+abs(b[s])+1) for s in law)
    for j, (lo, hi, g, v) in enumerate(certificates(law, rate, b, steps), 1):
        assert 0 <= lo <= hi <= 1 and (hi-lo)*j <= bound
    cost = p*sum(law[s]*(g[s]-g[t])**2 for s in law for t in rate[s] if t > s)
    assert lo == sum(law[s]*b[s]*g[s]**2 for s in law)-cost
    check = sum(law[s]*max(0, b[s]+sum(a*(v[t]/v[s]-1)
                                      for t, a in rate[s].items())) for s in law)
    assert check == hi
    return lo, hi


def run():
    # One edge gives Q = 1 throughout. With two singleton edges and p=1/2,
    # the maximum is symmetric, at g(singleton)=1, g(pair)=1/7 for K=8.
    assert verify(3, {3: 1}, F(1, 3), 4, 3) == (1, 1)
    lo, hi = verify(2, {1: 1, 2: 1}, F(1, 2), 8, 50)
    assert lo <= F(2, 7) <= hi and hi-lo < F(1, 10**20)
    print("Single edge: 1. Two singleton edges: 2/7 within bracket width < 1e-20.")
    for mask in range(1, 64):
        weights = {x: i+1 for i, x in enumerate((3, 5, 6, 9, 10, 12)) if mask >> i & 1}
        for p in (F(1, 4), F(2, 3)):
            verify(4, weights, p, 5, 10)
    print("126 weighted chains verified with exact fractions.")
    points = list(range(9))
    edges = {}
    for i, j, k in combinations(points, 3):
        a, b = divmod(i, 3)
        c, d = divmod(j, 3)
        e, f = divmod(k, 3)
        if (a-c)*(b-f) != (a-e)*(b-d):
            edges[(1<<i)+(1<<j)+(1<<k)] = 1
    assert len(edges) == 76
    assert verify(9, edges, F(1, 3), 6, 12) == (0, 0)
    print('3x3 grid, legal triples, p=1/3, K=6: exact zero.')
    lo, hi = verify(9, edges, F(1, 6), 12, 24)
    # Outward rounding. The interval itself is rational.
    scale = 10**8
    print(f"3x3 grid, legal triples, p=1/6, K=12: [{int(lo*scale)/scale:.8f}, "
          f"{float(-((-hi*scale)//1))/scale:.8f}]")
    for j in range(-120, 121):
        a = j/10
        u = (1+erf(a/sqrt(2)))/2
        m = (1+a*a)*u+a*exp(-a*a/2)/sqrt(2*pi)
        assert m >= 2*u-.5+.5*(u-.5)**2-1e-12
    print("241 numerical checks of the unclipped Gaussian inequality.")


if __name__ == "__main__":
    run()
