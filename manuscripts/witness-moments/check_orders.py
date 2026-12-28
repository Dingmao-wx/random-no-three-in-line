"""Checks for Section 11. Only standard-library arithmetic is needed."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb, isqrt


def subsets(items):
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def small(d, J):
    # Exhaust every row of a rank 4 or 8 example at b = 1.
    n, p = 3, F(1, 2**d)
    u = 1 + 2*p*p*J/n
    eta, x = 1/u, 1-1/u
    L = comb(n+1, 2)*p**(n-1)
    rows, prices = defaultdict(F), {}
    for g in combinations(range(n+1), n-1):
        prices[tuple(d*i+j for i in g for j in range(d))] = u
    count = 0
    scores = defaultdict(F)
    start = (n+1)*d
    for size, copies, mass in [(n-1, 4**d, eta*p**(n-1)), (n, J, x*p**(n-1)/2)]:
        for g in combinations(range(n+1), size):
            core = tuple(d*i+j for i in g for j in range(d))
            pad = (n+1-size)*d
            for _ in range(copies):
                edge = core + tuple(range(start, start+pad))
                start += pad
                count += 1
                z = mass/copies
                D = F(1, 2**len(edge))/z
                total = 0
                for S in subsets(edge):
                    rows[S] += z
                    total += prices.get(S, 0)
                assert total == D
                for t in (-1, 0, 1, 2, 3):
                    scores[t] += z*D**t
    assert all(v <= F(1, 2**len(S)) for S, v in rows.items())
    assert all(rows[S] == F(1, 2**len(S)) for S in prices)
    for t, v in scores.items():
        assert v == L*u**t*(eta+x*F(n)**(t-1))
    print(f'd={d}  J={J}  edges={count}  rows={len(rows)}  all capacities and scores pass')


def hit():
    n, J, p = 16, 512, F(1, 2)
    eta = 1/(1+2*p*p*J/n)
    mass = eta+(1-eta)/n
    lower = (1-p)**2*(1-(1-p**2)**4)
    assert lower/mass == F(2975, 2048) > 1
    print('rank 17  hit/M0 >=', lower/mass)


def exact(base, exp):
    v = base**exp.numerator
    if exp.denominator == 1:
        return v
    assert exp.denominator in (2, 4)
    r = v
    for _ in range(exp.denominator.bit_length()-1):
        r = F(isqrt(r.numerator), isqrt(r.denominator))
    assert r**exp.denominator == v
    return r


def separation(b, q, power):
    # At lambda = 1 verify strict failure with rational bounds on F_q or G_q.
    b, q, n = F(b), F(q), F(2**power)
    a = (q-b)/b
    rho = 1/q if q > 1 else F(1)
    p = F(1, 4 if a > 0 else 2)
    J = exact(n, 1/b-rho*a)/(2*p*p)
    assert J.denominator == 1 and J*p >= 1
    eta = 1/(1+2*p*p*J/exact(n, 1/b))
    x = 1-eta
    assert x <= 2*p and 3*p*(1+eta) <= 2
    score = eta+x*exact(n, a)
    if q == 2:
        y = F(1, 2) if a > 0 else F(1, 3)
        assert 3*p*(1+y) <= 2 and 1-y <= 2*p
        upper = eta**2/y + x**2*exact(n, a)/(1-y)
        assert score > upper
        print(f'b={b}  q={q}  n=2^{power}  Hq/Pq >', int(score/upper)-1)
    else:
        # For a > 0 retain the long term and use x/(4p) >= n^(-a)/8.
        # Otherwise use the short term with eta >= n^a/2.
        if a > 0:
            assert x >= 1/(2*exact(n, a))
            lower = 2*p*(1-p)/8*exact(n, a)*exact(F(1)/exact(n, a), q)/4
        else:
            assert eta >= exact(n, a)/2
            lower = p*p*(1-p)**2*exact(exact(n, a), q)/2
        assert lower > score
        print(f'b={b}  q={q}  n=2^{power}  raw/Hq >', int(lower/score)-1)


def calculator():
    from packing import _power_interval, product_law, solve
    roots = 0
    for base in [F(1, 3), F(4, 9), F(2**141, 7), F(5, 2**187), F(1)]:
        for a in range(-7, 8):
            for b in range(1, 8):
                for bits in (1, 27, 65):
                    lo, hi = _power_interval(base, F(a, b), bits)
                    assert 0 < lo and lo**b <= base**a <= hi**b
                    roots += 1
    print(roots, 'signed rational powers verified by integer powers')

    # Five independent sites. At order q the short-core proportion on
    # each tight triple is 1/u, where u=1+64*4**(-1/q). The remaining
    # proportion is split over its two extensions. Formula (11.4)
    # verifies feasibility for u>=3. A triple price of u**q is tight.
    family = {frozenset(X): 64 if len(X) == 4 else 1
              for X in subsets(range(5)) if len(X) in (3, 4)}
    L = F(10, 8)
    for steps in (1, 10, 500):
        c = solve(family, product_law([F(1, 2)]*5), steps=steps)
        if steps == 1:
            assert c.factor > 1
        for bits in (1, 32, 80):
            for q, u in [(F(1, 2), 5), (F(2, 3), 9), (F(1), 17), (F(2), 33)]:
                lo, hi = c.optimized(q, bits)
                assert (lo/L)**q.denominator <= u**q.numerator <= (hi/L)**q.denominator
                # Independent enumeration by the size of the sample.
                terms = [(comb(5, s), comb(s, 3)+64*comb(s, 4)) for s in (3, 4, 5)]
                bound = sum(k*_power_interval(y, q, 100)[int(q < 1)]
                            for k, y in terms)/32
                assert (bound <= hi if q < 1 else bound >= lo)
    print('36 enclosures verified against exact order-dependent optima and sample side')


if __name__ == '__main__':
    small(1, 12)
    small(2, 8)
    hit()
    calculator()
    for args in [(1, 2, 16), (4, 2, 32), (1, F(1, 2), 48),
                 (F(1, 4), F(1, 2), 32), (1, 0, 16)]:
        separation(*args)
