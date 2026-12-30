"""Exact finite checks of Section 7. No asymptotic assertions are tested."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod


def divisors(n):
    return [k for k in range(1, n+1) if n % k == 0]


def beta(n):
    return Q(1, n)*prod(Q(p, p+1) for p in divisors(n) if len(divisors(p)) == 2)


def law(h, power):
    # Invert the tails on the finite divisor lattice.
    w = {}
    for k in reversed(divisors(h)):
        w[k] = beta(k)**power - sum(v for d, v in w.items() if d % k == 0)
    assert min(w.values()) >= 0 and sum(w.values()) == 1
    return w


def residue(h):
    w = law(h, 1)
    common = law(h, 2)
    # Count the compatible scalar pairs directly, then take the Cartesian square.
    for d, e in product(w, repeat=2):
        count = sum((d*a-e*b) % h == 0 for a, b in product(range(h), repeat=2))
        assert count**2 == h*h*gcd(d, e, h)**2
    for k in common:
        assert common[k] == sum(w[d]*w[e] for d, e in product(w, repeat=2)
                                if gcd(d, e) == k)
    expected = sum(common[d]*Q(d*d, h*h) for d in common)
    psi = [sum(w[d]*Q(d*d, h*h) for d in w if a % d == b % d == 0)
           for a, b in product(range(h), repeat=2)]
    assert sum(psi) == 1 and sum(x*x for x in psi) == expected
    if len(w) == 2:
        assert expected-Q(1, h*h) == Q(h-1, h*h*(h+1))
    if h == 2:
        assert expected-Q(1, 4) == Q(1, 12)


def conditioned(j, mean):
    # Differentiate a normalised j-list at zero with pair and one-body terms.
    sites = range(3)
    u = [Q(1,6), Q(1,3), Q(1,2)]
    def k(x, y):
        return Q((x-y)**2, 1+x+y)
    row = [sum(u[y]*k(x, y) for y in sites) for x in sites]
    avg = sum(u[x]*row[x] for x in sites)
    pair = {(x, y): Q(0) for x, y in product(sites, repeat=2)}
    for a in product(sites, repeat=j):
        score = sum(k(x, y) for i, x in enumerate(a) for y in a[:i])
        score += -mean*sum(row[x] for x in a) + mean**2*avg/2
        pair[a[:2]] += score*prod(u[x] for x in a)
    mass = sum(pair.values())
    assert mass == avg*((j-mean)**2-j)/2
    delta = {(x, y): z-u[x]*u[y]*mass for (x, y), z in pair.items()}
    marg = [sum(delta[x, y] for y in sites) for x in sites]
    for (x, y), z in delta.items():
        assert z-marg[x]*u[y]-u[x]*marg[y] == u[x]*u[y]*(k(x,y)-row[x]-row[y]+avg)


def merge(p):
    # All laws on the four flags with masses proportional to entries from 0 to 3.
    flags = list(product([0, 1], repeat=2))
    for w in product(range(4), repeat=4):
        if sum(w) == 0:
            continue
        before = sum(t*(1-p*a)*(1-p*b) for t, (a,b) in zip(w, flags))
        after = sum(t*(1-p*max(a,b)) for t, (a,b) in zip(w, flags))
        assert after/before == 1+p*(1-p)*w[3]/before


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    for h in range(1, 61):
        residue(h)
    print("OK  divisor tails, collision counts and residue squares for moduli 1..60")
    for j in range(2, 7):
        for mean in (Q(2,3), Q(1), Q(7,2)):
            conditioned(j, mean)
    print("OK  exact centring of ordered lists at counts 2..6 and three Poisson means")
    for p in (Q(1,7), Q(1,2), Q(4,5)):
        merge(p)
    print("OK  merging two Bernoulli copies for 255 flag weight vectors at each of three rates")
