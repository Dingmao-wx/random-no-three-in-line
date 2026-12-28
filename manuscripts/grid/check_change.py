"""Finite checks for Section 24. Standard library only, Python 3.10+."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm, prod
from random import Random


def factors(n):
    out = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            n //= p
            out[p] = out.get(p, 0) + 1
        p += 1
    if n > 1:
        out[n] = 1
    return out


def part(n, group):
    return prod(p**a for p, a in factors(n).items() if p in group)


def directions():
    tests = 0
    for m in range(2, 45):
        pairs = [(a,b) for a,b in product(range(m), repeat=2) if gcd(a,b,m) == 1]
        units = [t for t in range(m) if gcd(t,m) == 1]
        weight = F(1, m)*prod(F(p,p+1) for p in factors(m))
        assert len(units) == len(pairs)*weight
        seen = set()
        for a,b in pairs:
            orbit = {(t*a % m, t*b % m) for t in units}
            assert len(orbit) == len(units)
            if (a,b) not in seen:
                assert seen.isdisjoint(orbit)
                seen |= orbit
            assert orbit <= seen
            tests += 1
        assert seen == set(pairs)
    print(tests, "primitive characters, all projective weights through denominator 44")


def hybrids():
    # Sample divisors of M as gcd(U,M) for U uniform modulo M.
    M = 2**3*3**2*5*7
    mass = defaultdict(F)
    for x in range(M):
        mass[gcd(x, M)] += F(1, M)
    groups = [{2,5}, {3}, {7}]
    visits = [defaultdict(F) for _ in range(len(groups)+1)]
    links = [defaultdict(F) for _ in groups]
    for a,b in product(mass, repeat=2):
        r = a
        p = mass[a]*mass[b]
        visits[0][r] += p
        for j,g in enumerate(groups):
            q = r//part(r,g)*part(b,g)
            visits[j+1][q] += p
            links[j][lcm(r,q)] += p
            assert lcm(a,b) % q == 0
            r = q
        assert r == b
    for law in visits:
        assert law == mass
    for g,law in zip(groups, links):
        for h in mass:
            observed = sum(p for r,p in law.items() if r % h == 0)
            exact = prod((2-F(1,p**a)) if p in g else F(1)
                         for p,a in factors(h).items())/h
            assert observed == exact <= F(2**len(set(factors(h)) & g),h)
    print(len(mass)**2, "parent pairs, exact marginals and prime-power lcm bounds")


def residue_path(rng):
    # Two-dimensional residues. The actual label may be randomized at a site.
    m = [12, 3, 5, 35]
    assert gcd(m[0],m[-1]) == 1
    M = lcm(*m)
    n = M*M
    divs = sorted(set(m+[lcm(a,b) for a,b in zip(m,m[1:])]))
    for kind in ('uniform', 'tilted', 'sparse'):
        tables = {r:[[0,0] for _ in range(r*r)] for r in divs}
        for i,j in product(range(M), repeat=2):
            w = 12 if kind == 'uniform' else rng.randint(1, 39)
            red = int((i+3*j) % 101 == 0) if kind == 'sparse' else rng.randint(0,w)
            for r in divs:
                row = tables[r][i%r*r+j%r]
                row[0] += w-red
                row[1] += red
        total = sum(sum(row) for row in tables[3])
        s = F(sum(row[1] for row in tables[3]), total)
        def prediction(r,i,j):
            blue,red = tables[r][i%r*r+j%r]
            return red > blue
        errors = [F(sum(min(row) for row in tables[r]), total) for r in m]
        chi = {r:F(sum(sum(row)**2 for row in tab)*r*r, total**2)-1
               for r,tab in tables.items()}
        charges, disagree = [], F(0)
        for k,(a,b) in enumerate(zip(m,m[1:])):
            r = lcm(a,b)
            for mod in (a,b):
                assert chi[mod] <= chi[r]
            D = chi[r]
            cnt = cost = 0
            for i,j in product(range(r), repeat=2):
                if prediction(a,i,j) != prediction(b,i,j):
                    cnt += 1
                    cost += sum(tables[r][i*r+j])
            assert F(cnt,r*r) <= 2*F(cost,total)+D <= 2*(errors[k]+errors[k+1])+D
            disagree += F(cnt,r*r)
            charges.append(D)
        p = F(sum(a < b for a,b in tables[m[0]]),m[0]**2)
        q = F(sum(a >= b for a,b in tables[m[-1]]),m[-1]**2)
        assert p*q <= disagree
        limit = errors[0]+charges[0]+2*(errors[-1]+charges[-1])+4*sum(
            2*(errors[j]+errors[j+1])+D for j,D in enumerate(charges))
        assert s*(1-s) <= limit
        print(kind, "binary path passed on", n, "sites")


def minority():
    for i,j,k in product(range(21), repeat=3):
        a,b,t = map(lambda n: F(n, 12), (i,j,k))
        assert min(a,b) <= 4*a*b + 2*(a+b+t-1)**2 + 2*t
    print(21**3, "local minority bounds including missing mass")


if __name__ == '__main__':
    directions()
    hybrids()
    residue_path(Random(24011))
    minority()
