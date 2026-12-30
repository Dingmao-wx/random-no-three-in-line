"""Exact finite identities underlying Sections 7 and 8. No limit is tested."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def check_periods():
    shifts = congruences = 0
    mu = {1: 1}
    for h in range(2, 31):
        mu[h] = -sum(mu[d] for d in divisors(h) if d < h)
    for m in [*range(1, 13), 18, 24, 30]:
        grid = list(product(range(m), repeat=2))
        ds = divisors(m)
        phi = {d: sum(gcd(a, d) == 1 for a in range(d)) for d in ds}
        # On this torus the origin has weight m, not the infinite-grid zero convention.
        f = {(x, y): gcd(x, y, m) for x, y in grid}
        coeff = {h: sum(F(phi[d], d*d) for d in ds if d % h == 0) for h in ds}
        for i, j in grid:
            direct = sum(f[x, y]*f[(x-i) % m, (y-j) % m] for x, y in grid)
            predicted = sum(coeff[h]**2 * sum(k*k*mu[h//k] for k in divisors(h)
                                               if i % k == j % k == 0) for h in ds)
            assert direct == m*m*predicted
            shifts += 1
            count = sum((i*x+j*y) % m == 0 for x, y in grid)
            assert count == m*gcd(i, j, m)
            congruences += 1
    print("Torus correlations:", shifts, "linear congruence counts:", congruences)


def check_endpoint():
    """Compare the omitted mass to a restricted sum indexed by divisors."""
    n = 32
    grid = list(product(range(1, n+1), repeat=2))
    ds = {k: divisors(k) for k in range(1, n+1)}
    phi = {k: sum(gcd(i, k) == 1 for i in range(k)) for k in ds}

    def primes(k):
        return {p for p in divisors(abs(k)) if p >= 2 and
                all(p % i for i in range(2, int(p**0.5)+1))}

    # Retain d <= 7 in each weight. Mark omitted pairs by two disjoint prime sets.
    g = {a: gcd(*a) for a in grid}
    cut = {a: sum(phi[d] for d in ds[g[a]] if d <= 7) for a in grid}
    omitted = defaultdict(int)
    for x, y in grid:
        for u, t in grid:
            omitted[x-u, y-t] += g[x, y]*g[u, t]-cut[x, y]*cut[u, t]
    selected = defaultdict(int)
    terms = 0
    for d in range(8, n+1):
        for v, w in product(range(1, n//d+1), repeat=2):
            for e in range(2, 8):
                first = primes(e)
                for z, t in product(range(1, n//e+1), repeat=2):
                    det = v*t-w*z
                    if not det or not primes(det)-first:
                        continue
                    r, s = d*v-e*z, d*w-e*t
                    m = v*s-w*r
                    assert m == -e*det
                    assert len(primes(m)) >= len(first) + 1
                    selected[r, s] += phi[d]*phi[e]
                    terms += 1
    assert 0 < len(selected) < len(omitted) and terms > len(selected)
    assert all(weight <= omitted[r] for r, weight in selected.items())
    assert sum(omitted.values()) == sum(g.values())**2-sum(cut.values())**2
    print("Divisor witnesses:", terms, "marked shifts:", len(selected),
          "selected / omitted weight:", F(sum(selected.values()), sum(omitted.values())))


def check_lists():
    # A finite model with one binary residue pair and a uniform boundary label.
    # chi = 1/2 or 5/2 with mean one. B has row mean one.
    # Every list index gets the same residue across all its incident pairs.
    for j in range(2, 6):
        pairs = list(combinations(range(j), 2))
        hist = defaultdict(int)
        for r in product(range(4), repeat=j):
            hist[tuple(r[i] == r[k] for i, k in pairs)] += 1
        assert hist[(True,)*len(pairs)] == 4
        full = projected = signed = 0
        for arr, multiplicity in hist.items():
            cell = 0
            chi2 = [5 if bit else 1 for bit in arr]
            for positions in product(range(3), repeat=j):
                score2 = sum(c*3*(positions[i] == positions[k])-2
                             for c, (i, k) in zip(chi2, pairs))
                cell += score2
                full += multiplicity*abs(score2)
            assert cell == 3**j*sum(c-2 for c in chi2)
            projected += multiplicity*abs(cell)
            signed += multiplicity*cell
        assert signed == 0 and full > projected
        print("j =", j, "arrays =", len(hist), "full and projected half absolute masses:",
              F(full, 4*12**j), F(projected, 4*12**j))


if __name__ == "__main__":
    check_periods()
    check_lists()
    check_endpoint()
