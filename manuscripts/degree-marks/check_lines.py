"""Exact finite checks for Section 7. Python 3.10+, standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def check(rows, cols, m):
    points = list(product(range(rows), range(cols)))
    N = len(points)
    V = range(N)
    p = F(m, N)
    lines = set()
    for i, j in combinations(V, 2):
        x, y = points[i]
        a, b = points[j]
        lines.add(tuple(z for z, (u, v) in enumerate(points)
                        if (u-x)*(b-y) == (v-y)*(a-x)))
    triples = [sum(1 << i for i in T) for L in lines for T in combinations(L, 3)]
    pencil = [[len(L)-2 for L in lines if i in L] for i in V]
    slices = [Counter() for _ in range(N+1)]
    for S in range(1 << N):
        iso = S
        for T in triples:
            if S & T == T:
                iso &= ~T
        slices[S.bit_count()][iso] += 1
    weights = [p**k*(1-p)**(N-k) for k in range(N+1)]
    patterns = sorted(set().union(*slices))
    rho = [F(0)]*N
    dr = [F(0)]*N
    ddr = [F(0)]*N
    pairs = [[F(0)]*N for _ in V]
    law = {}
    for S in patterns:
        counts = [c[S] for c in slices]
        # Convert independent sampling to the monomial basis in r.
        coeff = [sum(counts[k]*(-1)**(j-k)*comb(N-k, j-k)
                     for k in range(j+1)) for j in range(N+1)]
        # E[(K)_i/(N)_i] = r^i. Invert at K=m for each label pattern.
        recovered = sum(coeff[i]*F(comb(m, i), comb(N, i)) for i in range(m+1))
        assert recovered == F(counts[m], comb(N, m))
        c = [a*p**i for i, a in enumerate(coeff)]
        law[S] = sum(c)
        assert law[S] == sum(x*y for x, y in zip(counts, weights))
        sites = [i for i in V if S >> i & 1]
        for i in sites:
            rho[i] += law[S]
            dr[i] += sum(j*x for j, x in enumerate(c))
            ddr[i] += sum(j*(j-1)*x for j, x in enumerate(c))
            for j in sites:
                if i != j:
                    pairs[i][j] += law[S]
    assert sum(law.values()) == 1
    for i in V:
        assert rho[i] == p*prod((1-p)**a*(1+a*p) for a in pencil[i])
        first = 1+sum(a*p/(1+a*p)-a*p/(1-p) for a in pencil[i])
        second = -1-sum((a*p/(1+a*p))**2+a*(p/(1-p))**2 for a in pencil[i])
        assert dr[i] == rho[i]*first
        assert ddr[i] == rho[i]*(second+first**2)
    # Polynomial of the thinned law tested against a product of label weights.
    # Verify its first two coefficients after Poisson immigration, including
    # the diagonal of A_2, and the differentiated identity at two interior t.
    z = [F((i*7+2) % 13-6, 8) for i in V]
    linear = sum(x*y for x, y in zip(z, rho))
    pair = sum((pairs[i][j]-rho[i]*rho[j])*z[i]*z[j] for i in V for j in V)/2
    H = [F(0)]*(N+1)
    for S, mass in law.items():
        c = [mass]
        for i in V:
            if S >> i & 1:
                c = [a+b*z[i] for a, b in zip(c+[0], [0]+c)]
        for j, a in enumerate(c):
            H[j] += a
    assert H[0] == 1 and H[1] == linear and H[2]-linear**2/2 == pair
    for t in [F(1, 3), F(3, 4)]:
        value = sum(a*t**j for j, a in enumerate(H))
        derivative = sum(j*a*t**(j-1) for j, a in enumerate(H) if j)
        palm = sum(mass*prod(1+t*z[i] for i in V if S >> i & 1)
                   * sum(z[i]/(1+t*z[i]) for i in V if S >> i & 1)
                   for S, mass in law.items())
        assert derivative-linear*value == palm-sum(z[i]*rho[i]*value for i in V)
    print(f"{rows}x{cols}, m={m}, {1 << N} samples, {len(patterns)} patterns: OK")


if __name__ == "__main__":
    for dims in [(3, 3, 3), (3, 4, 4), (4, 4, 4)]:
        check(*dims)
    print("Exact label inversion, site jets, Palm derivative and pair coefficient verified.")
