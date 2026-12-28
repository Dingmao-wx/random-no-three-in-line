"""Finite tests of Section 10, standard library only. Run with python -B."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod


def rows(x):
    s = x
    while True:
        yield s
        if not s:
            return
        s = (s-1) & x


def sign(i, bit):
    return 1 << (2*i+bit)


def compatible(x):
    return (x & (x >> 1) & 0x5555555555555555) == 0


def audit(edges, prices, marg):
    # Integer bit masks. Recompute every score and every primal mass.
    def pi(s):
        assert compatible(s)
        return prod((p for j, p in enumerate(marg) if s >> j & 1), start=Q(1))
    count = defaultdict(int)
    by_score = defaultdict(int)
    for X, weight in edges.items():
        D = sum(price for S, price in prices.items() if S & X == S)
        assert D > 0
        mass = weight*pi(X)/D
        by_score[D] += mass
        for S in rows(X):
            count[S] += mass
    assert all(count[S] <= pi(S) for S in count)
    assert all(count[S] == pi(S) for S in prices)
    print(len(edges), "edges,", len(count), "capacities verified")
    return dict(by_score)


def binary():
    # Compact test instance. p=1/4 here, instead of the asymptotic p=1/(8n).
    p, J = Q(1, 4), 3
    u = 3*(1-p)**2*(1+J*p/2)
    original = {}
    for plus in combinations(range(4), 2):
        original[sum(sign(i, int(i in plus)) for i in range(4))] = J
    for i in range(4):
        for skip in range(4):
            if i != skip:
                original[sum(sign(j, int(i == j)) for j in range(4) if j != skip)] = 1
    before = audit(original, {sign(i, 1): u for i in range(4)}, [1-p, p]*4)

    def word(i, j):
        return sign(2*i, j//2)+sign(2*i+1, j%2)
    code = {word(i, 0): u for i in range(4)}
    expanded = {}
    for X, wt in original.items():
        choices = [[word(i, 0)] if X & sign(i, 1) else
                   [word(i, j) for j in (1, 2, 3)] if X & sign(i, 0) else [0]
                   for i in range(4)]
        for seq in product(*choices):
            assert sum(seq) not in expanded
            expanded[sum(seq)] = wt
    assert audit(expanded, code, [Q(1, 2)]*16) == before

    uniform = {}
    for X, wt in expanded.items():
        for j in range(wt):
            # Padding can be reused across different original projections.
            pads = [8+j] if wt == J else [8, 9, 10]
            for bits in product(range(2), repeat=len(pads)):
                Y = X+sum(sign(i, b) for i, b in zip(pads, bits))
                assert Y.bit_count() == 9 and Y not in uniform
                uniform[Y] = 1
    assert audit(uniform, code, [Q(1, 2)]*22) == before
    independent2 = sum(Q(1, 1 << (X | Y).bit_count()) for X in uniform for Y in uniform)
    paired2 = 0
    for bits in product(range(2), repeat=11):
        mask = sum(sign(i, b) for i, b in enumerate(bits))
        z = sum(X & mask == X for X in uniform)
        j = sum(bits[i] == bits[i+1] == 0 for i in range(0, 8, 2))
        assert z == {1: 3, 2: 2+J}.get(j, 0)
        paired2 += Q(z*z, 2048)
    m2 = sum(d*d*z for d, z in before.items())
    assert independent2 >= m2 and independent2 > paired2
    print("2048 paired outcomes; M2 =", m2, "paired E Z^2 =", paired2,
          "independent E Z^2 =", independent2)


def separation(n):
    # Exact integers for r=q=2 and n a square. No block enumeration.
    J = n*int(n**.5)
    assert J**2 == n**3
    p = Q(1, 8*n)
    lam = comb(2*n, n-1)*p**(n-1)
    b = 1//lam
    L = b*lam
    x = J*p/(n+J*p)
    u = (n+1)*(1-p)**n*(1+J*p/n)
    assert Q(1, 2) <= L <= 1 and x <= (n+1)*p*(1-p)**n
    assert 2*n*p <= (1-p)**n and p <= Q(1, n+1)
    prob1 = lam*(1-p)**(n+1)
    prob2 = lam*Q(n+1, n)*p*(1-p)**n
    mu1 = prob1*(n+1)+prob2*(n+J)
    assert b*mu1 == L*u
    second = prob1*(n+1)**2+prob2*(n+J)**2
    B = (b*second+b*(b-1)*mu1**2)/(L*u)**2
    A = (1-x+n*x)/L
    if n == 1024:
        assert B < 3 < 4 < A
    print(f"n={n:4} score ratio={float(A):.6f} paired second moment ratio={float(B):.6f}")


def slices():
    # Check forced extension and the survival bound on small slices.
    cases = 0
    for N in range(4, 9):
        for l in range(4, N+1):
            for k in range(2, l//2+1):
                X = frozenset(range(k))
                for s in range(k+1):
                    S = frozenset(range(s))
                    outcomes = [frozenset(x) for x in combinations(range(N), l) if S <= set(x)]
                    image = defaultdict(int)
                    for old in outcomes:
                        outside = old-X
                        new = [X.union(a) for a in combinations(outside, l-k)]
                        for result in new:
                            image[result] += Q(1, len(new)*len(outcomes))
                        for T in combinations(old, k):
                            assert Q(sum(set(T) <= y for y in new), len(new)) >= Q(comb(l-k, k), comb(l, k))
                            cases += 1
                    assert len(image) == comb(N-k, l-k)
                    assert set(image.values()) == {Q(1, len(image))}
    print(cases, "conditional survival checks on uniform slices")


if __name__ == "__main__":
    binary()
    slices()
    for n in (16, 64, 256, 1024):
        separation(n)
