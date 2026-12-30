"""Finite checks for the shared-vertex manuscript. Python >= 3.10."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, perm


def patterns(d, side):
    return [x for x in range(1 << d) if x.bit_count() % 2 == side]


def finite_laws(side):
    # One site per row, four hubs, six private vertices. No completion
    # is needed when checking the projected law on the three sites.
    triples = []
    for h, mask in enumerate(patterns(3, side), 3):
        for i in range(3):
            if mask >> i & 1:
                triples.append((i, h, 7 + len(triples)))
    assert len(triples) == 6
    assert len({pair for a in triples for pair in combinations(a, 2)}) == 18
    counts = [Counter() for _ in range(8)]
    for x in range(1 << 13):
        y = x & 7
        for i, h, v in triples:
            if x >> h & x >> v & 1:
                y &= ~(1 << i)
        for mask in range(8):
            counts[mask][x.bit_count(), y & mask] += 1
    return counts


def parity():
    a, b = finite_laws(0), finite_laws(1)
    assert a[:7] == b[:7] and a[7] != b[7]
    print("13 vertices, 8192 samples per host, all sizes: proper projections agree.")
    print("The joint counts of sample size and all three site reports differ.")
    for d in range(3, 12, 2):
        for i in range(d):
            mask = ((1 << d) - 1) ^ (1 << i)
            assert Counter(x & mask for x in patterns(d, 0)) == Counter(
                x & mask for x in patterns(d, 1))
    print("Toggling each missing row preserves projections for d = 3,5,7,9,11.")
    # Compute the weight of covers, without the common exp(-2).
    for side in (0, 1):
        cols = patterns(3, side)
        cover = F(0)
        for counts in product(range(2), repeat=4):
            if all(sum(n * (x >> i & 1) for n, x in zip(counts, cols)) == 1
                   for i in range(3)):
                cover += F(1, 2) ** sum(counts)
        # The dummy even column cannot alter the impossible parity.
        assert cover == (0 if side == 0 else F(5, 8))
    # Rational bounds for exp(2) enclose the stated lower bound.
    lo = sum(F(2**i, factorial(i)) for i in range(13))
    hi = lo + F(2**13, factorial(13)) / (1 - F(2, 14))
    gap = F(5, 8) / hi - 8 / lo**4
    assert gap > F(81, 1000)
    print("d=3, t=8: rational lower bound for limiting TV gap > 0.081.")


def fixed_size():
    checks = 0
    for n in range(2, 45):
        for m in range(1, n):
            p = F(m, n)
            for j in range(1, n + 1):
                assert 0 <= p**j - F(perm(m, j), perm(n, j)) <= (
                    p**j * F(j * (j-1), 2*m))
                checks += 1
            for d in range((n-1)//2 + 1):
                prob = sum((-1)**a * comb(d, a) *
                           F(perm(m, 2*a+1), perm(n, 2*a+1))
                           for a in range(d+1))
                exact = sum(comb(d, a)*2**a*comb(n-1-2*d, m-1-a)
                            for a in range(min(m-1, d)+1))
                assert prob == F(exact, comb(n, m))
    print(f"Conditioning: {checks} falling-factorial inequalities and all "
          "linear-star marginals for 2 <= N <= 44, 1 <= m < N.")


def moments():
    # Evaluate at seven points. The recurrence has degree at most six.
    for x in range(7):
        raw = [1, x, 1, 2*x, 3, 8*x, 15]
        c = [0]
        for j in range(1, 7):
            c.append(raw[j] - sum(comb(j-1, a-1)*c[a]*raw[j-a]
                                  for a in range(1, j)))
        assert c[6] == -4*x*x*(7-30*x*x+30*x**4)
    v = F(7, 11)
    assert 7 - 30*v + 30*v*v == F(7, 121)
    print("Half-normal sixth cumulant polynomial and rational endpoint verified.")


def star():
    for p in [F(1, 2), F(1, 3), F(1, 10)]:
        c = p**3*(1-p)/(1-p*p)**2
        for d in range(13):
            residual = F(0)
            for f in range(d+1):
                weight = comb(d, f)*p**f*(1-p)**(d-f)
                ratio = (1-p)**f/(1-p*p)**d
                linear = p*(d*p-f)/(1-p*p)
                residual += weight*(ratio-1-linear)**2
            assert residual == (1+c)**d-1-d*c
    print("39 exact second moments of the discarded terms verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parity()
    fixed_size()
    moments()
    star()
