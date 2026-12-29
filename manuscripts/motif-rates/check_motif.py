"""Finite checks for repeated hypergraphs. Standard library only, run without -O."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod, isqrt
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def moment(law, S):
    return sum(w * prod(x[i] for i in S) for w, x in law)


def patterns(d):
    for k in range(d + 1):
        yield from combinations(range(d), k)


def check_parts(b, a, beta):
    # Rational version of the two-mass construction, pi = b beta^2.
    pi = b * beta**2
    assert 0 < pi < 1
    d = b * a
    law = []
    for h in range(b):
        law.append((pi / b, tuple(b * beta / pi if i // a == h else 0 for i in range(d))))
    for j in range(d):
        law.append(((1 - pi) / d, tuple(d * (1 - beta) / (1 - pi) if i == j else 0
                                         for i in range(d))))
    assert moment(law, ()) == 1
    assert all(moment(law, (i,)) == 1 for i in range(d))
    for i, j in combinations(range(d), 2):
        assert moment(law, (i, j)) == int(i // a == j // a)
    assert sum(w * (sum(x) - max(x))**2 for w, x in law) <= d * (a - 1)


def pairs(b):
    # (1+t,1-t) with t^2 = 1-1/b, over Q[t]/(t^2 - (1-1/b)).
    t2 = 1 - F(1, b)
    # The ordered pair moment equals b*(1-t^2).
    assert b * (1 - t2) == 1
    assert isqrt(b * (b - 1))**2 < b * (b - 1)


def complete(d, r):
    # Start with a random axis. Correct all deficient proper moments
    # from the largest size downwards. No r-fold product is introduced.
    rho = F(1, 20)
    B = 100000
    law = [((1 - rho) / d, tuple(d * (1 - rho) if i == j else 0 for i in range(d)))
           for j in range(d)]
    for s in reversed(range(1, r)):
        for S in combinations(range(d), s):
            v = B if s > 1 else 4 * d
            deficit = 1 - moment(law, S)
            assert 0 < deficit <= 1
            law.append((deficit / v**s, tuple(v if i in S else 0 for i in range(d))))
    spare = 1 - moment(law, ())
    assert spare > 0
    law.append((spare, (0,) * d))
    for S in patterns(d):
        assert moment(law, S) == int(len(S) < r)
    # At a valid p compare the expansion with the exact pattern law.
    p = F(1, 2 * B)
    for S in patterns(d):
        pr = sum(w * prod(p * u if i in S else 1 - p * u for i, u in enumerate(x))
                 for w, x in law)
        assert pr == sum((-1)**(len(D) - len(S)) * p**len(D)
                         for D in patterns(d) if set(S) <= set(D) and len(D) < r)


def vector_prob(q):
    return {bits: prod(v if x else 1 - v for x, v in zip(bits, q))
            for bits in product((0, 1), repeat=len(q))}


def conditional(law, k):
    mass = sum(w for x, w in law.items() if sum(x) == k)
    return mass, {x: w / mass for x, w in law.items() if sum(x) == k and w}


def shifted():
    # Force one allowed opposite pair in a uniform copy of C4, then
    # choose a fresh independent profile on the other two copies.
    p = F(1, 6)
    single = [(F(1, 2), (p,) * 4), (F(1, 4), (2 * p, 2 * p, 0, 0)),
              (F(1, 4), (0, 0, 2 * p, 2 * p))]
    forced = (1, 1, 0, 0)
    avg = defaultdict(F)
    small = defaultdict(F)
    for w, q in single:
        for y, pr in vector_prob(q).items():
            small[y] += w * pr
    labels = []
    for j in range(3):
        for (w, u), (v, t) in product(single, repeat=2):
            rows = [u, t]
            rows.insert(j, forced)
            law = vector_prob(sum(rows, ()))
            prior = w * v / 3
            labels.append((prior, law))
            for x, pr in law.items():
                if pr:
                    avg[x] += prior * pr
    ref = defaultdict(F)
    for j in range(3):
        for x, y in product(small, repeat=2):
            rows = [x, y]
            rows.insert(j, forced)
            ref[sum(rows, ())] += small[x] * small[y] / 3
    assert sum(avg.values()) == 1 and dict(avg) == dict(ref)
    cases = 0
    for k in range(2, 11):
        denom, want = conditional(avg, k)
        got, unweighted = defaultdict(F), defaultdict(F)
        for w, law in labels:
            mass, post = conditional(law, k)
            for x, pr in post.items():
                got[x] += w * mass * pr / denom
                unweighted[x] += w * pr
        assert got == want
        if k == 4:
            assert unweighted != want
        cases += len(got)
    print("C4 translated counts and reweighted labels", len(labels), "components",
          cases, "positive outcomes across 9 slices")


def check():
    for b in range(2, 101):
        pairs(b)
    for b in range(2, 6):
        for a in range(2, 7):
            for beta in [F(1, 4), F(1, 3), F(2, 5)]:
                check_parts(b, a, beta)
    print("Pair identities 99, multipartite rational profiles 60")
    for d in range(3, 7):
        for r in range(3, d + 1):
            complete(d, r)
    print("Descending completions and inclusion-exclusion 10 hypergraphs")
    shifted()


if __name__ == "__main__":
    check()
