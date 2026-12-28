"""Finite checks for the label spectrum, including every clock order."""
from fractions import Fraction as R
from itertools import product, permutations
from math import prod
from random import Random
from bands import LabelSpectrum, at

if not __debug__:
    raise RuntimeError("enable assertions")
rng = Random(2601)
p, half = R(1, 64), R(1, 2)
fair = (half, half)


def check_paths(law, refs, rates):
    x = LabelSpectrum(law, refs, rates)
    assert x.U[0] == x.sigma**2/4 and min(x.U) >= 0
    assert x.delta <= x.sigma
    (lo, hi), (sqlo, sqhi) = x.bounds(10)
    assert 0 <= lo <= hi and 0 <= sqlo <= sqhi
    assert sqhi <= 256*x.sigma*x.delta
    for h in range(10):
        band, gain, _ = x.interval(h)
        assert 0 <= band <= 12*gain
    n = len(refs)
    cache = {}

    def state(idx, y):
        key = (idx, tuple(y[i] for i in idx))
        if key not in cache:
            q = prod((refs[i][y[i]] for i in idx), start=R(1))
            a, b = R(0), R(0)
            for (z, label), w in law.items():
                if all(z[i] == y[i] for i in idx):
                    a += w
                    b += w*label
            cache[key] = (a+q)/(2*q), b/(2*q), b/(a+q)
        return cache[key]

    paths = 0
    late = R(0)
    for size in range(n+1):
        for order in permutations(range(n), size):
            paths += 1
            jumps = post = energy = cost = endpoint = R(0)
            for y in product(*(range(len(row)) for row in refs)):
                q = prod(row[j] for row, j in zip(refs, y))
                m, b, r = R(1), x.sigma/2, x.sigma/2
                stop = False
                for i in range(1, size+1):
                    a, z, t = state(order[:i], y)
                    inc = q*(z-b)**2
                    if stop:
                        post += inc
                    else:
                        assert inc <= q*(8*a*(t-r)**2+2*(a-m)**2)
                    jumps += inc
                    cost += q*a*(t-r)**2
                    m, b, r = a, z, t
                    stop |= m > R(4, 3)
                endpoint += q*b*b
                energy += q*(m-1)**2
            mask = sum(1 << i for i in order)
            f, d, _ = x.tables[mask]
            assert jumps == endpoint-x.U[0] and cost == f-x.U[0] and energy == d
            assert post <= 16*d and jumps <= 8*cost+2*d+post
            late += post
    return paths, late, lo


rare = (R(1, 64), R(63, 64))
law = {((0, 0), 1): half, ((1, 1), 0): half}
paths, late, excess = check_paths(law, [rare, fair], [p, p])
assert late > 0 and excess > 0
print("Positive post-stop cost and positive interval excess confirmed")
for n in range(1, 5):
    for trial in range(3):
        counts = {(y, b): rng.randrange(1, 9) if not b else rng.randrange(2)
                  for y in product([0, 1], repeat=n) for b in (0, 1)}
        counts[(0,)*n, 1] = 1
        law = {k: R(v, sum(counts.values())) for k, v in counts.items()}
        refs = [rng.choice([fair, (R(1, 4), R(3, 4))]) for _ in range(n)]
        paths += check_paths(law, refs, [p]*n)[0]
print(paths, "ordered observation schedules passed, including all partial schedules")

# Exact rational realization of H_K on a binary cube with nested parity products.
for k in [2, 4, 6]:
    scale = R(1, 8**(k+1))
    rates = [p]+[p*R(j-1, j) for j in range(2, k+1)]
    law = {}
    for y in product([0, 1], repeat=k):
        mass = 1+scale*sum(8**j*(-1)**sum(y[:j]) for j in range(2, k+1))
        law[y, y[0]] = mass/2**k
    x = LabelSpectrum(law, [fair]*k, rates)
    assert x.D == (0, 0)+tuple(scale**2/(4*j) for j in range(2, k+1))
    for j in range(17):
        t = R(j, 16)
        lhs = (1-t)**2*at(x.D, t, 2)*4/scale**2
        assert lhs == 1-t**(k-1)*(1+(k-1)*(1-t))
print("3 prescribed divergence polynomials and 51 second-derivative identities passed")
