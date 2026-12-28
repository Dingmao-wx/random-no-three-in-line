"""Exact regression examples for (25.2) to (25.4) and the prime mask."""
from fractions import Fraction as R
from itertools import product
from math import prod, comb
from random import Random
from exposure import Exposure, at

if not __debug__:
    raise RuntimeError("enable assertions")
rng = Random(251)
fair = (R(1, 2),)*2
p = R(1, 64)


def verify(x):
    assert x.D[0] == 0 and min(x.D) >= 0
    assert x.F[0] == (x.sigma/2)**2 and x.error[0] == x.sigma
    for t in map(lambda j: R(j, 8), range(9)):
        assert x.derivative_bounds(t)
        weights = [prod(t*q if s >> i & 1 else 1-t*q for i, q in enumerate(x.rates))
                   for s in range(len(x.tables))]
        assert sum(weights) == 1
        for col, poly in zip(zip(*x.tables), [x.F, x.D, x.error]):
            assert sum(v*w for v, w in zip(col, weights)) == at(poly, t)
        # Direct finite differences with the differentiated indices omitted.
        for j, poly, order in [(0, x.F, 1), (1, x.D, 1), (1, x.D, 2)]:
            total = R(0)
            for s, w in enumerate(weights):
                missing = [(1 << i, q/(1-t*q)) for i, q in enumerate(x.rates)
                           if not s >> i & 1]
                def value(mask):
                    return x.tables[mask][j]
                for a, qa in missing:
                    if order == 1:
                        total += w*qa*(value(s+a)-value(s))
                    else:
                        for b, qb in missing:
                            if a != b:
                                total += w*qa*qb*(value(s+a+b)-value(s+a)-value(s+b)+value(s))
            assert total == at(poly, t, order)


for case in range(24):
    n = 1+case % 6
    refs = []
    for i in range(n):
        raw = [rng.randrange(1, 10) for _ in range(2+(i+case) % 2)]
        refs.append(tuple(R(v, sum(raw)) for v in raw))
    mass = {}
    for y in product(*(range(len(row)) for row in refs)):
        mass[y, 0] = rng.randrange(1, 9) * (10**7 if case % 3 == 0 else 3)
        mass[y, 1] = rng.randrange(4)
    mass[y, 1] = 1
    z = sum(mass.values())
    x = Exposure({k: R(v, z) for k, v in mass.items()}, refs,
                 [rng.choice([0, p, R(1, 67), R(1, 401)]) for _ in refs])
    verify(x)
print("24 joint laws, including rare labels and zero rates, passed at 9 times each")

for n in [2, 4, 6]:
    support = list(product(range(2), repeat=n))
    x = Exposure({(y, sum(y) % 2): R(1, 2**n) for y in support}, [fair]*n, [p]*n)
    verify(x)
    assert x.delta == 0 and at(x.error) == (1-p**n)/2
    x = Exposure({(y, y[0]): R(2, 2**n) for y in support if sum(y) % 2 == 0},
                 [fair]*n, [p]*n)
    verify(x)
    assert x.D == (0,)*n + (p**n/4,)
print("3 product laws and 3 parity constraints passed, including pure highest degree")

# The rows below implement the observation law without enumerating 2**384 masks.
# All coordinates equal the label under P, while Q is uniform and independent.
k = 384
weights = [comb(k, j)*p**j*(1-p)**(k-j) for j in range(k+1)]
assert sum(weights) == 1
err = weights[0]/2
delta = sum(weights[j]*(2**(j-1)-1) for j in range(1, k+1))
assert err < R(1, 128) and delta == ((1+p)**k + (1-p)**k)/2 - 1
assert delta > R(1, 2*65536)  # log(64(1+J)) > 1
print("384 identical fair bits passed the prediction hypothesis and cost bound")

primes = (67, 71, 73, 79, 83)
prob = {}
for bits in product([0, 1], repeat=len(primes)):
    m = prod(q for q, b in zip(primes, bits) if b)
    prob[m] = prod(R(1, q**b) for q, b in zip(primes, bits))
norm = sum(prob.values())
for m in prob:
    want = prod(R(1, q+1) for q in primes if m % q == 0)
    assert sum(w for j, w in prob.items() if j % m == 0)/norm == want
print("32 conditioned squarefree divisibility probabilities matched exactly")
