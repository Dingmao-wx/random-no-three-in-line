"""Reproduce finite checks of the degree mark calculation. Python 3.10+."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, cos, exp, factorial, prod, sqrt
from degree_marks import estimate, periodic


def host_checks(edges, n, p):
    """Integrate all paths of the joint threshold coupling exactly."""
    B = max(sum(i in e and j in e for e in edges)
            for i, j in combinations(range(n), 2))
    q = len(edges[0])-1
    assert all(len(e) == q+1 for e in edges)
    def label(S):
        return S.difference(*(e for e in edges if e <= S))

    laws = {}
    for bits in product([0, 1], repeat=n):
        S = frozenset(i for i, b in enumerate(bits) if b)
        laws[S] = p**len(S)*(1-p)**(n-len(S))
    assert sum(laws.values()) == 1
    visited = 0
    for x in range(n):
        order = [i for i in range(n) if i != x]
        target = {S: w for S, w in laws.items() if x in label(S)}
        mass = sum(target.values())
        target = {S: w/mass for S, w in target.items()}
        current = {(frozenset(), frozenset([x])): 1-p,
                   (frozenset([x]), frozenset([x])): p}
        done = {x}
        for y in order:
            new = defaultdict(F)
            for (s, t), weight in current.items():
                candidates = [(a, w) for a, w in target.items() if a & done == t]
                accept = sum((w for a, w in candidates if y in a), F()) / sum(
                    w for a, w in candidates)
                upper = sum((p**len(e-done-{y}) for e in edges
                             if {x, y} <= e and (e & done) <= t), F())
                assert p*(1-upper) <= accept <= p
                for a, b, f in [(s, t, 1-p), (s|{y}, t, p-accept),
                                (s|{y}, t|{y}, accept)]:
                    if f:
                        new[a, b] += weight*f
            done.add(y)
            current = new
        orig, cond = defaultdict(F), defaultdict(F)
        for (s, t), weight in current.items():
            orig[s] += weight
            cond[t] += weight
            assert t-{x} <= s
        assert orig == laws and cond == target
        for y in order:
            loss = sum(w for (s, t), w in current.items()
                       if y in label(s) and y not in label(t))
            ry = sum(w for s, w in laws.items() if y in label(s))
            assert loss <= 2*B*ry*p**(q-1)
        visited += len(current)
    return visited


def H(t):
    u = t % 1
    return u*(1-u)


def lattice_checks():
    cases = 0
    for a, b in [(1, 1), (1, 3), (4, 1), (2, 3), (1, 9)]:
        mark = [F(-a, 5), F(b, 5)]
        prob = [F(b, a+b), F(a, a+b)]
        law = {F(0): F(1)}
        for j in range(1, 7):
            nxt = defaultdict(F)
            for v, mass in law.items():
                for y, w in zip(mark, prob):
                    nxt[v+y] += w*mass
            law = nxt
            var = sum(z*z*w for z, w in law.items())
            phases = [F(k, 11) for k in range(-11, 12)]
            vals, err = periodic(list(map(float, mark)), list(map(float, prob)), j,
                                 list(map(float, phases)), 512)
            mx = var+sum(w*H(-z) for z, w in law.items())
            for t, val in zip(phases, vals):
                R = ceil(abs(t)+max(map(abs, law)))+1
                direct = sum(w*sum(abs(k-t+z)-abs(k-t) for k in range(-R, R+1))
                             for z, w in law.items())
                formula = var+sum(w*H(t-z) for z, w in law.items())-H(t)
                assert 0 <= direct == formula <= mx
                assert abs(val-float(formula)) <= err+1e-12
                cases += 1
    return cases


def newton_checks():
    cases = 0
    for R in range(4, 15):
        for step in (2, 3, 17, 101):
            def lagrange(j, t):
                return prod(F(t-i*step, (j-i)*step) for i in range(R) if i != j)
            weights = [lagrange(j, 2)-2*lagrange(j, 1)+lagrange(j, 0) for j in range(R)]
            for i in range(R):
                assert sum(w*(j*step)**i for j, w in enumerate(weights)) == 2**i-2+0**i
                cases += 1
    return cases


def compare():
    expected = [1+(1-exp(-8))/8, 1+4/27*(1-exp(-13.5)*cos(9*sqrt(3)/2))]
    for d, ref in zip((2, 3), expected):
        v = sum(exp(-d*d)*(d*d)**k/factorial(k)*float(H(F(k, d))) for k in range(100))
        assert abs(1+v-ref) < 1e-13
        print(f"Variance 1, jump -1/{d}, limit at zero {1+v:.10f}")
    assert expected[1] > expected[0]
    # Smoke test on a synthetic degree histogram.
    hist = {5: 15, 4: 15, 0: 1}
    args = [estimate(hist, 2, 12, K) for K in (500, 4000)]
    for key in ('scaled_equal_gain', 'scaled_deficiency'):
        assert abs(args[0][key]-args[1][key]) < sum(r['scaled_truncation'] for r in args)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    fano = [frozenset((a-1, b-1, (a^b)-1))
            for a, b in combinations(range(1, 8), 2) if b < (a^b)]
    twins = [frozenset((a, b, c)) for a in (0, 1) for b, c in [(2, 3), (3, 4), (4, 5)]]
    assert len(fano) == 7
    for name, edges, n in [('Fano', fano, 7), ('shared links', twins, 6)]:
        totals = sum(host_checks(edges, n, p) for p in [F(1, 8), F(1, 3), F(2, 3)])
        print(name, totals, "terminal source-target pairs over all roots and rates")
    print(newton_checks(), "exact second differences by interpolation")
    print(lattice_checks(), "exact periodic identities and floating Fourier checks")
    compare()
