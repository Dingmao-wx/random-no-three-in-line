"""Subset packing certificates. Python 3.10+, standard library only.

Input: positive rational edge weights keyed by frozensets of integer vertices,
and a function pi(S) giving the exact inclusion probability. The probability
bounds require log-submodular inclusions, an assumption on the input law.
Floating point finds candidate prices. All certificate computations are rational.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod, isfinite


def subsets(X):
    v = sorted(X)
    for i in range(len(v) + 1):
        yield from map(frozenset, combinations(v, i))


def product_law(probabilities):
    p = tuple(map(Q, probabilities))
    if not all(0 <= x <= 1 for x in p):
        raise ValueError("invalid probability")
    return lambda S: prod((p[i] for i in S), start=Q(1))


def fixed_size(n, l):
    if not 0 <= l <= n:
        raise ValueError("invalid sample size")
    return lambda S: Q(comb(l, len(S)), comb(n, len(S)))


def _power_interval(base, exponent, bits):
    """Enclose a positive rational to a rational power, by integer comparisons."""
    base, exponent = Q(base), Q(exponent)
    if base <= 0 or type(bits) is not int or bits < 1:
        raise ValueError("need a positive base and positive integer precision")
    v = base**exponent.numerator
    d = exponent.denominator
    if d == 1:
        return v, v
    # Choose a dyadic step, then take the floor of (v / step**d)**(1/d).
    e = (v.numerator.bit_length() - v.denominator.bit_length()) // d
    step = Q(2)**(e - bits)
    y = v / step**d
    n = y.numerator // y.denominator
    lo, hi = 0, 1 << ((n.bit_length() + d - 1)//d)
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**d <= n:
            lo = mid
        else:
            hi = mid
    assert 0 < lo and lo**d <= y < hi**d
    return lo*step, (lo if lo**d == y else hi)*step


@dataclass
class Certificate:
    pi: dict
    a: dict
    y: dict
    z: dict
    D: dict
    B: int
    factor: Q

    def optimized(self, order, bits=64):
        """Outward rational bounds on the order-specific packing P_q, Section 11.

        Supply an int or Fraction. A modest numerator and denominator are
        recommended. The lower endpoint for q>1 or upper endpoint for q<1
        applies also to E[Z**q]. The other endpoint need not bound E[Z**q].
        """
        if isinstance(order, float):
            raise TypeError("use Fraction for a fractional order")
        q = Q(order)
        if q <= 0 or type(bits) is not int or bits < 1:
            raise ValueError("need a positive order and positive integer precision")
        m = sum(self.a.values())
        if q == 1:
            return m, m
        # For q>1 round primal terms up, price terms down. Reverse for q<1.
        i = int(q > 1)
        primal = sum(a*_power_interval(a/self.z[X], q-1, bits)[i]
                     for X, a in self.a.items())
        tilted = sum(a*_power_interval(self.D[X], 1-1/q, bits)[1-i]
                     for X, a in self.a.items())
        price = m*_power_interval(tilted/m, q, bits)[1-i]
        lo, hi = (price, primal) if i else (primal, price)
        assert 0 < lo <= hi
        return lo, hi

    def expected_parts(self):
        """E of each summand y[S] * sum_{X containing S} raw[X] I_X / pi(X)."""
        return {S: u*self.factor*sum(v for X, v in self.z.items() if S <= X)
                for S, u in self.y.items() if u > 0}

    def hit(self):
        """Feasible second-moment lower bound and integral cover upper bound."""
        return (sum(self.z.values()) / self.B,
                min(Q(1), sum(self.pi[S] for S in self.y if self.y[S] > 0)))

    def capped(self, t):
        """Bounds for E min(Z,t). Divide by E Z to get testing risk at c=t/E Z."""
        t = Q(t)
        if t <= 0:
            raise ValueError("nonpositive cap")
        lo = sum(min(self.a[X], t * self.z[X]) for X in self.a) / (1 + self.B)
        hi = sum(min(b, self.pi[S]*t) for S, b in self.expected_parts().items())
        return lo, min(hi, t, sum(self.a.values()))

    def second(self):
        """Use conditional Jensen for the lower bound and Lemma 2.1 above."""
        lo = sum(b*b/self.pi[S] for S, b in self.expected_parts().items())
        hi = self.B * sum(a*a / self.z[X] for X, a in self.a.items())
        return max(lo, sum(self.a.values())**2), hi


def solve(weights, pi, steps=1000, tol=1e-9):
    """Find a feasible certificate. Inspect factor >= 1 for optimization accuracy.

    factor = 1 certifies optimality. For factor > 1 the log objective gap
    divided by the mean is at most log(factor), regardless of convergence.
    """
    if not weights or any(w <= 0 for w in weights.values()) or steps < 1:
        raise ValueError("need positive weights and a positive iteration count")
    sub = {X: list(subsets(X)) for X in weights}
    inc = {}
    for X in sub:
        for S in sub[X]:
            inc.setdefault(S, []).append(X)
    p = {S: Q(pi(S)) for S in inc}
    if p[frozenset()] != 1 or any(not (0 < v <= 1) for v in p.values()):
        raise ValueError("check inclusion probabilities; remove impossible edges")
    a = {X: Q(weights[X])*p[X] for X in sub}
    m = sum(a.values())
    # u is normalized price expenditure, u[S] = pi[S] * y[S] / m.
    u = {S: 1/len(inc) for S in inc}
    pf = {S: float(p[S]) for S in inc}
    af = {X: float(a[X]/m) for X in sub}
    if min(pf.values()) == 0 or min(af.values()) == 0:
        raise ArithmeticError("inputs too small for the floating search")
    for _ in range(steps):
        z0 = {X: af[X]/sum(u[S]/pf[S] for S in sub[X]) for X in sub}
        load = {S: sum(z0[X] for X in inc[S])/pf[S] for S in inc}
        if not all(isfinite(v) for v in load.values()):
            raise ArithmeticError("nonfinite search iterate")
        if max(load.values()) <= 1+tol:
            break
        u = {S: u[S]*load[S] for S in inc}
    # Normalize all expenditures exactly; preserve coverage if rounding to zero.
    q = {S: Q(v).limit_denominator(10**10) for S, v in u.items()}
    for X in sub:
        if not any(q[S] for S in sub[X]):
            q[X] = Q(1, 10**12)
    norm = sum(q.values())
    y = {S: m*v/(norm*p[S]) for S, v in q.items()}
    score = {X: sum(y[S] for S in sub[X]) for X in sub}
    raw = {X: a[X]/score[X] for X in sub}
    r = max(sum(raw[X] for X in inc[S])/p[S] for S in inc)
    z = {X: raw[X]/r for X in sub}
    assert r >= 1 and sum(y[S]*p[S] for S in inc) == m
    assert all(sum(z[X] for X in inc[S]) <= p[S] for S in inc)
    assert all(z[X]*score[X]*r == a[X] for X in sub)
    B = max(len({X & Y for Y in sub}) for X in sub)
    return Certificate(p, a, y, z, score, B, r)


if __name__ == "__main__":
    family = {frozenset(X): w for X, w in [
        ((0, 1), 12), ((0, 2), 9), ((0, 3), 3), ((3, 4), 1), ((4,), 2)]}
    for sampling in [product_law([Q(1,3)]*5), fixed_size(5, 3)]:
        cert = solve(family, sampling)
        print("factor", float(cert.factor), "B", cert.B)
        print("edge scores", [(sorted(X), round(float(v), 6)) for X, v in cert.D.items()])
        print("hit", tuple(map(float, cert.hit())))
        print("cap at 2", tuple(map(float, cert.capped(2))))
        print("second", tuple(map(float, cert.second())))
