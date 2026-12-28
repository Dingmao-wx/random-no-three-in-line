"""Exact small finite examples for Section 25. Exponential in the dimension."""
from fractions import Fraction as R
from math import prod


def polynomial(table, rates):
    """Coefficients of the expectation of table[S] at rates t * rates."""
    diff = list(table)
    n = len(rates)
    for i in range(n):
        bit = 1 << i
        for s in range(1 << n):
            if s & bit:
                diff[s] -= diff[s ^ bit]
    coeff = [R(0)] * (n + 1)
    for s, v in enumerate(diff):
        coeff[s.bit_count()] += v * prod(p for i, p in enumerate(rates) if s >> i & 1)
    return tuple(coeff)


def at(coeff, t=1, order=0):
    """Evaluate a derivative (order zero by default) at a rational number."""
    if not isinstance(order, int) or order < 0:
        raise ValueError("invalid derivative order")
    t = R(t)
    return sum((a * prod(range(j-order+1, j+1)) * t**(j-order)
                for j, a in enumerate(coeff) if j >= order), R(0))


class Exposure:
    """law[(tuple of zero-based symbols, label)] = joint probability.
    refs[i] gives positive probabilities for coordinate i under Q.
    Use integers or Fractions for exact input. Rates are in [0,1/64].
    F, D, error are polynomial coefficients in increasing degree.
    """

    def __init__(self, law, refs, rates):
        self.rates = rates = tuple(map(R, rates))
        refs = tuple(tuple(map(R, row)) for row in refs)
        law = {key: R(value) for key, value in law.items()}
        n = len(rates)
        if n != len(refs) or any(p < 0 or p > R(1, 64) for p in rates):
            raise ValueError("invalid rates")
        if any(sum(row) != 1 or min(row) <= 0 for row in refs):
            raise ValueError("reference must have full support")
        if sum(law.values()) != 1 or min(law.values()) < 0:
            raise ValueError("invalid law")
        for x, b in law:
            if b not in (0, 1) or len(x) != n or any(
                    not isinstance(a, int) or not 0 <= a < len(refs[i])
                    for i, a in enumerate(x)):
                raise ValueError("invalid symbol or label")
        self.sigma = sum(w for (_, b), w in law.items() if b)
        if not 0 < self.sigma <= R(1, 2):
            raise ValueError("use the less frequent positive label")
        self.J, self.pmax = sum(rates, R(0)), max(rates, default=R(0))
        self.tables = []
        for s in range(1 << n):
            idx = [i for i in range(n) if s >> i & 1]
            atoms = {}
            for (x, b), w in law.items():
                atoms.setdefault(tuple(x[i] for i in idx), [R(0), R(0)])[b] += w
            f, d, err = R(0), R(-1), R(0)
            for y, (a, b) in atoms.items():
                q = prod((refs[i][j] for i, j in zip(idx, y)), start=R(1))
                f += b*b / (2*(a+b+q))
                d += (a+b)**2 / q   # chi^2 = sum P^2 / Q - 1
                err += min(a, b)
            self.tables.append((f, d/4, err))
        self.F, self.D, self.error = (polynomial(col, rates) for col in zip(*self.tables))
        self.delta = 4*at(self.D)

    def derivative_bounds(self, t):
        """Test Lemma 25.3 without taking a square root."""
        t = R(t)
        if not 0 <= t <= 1:
            raise ValueError("t outside [0,1]")
        v, g, h = (at(self.D, t, j) for j in range(3))
        theta, a = self.sigma/2, at(self.F, t, 1)
        excess = max(0, a-2*self.pmax*theta-g/2)
        return (min(v, g, h, a) >= 0 and a <= self.J*theta
                and excess**2 <= 8*(theta+v)*h)
