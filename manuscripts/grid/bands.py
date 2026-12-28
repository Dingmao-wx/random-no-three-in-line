"""Exact label energy and dyadic intervals for Section 26 (small alphabets)."""
from fractions import Fraction as R
from math import prod
from exposure import Exposure, polynomial, at


class LabelSpectrum(Exposure):
    """Exposure with the positive-label subdensity under the reference law.

    self.U[j] is the contribution from sets of j coordinates, including
    the mask weights and the factor 1/4. Zero rates are allowed.
    """

    def __init__(self, law, refs, rates):
        refs = tuple(tuple(map(R, row)) for row in refs)
        super().__init__(law, refs, rates)
        tables = []
        for mask in range(1 << len(refs)):
            idx = [i for i in range(len(refs)) if mask >> i & 1]
            mass = {}
            for (x, bit), weight in law.items():
                if bit:
                    key = tuple(x[i] for i in idx)
                    mass[key] = mass.get(key, R(0)) + R(weight)/2
            tables.append(sum(v*v/prod(refs[i][a] for i, a in zip(idx, key))
                              for key, v in mass.items()))
        self.U = polynomial(tables, self.rates)

    def interval(self, h):
        """Return (degree-band mass, time increment, positive excess)."""
        if not isinstance(h, int) or h < 0:
            raise ValueError("nonnegative integer required")
        k = 1 << h
        start, end = 1-R(1, k), 1-R(1, 2*k)
        gain = at(self.U, end)-at(self.U, start)
        price = 4*self.pmax*self.sigma*(end-start)/(1-self.pmax)
        return sum(self.U[k:2*k], R(0)), gain, max(R(0), gain-price)

    def bounds(self, depth=12):
        """Enclose the total excess and squared excess (including the tail).

        Each pair has the certified lower endpoint first. The tail of
        the gain dominates the tail of the excess term by term.
        """
        if not isinstance(depth, int) or depth < 0:
            raise ValueError("nonnegative integer required")
        values = [self.interval(i)[2] for i in range(depth)]
        tail = at(self.U)-at(self.U, 1-R(1, 1 << depth))
        total = sum(values, R(0))
        squares = sum((v*v for v in values), R(0))
        return (total, total+tail), (squares, squares+tail*tail)
