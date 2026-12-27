"""Steiner critical profiles, Python 3.10+. See Theorem 6.1."""
from fractions import Fraction
from math import exp, expm1, inf, isfinite, sqrt
from statistics import NormalDist


def pasch_counts(host):
    """Return (number of Pasches, normalized density) from a pair_score.Host."""
    N = host.N
    if host.q != 2 or host.d != N-1 or N <= 3:
        raise ValueError("a Steiner triple system on more than three points is required")
    doubles = 0
    for x, y in host.A:
        _, graph = host.witnesses(x, y)
        doubles += sum(n == 2 for n in graph.values())
    count, remainder = divmod(doubles, 6)
    if remainder:
        raise ArithmeticError("inconsistent witness counts")
    return count, Fraction(24*count, N*(N-1)*(N-3))


def critical_errors(lam, rho, t=inf):
    """Limiting errors (old paths, all paths). These are asymptotic parameters."""
    if not (isfinite(lam) and lam > 0 and 0 <= rho <= 1):
        raise ValueError("need a finite positive lambda and rho in [0,1]")
    if not t >= 0:
        raise ValueError("need nonnegative horizon in hazard units")
    if t == 0:
        return (0.0, 0.0)
    lam *= -expm1(-2.0*t)
    if not lam:
        return (0.0, 0.0)
    Phi = NormalDist().cdf
    sigma = sqrt(lam) * sqrt(1 + float(rho)) / 2
    alpha = lam / 2
    return (2*Phi(sigma/2)-1,
            Phi(sigma/2 + alpha/sigma) - exp(-alpha)*Phi(-sigma/2 + alpha/sigma))
