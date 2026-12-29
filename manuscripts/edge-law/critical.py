"""Rational enclosures of log(2A)+B_c(x) in Section 8, for irrational x.

Pass a closed rational interval containing x and a positive rational c.
No Diophantine or stationarity condition is inferred from this enclosure.
"""
from fractions import Fraction as F
from math import floor, gcd


def _atan(q):
    z = F(1, q)
    a = sum((-1)**i*z**(2*i+1)/(2*i+1) for i in range(16))
    return a, a+z**33/33


def _A():
    # Machin's identity and the first omitted term.
    a, b = _atan(5)
    u, v = _atan(239)
    return 6/(16*b-4*u)**2, 6/(16*a-4*v)**2


def _log_unit(y):
    assert 1 <= y <= 2
    z = (y-1)/(y+1)
    a = 2*sum(z**(2*i+1)/(2*i+1) for i in range(14))
    return a, a+2*z**29/(29*(1-z*z))


def _log(y):
    if y < 1:
        lo, hi = _log(1/y)
        return -hi, -lo
    n = 0
    while y > 2:
        y /= 2
        n += 1
    a, b = _log_unit(y)
    u, v = _log_unit(F(2))
    return a+n*u, b+n*v


def _product(a, b):
    values = [x*y for x in a for y in b]
    return min(values), max(values)


def _g2(s):
    return 1-1/(1+s)**2


def _side(lo, hi, c, n):
    sl = su = rl = ru = F(0)
    for j in range(1, n+1):
        a, b = j/hi, j/lo
        if floor(a) == floor(b):
            sl += (1-b % 1)/j**2
            su += (1-a % 1)/j**2
        else:
            su += F(1, j**2)
        # Active directions have u < j/y. Equality can be ignored for
        # irrational y. Count definite and possible rays separately.
        low = sum(gcd(i, j) == 1 for i in range(1, floor(a)+1))
        high = low+sum(gcd(i, j) == 1 for i in range(floor(a)+1, floor(b)+1))
        rl += low*_g2(c*lo/j)/j**2
        ru += high*_g2(c*hi/j)/j**2
    # For each y the count is <= j/y and g''(cy/j) <= 2cy/j.
    return (sl, su+F(1, n)), (rl, ru+2*c/n)


def threshold(left, right, c, n=100):
    """Return rational lower and upper bounds. Runtime grows near the ends."""
    if any(not isinstance(v, (int, F)) for v in (left, right, c)):
        raise TypeError("supply integers or Fractions")
    a, b, c = map(F, (left, right, c))
    if not (0 < a < b < 1 and c > 0 and isinstance(n, int) and n > 0):
        raise ValueError("require 0 < left < right < 1, c>0 and positive integer cutoff")
    (s, t), (r, u) = _side(a, b, c, n)
    (v, w), (y, z) = _side(1-b, 1-a, c, n)
    A, B = _A()
    inner = s+v-(2+u+z)/A, t+w-(2+r+y)/B
    p = (a*(1-b), b*(1-a))
    g, h = _product(p, inner)
    l, m = _product((1-b, 1-a), (_log(a)[0], _log(b)[1]))
    d, e = _product((a, b), (_log(1-b)[0], _log(1-a)[1]))
    return 2+_log(2*A)[0]+l+d+g, 2+_log(2*B)[1]+m+e+h


def decimal_bounds(interval, places=5):
    """Round the lower endpoint down and the upper endpoint up."""
    scale = 10**places

    def show(q):
        sign = "-" if q < 0 else ""
        i, j = divmod(abs(q), scale)
        return f"{sign}{i}.{j:0{places}d}"

    a, b = interval
    return show(floor(a*scale)), show(-floor(-b*scale))
