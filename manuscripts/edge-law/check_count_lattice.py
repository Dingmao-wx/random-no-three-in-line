"""Checks for Section 6.5. Standard library only. Run with assertions enabled.

The binomial example is a synthetic marked Poisson score, not a grid simulation.
Computations after the coupling check use floating point and truncated tails.
"""
from bisect import bisect_left
from fractions import Fraction
from itertools import product, accumulate
from math import ceil, cos, erfc, exp, fsum, pi, sqrt


C = pi/sqrt(6)
A = 2/C
PHI1 = exp(-0.5)/sqrt(2*pi)


def line_checks():
    for d in range(1, 10):
        for p in map(Fraction, ("1/10", "1/3", "1/2", "9/10")):
            q0 = (1-p)**d
            q1 = d*p*(1-p)**(d-1)
            keep = q1/(q0+q1)/(1-q0)
            assert 0 <= keep <= 1 and 1-keep <= d*p
            out = [Fraction(0)]*(d+1)
            for row in product(range(2), repeat=d):
                k = sum(row)
                mass = p**k*(1-p)**(d-k)
                if not k:
                    out[0] += mass
                    continue
                out[0] += mass*(1-keep)
                for i, occupied in enumerate(row):
                    out[i+1] += mass*occupied*keep/k
            assert out == [q0/(q0+q1)]+[q1/d/(q0+q1)]*d
    print("36 conditional line laws checked with fractions")


def normal_gap(z):
    y = abs(A*z)
    return sqrt(2/pi)*exp(-y*y/2)-y*erfc(y/sqrt(2))


def period(width, x):
    x -= round(x)
    r = ceil(10*width+1)
    return fsum(normal_gap((k-x)/width) for k in range(-r, r+1))


def fourier(width, x):
    # Sum the non-exponential part analytically by the Bernoulli polynomial.
    x %= 1
    r = ceil(10/width)
    correction = fsum(cos(2*pi*m*x)*exp(-2*(pi*m*width/A)**2)/m**2
                      for m in range(1, r+1))
    return width/A+A/width*(x*x-x+1/6-correction/pi**2)


def spectrum():
    for w in (0.01, 0.1, 0.5, 1, 2, 10, 100):
        for i in range(101):
            assert abs(period(w, i/101)-fourier(w, i/101)) < 1e-11
            assert period(w, i/101) <= period(w, 0)+1e-12
    print("707 spatial and Fourier sums agree within 1e-11")


def poisson(h, r):
    mode = int(h)
    terms = {mode: 1.0}
    for k in range(mode, mode+r):
        terms[k+1] = terms[k]*h/(k+1)
    for k in range(mode, max(0, mode-r), -1):
        terms[k-1] = terms[k]*k/h
    mass = fsum(terms.values())
    return [(k, v/mass) for k, v in terms.items()]


def binomial(k):
    # Centred sum of k independent fair signs.
    m = k//2
    terms = {m: 1.0}
    for j in range(m, min(k, m+ceil(5*sqrt(k))+1)):
        terms[j+1] = terms[j]*(k-j)/(j+1)
    terms.update({k-j: v for j, v in terms.items()})
    mass = fsum(terms.values())
    return [(2*j-k, v/mass) for j, v in terms.items()]


def score(h, L):
    # l' = -2 L / C plus a fair sign, l'' = -2 L / C^2.
    # All scores divided by 2 L h. Truncate at roughly ten sd.
    s = sqrt(h)
    theta, b, bp = 0.3, -2*L/C, 1-2*L/C**2
    rows = []
    for k, pk in poisson(h, ceil(10*s)):
        d = k-h
        a = (theta*b*d+C/2*(b*b*(d*d-h)+bp*d))/(2*L*h)
        items = sorted((((theta+C*b*d)*z+C/2*(z*z-k))/(2*L*h), p)
                       for z, p in binomial(k))
        x, mass = zip(*items)
        left = [0.0]+list(accumulate(mass))
        weighted = [0.0]+list(accumulate(t*p for t, p in items))
        assert abs(weighted[-1]) < 1e-10
        rows.append((a, pk, x, left, weighted))

    def improvement(t):
        total = 0
        for a, pk, x, left, weighted in rows:
            u = a+t
            if -u <= x[0] or -u >= x[-1]:
                continue
            j = bisect_left(x, -u)
            total += 2*pk*(min(u, 0)-u*left[j]-weighted[j])
        return s*total

    best = max(improvement(-row[0]) for row in rows)
    equal = improvement(0)
    fixed = fsum(pk*sum(abs(z)*(p-q) for z, p, q in zip(x, left[1:], left))
                 for _, pk, x, left, _ in rows)
    w = s/L
    theory = PHI1*(period(w, 0)+period(w, 2*h))
    test = PHI1*(period(w, h+s)+period(w, h-s))
    assert -1e-9 <= equal <= best+1e-9
    return best, theory, max(0, equal), test, fixed


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    line_checks()
    spectrum()
    print("Synthetic scores with sigma=1. Each pair is finite score / limit formula.")
    print("h L   maximum           equal priors      count preserving")
    for h, L in [(10000, 1000), (10100, 1000), (10000.25, 1000),
                 (10000.25, 200), (10000.25, 50), (10000.25, 20)]:
        b, u, e, t, f = score(h, L)
        print(h, L, *(f"{v:.6f}" for v in (b, u, e, t, f, 2/pi)))
        assert max(abs(b-u)/(1+u), abs(e-t)/(1+t), abs(f-2/pi)) < 0.025
