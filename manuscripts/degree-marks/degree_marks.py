"""Leading terms from a hypergraph degree histogram (Python 3.10+).

The analytical error bound is for Fourier truncation only. All calculations
here use ordinary floating point. The asymptotic hypotheses, including the
pair-degree bound, cannot be checked from a histogram alone.
"""
from cmath import exp as cexp
from math import exp, fsum, isfinite, pi, sqrt


def periodic(marks, weights, draws, phases, modes):
    """Periodised absolute gain of a sum of iid centered marks.

    weights are probabilities. Return the values and an absolute tail bound
    per phase. There is no division by the variance.
    """
    if not isinstance(modes, int) or modes < 1 or not isinstance(draws, int) or draws < 0:
        raise ValueError("Use a positive cutoff and a nonnegative integer draw count")
    if not marks or len(weights) != len(marks) or not all(isfinite(y) for y in marks):
        raise ValueError("A finite nonempty mark law is required")
    if any(p < 0 or not isfinite(p) for p in weights) or abs(fsum(weights)-1) > 1e-10:
        raise ValueError("The weights must be probabilities of total mass one")
    if abs(fsum(y*p for y, p in zip(marks, weights))) > 1e-10:
        raise ValueError("The marks must be centered")
    variance = draws * fsum(y*y*p for y, p in zip(marks, weights))
    coeff = []
    for k in range(1, modes+1):
        terms = [p*cexp(-2j*pi*k*y) for p, y in zip(weights, marks)]
        chi = complex(fsum(c.real for c in terms), fsum(c.imag for c in terms))
        coeff.append((1-chi**draws)/(pi*k)**2)
    values = [variance + fsum((z*cexp(2j*pi*k*(t % 1))).real
                              for k, z in enumerate(coeff, 1)) for t in phases]
    return values, 2/(pi*pi*modes)


def estimate(histogram, q, m, modes=1024):
    """histogram maps degree to multiplicity. Edges have size q+1.

    The reported values approximate 4m/b^2 times each quantity.
    A truncated leading term can be negative near a zero.
    """
    if not isinstance(q, int) or q < 2 or not histogram:
        raise ValueError("Require integer q >= 2 and a degree histogram")
    if any(not isinstance(d, int) or d < 0 or not isinstance(n, int) or n <= 0
           for d, n in histogram.items()):
        raise ValueError("Degrees and multiplicities must be nonnegative and positive integers")
    N = sum(histogram.values())
    if not isinstance(m, int) or not 0 < m < N:
        raise ValueError("The sample size must be an integer in (0,N)")
    p = m/N
    t = [d*p**q for d in histogram]
    mass = [n*p*exp(-a) for n, a in zip(histogram.values(), t)]
    h = fsum(mass)
    if not 1 <= h < 2**48:
        raise ValueError("Check mean or use higher precision")
    prob = [r/h for r in mass]
    b = fsum(r*(q*a-1) for r, a in zip(prob, t))
    if b <= 0:
        raise ValueError("Positive logarithmic slope required")
    marks = [(q*a-1)/b-1 for a in t]
    v = fsum(r*y*y for r, y in zip(prob, marks))
    beta = h-(v-(q-1)/b-q/b**2)/2
    z = sqrt(h+(h-beta)**2)
    values, error = periodic(marks, prob, int(h), [0, 2*beta, beta+z, beta-z], modes)
    phi = 1/sqrt(2*pi*exp(1))
    return dict(h=h, b=b, w2=h*v, scale=4*m/b**2,
                scaled_deficiency=phi*sum(values[:2]),
                scaled_equal_gain=phi*sum(values[2:]),
                scaled_truncation=2*phi*error)
