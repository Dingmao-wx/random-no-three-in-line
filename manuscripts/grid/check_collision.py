"""Numerical normalization tests for Section 19. No minimizer is fitted."""
from math import cos, exp, inf, log, pi, sqrt
from scipy.integrate import quad
from scipy.special import dawsn, i0e


def integrate(f, left, right, **kw):
    value, error = quad(f, left, right, epsabs=2e-11, epsrel=2e-11,
                        limit=300, **kw)
    assert error < 1e-8
    return value


def ramp(s):
    # Inverse transform of |tau| exp(-pi tau^2).
    u = sqrt(pi) * s
    return (1 - 2 * u * dawsn(u)) / pi


def test_gaussian():
    # The test law has area density exp(-pi |x|^2).
    assert abs(integrate(ramp, 0, inf)) < 2e-11
    worst = 0
    for h in (0.125, 0.5, 1, 2, 8):
        for x in (0, 0.35, 1, 2):
            # Use paired offsets, so first-order terms cancel.
            def projected(s):
                def pair(angle):
                    z = x * cos(angle)
                    return (exp(-pi*(z-s)**2) + exp(-pi*(z+s)**2)
                            - 2*exp(-pi*z*z))
                return 2 * integrate(pair, 0, pi/2)
            # Large offsets contribute just the constant subtraction.
            # Integrate that constant on (end,infinity) by zero kernel mass.
            end = x + 7
            got = integrate(lambda s: ramp(s/h)*projected(s)/h**2, 0, end)
            got += (2*pi*i0e(pi*x*x/2)
                    * integrate(lambda s: ramp(s/h)/h**2, 0, end))
            want = exp(-pi*x*x/(1+h*h))/(1+h*h)
            worst = max(worst, abs(got-want))
        z = 1+h*h
        norm = integrate(lambda r: 2*pi*r*exp(-pi*r*r*(1+2/z))/z**2, 0, inf)
        assert abs(norm - 1/(z*(z+2))) < 1e-11
    assert worst < 2e-10
    print("Gaussian ramp inversion: 20 points, absolute error below 2e-10.")
    print("Five weighted Gaussian integrals agree within 1e-11.")


def trapezoid(x, a, b, c):
    # Sum of independent uniforms with half-widths a,b and total shift c.
    return max(0, min(2*min(a, b), a+b-abs(x-c))) / (4*a*b)


def rectangle(e, remainder):
    # Four quadrants times two slope charts. The angular Jacobian
    # cancels the scale of the cubic integral in each chart.
    def chart(t, exchange):
        a, b = (t, 1) if exchange else (1, t)
        u, c = (1-e)*a, -e*a
        knots = sorted({center+i*w+j*b for w, center in ((a, 0), (u, c))
                        for i in (-1, 1) for j in (-1, 1)})
        def integrand(x):
            f = trapezoid(x, a, b, 0)
            g = trapezoid(x, u, b, c)
            return (g-f)**2*(g+2*f) if remainder else g**3
        # Two-point Gauss rule is exact on each cubic piece.
        total = 0
        for l, r in zip(knots, knots[1:]):
            d, m = (r-l)/2, (r+l)/2
            total += d*(integrand(m-d/sqrt(3)) + integrand(m+d/sqrt(3)))
        return total
    return 4*sum(integrate(lambda t: chart(t, b), 0, 1, points=[e, 1-e])
                 for b in (False, True))


def test_compression():
    print("Uniform square under one-sided compression")
    print("epsilon       cubic remainder/epsilon      entropy remainder/epsilon")
    for j in (2, 4, 6, 8, 10, 12):
        e = 2**-j
        assert abs(rectangle(e, False)-1.5/(1-e)) < 2e-10
        rem = rectangle(e, True)
        assert rem > 0
        print(f"{e:10.8f}    {rem/e:17.9f}               {(-log(1-e)-e)/e:12.9f}")
    print("Six determinant scalings agree within 2e-10.")


if __name__ == "__main__":
    test_gaussian()
    test_compression()
