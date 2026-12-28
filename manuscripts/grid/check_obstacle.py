"""Numerical audit of Section 21. Python 3.10+ and mpmath 1.3.0."""
import mpmath as m


def phi(x):
    return m.exp(-x*x/2) / m.sqrt(2*m.pi)


def Phi(x):
    return m.erfc(-x/m.sqrt(2))/2


def primitive(x):
    return m.sqrt(m.pi/2)*m.erfi(x/m.sqrt(2))


def boundary(a):
    """Solve for b(a) using a monotone bracket. Use m.mpf inputs."""
    if a <= 0:
        raise ValueError("a must be positive")
    target = primitive(a)-m.exp(a*a/2)/a
    lo, hi = -m.mpf(1), a
    while primitive(lo) > target:
        lo *= 2
    # Beyond the working precision the bracket stops shrinking.
    for _ in range(m.mp.prec+12):
        mid = (lo+hi)/2
        if mid == lo or mid == hi:
            break
        if primitive(mid) < target:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2


def profile(r):
    if not 0 <= r <= 1:
        raise ValueError("success probability must lie in [0,1]")
    if r <= m.mpf("0.5"):
        return m.mpf(0)
    if r == 1:
        return m.mpf(1)
    return Phi(boundary(m.sqrt(2)*m.erfinv(2*r-1)))


def check():
    half = m.mpf("0.5")
    assert profile(0) == profile(half) == 0 and profile(1) == 1
    prev = -m.inf
    for value in ["0.001", "0.1", "0.7", "1", "1.5", "3", "5"]:
        a = m.mpf(value)
        b = boundary(a)
        assert prev < b < a
        prev = b
        scale = m.exp(-b*b/2)

        def slope(u):
            return -scale*(primitive(u)-primitive(b))

        def v(u):
            return scale*m.exp(u*u/2)+u*slope(u)

        assert abs(v(b)-1)+abs(slope(b))+abs(v(a)) < m.mpf("1e-80")
        for j in range(1, 10):
            u = b+(a-b)*j/10
            assert 0 < v(u) < 1 and slope(u) < 0
            assert abs(m.diff(v, u, 2)-u*m.diff(v, u)+v(u)) < m.mpf("1e-80")
        # Direct integration of the primal value on the transition interval.
        residual = m.quad(lambda u: (v(u)**2-slope(u)**2)*phi(u), [b, a])
        assert abs(residual) < m.mpf("1e-80")
        assert abs(profile(Phi(a))-Phi(b)) < m.mpf("1e-80")
    print("7 boundary, ODE and primal integral checks passed.")
    print("s           upper B log(1/V)/sqrt(V)    lower B log(1/V)/V")
    for exponent in [3, 6, 12, 24, 48, 72]:
        s = m.mpf(10)**(-exponent)
        j = profile(half+s)
        vu = s*s
        vl = s*(half-s)
        up = j/2*m.log(1/vu)/m.sqrt(vu)
        low = (1-2*s)*j*m.log(1/vl)/vl
        assert abs(2*s*s+(1-2*s)*(half+s)-half) < m.mpf("1e-90")
        assert abs(2*s*(s-half)**2+(1-2*s)*s*s-vl) < m.mpf("1e-90")
        print(f"1e-{exponent:<7} {m.nstr(up, 12):<28} {m.nstr(low, 12)}")
        for variance, defect in [(vu, j/2), (vl, (1-2*s)*j)]:
            R = 3+m.sqrt(2*m.log(1/variance))
            # E[(2-G)^2 1_{G<2-R}], evaluated by integration by parts.
            err = 5*Phi(2-R)+(R+2)*phi(2-R)
            assert R**2*defect >= 2*variance-err
    assert abs(up-half) < m.mpf("0.025") and abs(low-1) < m.mpf("0.05")
    print("Limiting constants from the proof: 1/2 and 1.")


if __name__ == "__main__":
    with m.workdps(105):
        check()
