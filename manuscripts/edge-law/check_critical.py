"""Checks of the critical peak calculation. Python standard library only."""
from fractions import Fraction as F
from math import gcd, floor, fsum, log
from critical import threshold, decimal_bounds
from check_local import saw

if not __debug__:
    raise RuntimeError("enable assertions")


def mesh_checks():
    cases = 0
    for m in range(2, 11):
        for a in range(1, m):
            if gcd(a, m) != 1:
                continue
            r = F(a, m)
            for w in [F(1, 2), F(2, 13), F(1, 16)]:
                for side in [-1, 1]:
                    v = side*w/(m*m)
                    for j in range(1, 42):
                        K = j*m
                        row = range(K+1, K+m+1)
                        fixed = sum(saw(k*r+K*v, side)-saw(k*r, side) for k in row)
                        assert fixed == -side*((j*w) % 1)
                        for end in [-1, 1]:
                            true = sum(saw(k*(r+v), end)-saw(k*r, side) for k in row)
                            discrepancy = true-fixed+v*m*(m+1)/2
                            if discrepancy:
                                assert -floor(-j*w) <= (j+1)*w
                                assert abs(discrepancy) <= 1
                        cases += 1
    print(cases, "translated meshes passed for both final limits")


def slope_checks():
    # Direct partial sums with integer residues. The omitted contribution
    # to the scaled difference has absolute value at most 1/(cutoff*|v|).
    worst = 0
    for m, a in [(2, 1), (5, 2), (7, 5)]:
        for side in [-1, 1]:
            t = 64
            den, num = t*m*m, t*m*a+side
            cutoff = 128*den

            def values():
                for k in range(1, cutoff+1):
                    old, new = k*a % m, k*num % den
                    if side < 0:
                        old, new = old or m, new or den
                    yield (old*t*m-new)/(k*k)
            estimate = -side*fsum(values())-log(t*m)
            worst = max(worst, abs(estimate-1)+den/cutoff)
    assert worst < .05
    print("6 slope constants within 0.05 including tail allowance (floating point)")


def cf_checks():
    cases = 0
    for j in range(2, 12):
        M = j*j
        for i in range(1, M):
            x = F(i, M)
            digits = []
            while x:
                z = 1/x
                digits.append(floor(z))
                x = z % 1
            assert max(digits) <= M
            for end in (0, 1):
                tail = F(1, M+end)
                for a in reversed(digits):
                    tail = 1/(a+tail)
                assert abs(tail-F(i, M)) <= F(1, M)
                # [0; 2, 3, 5+tail] with convergent 3/7, predecessor 1/2.
                y = 1/(2+1/(3+1/(5+tail)))
                assert 1/(49*abs(y-F(3, 7))) == 5+tail+F(2, 7)
                cases += 1
    print(cases, "continued fraction endpoints passed")


def enclosure_checks():
    # sqrt(2)-1 illustrates evaluation only. It is not asserted critical.
    a, b = F(41421356, 10**8), F(41421357, 10**8)
    assert (1+a)**2 < 2 < (1+b)**2
    prev = None
    for c in [F(1, 2), F(1), F(2)]:
        lo, hi = threshold(a, b, c, 128)
        assert (lo, hi) == threshold(1-b, 1-a, c, 128)
        assert lo < hi and (prev is None or hi < prev)
        prev = lo
        print("c =", str(c), "threshold enclosed by", *decimal_bounds((lo, hi)))


if __name__ == "__main__":
    mesh_checks()
    slope_checks()
    cf_checks()
    enclosure_checks()
