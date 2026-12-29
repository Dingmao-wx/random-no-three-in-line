"""Exact tests of the rational mesh and reflected jump in Section 8."""
from fractions import Fraction as F
from math import ceil, gcd

if not __debug__:
    raise RuntimeError("enable assertions")


def saw(x, side):
    # side=-1 is the left limit of 1-{x}.
    if x.denominator == 1 and side == -1:
        return F(0)
    return 1-x % 1


def block(r, v, end):
    m, d = r.denominator, abs(v)
    side = 1 if v > 0 else -1
    w = m*m*d
    N = m*ceil(max(1, 1/w))

    def inc(k):
        return saw(k*(r+v), end)-saw(k*r, side)

    total = F(0)
    for k in range(1, N+1):
        jumps = inc(k)+k*v
        assert jumps.denominator == 1 and side*jumps >= 0
        if jumps:
            assert k*m*d >= 1
        total += abs(jumps)/k**2
    assert total <= 8*d*(1+w*w)
    for j in [0, 1, 4, 17, 101]:
        K = N+j*m
        row = [inc(k) for k in range(K+1, K+m+1)]
        net, mass = abs(sum(row)), sum(map(abs, row))
        assert net <= 4*(1+w) and mass <= 8*(1+m*K*d)
        exact = sum(a/k**2 for k, a in enumerate(row, K+1))
        assert abs(exact-sum(row)/K**2) <= 2*m*mass/K**3
    assert (1+w)/(m*N)+F(1, N*N)+m*d/N <= 4*d


def rational_tests():
    count = 0
    for m in range(2, 15):
        for a in range(1, m):
            if gcd(a, m) != 1:
                continue
            for w in [F(1, 9), F(1, 2), F(1), F(3, 2), F(7)]:
                if 2*w >= m*m:
                    continue
                for direction in [-1, 1]:
                    for end in [-1, 1]:
                        block(F(a, m), direction*w/(m*m), end)
                        count += 1
    print(count, "rational displacements with endpoint conventions")
    print(5*count, "exact tail blocks passed signed and absolute bounds")


def reflection_tests():
    count = 0
    for a, b in [(1, 2), (2, 7), (13, 29), (97, 101)]:
        q = F(a, b)
        for c in [F(1, 4), F(1), F(7, 3)]:
            coefficient = c*c/(q*(1-q))
            jump = c*c*b/((b+c)*a*(b-a))
            assert jump == coefficient/(b*(b+c))
            for z in [F(1, 7*b*b), F(-1, 11*b*b)]:
                e = abs(z)
                for j in range(-30, 31):
                    h = j*z/10
                    H = abs(h)
                    P = max(z+h, 0)-max(z, 0)-(h if z > 0 else 0)
                    assert P == (H-e if z*(z+h) <= 0 else 0)
                    assert 4*e*P <= H*H
                    if h:
                        assert (4*e*P == H*H) == (h == -2*z)
                    count += 1
    print(count, "hinge remainders passed, including both reflection directions")


if __name__ == "__main__":
    rational_tests()
    reflection_tests()
