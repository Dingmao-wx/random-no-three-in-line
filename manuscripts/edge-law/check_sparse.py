"""Exact checks of the binary example and determinant bound in Proposition 8.16."""
from fractions import Fraction as F
from critical import _log, _A

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

lo, hi = _A()


def split(q):
    p, b = q.numerator, q.denominator
    L, U = _log(F(b))
    k = int(2*lo*L)
    assert 10 <= k == int(2*hi*U)
    sides = []
    for sign in (-1, 1):
        d = (-sign*pow(p, -1, b)) % b
        r, rem = divmod(p*d+sign, b)
        assert 0 < d < b and not rem
        y = F(k*p+r, k*b+d)
        assert y.denominator == k*b+d
        assert (y-q)*sign == F(1, b*y.denominator)
        # Inductive enclosure of all descendants, using k >= 10.
        radius = F(1, 8*y.denominator**2)
        assert abs(y-q)+radius < F(1, 8*b*b)
        assert radius < abs(y-q)
        sides.append((y, radius))
    (x, ex), (y, ey) = sides
    a, z = y-x-ex-ey, y-x+ex+ey
    # The full separation lies in [a,z]. Bound b^2 h log(1/h)
    # without evaluating logs of endpoints at every node.
    assert 0 < a < z < F(1, b*b)
    assert a > F(1, b**3)
    assert b*b*a*(2*L) > 1/hi
    assert b*b*z*(3*U) < 4/lo
    return x, y


def check(depth):
    layer = [F(4142, 10007)]
    for n in range(depth):
        children = []
        for q in layer:
            children.extend(split(q))
        for x,y in zip(children,children[1:]):
            b,d = x.denominator, y.denominator
            assert y-x >= F(1,b*d)
            assert y-x > F(1,8*b*b)+F(1,8*d*d)
        assert len(children)==2**(n+1)
        layer = children
    gap = min(y-x-F(1,8*x.denominator**2)-F(1,8*y.denominator**2)
              for x,y in zip(layer,layer[1:]))
    print("depth", depth, "subtrees", len(layer), "minimum certified separation", gap)
    print("Cartesian square packing", len(layer)**2, "at half that scale")


if __name__ == "__main__":
    check(10)
