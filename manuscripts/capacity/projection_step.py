"""Certified cubic projection energy of a symmetric rectangular step law.

No quadrature or floating-point arithmetic is used. The verifier needs
Python 3.10+ with assertions enabled. See the proof for normalisations.
"""
from collections import defaultdict
from fractions import Fraction as F
from math import gcd

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

SCALE = 1 << 130


def log_bounds(u, v):
    # Return integer bounds on SCALE * log(u/v), 1 <= u/v <= 2.
    a, b = u-v, u+v
    assert 0 <= 3*a <= b
    out = 0
    for j in range(1, 91, 2):
        out += (2*SCALE*a**j)//(j*b**j)
    # The tail starting at power 91 is < 1 unit. Each quotient loses < 1.
    return out, out+46


LOG2 = log_bounds(2, 1)


def primitive(p, u, v):
    # Endpoint evaluation of the integral of p(t)/t^3 at t=u/v.
    a, b, c, d, e = p
    assert 0 < u <= v
    den = 2*u*u*v*v
    num = -a*v**4-2*b*u*v**3+2*d*u**3*v+e*u**4
    base = (num*SCALE)//den
    k = 0
    while u < v:
        u *= 2
        k += 1
    l, h = log_bounds(u, v)
    l, h = l-k*LOG2[1], h-k*LOG2[0]
    return base+min(c*l, c*h), base+1+max(c*l, c*h)


def knots(cuts, heights):
    n = len(heights)
    assert n > 0 and len(cuts) == n+1 and cuts[0] == 0
    assert all(x < y for x, y in zip(cuts, cuts[1:]))
    assert all(len(row) == n for row in heights)
    assert all(h >= 0 and h == heights[j][i] for i, row in enumerate(heights)
               for j, h in enumerate(row))
    side = [b-a for a, b in zip(cuts, cuts[1:])]
    mass = sum(x*y*heights[i][j] for i, x in enumerate(side)
               for j, y in enumerate(side))
    assert mass > 0

    def get(i, j):
        return heights[i][j] if max(i, j) < n else 0

    corners = []
    for i, x in enumerate(cuts[1:]):
        for j, y in enumerate(cuts[1:]):
            h = get(i, j)-get(i+1, j)-get(i, j+1)+get(i+1, j+1)
            if h:
                for s in (-1, 1):
                    for t in (-1, 1):
                        corners.append((s*x, t*y, s*t*h))
    return sorted(corners), mass


def strip(a, b, prefix):
    # 4 times the integral of the cubed spline between two adjacent knots.
    x, y, _ = a
    u, v, _ = b
    s, l, k = prefix
    f, g = s*x-l, s*y-k
    h, j = s*u-l, s*v-k
    a0, a1 = f+h, g+j
    b0, b1, b2 = f*f+h*h, 2*(f*g+h*j), g*g+j*j
    dx, dy = u-x, v-y
    c0, c1, c2 = dx*a0, dx*a1+dy*a0, dy*a1
    return (c0*b0, c0*b1+c1*b0, c0*b2+c1*b1+c2*b0,
            c1*b2+c2*b1, c2*b2)


def energy(cuts, heights):
    corners, mass = knots(cuts, heights)
    n = len(corners)
    order = list(range(n))
    loc = order.copy()
    pref = [(0, 0, 0)]*(n+1)
    strips = [(0,)*5]*n
    poly = [0]*5

    def update(i):
        x, y, h = corners[order[i]]
        s, l, k = pref[i]
        pref[i+1] = (s+h, l+x*h, k+y*h)
        if i+1 < n:
            old = strips[i]
            new = strip(corners[order[i]], corners[order[i+1]], pref[i+1])
            strips[i] = new
            for j in range(5):
                poly[j] += new[j]-old[j]

    for i in range(n):
        update(i)
    assert pref[-1] == (0, 0, 0) and poly[:3] == [0]*3
    events = defaultdict(list)
    for i, (x, y, _) in enumerate(corners):
        for j in range(i+1, n):
            u, v, _ = corners[j]
            a, b = u-x, y-v
            if 0 < a < b:
                g = gcd(a, b)
                events[a//g, b//g].append((i, j))
    lo = hi = 0
    for a, b in sorted(events, key=lambda pair: F(*pair)):
        # Simultaneous ties at distinct heights are disjoint consecutive runs.
        groups = {}
        for i, j in events[a, b]:
            z = b*corners[i][0]+a*corners[i][1]
            left, right = groups.get(z, (n, -1))
            groups[z] = min(left, loc[i]), max(right, loc[j])
        previous = poly.copy()
        for z, (left, right) in groups.items():
            assert left < right
            order[left:right+1] = reversed(order[left:right+1])
            if left:
                update(left-1)
            for pos in range(left, right+1):
                i = order[pos]
                assert b*corners[i][0]+a*corners[i][1] == z
                loc[i] = pos
                update(pos)
        delta = [v-w for v, w in zip(previous, poly)]
        l, h = primitive(delta, a, b)
        lo += l
        hi += h
    assert order == sorted(range(n), key=lambda i: (sum(corners[i][:2]), -corners[i][1]))
    l, h = primitive(poly, 1, 1)
    factor = F(cuts[-1]**2, 32*mass**3*SCALE)
    return (lo+l)*factor, (hi+h)*factor


def read_law(path):
    rows = [list(map(int, s.split())) for s in path.read_text('ascii').splitlines()]
    return rows[0], rows[1:]
