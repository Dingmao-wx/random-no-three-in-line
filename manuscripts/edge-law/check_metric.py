"""Exact finite checks for Section 8.4. Python 3.10+, standard library."""
from fractions import Fraction as F
from itertools import product
from math import gcd


def require(condition, *where):
    if not condition:
        raise ArithmeticError(where)


def tail(t, j):
    return (1+t)/(1+t+j)


def digit(t, k):
    return (1+t)/((k+t)*(k+1+t))


def length(q, v):
    return F(1, q*(q+v))


def cylinders():
    # An adaptive bounded ceiling, for testing the change of measure
    # independently of the asymptotic choice of cutoff in the theorem.
    states = [(1, 0, F(1), F(1))]
    nodes = 0
    for level in range(7):
        new = []
        for q, v, mass, survival in states:
            t = F(v, q)
            cap = 2 + (q+v+level) % 4
            accept = 1-tail(t, cap)
            require(sum(digit(t, k) for k in range(1, cap+1)) == accept, q, v)
            for k in range(1, cap+1):
                p = digit(t, k)
                u = k*q+v
                require(p == tail(t, k-1)-tail(t, k), t, k)
                require(length(u, q) == length(q, v)*p, q, v, k)
                m, s = mass*p/accept, survival*accept
                require(m*s == length(u, q), q, v, k)
                new.append((u, q, m, s))
                nodes += 1
        require(sum(row[2] for row in new) == 1, level)
        states = new
    return nodes


def contraction():
    # Test the two costs separately. Collapse the tail onto its first
    # branch for this finite operator. The proof takes the infinite sum.
    checks = 0
    grid = [F(i, 12) for i in range(13)]
    for t, u in product(grid, repeat=2):
        if t >= u:
            continue
        for m in (2, 3, 7, 23):
            p = [digit(t, k) for k in range(1, m)] + [tail(t, m-1)]
            motion = sum(w*(1/(k+t)-1/(k+u)) for k, w in enumerate(p, 1))
            change = sum((tail(u, k)-tail(t, k)) *
                         (1/(k+u)-1/(k+1+u)) for k in range(1, m))
            require(0 <= motion <= F(5, 8)*(u-t), m, t, u)
            require(0 <= change <= F(1, 4)*(u-t), m, t, u)
            checks += 1
    return checks


def longest_ray():
    # Axis contributions are identical at both locations. For the
    # remaining directions check the unique largest length and the
    # sign of a high moment difference on a finite truncation.
    heights = [(h, j) for h, j in product(range(1, 10), repeat=2)
               if gcd(h, j) == 1]
    positions = [F(i, 24) for i in range(1, 12)]
    rays = {x: [min(F(1, h), z/j) for h, j in heights for z in (x, 1-x)]
            for x in positions}
    checks = 0
    for i, x in enumerate(positions):
        for y in positions[i+1:]:
            both = rays[x]+rays[y]
            require(max(both) == 1-x and both.count(1-x) == 1, x, y)
            require(sum(t**48 for t in rays[x]) > sum(t**48 for t in rays[y]), x, y)
            checks += 1
    return checks


if __name__ == '__main__':
    print('Cylinder transitions and restricted masses', cylinders())
    print('Separated contraction estimates', contraction())
    print('Pairs of locations with distinct longest rays', longest_ray())
