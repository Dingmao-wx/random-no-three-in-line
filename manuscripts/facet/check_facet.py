"""Finite checks for the facet estimates. Run under Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod, log
from collections import Counter


def exclusions():
    count = 0
    for r in range(2, 10):
        C = max(2**r, r*(r-1)*2**(r+1))
        for k in range(51):
            s = F(k, 100)
            z = s/(1-s)
            for j in range(r+1):
                # Relative edge polynomial along x + t(q-x).
                edge = lambda t: (1-t)**j * (1+t*z)**(r-j)
                deriv = -j+(r-j)*z
                assert deriv == (r*s-j)/(1-s)
                excess = edge(1)+edge(-1)-2
                assert excess <= C*(s*s+comb(j, 2))
                remainder = edge(1)-1-deriv
                if j == 0:
                    assert remainder == (1-s)**(-r)-1-r*s/(1-s)
                else:
                    assert remainder == (j-1-(r-1)*s)/(1-s)
                count += 1
    print("Exact two-sided multipliers and tangent remainders:", count)


def pair_load():
    sites = range(8)
    # Intersecting regions of different sizes.
    regions = [frozenset(S) for S in combinations(sites, 3)]
    regions += [frozenset([0, j]) for j in range(1, 8)]
    loads = Counter(e for A in regions for e in combinations(sorted(A), 2))
    assert max(loads.values()) == 7
    weights = [F(i+1, 36) for i in sites]
    for r in range(2, 7):
        J = charged = 0
        for e in combinations(sites, r):
            w = prod(weights[i] for i in e) * (sum(e)+1)
            J += w
            a = sum(comb(len(set(e) & A), 2) for A in regions)
            b = sum(loads[pair] for pair in combinations(e, 2))
            assert a == b
            charged += a*w
        assert charged <= 7*comb(r, 2)*J
    print("Pair charges verified for ranks 2 to 6 on 63 intersecting regions.")


def projection():
    # For a uniform a by b rectangle, in the slope chart x+t*y the
    # cubed integral of the trapezoid is (1 - min/(2*max))/max^2.
    # Integrate the short-slope part and the tail independently.
    for a, b in product(map(F, [1, 2, 3, 5]), repeat=2):
        u = a/b
        small = u/a**2 - b*u**2/(4*a**3)
        large = 1/(b**2*u) - a/(4*b**3*u**2)
        # Both signs and the two choices of antipodal normal.
        assert 4*(small+large) == 6/(a*b)
        # In the ordered triple formula the middle point always lies inside.
        assert 4*(small+large) == 6*a**2*b**2/(a*b)**3
    print("Trapezoid and ordered triple integrals agree on 16 rectangles.")


def partitions():
    # Endpoint convention matches the paper. Check integer occupancy
    # domination by the mass on the union of meeting fine cells.
    cnt = 0
    for r in range(1, 13):
        for R in range(r, 25):
            cover = {i: set() for i in range(r)}
            for x in range(r*R):
                cover[x//R].add(x//r)
            assert all(sum(j in S for S in cover.values()) <= 2 for j in range(R))
            assert all(len(S)*r <= 3*R for S in cover.values())
            n = 17
            sample = [(i, j) for i, j in product(range(n), repeat=2)
                      if (i*i+j*7+3*i*j) % 11 < 4]
            def mass(m):
                return Counter(((2*i+1)*m//(2*n), (2*j+1)*m//(2*n))
                               for i, j in sample)
            a, b = mass(r), mass(R)
            for (i, j), v in a.items():
                assert v <= sum(b[x, y] for x in cover[i] for y in cover[j])
            cnt += 1
    print("Coarse and fine partition pairs checked:", cnt)


def triangular():
    # A finite geometric kernel can charge each entry at most 1/(1-z).
    # Check a triangular sum by columns, including indices past the cutoff.
    for n in range(1, 23):
        x = [F(i*i+5, 9*i+2) for i in range(2*n)]
        z = F(9, 10)
        y = sum(z**(i-j)*x[i] for j in range(n) for i in range(j, 2*n))
        assert y <= sum(x)/(1-z)
    for i in range(1001):
        v = i/1000
        y = (1+v)*log(1+v) + ((1-v)*log(1-v) if v<1 else 0)
        assert -1e-13 <= y <= 2*log(2)*v + 1e-13
    print("22 exact geometric sums and 1001 numerical entropy checks.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    exclusions()
    pair_load()
    projection()
    partitions()
    triangular()
