"""Checks of the square edge law. Python 3.10+, standard library.
All counts and jumps of finite ray sums use rational arithmetic.
The comparison of two regularizations of the integral uses floats.
"""
from fractions import Fraction as F
from itertools import combinations
from math import floor, fsum, gcd, log, pi, prod

A = 6/pi**2


def direct(y, cutoff):
    # Integrate D(y) - D(0) on [1/cutoff, 1] by exact floor intervals.
    knots = {F(1, cutoff), F(1)}
    for u in (y, 1-y, F(1)):
        knots.update(u/k for k in range(1, floor(cutoff*u)+1))
    order = sorted(knots)
    ans = F(0)
    for s, t in zip(order, order[1:]):
        mid = (s+t)/2
        delta = y//mid + (1-y)//mid - 1//mid
        ans += (t*t-s*s)/2*(1+1//mid)*delta
    return ans


def primitive_R(x):
    # Integrate s(1 + floor(1/s)) - 1 term by term.
    if not x:
        return 0.
    m = floor(1/x)
    tail = pi*pi/6 - fsum(1/j**2 for j in range(1, m+1))
    return ((1+m)*float(x)**2+tail)/2-float(x)


def series(y, cutoff):
    entropy = sum(float(t)*log(float(t)) for t in (y, 1-y) if t)
    return entropy+fsum(primitive_R(y/k)+primitive_R((1-y)/k)-primitive_R(F(1,k))
                        for k in range(1, cutoff+1))


def ray_jump(y, c, height):
    loss = F(0)
    for u in range(1, height+1):
        for j in range(1, height+1):
            if gcd(u, j) == 1:
                # The derivative of the minimum is on the linear branch
                # exactly on one side of a crossing.
                for z in (y, 1-y):
                    m = min(F(1, u), z/j)
                    slope = c*(c*m)**2/(1+c*m)/j
                    loss += slope*(int(z*u <= j)-int(z*u < j))
    return loss


def jumps():
    cases = 0
    for b in range(2, 23):
        for a in range(1, b):
            if gcd(a, b) != 1:
                continue
            y = F(a, b)
            for c in (F(1, 3), F(1), F(7, 4)):
                rays = ray_jump(y, c, 23)
                full = c*c*b/((b+c)*a*(b-a))
                assert c*c*(y/a**2+(1-y)/(b-a)**2)-rays == full > 0
                # Detect the changing floor by left and right rational probes.
                H = 300
                eps = F(1, 10**9)
                terms = []
                for z in (y, 1-y):
                    for k in range(1, H+1):
                        n = k//(z-eps)-k//(z+eps)
                        assert n in (0, 1)
                        terms.append(n*z/k**2)
                partial = fsum(terms)*A*float(c*c)-float(rays)
                assert -1e-14 <= float(full)-partial <= A*float(c*c)/H+1e-14
                cases += 1
    return cases


def sites(n):
    grid = [(i, j) for i in range(n) for j in range(n)]
    triples = []
    for x, y, z in combinations(grid, 3):
        if (y[0]-x[0])*(z[1]-x[1]) == (y[1]-x[1])*(z[0]-x[0]):
            triples.append({x, y, z})
    p = F(1, n)
    counts = dict.fromkeys(grid, F(0))
    for size in range(n*n+1):
        mass = p**size*(1-p)**(n*n-size)
        for sample in combinations(grid, size):
            live = set(sample)
            for e in triples:
                if e.issubset(sample):
                    live -= e
            for x in live:
                counts[x] += mass
    for x in grid:
        rays = {}
        for z in grid:
            if x == z:
                continue
            u, v = z[0]-x[0], z[1]-x[1]
            h = gcd(u, v)
            sign = int((u, v) < (0, 0))
            if sign:
                h = -h
            rays.setdefault((u//h, v//h), [0, 0])[sign] += 1
        lengths = [s+t for s, t in rays.values()]
        w = prod((1-p)**(m-1)*(1+(m-1)*p) for m in lengths)
        assert counts[x] == p*w
        D = sum(x in e for e in triples)
        B = sum(s*t for s, t in rays.values())
        assert D-B == sum(gcd(x[0]-z[0], x[1]-z[1])-1 for z in grid if z != x)
    return 2**(n*n)


def check_residual():
    # t and psi on finite product spaces, verifying the interaction sign.
    for p in (F(1, 4), F(1, 2), F(3, 4)):
        for q in (F(1, 5), F(3, 5)):
            T, Y = ((1, p), (4, 1-p)), ((-3, q), (0, 1-q))
            mt = sum(t*r for t, r in T)
            my = sum(y*s for y, s in Y)
            def f(t, y):
                return t*t - t*y
            mean = sum(f(t, y)*r*s for t, r in T for y, s in Y)
            for t, _ in T:
                for y, _ in Y:
                    x = f(t, y)-sum(f(t, z)*s for z, s in Y)-sum(f(z, y)*r for z, r in T)+mean
                    assert x == -(t-mt)*(y-my)


if __name__ == "__main__":
    print("Exact subset probabilities and degree counts on sides 2, 3, 4:",
          sum(sites(n) for n in (2, 3, 4)), "subsets")
    print("Reduced fraction and density tests:", jumps())
    H = 160
    errors = [abs(float(direct(y, H))-series(y, H)) for y in (F(i, 20) for i in range(21))]
    # The direct small-s tail is at most (1+1/H)/H.
    # The tail of the integrated sawtooth series is at most 1/H.
    assert max(errors) < (2+1/H)/H+1e-11
    print("21 floor-integral checks at cutoff 160, max difference %.8f" % max(errors))
    check_residual()
    print("Centered interaction verified on 6 finite product spaces")
