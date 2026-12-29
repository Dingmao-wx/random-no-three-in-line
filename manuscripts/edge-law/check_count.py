"""Exact checks for Section 6 of edge-count.tex. Python 3.10+, standard library."""
from fractions import Fraction as F
from itertools import product
from math import prod


def scores():
    # A finite marked Poisson intensity, its first and second log derivatives.
    count = 0
    for masses, first, second in [
        ([F(1, 3), F(2, 3)], [F(-5), F(3)], [F(-1), F(4)]),
        ([F(3, 4), F(3), F(1, 4)], [F(-3), F(1), F(7)], [F(0), F(-3), F(1)]),
    ]:
        m = sum(masses)
        w = [x / m for x in masses]
        b = sum(x * y for x, y in zip(w, first))
        h = sum(x * y for x, y in zip(w, second))
        var = sum(x * (y - b)**2 for x, y in zip(w, first))
        m1 = sum(x * y for x, y in zip(masses, first))
        m2 = sum(x * (y*y + z) for x, y, z in zip(masses, first, second))
        for j, theta, c in product(range(7), (F(0), F(2, 7), F(9, 10)), (F(1), F(9, 7))):
            d = j - m
            a = theta*b*d + c/2 * (b*b*(d*d - m) + (h + var)*d)
            total = norm = positive = negative = mass = F(0)
            for marks in product(range(len(w)), repeat=j):
                p = prod((w[k] for k in marks), start=F(1))
                # Differentiate exp(-M) times ordered intensity factors directly.
                r1, r2 = -m1, m1*m1 - m2
                for k in marks:
                    f = first[k]
                    r2, r1 = r2 + 2*r1*f + f*f + second[k], r1 + f
                score = theta*r1 + c/2*r2
                z = sum(first[k] - b for k in marks)
                t = sum(second[k] - h for k in marks)
                centered = (theta + c*b*d)*z + c/2*(z*z - j*var + t)
                assert score == a + centered
                mass += p
                total += p*score
                norm += p*abs(score)
                positive += p*max(score, 0)
                negative += p*max(-score, 0)
                count += 1
            assert mass == 1 and total == a
            assert norm - abs(a) == 2*min(positive, negative)
    return count


def profiles():
    # Use square means so both roots in the count coordinate are integral.
    # A centered two-valued mark has the same variance at all rounding phases.
    c = F(7, 5)
    count = 0
    for k, sign, phase in product(range(1, 5), (-1, 1), (F(0), F(1, 3), F(5, 6), F(1))):
        x, d = F(k*k), F(k*sign)
        j = int(x + d)
        if j == 0:
            continue
        # Convolve j iid variables with values -2,1 of probabilities 1/3,2/3.
        dist = {0: F(1)}
        for _ in range(j):
            dist = {z: (dist.get(z + 2, 0) + 2*dist.get(z - 1, 0))/F(3)
                    for z in range(min(dist)-2, max(dist)+2, 3)}
        assert sum(dist.values()) == 1 and sum(z*p for z, p in dist.items()) == 0
        assert sum(z*z*p for z, p in dist.items()) == 2*j
        slope, shift = -2*(2*d+1)/c, -(2*phase+1)*d/c

        def gap(s):
            q = slope*s + shift
            return sum(p*abs(q-2*d*z) for z, p in dist.items()) - abs(q)

        knots = sorted({(2*d*z-shift)/slope for z in dist} | {-shift/slope})
        assert gap(knots[0]) == gap(knots[-1]) == 0
        area = sum((v-u)*(gap(u)+gap(v))/2 for u, v in zip(knots, knots[1:]))
        assert area/(2*x) == c*2*j/abs(2*d+1)
        assert (2*d+1)**2 == 4*j+1
        assert gap(0) > 0
        count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O for exact assertions")
    print("ordered marked configurations:", scores())
    print("integrated profiles:", profiles())
