"""Reproduce the grid bounds with integers and Fraction, using Python 3.10+.

Run from any directory with assertions enabled. No optimizer is needed.
"""
from fractions import Fraction as F
from pathlib import Path

from projection_step import energy, read_law, knots
from projection_dual import read_test, certify, dispersion, back_projection, powers, UNIT


HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def bounds(x, digits=10):
    s = 10**digits
    return (x*s//1, -((-x*s)//1))


def atan(q):
    # Alternating series for atan(1/q), ending after a negative term.
    lo = sum(F((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(20))
    return lo, lo+F(1, 41*q**41)


def cube_lower(x):
    unit = 10**12
    lo, hi = 0, 2*unit
    assert 0 <= x < 8
    while hi-lo > 1:
        mid = (hi+lo)//2
        if mid**3 <= x*unit**3:
            lo = mid
        else:
            hi = mid
    return F(lo, unit)


def mean_radius(cuts, heights):
    _, m = knots(cuts, heights)
    dx = [y-x for x, y in zip(cuts, cuts[1:])]
    cube = [y**3-x**3 for x, y in zip(cuts, cuts[1:])]
    return F(2*sum(r*s*heights[i][j] for i, r in enumerate(dx)
                   for j, s in enumerate(cube)), 3*m*cuts[-1]**2)


def smoke():
    # Uniform square, a scaled copy and an asymmetric slope-bin test.
    for cuts, heights, target in [([0, 1], [[1]], F(3, 2)),
                                   ([0, 1, 2], [[3, 0], [0, 0]], F(6)),
                                   ([0, 1, 3], [[4, 4], [4, 4]], F(3, 2))]:
        l, h = energy(cuts, heights)
        assert l <= target <= h and h-l < F(1, 10**20)
    # P=z^2 in the first bin [0,1/8], zero elsewhere.
    # A=R*integral_0^(1/8)((1-y)^2+y^2)dy.
    v = F(1, 8)
    a = v-v**2+2*v**3/3
    test = [[UNIT//2, UNIT//2], [0, 0]]
    assert back_projection(powers(test)) == [[a, a/2], [a/2, 0]]
    assert certify([[UNIT, 0]], depth=1)[0] == 1
    assert 1 <= certify([[UNIT, 0]], depth=1)[1] < 1+F(1, 10**20)


def main():
    smoke()
    p0, p1 = atan(5)
    q0, q1 = atan(239)
    pi0, pi1 = 16*p0-4*q1, 16*p1-4*q0
    cuts, heights = read_law(HERE/'trial.txt')
    radius = mean_radius(cuts, heights)
    l, h = energy(cuts, heights)
    print('Trial J, endpoints times 10^10 rounded out:', bounds(l)[0], bounds(h)[1])
    print('Trial R mean, times 10^10 rounded out:', *bounds(radius))
    U = F('1.291446')
    assert 0 < l <= h < U
    c, b = certify(read_test(HERE/'flat.txt'))
    print('Flat test c lower, B upper, times 10^10:', bounds(c)[0], bounds(b)[1])
    L = F('1.291047')
    assert 3*c-2*b > L
    assert 2*U*F('1.95477')**2 < pi0**2
    assert 2*L*F('1.95508')**2 > pi1**2
    print('1.291047 < J* < 1.291446; 1.95477 < s* < 1.95508')

    for label, sign, t, threshold, lo, hi in [
            ('outer', 1, '0.0484', '0.8691', '2.0351', '2.0371'),
            ('inner', -1, '-0.0447', '0.8449', '1.8792', '1.8810')]:
        theta = F(sign, 25)
        c, b = certify(read_test(HERE/(label+'.txt')), theta)
        print(label, 'c lower, B upper, times 10^10:', bounds(c)[0], bounds(b)[1])
        assert c > 2*abs(theta) and b > 0
        assert (c+theta*F(threshold))**3 > U*b*b
        # Maximise the upper formula, then square both positive sides.
        t = F(t)
        x = max(0, min(2, 2*c/theta-3/t))
        assert 2*(c+theta*x)**3*F(hi)**2 > (1+t*x)**2*b*b*pi1**2
        chord = 1+radius*(cube_lower((1+2*t)**2)-1)/2
        assert chord > 0 and 2*U*F(lo)**2 < pi0**2*chord**3
        print(lo, f'< H(1 {"+" if t > 0 else "-"} {abs(t)} R) <', hi)
    print('0.8449 < mean_R < 0.8691')

    m, v, b = dispersion(read_test(HERE/'spread.txt'))
    print('Spread test mean lower, variance and B upper, times 10^10:',
          bounds(m)[0], bounds(v)[1], bounds(b)[1])
    assert 3*m-2*b > U and v > 0
    assert (3*m-2*b-U)**2 > 9*v*F('0.435')
    assert pi0**2*F('1.435') > 8*U*F('1.370')
    print('Collision integral > 1.435; displacement lower bound > 1.370')


if __name__ == '__main__':
    main()
