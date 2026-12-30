"""Rational Chebyshev certificates for projection inequalities.

Input row j gives the coefficients of T_0,T_2,... scaled by 10^11,
on the slope interval [j^2,(j+1)^2]/(2*n^2). No floating point is used.
"""
from fractions import Fraction as F
from math import comb, isqrt, lcm

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

UNIT = 10**11


def powers(rows):
    n, d = len(rows), len(rows[0])-1
    assert d >= 1 and n > 0 and all(len(r) == d+1 for r in rows)
    basis = [[1]+[0]*d, [-1, 2]+[0]*(d-1)]
    for k in range(2, d+1):
        a, b = basis[-2:]
        basis.append([4*c-2*u-v for c, u, v in zip([0]+b, b, a)])
    return [[sum(r[j]*basis[j][i] for j in range(i, d+1))
             for i in range(d+1)] for r in rows]


def back_projection(rows, scale=UNIT):
    # Return the full tensor Chebyshev expansion on [-1,1]^2.
    n, d = len(rows), len(rows[0])-1
    base = 2*n*n
    den = base**(2*d+1)*lcm(*range(1, 2*d+2))
    moments = []
    for l in range(2*d+1):
        mult = den//((l+1)*base**(l+1))
        moments.append([((i+1)**(2*l+2)-i**(2*l+2))*mult for i in range(n)])
    poly = [[0]*(d+1) for _ in range(d+1)]
    for k in range(d+1):
        integrals = [sum(r[k]*w for r, w in zip(rows, m)) for m in moments[:2*k+1]]
        for i in range(k+1):
            a, b = 2*i, 2*(k-i)
            term = comb(2*k, a)*sum((-1)**l*comb(a, l)*integrals[l+b]
                                    for l in range(a+1))
            poly[i][k-i] += term
            poly[k-i][i] += term
    trans = [[(1 if j == 0 else 2)*comb(2*i, i-j)*4**(d-i)
              if i >= j else 0 for j in range(d+1)] for i in range(d+1)]
    def axis(mat):
        return [[sum(a*b for a, b in zip(row, col)) for col in zip(*trans)]
                for row in mat]
    mat = axis(list(zip(*axis(poly))))
    return [[F(v, den*scale*4**(2*d)) for v in row] for row in mat]


# Scale for Bernstein coefficients, divisible by an even power of 2.
BITS = 96
ONE = 1 << BITS


def subdivide(a):
    left, right = [], []
    while a:
        left.append(a[0])
        right.append(a[-1])
        a = [(u+v+1)//2 for u, v in zip(a, a[1:])]
    return left, right[::-1]


def average_upper(a, depth):
    if max(a) <= 0:
        return 0
    if depth == 0:
        return sum(isqrt(v**3)+1 for v in a if v > 0)
    u, v = subdivide(a)
    return average_upper(u, depth-1)+average_upper(v, depth-1)


def endpoint_upper(c, depth, rounds=10):
    if not rounds:
        return average_upper(c, depth)
    low, high = subdivide(c)
    return (average_upper(low, depth) << (rounds-1)) + endpoint_upper(high, depth, rounds-1)


def penalty(rows, depth, scale=UNIT):
    m, n = 2*(len(rows[0])-1), len(rows)
    den = lcm(*(comb(m, k) for k in range(0, m+1, 2)))
    trans = [[comb(i, k)*(den//comb(m, k)) for k in range(0, i+1, 2)]
             for i in range(m+1)]
    total = 0
    for j, row in enumerate(rows):
        c = [-((-ONE*sum(u*v for u, v in zip(row, a)))//(scale*den))
             for a in trans]
        total += (2*j+1)*endpoint_upper(c, depth)
    return F(total, (m+1)*n*n*2**(depth+10)*2**(BITS*3//2))


def read_test(path):
    return [list(map(int, s.split())) for s in path.read_text('ascii').splitlines()]


def certify(rows, theta=F(0), depth=4):
    p = powers(rows)
    a = back_projection(p)
    a[0][1] -= theta/2
    a[1][0] -= theta/2
    center = a[0][0]
    radius = sum(abs(v) for r in a for v in r)-abs(center)
    b = penalty(p, depth)
    return center-theta-radius, b



def dispersion(rows, depth=4):
    """Return E_U A, Var_U A, and an upper bound for the penalty."""
    p = powers(rows)
    a = back_projection(p)
    n = len(a)

    def mean(i):
        return F(1, 1-4*i*i)

    weights = [mean(i) for i in range(n)]
    gram = [[(mean(i+j)+mean(i-j))/2 for j in range(n)] for i in range(n)]
    avg = sum(weights[i]*weights[j]*a[i][j] for i in range(n) for j in range(n))
    # Trace((A G)^2) uses symmetry of A.
    assert all(a[i][j] == a[j][i] for i in range(n) for j in range(n))
    ag = [[sum(x*y for x, y in zip(r, g)) for g in gram] for r in a]
    var = sum(ag[i][j]*ag[j][i] for i in range(n) for j in range(n))-avg**2
    return avg, var, penalty(p, depth)
