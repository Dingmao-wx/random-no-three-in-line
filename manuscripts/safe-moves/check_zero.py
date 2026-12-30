"""Integer certificate for the zero of the total response in moves.tex.
Python 3.10+. The only divisions before the last polynomial step are floors.
"""
from fractions import Fraction as Q
from math import comb, factorial

M = 1 << 17
S = 10**15
D = 13


def log_unit(a, b):
    # 1 <= a/b <= 2.  Return a lower approximation to S log(a/b).
    assert b <= a <= 2*b
    z = S * (a-b) // (a+b)
    z2 = z*z // S
    y, total = z, 0
    for k in range(18):
        total += 2*y // (2*k+1)
        y = y*z2 // S
    return total


LOG2 = log_unit(2,1)


def log_odds(i):
    # S log((2M-i)/i), with additive error < 20000.
    a, b = 2*M-i, i
    h = (a//b).bit_length()-1
    assert 0 <= h <= 18
    return h*LOG2 + log_unit(a, b << h)


def odds_moments():
    # Upper corners (i,j)/2M in a square after reflecting both axes.
    # x=i/2M <= y=j/2M.  Scale 1+cross by (2M)^2*S.
    # Also record the moments of cells against the top boundary j=M.
    L = 2*M
    P = L*L*S
    coeffs = [[comb(k,h) for h in range(k+1)] for k in range(D+1)]
    sums, top, tail = ([0]*(D+1) for _ in range(3))
    for i in range(M,0,-1):
        log = log_odds(i)
        A = P + L*i*(2*S+log)
        C = -(L-2*i)*log
        B = A + i*C
        ap, bp, cp, ip = [1], [1], [1], [1]
        for _ in range(D):
            ap.append(ap[-1]*A)
            bp.append(bp[-1]*B)
            cp.append(cp[-1]*C)
            ip.append(ip[-1]*i)
        # Strictly above diagonal, reflect and then add the diagonal once.
        row = [ip[h]*tail[h] for h in range(D+1)]
        for k in range(D+1):
            sums[k] += bp[k] + 2*sum(c*ap[k-h]*row[h]
                                    for h,c in enumerate(coeffs[k]))
            top[k] += ap[k]
            tail[k] += cp[k]
    # Remove last row and column, adding the corner back.  On the new
    # axes the factor 1+cross is exactly 1.
    low = [sums[k]-2*top[k]+(2*P)**k+(2*M-1)*P**k for k in range(D+1)]
    assert low[0] == sums[0] == M*M
    return [[Q(a, M*M*P**k) for k,a in enumerate(vec)] for vec in (low,sums)]


def atan_inv(a):
    # Alternating bounds after 20 and 21 terms.
    lo = sum(Q((-1)**i,(2*i+1)*a**(2*i+1)) for i in range(20))
    return lo, lo+Q(1,41*a**41)


def certificate():
    a,b = atan_inv(5)
    c,d = atan_inv(239)
    p0,p1 = 16*a-4*d,16*b-4*c
    assert 3 < p0 < p1 and p1-p0 < Q(1,10**25)
    assert 3**36 > S//10
    lo,hi = odds_moments()
    # Uniform H(a)=(1-2a)exp(-a) polynomial error on [0,1],
    # plus the pi and logarithm errors described in the paper.
    margin = Q(1,10**8)
    assert Q(2*D+3,factorial(D+1)) + Q(1,10**9) < margin
    print('Mesh subdivisions per reflected axis:',M)
    print('Polynomial degree:',D)
    for t,sign in [(Q(74699,100000),1),(Q(747,1000),-1)]:
        u = 6*t*t/(p0*p0)
        assert 0 < u < Q(2,5)
        def value(vec):
            return sum(Q((-1)**k*(2*k+1),factorial(k))*u**k*vec[k]
                       for k in range(D+1))
        lower,upper = value(hi)-margin,value(lo)+margin
        assert lower <= upper and min(sign*lower,sign*upper)>0
        print('t',t,'response times 10^9 in',
              (lower*10**9//1,-((-upper)*10**9//1)))
    print('Certified 0.74699 < t_star < 0.74700')


if __name__ == '__main__':
    certificate()
