"""Numerical estimates for Corollary 15.2. Python 3.10+, standard library.
Use python -B field_curve.py --check. No rigorous floating-point enclosure.
"""
import argparse
from bisect import bisect_left, bisect_right
from math import exp, floor, fsum, gcd, isclose, log, log1p, pi, sqrt

from window_sums import main_term

A = 6/pi**2
C = pi/sqrt(18)
ALPHA = A*C*C
ETA = exp(C)/(1+C)**2


def totient_constant(n=100000):
    # Constant term of zeta(1+s)/zeta(2+s) at s=0.
    # First two Euler--Maclaurin tail terms for -zeta'(2).
    neg = fsum(log(k)/k**2 for k in range(2,n+1))
    neg += (log(n)+1)/n-log(n)/(2*n*n)
    return A*0.57721566490153286+A*A*neg


def correction(y,h):
    # Integrate the floor functions on their exact intervals above 1/h.
    cuts = sorted({t/d for t in (1,y,1-y) for d in range(1,floor(t*h)+1)})
    terms = []
    for l,r in zip(cuts,cuts[1:]):
        s = (l+r)/2
        size = (1+floor(1/s))*(1+floor(y/s)+floor((1-y)/s))
        terms.append((r-l)*(r+l)*(size-1)/2-log1p((r-l)/l))
    return fsum(terms)


def g(z):
    return log1p(z)-z+z*z/2


def directions(h):
    return [(u,[v for v in range(1,h+1) if gcd(u,v)==1],g(C/u))
            for u in range(1,h+1)]


def oblique(t,rows):
    # Split min(1/u,t/v) at v=t*u. In the second part interchange u,v.
    if t==0:
        return 0.
    return fsum(bisect_right(vs,t*u)*gu+bisect_left(vs,u/t)*g(C*t/u)
                for u,vs,gu in rows)


def estimate(h,m):
    const = totient_constant()
    rows = directions(h)
    def profile(y):
        d = const-1+A*correction(y,h)
        series = 2*g(C)+oblique(y,rows)+oblique(1-y,rows)
        return exp(-C*C*(d+y*(1-y))+series)
    # Midpoints on [0,1], using reflection symmetry.
    values = [profile((i+.5)/m) for i in range(m//2)]
    avg = fsum(values)/len(values)
    m2,m3 = (fsum((x/avg)**p for x in values)/len(values) for p in (2,3))
    k = 4*avg/(A*C)
    tau = ETA**3*ALPHA**2/288
    v = ((1-ETA)**2*ALPHA**2/48+(1-ETA)*ALPHA*C*A*m2/16
         +C*C*A*A*m3/16)
    return k,tau,v


def check():
    for h in (1,5,16,33):
        rows = directions(h)
        for i in range(17):
            t = i/16
            raw = fsum(g(C*min(1/u,t/v)) for u,vs,_ in rows for v in vs)
            if not isclose(oblique(t,rows),raw,rel_tol=1e-13,abs_tol=1e-14):
                raise ArithmeticError(('directions',h,t))
            # Independent integral using s*(1+floor(1/s)) as base.
            # Expand (1+a)(1+b)-1 = a+b+ab term by term.
            def area(r):
                return max(0.,(r*r-1/h**2)/2)
            a = [1/u for u in range(1,h+1)]
            b = [y/u for u in range(1,h+1) for y in (t,1-t)]
            direct = (fsum(area(r) for r in a+b)
                      +fsum(area(min(r,s)) for r in a for s in b)-log(h))
            if not isclose(correction(t,h),direct,abs_tol=2e-13):
                raise ArithmeticError(('floors',h,t))
    print('68 direction sums and 68 floor integrals checked.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check',action='store_true')
    p.add_argument('--height',type=int,default=256)
    p.add_argument('--midpoints',type=int,default=512)
    args = p.parse_args()
    if args.height<2 or args.midpoints<4 or args.midpoints%4:
        p.error('Use height >= 2 and a positive multiple of four midpoints.')
    if args.check:
        check()
    print('Estimates only: height midpoints K T2 V2 TV(-2) TV(0) TV(2)')
    for h,m in ((args.height//2,args.midpoints//2),(args.height,args.midpoints)):
        k,tau,v = estimate(h,m)
        bs = [k**3*exp(-s) for s in (-2,0,2)]
        print(h,m,*('%.9g'%r for r in (k,tau,v,*(main_term(b*tau,b*v) for b in bs))))
