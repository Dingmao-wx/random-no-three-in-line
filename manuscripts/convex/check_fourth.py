"""Rational certificate for the fourth moment in the disk, Section 10.
All decimal constants below are exact. No floating-point arithmetic.
"""
from fractions import Fraction as Q
from math import gcd, isqrt


def certificate():
    size = 64
    scale = 10**6
    unit = 10**12
    lower = upper = count = 0
    for i in range(1, size+1):
        for j in range(size+1):
            if gcd(i, j) != 1:
                continue
            count += 1
            s = i*i + j*j
            direction = 1 - Q(8*i*i*j*j, s*s)
            k = isqrt(s*scale**2)
            a = Q(1447*scale, 1000*(k+1))
            b = Q(1448*scale, 1000*k)
            if direction >= 0:
                c = Q('.02425')*a**3/(1+Q('.645')*a)**2
            else:
                c = Q('.02426')*b**3*(1+Q('.09')*b*b)/(1+Q('.644')*b)**2
            d = Q('.098')*b**3*(1+3/((1+b)*(1+Q('.707')*b)))/4
            lower += (unit*direction*c)//1
            upper -= (-unit*d)//1
    print('Quarter-turn classes, lower and upper numerators, denominator:',
          count, lower, upper, unit)
    if not (lower > Q('.0072')*unit and upper < Q('.274')*unit):
        raise AssertionError('finite bounds')
    # Fewer than or equal to 2m representatives in the m-th square shell.
    if not (2*Q('.02426')*Q('1.448')**3 < Q('.148')
            and 2*Q('.098')*Q('1.448')**3 < Q('.60')):
        raise AssertionError('tail coefficients')
    if not (Q(lower,unit)-Q('.148')/size > Q('.0048')
            and Q(upper,unit)+Q('.60')/size < Q('.284')):
        raise AssertionError('full series bounds')
    r = Q('.142')
    # exp(r) <= 1/(1-r); 1/pi < 1/3.14.
    remainder = r*r/(2*(1-r)*Q('3.14'))
    moment = (Q('.0048')-remainder)*(1-r)/10
    if not (remainder < Q('.0038') and moment > Q(1,20000)):
        raise AssertionError('exponential remainder or moment')
    print('Fourth-moment lower bound 1/20000 certified given Section 10 estimates.')


if __name__ == '__main__':
    certificate()
