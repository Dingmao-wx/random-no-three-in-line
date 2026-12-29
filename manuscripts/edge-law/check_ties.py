"""Integer and rational certificate for the interval of Theorem 8.12."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from critical import _A, _log

if not __debug__:
    raise RuntimeError('Run without optimization to enable all certificate checks.')

M = 10**12
C, D, P = 1282, 1283, 1000
A0, A1 = _A()
assert A0 > F(3,5) and 5*A1 < 4 and _log(F(49))[0] > F(19,5)
assert A1*C**2 < P**2 < A0*D**2


def floor(f):
    return f.numerator // f.denominator


@lru_cache(None)
def tables(n):
    mu = [0, 1] + [0]*(n-1)
    div = [[] for _ in range(n+1)]
    for i in range(1,n+1):
        if not mu[i]:
            continue
        for j in range(i, n+1, i):
            div[j].append((i,mu[i]))
            if j > i:
                mu[j] -= mu[i]
    return div


@lru_cache(None)
def prefix(j):
    a = [0]
    for u in range(1,j+1):
        a.append(a[-1]+int(gcd(j,u)==1))
    return a

def direct(j,a):
    q,r = divmod(a,j)
    return q*prefix(j)[-1]+prefix(j)[r]

def side(i,h,n,deriv,alt):
    # Enclose v S(1/v) and the contribution of increasing rays
    # for irrational v between i/h and (i+1)/h.
    div = None if alt else tables(n)
    sl = su = rl = ru = 0
    for j in range(1,n+1):
        a = j*h//(i+1)
        b = (j*h-1)//i
        if not deriv:
            if a == b:
                sl += M*((1+a)*i-j*h)//(h*j*j)
                su += M*((1+a)*(i+1)-j*h)//(h*j*j)+1
            else:
                su += M*(i+1)//(h*j*j)+1
        lo = direct(j,a) if alt else sum(sign*(a//d) for d,sign in div[j])
        hi = lo if a == b else direct(j,b) if alt else sum(sign*(b//d) for d,sign in div[j])
        if not deriv:
            rl += M*lo*C*i*i//(h*j*j*(P*j*h+C*i))
            ru += M*hi*D*(i+1)**2//(h*j*j*(P*j*h+D*(i+1)))+1
        else:
            rl += M*lo*(P*i)**2//(j*(P*j*h+D*i)**2)
            ru += M*hi*(P*(i+1))**2//(j*(P*j*h+C*(i+1))**2)+1
    su += M*(i+1)//(h*n)+1
    ru += M*(i+1)*(P if deriv else D)//(P*h*n)+1
    return sl, su, rl, ru


def cell(i,h,n,alt):
    s,t,r,u = side(i,h,n,False,alt)
    a,b,c,d = side(h-i-1,h,n,False,alt)
    lo = _log(F(h-i-1,i+1))[0]
    hi = _log(F(h-i,i))[1]
    l = A0*(M*lo+a)-A1*t + F(M*(2*i-h),h)+r-d
    v = A1*(M*hi+b)-A0*s + F(M*(2*i+2-h),h)+u-c
    return floor(l), -floor(-v)


def run(alt):
    print('GCD refinement' if alt else 'Mobius count')
    mid = F(419,1000)
    left = F(41,100)
    right = F(211,500)
    fine,medium,coarse,dx = (((40000,1280),(5000,288),(1250,80),(5000,2400))
                            if alt else ((32000,1024),(4000,256),(1000,64),(4000,2000)))
    for h in [fine[0],dx[0]]:
        assert (left*h).denominator == (right*h).denominator == 1
    for direction in (-1,1):
        cur = mid
        total = F(0)
        smallest = 100*M
        for h,n,stop in ([(*fine,F(40,100)),(*medium,F(3,10)),(*coarse,F(1,50))]
                        if direction<0 else [(*fine,F(44,100)),(*medium,F(1,2))]):
            assert (cur*h).denominator == (stop*h).denominator == 1
            while cur != stop:
                i = int(cur*h)-(direction<0)
                l,u = cell(i,h,n,alt)
                inc = l if direction<0 else -u
                nxt = cur+F(direction,h)
                if (direction<0 and cur<=left) or (direction>0 and cur>=right):
                    smallest = min(smallest, total+min(0,F(inc,h)))
                total += F(inc,h)
                cur = nxt
        assert smallest > F((9 if direction<0 else 1)*M,10**5)
        print('Direction',direction,'scaled lower margin',smallest/M)
    h,n=dx
    val = max(side(i,h,n,True,alt)[3] - side(h-i-1,h,n,True,alt)[2]
              for i in range(int(left*h),int(right*h)))
    assert val < -M//500
    print('Mixed derivative upper bound',F(val,M))


if __name__ == '__main__':
    run(False)
    run(True)
