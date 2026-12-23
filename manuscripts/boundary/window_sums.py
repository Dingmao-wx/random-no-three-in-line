"""Evaluate (14.1) and the main term of (14.2), not finite-sample TV.

Python 3.10+. Two passes through maximal grid lines, O(n^4) time,
O(n^2) memory. A direct small-grid calculation checks both passes.
"""
import argparse
import json
from itertools import combinations
from math import erfc, exp, expm1, fsum, gcd, isclose, log, log1p, pi, sqrt


def lines(n):
    for dx in range(n):
        for dy in range(1 if dx == 0 else 1-n, n):
            if gcd(dx,dy) != 1:
                continue
            for x in range(n-dx):
                for y in range(max(0,-dy),min(n,n-dy)):
                    if x>=dx and 0<=y-dy<n:
                        continue
                    a,b = x,y
                    row = []
                    while a<n and 0<=b<n:
                        row.append(a*n+b)
                        a += dx
                        b += dy
                    yield row


def main_term(tau,v):
    if v==0:
        return -expm1(-tau)
    cut = (v/2-tau)/sqrt(v)
    tail = lambda x: erfc(x/sqrt(2))/2
    return tail(cut-sqrt(v))-exp(-tau)*tail(cut)


def evaluate(n,c):
    if n<3 or not 0<c<=1:
        raise ValueError('Use n>=3 and 0<c<=1')
    p = c/n
    logs = [log(p)]*(n*n)
    for row in lines(n):
        k = len(row)-2
        if k:
            shift = k*log1p(-p)+log1p(k*p)
            for x in row:
                logs[x] += shift
    means = list(map(exp,logs))
    d = [0.]*(n*n)
    tau = 0.
    for row in lines(n):
        r = p*(len(row)-1)
        logu = r-2*log1p(r)
        e1 = e2 = e3 = 0.
        for x in row:
            e3 += e2*means[x]
            e2 += e1*means[x]
            e1 += means[x]
        tau += exp(3*logu)*e3
        for x in row:
            d[x] += -expm1(logu)*(e1-means[x])
    mu = fsum(means)
    v = fsum(w*r*r for w,r in zip(means,d))
    return dict(n=n,c=c,mu=mu,C=mu**3*(log(n)*log(log(n))/n)**2,
                tau=tau,v=v,asymptotic_TV_term=main_term(tau,v))


def check():
    for n in range(3,7):
        pts = range(n*n)
        def collinear(i,j,k):
            a,b = divmod(i,n)
            x,y = divmod(j,n)
            z,w = divmod(k,n)
            return (x-a)*(w-b)==(y-b)*(z-a)
        for c in (0.4,pi/sqrt(18),0.9,1.):
            p = c/n
            u = {}
            means = [p]*(n*n)
            for i in pts:
                seen = set()
                for j in pts:
                    if j==i:
                        continue
                    row = frozenset(k for k in pts if collinear(i,j,k))
                    m = len(row)-1
                    u[i,j] = exp(p*m)/(1+p*m)**2
                    if row not in seen:
                        means[i] *= (1-p)**m + m*p*(1-p)**(m-1)
                        seen.add(row)
            tau = fsum(means[i]*means[j]*means[k]*u[i,j]*u[i,k]*u[j,k]
                       for i,j,k in combinations(pts,3) if collinear(i,j,k))
            v = fsum(means[i]*fsum(means[j]*(1-u[i,j]) for j in pts if i!=j)**2
                     for i in pts)
            result = evaluate(n,c)
            for name,val in [('mu',fsum(means)),('tau',tau),('v',v)]:
                if not isclose(result[name],val,rel_tol=1e-11,abs_tol=1e-14):
                    raise ArithmeticError((n,c,name,result[name],val))
    print('Direct pair and triple sums matched for 16 parameter choices.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--n',type=int,default=12)
    parser.add_argument('--c',type=float,default=pi/sqrt(18))
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    if args.check:
        check()
    print(json.dumps(evaluate(args.n,args.c),indent=2))
