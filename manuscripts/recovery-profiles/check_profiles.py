"""Finite identities, large factorial checks and profile plot. Python 3.10+, mpmath 1.3."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, erf, sqrt
from pathlib import Path
import sys
import mpmath as mp


def layer(n,k,a):
    """Counts for all observations containing one or more points of each sign."""
    left = set(range(n//2))
    family = [frozenset(x) for x in combinations(range(n),k) if len(set(x)&left)==a]
    assert len(family) == comb(n//2,a)*comb(n//2,k-a)
    num = ratios = 0
    for t in range(n+1):
        for obs in combinations(range(n),t):
            s = frozenset(obs)
            cnt = sum(x<=s for x in family)
            r = len(s&left)
            assert cnt == comb(r,a)*comb(t-r,k-a)
            num += 1
            if cnt:
                for i in set(range(n))-s:
                    new = sum(x<=s|{i} for x in family)
                    v,b = (r,a) if i in left else (t-r,k-a)
                    assert F(new,cnt) == F(v+1,v+1-b)
                    ratios += 1
    return num,ratios


def orbit_check():
    """Average over shifts and two different layer constraints."""
    n,k = 10,4
    parts = [(frozenset((0,1,2,5,8)),3),(frozenset((0,1,3,6,9)),2)]
    edges = [frozenset(x) for x in combinations(range(n),k)]
    shift = lambda a,t:frozenset((v+t)%n for v in a)
    def mass(x):
        return sum(F(1,len(parts)*n*comb(n//2,b)*comb(n//2,k-b))
                   for a,b in parts for t in range(n) if len(x&shift(a,t))==b)
    pi = {x:mass(x) for x in edges}
    assert sum(pi.values()) == 1
    assert all(pi[x]==pi[shift(x,1)] for x in edges)
    assert all(sum(pi[x] for x in edges if i in x)==F(k,n) for i in range(n))
    return len(edges)


def logfall(t,k):
    return mp.loggamma(t+1)-mp.loggamma(t-k+1)


def expansion(e,theta,label,x,noise):
    n = 10**e
    k = 10**(4*e//5)
    N,m = n*n,int(theta*n*n)
    lam = k/mp.sqrt(n)
    B = mp.log(n)
    t0 = 2*int(mp.nint((k+mp.mpf(m-k)*(n-k)/(N-k))/2))
    d0 = mp.sqrt(2*theta*(B-label)/lam)
    a = int(mp.nint(k*(1+d0)/2))
    delta = mp.mpf(2*a-k)/k
    t = t0+int(theta*mp.sqrt(n)*x)
    v = 2*a-k+int(theta*mp.sqrt(n)*noise)
    assert (t+v)%2==0
    common = 2*(logfall(t0//2,k//2)-logfall(m//2,k//2))
    actual = (logfall((t+v)//2,a)+logfall((t-v)//2,k-a)
              -logfall(m//2,a)-logfall(m//2,k-a)-common-lam*B)
    pred = lam*(x-label+delta*noise)
    return abs(actual-pred)/(lam*delta)


def plot():
    """Vector coordinates for the two independent-noise limit curves in Figure 1."""
    normal = lambda x:(1+erf(x/sqrt(2)))/2
    lines = []
    for name,fun in [('singleplot',lambda x:normal(-x)),
                     ('mixedplot',lambda x:(normal(-2-x)+normal(2-x))/2)]:
        lines.append(r'\newcommand{' + chr(92) + name+'}{%')
        for j in range(-100,101):
            x = j/20
            lines.append(f'({x:.2f},{fun(x):.7f})%')
        lines.append('}')
    return '\n'.join(lines)+'\n'


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    counts = [layer(n,k,a) for n,k in [(6,2),(8,4),(10,4)] for a in range(k+1)]
    print(sum(c for c,_ in counts),"observations and",sum(r for _,r in counts),"addition ratios.")
    print(orbit_check(),"candidate sets in cyclic mixture check.")
    mp.mp.dps = 240
    for e in (20,40,60,80):
        errors = [expansion(e,t,a,x,v) for t in (mp.mpf(1),mp.mpf('0.5'))
                  for a in (-2,0,2) for x in (-3,0,3) for v in (-2,0,2)]
        print("n = 10^"+str(e)+", max absolute error divided by lambda*delta:",mp.nstr(max(errors),7))
        assert max(errors)<1
    output = Path(__file__).with_name("curves.tex")
    if '--plot' in sys.argv:
        output.write_bytes(plot().encode('ascii'))
    assert output.read_text(encoding='ascii') == plot()
    print("Figure coordinates match the two limit curves.")


if __name__ == '__main__':
    main()
