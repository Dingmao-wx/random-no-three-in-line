"""Exact finite checks, followed by a separate floating-point illustration."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import exp, expm1, fsum, gcd, log, pi, sqrt
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def residues():
    count = 0
    for M in (1, 2, 3, 4, 6, 8, 9, 12, 15, 16, 20, 24, 30, 36, 60):
        rows = [(i, j) for i, j in product(range(M), repeat=2) if gcd(i, j, M) == 1]
        coeff = Counter((a*i % M, a*j % M) for i, j in rows for a in range(M))
        for i, j in product(range(M), repeat=2):
            q = M // gcd(i, j, M)
            expected = F(1, q)
            for p in range(2, q+1):
                if q % p == 0 and all(p % d for d in range(2, p)):
                    expected *= F(p, p+1)
            assert F(coeff[i,j], len(rows)) == expected
            count += 1
    print("Primitive-row Fourier coefficients", count)


def fold():
    pairs = laws = 0
    for n in (2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 23, 31):
        for i, j in product(range(n+1), repeat=2):
            x, y = F(i,n), F(j,n)
            r, t = min(x, 1-x), min(y, 1-y)
            lhs = min(x,y) + int(i+j>n) - 2*x*y
            sign = 1 if (2*i <= n) == (2*j <= n) else -1
            rhs = sign * (min(r,t)-2*r*t)
            assert lhs >= rhs
            assert 2*n*(min(r,t)-2*r*t) == sum(
                (int(k < 2*n*r)-2*r)*(int(k < 2*n*t)-2*t) for k in range(n))
            pairs += 1
    for n in range(1, 8):
        table = [(i,j,n*min(i,j) + n*n*int(i+j>n)-2*i*j)
                 for i,j in product(range(n+1), repeat=2)]
        for a in product(range(3), repeat=n+1):
            assert sum(a[i]*a[j]*r for i,j,r in table) >= 0
            laws += 1
    print("Folded kernel pairs", pairs, "weighted laws", laws)


def certificates():
    # One chart with two normal and two tangential cells of unit width.
    # Capacities are integers in these units. Field costs are one half.
    points = list(product(range(2), repeat=3))
    caps = [1+i+j for mark, i, j in points]
    tests = [(F(3,2), [F(1), F(2)], [F(1,2), F(3,2)]),
             (F(4), [F(2), F(1)], [F(2), F(2)]),
             (F(2), [F(0), F(0)], [F(2), F(2)])]
    gaps = []
    for lam, P, Z in tests:
        penalty = sum(c*max(0, lam-Z[j]-m*P[i]) for c,(m,i,j) in zip(caps, points))
        gaps.append(penalty + sum(x*x for x in P+Z)/2)
    checks = exact = 0
    for a in product(*(range(v+1) for v in caps)):
        t, y = [0,0], [0,0]
        for u,(m,i,j) in zip(a,points):
            t[i] += u*m
            y[j] += u
        cost = F(sum(x*x for x in t+y),2)
        for (lam,_,_), offset in zip(tests, gaps):
            lower = lam*sum(a)-offset
            assert cost >= lower
            checks += 1
            exact += cost == lower
    assert exact
    print("Discrete primal-dual checks", checks, "equalities", exact)


def illustration():
    # Use the earlier floor integral and primitive-direction summation at c0.
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'boundary'))
    import field_curve as fc
    fc.C = pi/sqrt(12)
    c = fc.C
    print("Numerical illustration only, b=1. No rigorous error enclosure.")
    for d, cells in [(64,128), (128,256), (256,512)]:
        rows = fc.directions(d)
        def H(y):
            # Omit constants independent of y, which cancel in normalisation.
            return exp(-c*c*(fc.A*fc.correction(y,d)+y*(1-y)) +
                       fc.oblique(y,rows)+fc.oblique(1-y,rows))
        vals = [H((i+.5)/cells) for i in range(cells//2)]
        avg = fsum(vals)/len(vals)
        second = fsum((v/avg)**2 for v in vals)/len(vals)
        print(f"cutoff {d} cells {cells} min f {min(vals)/avg:.6f} second moment {second:.6f}")
    B = c*fc.A/8
    D = c*exp(c)/(32*(1+c)**2)
    pi1 = c/(1+c)
    print("R   scalar lower   scalar upper   uniform upper (TV units)")
    for i in range(11):
        m = 1-i/10
        target = max(0., (m-(1-pi1))/pi1)
        l, u = 0., 1.
        for _ in range(75):
            z = (l+u)/2
            if z*(1-log(z)) < target:
                l = z
            else:
                u = z
        psi = u*u*(1-2*log(u))
        lo, hi = B*m*m + D*psi, B*second*m*m+D*psi
        prev = (B*second+D)*m*m
        assert lo <= hi + 1e-12 and hi <= prev + 1e-12
        print(f"{i/20:.2f}  {-expm1(-lo):.7f}      {-expm1(-hi):.7f}      {-expm1(-prev):.7f}")


if __name__ == "__main__":
    residues()
    fold()
    certificates()
    illustration()
