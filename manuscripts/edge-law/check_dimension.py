"""Exact finite checks for Section 8.3. Run with Python 3 and assertions."""
from fractions import Fraction as Q
from itertools import product


def matrix(word):
    p, a, b, d = 0, 1, 1, 0
    for n in word:
        p, a, b, d = n*p+a, p, n*b+d, b
    assert abs(p*d-a*b) == 1 and 0 <= d <= b
    return p, a, b, d


def image(M, z):
    p, a, b, d = M
    return (p+a*z)/(b+d*z)


def cylinder(word):
    M = matrix(word)
    left, right = sorted(image(M, z) for z in (Q(0), Q(1)))
    b, d = M[2:]
    assert right-left == Q(1, b*(b+d))
    assert Q(1, (b+d)**2) >= (right-left)/2
    return left, right


def lower_power(n, scale=10**9):
    # d = 1/n^2. Round d^(2/3) down using integer comparisons only.
    lo, hi = 0, scale+1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**3 * n**4 <= scale**3:
            lo = mid
        else:
            hi = mid
    assert lo**3*n**4 <= scale**3 < hi**3*n**4
    return Q(lo, scale)


def mesh_digits(i, j):
    a, b = i, j*j
    ds = []
    while a:
        k, r = divmod(b, a)
        ds.append(k)
        a, b = r, a
    assert len(ds) <= j*j and max(ds) <= j*j
    assert image(matrix(ds), Q(0)) == Q(i, j*j)
    return tuple(ds)+(j*j,)


def run():
    words = [(i,) for i in range(1, 64, 2)]
    Zlo = sum(lower_power(a+1) for a, in words)
    assert Zlo > 1
    intervals = sorted(map(cylinder, words))
    gaps = [(r, l) for (_, r), (l, _) in zip(intervals, intervals[1:])]
    g = min(l-r for r, l in gaps)
    assert g > 0
    print(f"free words={len(words)}, s=2/3, Z >= {Zlo}, tail gap={g}")
    count = 0
    for prefix in [(2,), (3, 1, 4, 1), (2,)*100, (2, 1, 1000000, 3)]:
        M = matrix(prefix)
        b, d = M[2:]
        for z, w in gaps:
            gap = abs(image(M, z)-image(M, w))
            assert gap == (w-z)/((b+d*z)*(b+d*w))
            assert gap >= g/(4*b*b)
            count += 1
    print(f"projected position gaps checked={count}")
    count = 0
    for j in range(2, 20):
        for i in range(1, j*j):
            aux = mesh_digits(i, j)
            for x in cylinder(aux):
                assert abs(x-Q(i, j*j)) <= Q(1, j*j)
            count += 1
    print(f"mesh insertions checked={count}")
    count = 0
    # A finite tree with path-dependent forced digits, checking the
    # derivative product before the asymptotic sublinear-cost argument.
    for a, b in product(words, repeat=2):
        insert = (200+a[0],)+mesh_digits(1+b[0]%8, 3)
        prefix = (2,)+a+b+insert
        lo, hi = cylinder(prefix)
        cost = 9
        for n in insert:
            cost *= (n+1)**2
        assert (hi-lo)*cost >= Q(1, ((a[0]+1)*(b[0]+1))**2)
        count += 1
    print(f"derivative product bounds checked={count}")
    print("Finite checks only. No parameter roots or dimensions are estimated.")


if __name__ == "__main__":
    run()
