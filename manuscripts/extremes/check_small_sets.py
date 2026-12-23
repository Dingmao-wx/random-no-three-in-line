"""Exact finite checks for the small-set estimates in Sections 12 and 15.

Only the Python standard library. The transform uses the additive binary
group, with a direct multiplicative check of the 256-element field.
These tests do not address limiting probabilities.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import log
from grid_density import grid_lines


def check(statement, *where):
    if not statement:
        raise AssertionError(where)


def multiply(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a >= 256:
            a ^= 0x11d  # x^8+x^4+x^3+x^2+1
    return out


def hadamard(a):
    step = 1
    while step < len(a):
        for i in range(0, len(a), 2*step):
            for k in range(i, i+step):
                u, v = a[k], a[k+step]
                a[k], a[k+step] = u+v, u-v
        step *= 2


def cube():
    d, n, h, w = 8, 256, 4, 64
    for x in range(1,n):
        check(len({multiply(a,x) for a in range(n)})==n, 'field', x)
    repeats = int(h*log(n))
    t = h*repeats
    check(t <= n, 'slope count')
    kernel = [0]*(n*n)
    traces = []
    for a in range(t):
        omitted = 3 << (2*(a//repeats))
        group = [x | (multiply(a,x)<<d) for x in range(n) if not x&omitted]
        check(len(group)==w and group[0]==0, a)
        support = set(group)
        check(all(i^j in support for i in group for j in group), 'subgroup', a)
        for z in group:
            if z:
                check(z%n and not kernel[z], 'vertical or repeated', z)
            kernel[z] += 1
        # Test the Gram matrix against each slope separately. This also
        # bounds trace loss for any family obtained by dropping cosets.
        moments = [d-2*(z%n).bit_count() for z in group]
        check(sum(moments)*4 == w*d, 'first moment')
        check(sum(v*v for v in moments)*16 >= w*d*d, 'second moment')
        traces.append(Q(sum(v*v for v in moments)-d*d,(w-1)*d*d))
    check(sum((d-2*x.bit_count())**2 for x in range(n))==n*d, 'Gram sum')
    check(sum(kernel)==t*w and kernel[0]==t, 'kernel')
    hadamard(kernel)
    check(kernel[0]==t*w, 'constant')
    for i, value in enumerate(kernel):
        check(0 <= value <= t*w and value%w == 0, 'subgroup average', i)
        if i<n:
            check(value*(1<<i.bit_count()) <= t*w, 'horizontal', i)
        else:
            check(value<=h*n, 'vertical', i)
    print('Binary model: slopes, nonzero displacements, modes:',t,t*(w-1),n*n)
    print('Minimum off-diagonal mean Gram weight:',min(traces))
    # Independent check of horizontal multipliers for two groups of eight.
    masks = [i+(j<<8) for i in (3,12,48,192) for j in (3,12,48,192)]
    for i in range(1<<16):
        hits = sum((i & mask)==i for mask in masks)
        check(hits*(1<<i.bit_count()) <= len(masks), 'two groups', i)
    print('Two-group horizontal characters:',1<<16)


def profile():
    points = list(product(range(3),repeat=2))
    blocks = list(grid_lines(points))
    triples = [sum(1<<x for x in edge)
               for F in blocks for edge in combinations(F,3)]
    pairs = [(x,y,len(F)) for F in blocks for x,y in combinations(F,2)]
    samples = range(1<<len(points))
    def sub(mask):
        a = mask
        while a:
            yield a
            a = (a-1)&mask
        yield 0
    e = [sum((edge & a)==edge for edge in triples) for a in samples]
    active = total = 0
    for U in samples:
        weight = 2*sum(w for x,y,w in pairs if U>>x&1 and U>>y&1)
        counts = [(len(F),sum(U>>x&1 for x in F)) for F in blocks]
        a = sum(w*w*k for w,k in counts)
        b = sum(k*(k-1)**2 for _,k in counts)
        check(b==6*e[U]+sum(k*(k-1) for _,k in counts),'cubic')
        check(6*e[U]<=weight and weight*weight<=a*b,'pair comparison',U)
        if not e[U]:
            continue
        active += 1
        base = [t for t in triples if t&U==t]
        for p in (Q(1,3),Q(1,2),Q(2,3)):
            mean = p**3*len(base)
            second = sum(p**(x|y).bit_count() for x in base for y in base)
            found = Q(0)
            for E in sub(U):
                mass = p**E.bit_count()*(1-p)**(U.bit_count()-E.bit_count())
                found += mass*(e[E]-mean)**2
                total += 1
            check(found==second-mean**2,'variance',U,p)
    print('Ground subsets, positive counts, weighted samples:',len(samples),active,total)


if __name__=='__main__':
    cube()
    profile()
