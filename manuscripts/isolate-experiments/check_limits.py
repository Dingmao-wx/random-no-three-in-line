"""Finite checks for isolate experiments. Only the Python 3.10+ standard library."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from decimal import Decimal, localcontext


def gadget(kind, D, extra):
    a = 3 if kind == 'triple' else 2
    count = a
    edges = []
    for x in range(a):
        for _ in range(D):
            edges.append((x, count, count+1))
            count += 2
    if kind == 'triple':
        edges.append((0, 1, 2))
    elif kind == 'common':
        for _ in range(extra):
            edges.append((0, 1, count))
            count += 1
    elif kind == 'matching':
        for _ in range(extra):
            for x in range(2):
                edges.append((x, count, count+1))
            count += 2
    else:
        raise ValueError(kind)
    return a, count, edges


def law(a, n, edges, p):
    masks = [sum(1 << i for i in e) for e in edges]
    out = Counter()
    for S in range(1 << n):
        I = S & ((1 << a)-1)
        for e in masks:
            if e & S == e:
                I &= ~e
        j = S.bit_count()
        out[I, j] += p**j * (1-p)**(n-j)
    assert sum(out.values()) == 1
    return out


def check_block(kind, D, extra, p):
    a, n, edges = gadget(kind, D, extra)
    raw = law(a, n, edges, p)
    probs = Counter()
    for (I, _), mass in raw.items():
        probs[I] += mass
    u = p*(1-p**2)**D
    if kind == 'matching':
        v = (1-p**2)**extra
        rho, q = u*v, u*u*v
    else:
        v = (1-p)**extra
        rho, q = u*(1-p+p*v), u*u*v
    for i in range(a):
        assert sum(x for I, x in probs.items() if I >> i & 1) == rho
    for i, j in combinations(range(a), 2):
        assert sum(x for I, x in probs.items() if I >> i & I >> j & 1) == q
    if kind == 'triple':
        assert not probs[7] and extra == 1
    # Verify the exact-subset ratio lower bound, including empty reports.
    pair_degree = max(Counter(e for T in edges for e in combinations(T, 2)).values())
    for I in range(1 << a):
        if I == 7:
            continue
        t = I.bit_count()
        ref = rho**t * (1-rho)**(a-t)
        assert probs[I] >= ref * (1-p)**(a+pair_degree*comb(t, 2))


def verify_host(kind, t):
    # Miniature connected version with a genuine Latin-square background.
    blocks, d = 4, 18
    a = 3 if kind == 'triple' else 2
    stride = a + 3*d
    edges = []
    for j in range(blocks):
        b = stride*j
        start = b+a
        _, used, local = gadget(kind, 1, t)
        assert used <= a+d-3
        edges.extend(tuple(b+i for i in e) for e in local)
        for x, y in product(range(d), repeat=2):
            edges.append((start+x, start+d+y, start+2*d+(x+y) % d))
        edges.append((start+d-3, start+d-2, ((j+1) % blocks)*stride+a+d-1))
    assert len(set(tuple(sorted(T)) for T in edges)) == len(edges)
    V = set(range(blocks*stride))
    reached = {0}
    while True:
        size = len(reached)
        for e in edges:
            if reached.intersection(e):
                reached.update(e)
        if len(reached) == size:
            break
    assert reached == V
    degree = Counter(tuple(sorted(e)) for T in edges for e in combinations(T, 2))
    assert max(degree.values()) == (2 if kind == 'matching' else t)
    assert all(len({x//stride for x in T}) == 1 for T in edges
               if any(x % stride < a for x in T))


def convolution(a, b):
    out = Counter()
    for (i, j), u in a.items():
        for (k, l), v in b.items():
            out[i+k, j+l] += u*v
    return out


def conditional_copy():
    p = F(1, 3)
    systems = [gadget('triple', 1, 1), gadget('common', 1, 2),
               gadget('matching', 1, 2)]
    # Add a one-bit block to make the total divisible by three.
    systems += [(1, 1, [])] * ((-sum(x[1] for x in systems)) % 3)
    n = sum(x[1] for x in systems)
    m = n//3
    joint = Counter({(0, 0): F(1)})
    separate = {(): Counter({0: F(1)})}
    predvar = F(0)
    for a, length, edges in systems:
        B = defaultdict(Counter)
        for (I, j), mass in law(a, length, edges, p).items():
            B[I][j] += mass
        J = Counter()
        for row in B.values():
            weight = sum(row.values())
            mean = sum(k*w for k, w in row.items())/weight
            predvar += weight*(mean-length*p)**2
            for j, k in product(row, repeat=2):
                J[j, k] += row[j]*row[k]/weight
        joint = convolution(joint, J)
        out = defaultdict(Counter)
        for (x, row), (y, col) in product(separate.items(), B.items()):
            for j, k in product(row, col):
                out[x+(y,)][j+k] += row[j]*col[k]
        separate = out
    pm = comb(n, m)*p**m*(1-p)**(n-m)
    assert sum(joint.values()) == 1 and sum(row[m] for row in separate.values()) == pm
    ez2 = sum(row[m]**2 / sum(row.values()) for row in separate.values()) / pm**2
    assert ez2 == joint[m, m]/pm**2
    assert sum((j-m)*(k-m)*w for (j, k), w in joint.items()) == predvar
    print(f"Conditional copies: N={n}, m={m}, reports={len(separate)}, E[Z^2]={float(ez2):.9f}")


def polynomial():
    # Coefficients in ascending powers after removing the constant.
    for d in (F(1, 4), F(1, 10), F(1, 17)):
        b = (1-d)**2-d*d/300
        c = -2*(1-d)
        coeff = (b, c-2*b, 1-2*c+b, c-2, F(1))
        assert sum(coeff) == 0 and sum(j*a for j, a in enumerate(coeff, 1)) == 0
        x = 1-d
        assert sum(a*x**j for j, a in enumerate(coeff, 1)) == -x*d**4/300


def crossover():
    # High precision numerical illustration of Proposition 4.1, not exact tests.
    with localcontext() as ctx:
        ctx.prec = 65
        print("k           forbidden      three pair masses     remaining")
        for k in [100, 10**4, 10**6, 10**8]:
            p = Decimal(1)/k
            D = int(k*k*Decimal(k).ln())
            u = p*(1-p*p)**D
            rho, q = u*(1-p*p), u*u*(1-p)
            null = [(1-rho)**3, rho*(1-rho)**2, rho*rho*(1-rho), rho**3]
            alt = [1-3*rho+3*q, rho-2*q, q, Decimal(0)]
            masses = [comb(3, j)*k**6*(x.sqrt()-y.sqrt())**2
                      for j, (x, y) in enumerate(zip(null, alt))]
            print(f"{k:<12}{masses[3]:.9f}    {masses[2]:.9f}            {masses[0]+masses[1]:.3E}")


if __name__ == '__main__':
    for mode, extra in [('common', 1), ('common', 3), ('matching', 2), ('triple', 1)]:
        verify_host(mode, extra)
        for p in [F(1, 4), F(1, 3)]:
            check_block(mode, 1, extra, p)
    polynomial()
    print("8 exact block checks, 4 connected hosts, 3 polynomial checks: OK")
    conditional_copy()
    crossover()
