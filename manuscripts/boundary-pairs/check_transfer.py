"""Finite checks for Section 7. Python 3.10+, no third-party dependencies."""
from collections import Counter
from itertools import combinations
from math import comb, perm, lcm
from fractions import Fraction as F


def kernels():
    cases = 0
    for n in range(2, 37):
        for m in range(1, n):
            w = [comb(n, j)*m**j*(n-m)**(n-j) for j in range(n+1)]
            total = n**n
            u = [sum((k-j)*w[k] for k in range(j+1, n+1))
                 - max(0, m-j)*total for j in range(n+1)]
            assert u[0] == u[n] == 0 and 2*n*sum(u) == m*(n-m)*total
            for j in range(n):
                assert 0 <= n*u[j] <= m*(n-j)*w[j] == (n-m)*(j+1)*w[j+1]
            for j in range(n+1):
                # Check every coefficient, hence the identity for any event.
                assert 2*u[j]-u[j-1]-u[(j+1) % (n+1)] == (j == m)*total-w[j]
            cases += 1
    print("Binomial kernels (including noncentral means):", cases)


def systems():
    # All directed one-site obstructions, graphs, and 3-uniform hypergraphs.
    for n, size in [(4, 1), (5, 2), (5, 3)]:
        bits = [1 << i for i in range(n)]
        sites = range(1 << n)
        sub = [[v for v in bits if v & s] for s in sites]
        layers = [[s for s in sites if len(sub[s]) == j] for j in range(n+1)]
        if size == 1:
            blocks = [(x+y, x) for x in bits for y in bits if x != y]
        else:
            blocks = [(sum(e), sum(e)) for e in combinations(bits, size)]
        unit = lcm(*range(1, n+1))
        for mask in range(1 << len(blocks)):
            report = list(sites)
            for i, (b, hit) in enumerate(blocks):
                if mask >> i & 1:
                    for s in sites:
                        if s & b == b:
                            report[s] &= ~hit
            cnt = [Counter(report[s] for s in layer) for layer in layers]
            down = [sum(report[s] != report[s-v] for v in sub[s]) for s in sites]
            up = [sum(report[s] != report[s+v] for v in bits if not s & v) for s in sites]
            d = [x*unit//max(1, s.bit_count()) for s, x in enumerate(down)]
            a = [x*unit//max(1, n-s.bit_count()) for s, x in enumerate(up)]
            gd = [sum(abs(d[s]-d[s-v]) for v in sub[s]) for s in sites]
            ga = [sum(abs(a[s]-a[s-v]) for v in sub[s]) for s in sites]
            for j in range(1, n):
                # Signed excess summed over positive atoms takes the worst event.
                scale = unit*unit*comb(n, j-1)*comb(n, j)*comb(n, j+1)
                v = Counter()
                for i, factor in [(j, 2), (j-1, -1), (j+1, -1)]:
                    for x, count in cnt[i].items():
                        v[x] += factor*count*(scale//comb(n, i))
                for i, g in [(j, ga), (j+1, gd)]:
                    div = unit*i*comb(n, i)
                    assert scale % div == 0
                    for s in layers[i]:
                        v[report[s]] -= 4*g[s]*(scale//div)
                bad = sum(2*max(d[s], a[s]) > unit for s in layers[j])
                assert sum(max(0, z) for z in v.values()) <= 2*bad*(scale//comb(n, j))
                # Count mixed square contributions from the upper endpoint.
                lower = sum(sum(abs(up[s]-up[s-v]) for v in sub[s]) - down[s]
                            for s in layers[j])
                upper = 0
                for t in layers[j+1]:
                    for w in sub[t]:
                        for x in sub[t-w]:
                            upper += ((report[t] != report[t-w]) !=
                                      (report[t-x] != report[t-w-x]))
                assert lower <= upper
        print("All report events and mixed squares, n =", n,
              "block type", size, "systems", 1 << len(blocks))

def clique(l, m):
    """Exact factorial moments and a rigorous truncation interval for the TV."""
    k, rem = divmod(2*m, l)
    assert not rem
    lam = F(k*l, 2**l)
    r = min(k, int(8*lam)+65)
    den = perm(2*m, r*l)
    scale = den * 2**(r*l)
    fixed, free = [], []
    x = scale
    for t in range(r+1):
        if t*(l-1) > m:
            x = 0
        elif t:
            div = t*perm(2*m-(t-1)*l, l)
            y = x*(k-t+1)*l*(m-t+1)*perm(m-(t-1)*(l-1), l-1)
            x, residue = divmod(y, div)
            assert residue == 0
        fixed.append(x)
        free.append(comb(k, t)*l**t*den*2**((r-t)*l))
    # Binomial inversion. If r < k, stop before r. Bonferroni bounds
    # the error at each j <= r by binom(r,j) times moment r.
    end = r+1 if r == k else r
    error = 0 if r == k else (1 << r)*(fixed[r]+free[r])
    assert error*10**16 < scale
    def invert(f, j):
        return sum((-1)**(t-j)*comb(t, j)*f[t] for t in range(j, end))
    diff, lead = 0, F(0)
    for j in range(end):
        a, b = invert(fixed, j), invert(free, j)
        diff += abs(a-b)
        lead += b*abs(lam-(j-lam)**2)
    if r < k:
        # Beyond r the quadratic weight is bounded by (k+lam+1)^2.
        lead_error = (k+lam+1)**2*error
        assert lead_error*10**7 < lead
    else:
        lead_error = 0
    assert diff > error
    lo = F(4*m*(diff-error), l*l)/(lead+lead_error)
    hi = F(4*m*(diff+error), l*l)/(lead-lead_error)
    assert hi-lo < F(1,10**7)
    print(f"{l:3d} {m:10d} {float(lam):10.5f} {float(F(diff,2*scale)):12.6g} {float(lo):10.6f}")


if __name__ == "__main__":
    kernels()
    systems()
    print("  l          m     lambda           TV   TV / lead")
    for a, b in [(1, 1), (5, 4)]:
        for l in [8, 12, 16, 20, 24]:
            clique(l, l*((2**(l*a//b-2)+l-1)//l))
