"""Independent small-instance checks for Sections 7 and 8, Python 3.10+."""
from itertools import combinations
from math import prod, comb, log
from random import Random
from loads import load_table
from packing import Q, subsets, fixed_size, product_law


def optimum(t, a, rows):
    # Enumerate vertices using scaled variables u_X = t z_X.
    n = len(a)
    constraints = [(tuple(Q(s <= x) for x in a), t*v) for s, v in rows.items()]
    for i, v in enumerate(a.values()):
        constraints.append((tuple(Q(i == j) for j in range(n)), v))
        constraints.append((tuple(-Q(i == j) for j in range(n)), 0))
    best = Q(0)
    for basis in combinations(constraints, n):
        z = [list(row)+[v] for row, v in basis]
        for i in range(n):
            j = next((j for j in range(i, n) if z[j][i]), None)
            if j is None:
                break
            z[j], z[i] = z[i], z[j]
            z[i] = [x/z[i][i] for x in z[i]]
            for j in range(n):
                if j != i:
                    z[j] = [x-z[j][i]*y for x, y in zip(z[j], z[i])]
        else:
            u = [row[n] for row in z]
            if sum(u) > best and all(sum(x*y for x, y in zip(row, u)) <= v
                                      for row, v in constraints):
                best = sum(u)
    return best


def instance(rng, edges, pi, atoms, iid):
    # Manufacture an exact optimizer from a maximal positive feasible packing.
    sets = sorted({s for x in edges for s in subsets(x)}, key=lambda s: sorted(s))
    z = {x: min(map(pi, sets))/(2*len(edges)) for x in edges}
    slack = lambda s: pi(s)-sum(z[x] for x in edges if s <= x)
    for x in edges:
        z[x] += min(slack(s) for s in subsets(x))
    assert min(map(slack, sets)) == 0
    y = {s: Q(rng.randint(1, 7)) if slack(s) == 0 else Q(0) for s in sets}
    D = {x: sum(y[s] for s in subsets(x)) for x in z}
    scale = max([Q(1)]+[pi(x)/(z[x]*D[x]) for x in edges])
    y = {s: v*scale for s, v in y.items()}
    D = {x: v*scale for x, v in D.items()}
    w = {x: z[x]*D[x]/pi(x) for x in edges}
    tab = load_table(w, pi)
    a, H = tab.a, tab.pair_scores
    m, h = sum(a.values()), max(1, sum(a.values()))
    Z = {r: sum((w[x] for x in edges if x <= r), Q(0)) for r in atoms}
    assert sum(y[s]*pi(s) for s in sets) == m == sum(p*Z[r] for r, p in atoms.items())
    for x in edges:
        assert H[x] == sum(a[b]/pi(x & b) for b in edges)
        assert D[x] <= H[x]
    for s in sets:
        assert tab.loads[s] == sum(a[x] for x in edges if s <= x)/pi(s)
        assert sum(tab.mobius[u] for u in subsets(s)) == 1/pi(s)
    for q in (2, 3, 4):
        moment = sum(p*Z[r]**q for r, p in atoms.items())
        score = sum(a[x]*D[x]**(q-1) for x in edges)
        if iid:
            assert score <= moment
        if q == 2:
            assert max(score, moment) <= tab.pair_mass
            if iid:
                assert moment == tab.pair_mass
    # Check the exact cap optimum before and after dropping rows.
    saved = 0
    for t in (Q(1), m, max(tab.loads.values())):
        rows = tab.cap_rows(t)
        saved += len(tab.pi)-len(rows)
        val = optimum(t, a, rows)
        assert val == optimum(t, a, tab.pi)
        cap = sum(p*min(t, Z[r]) for r, p in atoms.items())
        lo, hi = tab.capped(t)
        assert lo <= cap <= min(hi, val)
        risk = sum(p*(t if any(s <= r and y[s] > t for s in sets) else Z[r])
                   for r, p in atoms.items())
        dual = sum(pi(s)*min(y[s], t) for s in sets)
        common = sum(z[x]*min(D[x], t) for x in edges)
        A = 2**max(map(len, edges))
        for cutoff in (t/4, t, t*4):
            for size in (1, 2):
                p0 = tab.exceptional(cutoff, size)
                assert val <= (1+size+A*cutoff/t)*cap+m*p0
                assert cap <= risk <= dual <= size*common+m*p0+A*cutoff*m/h
    # Test the deletion estimate on all nonempty retained subfamilies.
    kl = sum(float(p*Z[r]/m)*log(Z[r]/h) for r, p in atoms.items() if Z[r])
    for j in range(1, len(edges)+1):
        for keep in combinations(edges, j):
            b = load_table({x: w[x] for x in keep}, pi)
            u = sum(b.a.values())
            beta = 1-u/m
            entropy = -sum(float(x)*log(x) for x in (beta, 1-beta) if x)
            budget = (float(1-beta)*log(b.pair_mass/(u*h))
                      +float(beta)*log(sum(w.values())/h)+entropy)
            assert -1e-10 <= kl <= budget+1e-10
    return saved


def check():
    rng = Random(23071)
    count = saved = 0
    for n in (3, 4, 5):
        for _ in range(8):
            space = list(subsets(range(n)))
            l = rng.randrange(1, n+1)
            edges = rng.sample([s for s in space if len(s) <= min(3, l)], 3)
            p = [Q(rng.randint(1, 5), 6) for i in range(n)]
            iid = {s: prod(p[i] if i in s else 1-p[i] for i in range(n)) for s in space}
            fix = {s: Q(1, comb(n, l)) for s in space if len(s) == l}
            saved += instance(rng, edges, product_law(p), iid, True)
            saved += instance(rng, edges, fixed_size(n, l), fix, False)
            count += 2
    print(count, "exact optimizer instances with 3 edges and positive rational weights.")
    print(count*3, "cap optima matched before and after pruning.", saved, "rows removed.")
    print(count*18, "finite cap and risk comparisons verified.")
    print(count*7, "deletion budgets checked using floating-point logarithms.")


if __name__ == "__main__":
    check()
