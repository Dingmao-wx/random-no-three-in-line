"""Exact finite checks for the covered-grid label problem, standard library only."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def powerset(items):
    for k in range(len(items) + 1):
        for s in combinations(items, k):
            yield frozenset(s)


def check_graphs():
    graphs = weights = slices = 0
    posterior_needed = False
    for n in range(1, 6):
        V = frozenset(range(n))
        edges = tuple(combinations(range(n), 2))
        for graph in powerset(edges):
            neighbors = {i: {j for j in V if (i, j) in graph or (j, i) in graph} for i in V}
            degree = max(map(len, neighbors.values()))
            # Hit the activity bound exactly at t=1/3.
            t = Q(1, 3)
            lam = Q(1, 8 * (degree + 1))
            u = lam * (1 / t - 1)
            independent = [J for J in powerset(V) if all(not (neighbors[i] & J) for i in J)]
            Z = sum(lam**len(J) for J in independent)
            parent = {}
            for J in independent:
                rem = V - J - set().union(*(neighbors[i] for i in J))
                alt = sum((-u)**len(B) for B in independent if B <= rem)
                assert alt > 0
                parent[J] = (lam / t)**len(J) * alt / Z
            assert sum(parent.values()) == 1
            law = dict.fromkeys(independent, Q(0))
            masses = dict.fromkeys(range(n + 1), Q(0))
            for J, w in parent.items():
                for X in powerset(J):
                    z = w * t**len(X) * (1 - t)**(len(J) - len(X))
                    law[X] += z
                    masses[len(X)] += z
            for X in independent:
                assert law[X] == lam**len(X) / Z
            for k in range(max(map(len, independent)) + 1):
                want = [X for X in independent if len(X) == k]
                post = {J: w * comb(len(J), k) * t**k * (1-t)**(len(J)-k) / masses[k]
                        for J, w in parent.items() if len(J) >= k}
                assert sum(post.values()) == 1
                den = sum(parent[J] for J in post)
                for X in want:
                    prob = sum(post[J] / comb(len(J), k) for J in post if X <= J)
                    assert prob == Q(1, len(want))
                    naive = sum(parent[J] / comb(len(J), k) for J in post if X <= J) / den
                    posterior_needed |= naive != prob
                slices += 1
            graphs += 1
            weights += len(parent)
    assert posterior_needed
    print("Graphs", graphs, "parent weights", weights, "size restrictions", slices)


def check_permissions():
    # Exact averaging before normalization, including nonuniform partition weights.
    cases = 0
    conflicts = 0
    n = 4
    V = frozenset(range(n))
    h = Q(2, 15)
    lam = Q(1, 19)
    for graph in powerset(tuple(combinations(range(n), 2))):
        for U in powerset(V):
            D = {i: {j for j in U if (i, j) in graph or (j, i) in graph} for i in V}
            odds = {i: lam/(h if i in U else 1)/(1 - h)**len(D[i]) for i in V}
            raw = dict.fromkeys(powerset(V), Q(0))
            for flags in powerset(U):
                prior = h**len(flags) * (1 - h)**(len(U) - len(flags))
                active = {i for i in V if (i not in U or i in flags) and not (D[i] & flags)}
                partition = prod(1 + odds[i] for i in active)
                for X in powerset(active):
                    prob = prod(odds[i] for i in X)/Q(partition)
                    raw[X] += prior * partition * prob
            for X, mass in raw.items():
                must_clear = set().union(*(D[i] for i in X))
                repeated = sum(len(D[i]) for i in X) - len(must_clear)
                overlaps = sum(len(D[i] & D[j]) for i, j in combinations(X, 2))
                assert 0 <= repeated <= overlaps
                if X & must_clear:
                    assert mass == 0
                    conflicts += 1
                else:
                    assert mass == lam**len(X)/(1 - h)**repeated
                cases += 1
    print("Permission weights", cases, "forbidden patterns", conflicts)


def collinear(x, y, z):
    return (y[0] - x[0]) * (z[1] - x[1]) == (y[1] - x[1]) * (z[0] - x[0])


def grid(n):
    return tuple(product(range(n), repeat=2))


def check_pivots():
    V = grid(3)
    lines = {frozenset(z for z in V if collinear(x, y, z)) for x, y in combinations(V, 2)}
    colors = {x: (x[0] + 2*x[1]) % 3 for x in V}
    p = Q(2, 7)
    q = {x: Q(1+x[0]+x[1], 11) for x in V}
    def free(S):
        return {x for x in V if x not in S and all(len(L & S) <= 1 for L in lines if x in L)}
    total = checks = 0
    for S in powerset(V):
        C = frozenset().union(*(L & S for L in lines if len(L & S) >= 3))
        U = free(S)
        assert U <= free(C)
        bigger = {k: free({x for x in S if colors[x] != k}) for k in range(3)}
        assert all(U <= W for W in bigger.values())
        for x, y in combinations(U, 2):
            L = next(L for L in lines if x in L and y in L)
            centered = sum(sum((int(z in S) - p for z in L - {x, y} if colors[z] == k), Q(0))
                           for k in bigger if x in bigger[k] and y in bigger[k])
            assert centered == int(bool(L & S)) - p * (len(L) - 2)
            checks += 1
        family = [L for L in lines if L & C and len(L & U) >= 1]
        wt = {L: Q(1, len(L)) for L in family}
        hit = {L: sum(q[i] for i in U & L) for L in family}
        diag = sum(q[i]**2 for L in family for i in U & L)
        edge = sum(q[i]*q[j] for i, j in combinations(U, 2)
                   if any(i in L and j in L for L in family))
        assert sum(z*z for z in hit.values()) == 2*edge + diag
        assert sum(wt[L]*hit[L] for L in family)**2 <= sum(w*w for w in wt.values())*(2*edge+diag)
        total += 1
    print("Grid samples", total, "centered pivot entries", checks)


def check_chords():
    checks = 0
    for n in range(2, 13):
        for x, y in combinations(grid(n), 2):
            dx, dy = (y[i] - x[i] for i in range(2))
            g = gcd(dx, dy)
            step = (dx // g, dy // g)
            def distance(sign):
                return min(Q(n - 1 - pos if sign*u > 0 else pos, abs(u))
                           for pos, u in zip(x, step) if u)
            a, b = distance(1), distance(-1)
            length = int(a) + int(b)
            assert g <= length and 0 <= (a+b) - length < 2
            assert sum(sum(gcd(i, d) == 1 for i in range(1, d+1))
                       for d in range(1, n) if dx % d == dy % d == 0) == g
            checks += 1
    print("Chord and congruence comparisons", checks)


if __name__ == "__main__":
    check_graphs()
    check_permissions()
    check_pivots()
    check_chords()
