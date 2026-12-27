"""Exact checks for Sections 14 and 15. Python 3.10+, standard library."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, perm, prod

from cut_profile import cut_profile
from check_clocks import isolated, square, subsets


def bounds(U, H, K, h, e, a):
    lam = F(K * H, U)
    return 1 - 2*h/a - 8/(H*a), (1-e)**2 * lam/(2+lam) - H*a*a/2


def profile(vertices, edges, patch):
    certificate = cut_profile(vertices, edges, patch)
    # Direct enumeration on small systems, independently counting ordered pairs.
    pairs = {(x, z) for edge in edges for x in edge & patch for z in edge if x != z}
    N = len(vertices)
    degree = (certificate.uniformity-1)*certificate.degree

    def deviation(R):
        count = sum(z in R for x, z in pairs)
        return F(count, N*degree) - F(len(R)*len(patch), N*N)

    gap = certificate.discrepancy
    assert gap == deviation(certificate.maximizing_side)
    if N <= 9:
        assert gap == max(abs(deviation(R)) for k in range(N+1) for R in subsets(vertices, k))
    variance = certificate.density**2 * (certificate.gamma-1)
    assert 4*gap**2 <= variance <= 2*gap <= 2*certificate.density
    return certificate.gamma


def audit(vertices, edges, patch, sizes, H):
    stats = Counter()
    for m in sizes:
        for S in subsets(vertices, m):
            old = sorted(isolated(edges, S) & patch)
            left = vertices - S
            U = len(left)
            designated = {}
            for z in left:
                lost = [i for i, x in enumerate(old) if x not in isolated(edges, S | {z})]
                if len(lost) >= 2:
                    designated[z] = lost[:2]
            K = len(designated)
            if K == 0:
                continue
            stats["prefixes"] += 1
            paths, invalid, hist = Counter(), Counter(), Counter()
            for order in permutations(left, H):
                sample = S
                row = [H] * len(old)
                for j, z in enumerate(order):
                    sample = sample | {z}
                    alive = isolated(edges, sample)
                    for i, x in enumerate(old):
                        if row[i] == H and x not in alive:
                            row[i] = j
                            hist[j] += 1
                    if z in designated and any(row[i] != j for i in designated[z]):
                        invalid[j, z] += 1
                paths[tuple(row)] += 1
            total = perm(U, H)
            assert sum(paths.values()) == total
            stats["continuations"] += total
            e = F(max(invalid.values(), default=0) * U, total)
            h = F(max(hist.values()), total)
            assert 0 <= e <= 1
            stats["nontrivial_survival"] += int(0 < e < 1)
            exact = [Counter() for x in old]
            for row, count in paths.items():
                for i, j in enumerate(row):
                    exact[i][j] += F(count, total)
            # Include independent forecasts with deliberately distorted marginals.
            for laws in (exact, [Counter({H: F(1)}) for x in old],
                         [Counter({0: F(1)}) for x in old]):
                tv = 1 - sum(min(F(c, total), prod(laws[i][j] for i, j in enumerate(row)))
                             for row, c in paths.items())
                for a in (F(1, 10), F(1), F(2)):
                    heavy = [j for j in range(H) if sum(law[j] for law in laws) > a]
                    result = bounds(U, H, K, h, e, a)
                    branch = int(2*len(heavy) < H)
                    assert min(result) <= result[branch] <= tv <= 1
                    stats[("heavy", "light")[branch]] += 1
                    if branch:
                        light = set(range(H)) - set(heavy)
                        v = F(len(light)*K, U)
                        true = F(sum(c for row, c in paths.items()
                                     if any(row.count(j) >= 2 for j in light)), total)
                        assert true >= (1-e)**2 * v/(1+v)
    return stats


def paired(U, H, K, a, q):
    """Disjoint triples. Each old pair waits for its own distinct third site.
    The predictor gives each member loss mass q at each rank, independently.
    Compute the overlap on the exact support indexed by the number j of hits.
    """
    assert K <= U and H <= U and 0 <= H*q <= 1
    overlap = F(0)
    mass = F(0)
    for j in range(min(H, K)+1):
        mult = comb(K, j)*perm(H, j)
        true = F(perm(U-H, K-j), perm(U, K))
        predicted = q**(2*j) * (1-H*q)**(2*(K-j))
        mass += mult * true
        overlap += mult * min(true, predicted)
    assert mass == 1
    tv = 1-overlap
    lo = bounds(U, H, K, F(2*K, U), F(0), a)
    branch = int(2*K*q <= a)
    assert min(lo) <= lo[branch] <= tv <= 1
    return min(lo), tv


def main():
    v = frozenset(range(9))
    print("Square", dict(audit(v, set(square(3)), v, range(2, 7), 3)))
    for d in [2, 3, 4, 7, 11]:
        v = frozenset(range(3*d))
        P = frozenset(range(d))
        edges = {frozenset((x, d+y, 2*d+(x+y) % d)) for x in P for y in P}
        assert profile(v, edges, P) == F(3, 2)
        if d == 3:
            print("Cyclic triples", dict(audit(v, edges, P, range(3, 7), 3)))
    v = frozenset(range(7))
    edges = {frozenset((x-1, y-1, (x ^ y)-1)) for x, y in combinations(range(1, 8), 2)}
    for k in range(1, 8):
        for P in subsets(v, k):
            assert profile(v, edges, P) == 1 + F(7-k, 36*k)
    for E, P in [([], {0}), (edges, set()), (edges, {8}), ([{0, 1, 2}], {1}),
                 ([{0, 1, 2}, {0, 1, 4}], {0}), ([{0, 1}, {2, 3}], {1}),
                 ([{0, 1, 2}, {3, 4, 5, 6}], {0})]:
        try:
            cut_profile(v, E, P)
        except ValueError:
            continue
        raise AssertionError("accepted invalid input")
    print("Profiles: 5 cyclic systems and 127 nonempty Fano patches, 129 exhaustive cuts, 7 rejections")
    for U in range(1, 13):
        for K in range(1, U+1):
            for H in range(1, U+1):
                for q in [F(0), F(1, U), F(1, H)]:
                    paired(U, H, K, F(1, 3), q)
    print("Small paired systems: 1950 exact overlap comparisons")
    U, H, K = 10**6, 65536, 100
    for q in [F(0), F(1, U), F(1, H)]:
        lower, tv = paired(U, H, K, F(1, 512), q)
        assert lower > F(3, 5)
        print("Large paired system", "q", q, "lower", lower, "TV rounded", round(float(tv), 9))


if __name__ == "__main__":
    main()
