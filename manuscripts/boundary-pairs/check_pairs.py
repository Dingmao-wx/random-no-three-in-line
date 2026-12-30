"""Finite checks on tiny squares. No limit is tested here. Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod, gcd


def line_data(n):
    xy = list(product(range(n), repeat=2))
    edges = {}
    lines = set()
    for i, j in combinations(range(n*n), 2):
        x, y = xy[i]
        a, b = xy[j]
        dx, dy = a-x, b-y
        height = max(abs(dx), abs(dy)) // gcd(dx, dy)
        line = tuple(k for k, (u, v) in enumerate(xy) if dx*(v-y) == dy*(u-x))
        edges[i, j] = (dx*dy == 0, height, len(line))
        lines.add(line)
    # Independently partition by primitive step and line origin.
    counts = Counter()
    for dx in range(n):
        for dy in range(1-n, n):
            if (dx == 0 and dy <= 0) or gcd(dx, dy) != 1:
                continue
            for x, y in xy:
                if 0 <= x-dx < n and 0 <= y-dy < n:
                    continue
                a, b, k = x, y, 0
                while 0 <= a < n and 0 <= b < n:
                    k += 1
                    a, b = a+dx, b+dy
                if k >= 2:
                    counts[dx*dy == 0, max(dx, abs(dy)), k] += comb(k, 2)
    assert counts == Counter(edges.values())
    return lines, edges


def check(n):
    N = n*n
    sites = range(N)
    lines, edges = line_data(n)
    triples = [sum(1 << i for i in T) for line in lines for T in combinations(line, 3)]
    pi = []
    p = F(1, n)
    for i in sites:
        pi.append(p*prod((1-p)**(len(t)-2)*(1+p*(len(t)-2))
                         for t in lines if i in t))
    # Integer masses for the true Bernoulli sampling, fixed size and product law.
    bs, fs, null = [Counter() for _ in range(3)]
    axial = {}
    bad = {}
    for S in range(1 << N):
        occupied = [i for i in sites if S >> i & 1]
        mask = S
        for T in triples:
            if T & S == T:
                mask &= ~T
        bs[mask] += (n-1)**(N-len(occupied))
        if len(occupied) == n:
            fs[mask] += 1
        null[S] = prod(q.numerator if S >> i & 1 else q.denominator-q.numerator
                       for i, q in enumerate(pi))
        axial[S] = tuple(e for e in combinations(occupied, 2) if edges[e][0])
        bad[S] = mask
    assert sum(bs.values()) == n**N and sum(fs.values()) == comb(N, n)
    for i in sites:
        assert F(sum(w for S, w in bs.items() if S >> i & 1), n**N) == pi[i]
    move_counts(bad, N)
    information(n, bs, fs, null, axial)
    # Palm signed approximation projected on each past. Exact L1 inequality.
    if n == 3:
        palm_projection(bs, pi)
    # A change of a deletion status across a square needs one mixed label.
    squares = 0
    for S in range(1 << N):
        for i, j in combinations([i for i in sites if S >> i & 1], 2):
            a, b = S ^ (1 << i), S ^ (1 << j)
            c = a ^ (1 << j)
            x, y, z, w = (bad[k] for k in (S, a, b, c))
            if ((x != y) != (z != w)) or ((x != z) != (y != w)):
                assert ((x ^ y) | (z ^ w)) & ((x ^ z) | (y ^ w))
            squares += 1
    print(f"{n}x{n}, m={n}, {len(bs)} patterns, {squares} deletion squares")
    for label, dist in (("Bernoulli", bs), ("fixed", fs)):
        mass, total = sum(dist.values()), sum(null.values())
        diff = {S: dist[S]*total-null[S]*mass for S in null}
        assert sum(diff.values()) == 0
        projected = Counter()
        for S, weight in diff.items():
            projected[axial[S]] += weight
        event = abs(projected[()])
        listed = sum(abs(x) for x in projected.values())//2
        full = sum(abs(x) for x in diff.values())//2
        assert 0 <= event <= listed <= full
        print(label, "TV full / axial list / axial event",
              *(f"{x/(mass*total):.8f}" for x in (full, listed, event)))


def palm_projection(bs, pi):
    N, total = len(pi), sum(bs.values())
    law = {s: F(w, total) for s, w in bs.items()}
    rho = list(range(N))
    palms = [{s ^ (1 << x): w/pi[x] for s, w in law.items() if (s >> x) & 1}
             for x in rho]
    beta = [[sum(w for s, w in palms[x].items() if s >> y & 1)/pi[y]-1
             if x != y else F(0) for y in rho] for x in rho]
    l1 = lambda q: sum(map(abs, q.values()))
    diff = lambda a, b: Counter({s: a.get(s, 0)-b.get(s, 0) for s in a.keys() | b.keys()})
    for x, px in enumerate(palms):
        gap = diff(px, law)
        # Encode vectors of multiplicities in base three for signed shifts.
        code = lambda s: sum(3**i for i in rho if s >> i & 1)
        signed = Counter({code(s): w for s, w in gap.items()})
        correction = Counter()
        for y in rho:
            if not beta[x][y]:
                continue
            for s, w in law.items():
                d = pi[y]*beta[x][y]*w
                signed[code(s)+3**y] -= d
                signed[code(s)] += d
                if y < x:
                    correction[s & ((1 << x)-1)] += beta[x][y]*(((s >> y) & 1)-pi[y])*w
        for s, w in gap.items():
            correction[s & ((1 << x)-1)] -= w
        assert l1(correction) <= l1(signed)+sum(abs(beta[x][y])*pi[y]*l1(diff(palms[y], law))
                                               for y in range(x))
    print("Exact past projection inequalities:", N)


def move_counts(bad, N):
    # Unchanged edges on every pair of adjacent slices must have equal
    # projected multiplicities in the two orientations, label by label.
    down, up = Counter(), Counter()
    D, A = {}, {}
    for S, m in bad.items():
        D[S] = A[S] = 0
        j = S.bit_count()
        for i in range(N):
            b = 1 << i
            if S & b:
                if bad[S-b] == m:
                    down[j, m] += 1
                else:
                    D[S] += 1
            else:
                if bad[S+b] == m:
                    up[j+1, m] += 1
                else:
                    A[S] += 1
    assert up == down
    assert sum(up.values()) + sum(D.values()) == N * 2**(N-1)
    for S, out in bad.items():
        inside = [i for i in range(N) if S >> i & 1]
        attain = out
        for i in inside:
            x = S - (1 << i)
            attain |= bad[x]
            for j in inside:
                if j < i:
                    attain |= bad[x - (1 << j)]
        # All affecting directions for a label lie in a tree with at
        # most 1+2+4 vertices, including the label itself.
        assert sum(abs(D[S]-D[S-(1 << i)]) for i in inside) <= (
            (7 + 7*6)*attain.bit_count())
    print("Matching flow counts on all slices, unchanged edges:", sum(up.values()))


def information(n, bs, fs, null, axial):
    # Exact integer masses up to normalization. Use natural logarithms
    # only for the information identities, and eta=2/3 as a test tilt.
    from math import log, fsum, isclose

    def close(a, b):
        assert isclose(a, b, abs_tol=1e-10, rel_tol=1e-10), (a, b)

    def project(dist, fn):
        out = Counter()
        for x, w in dist.items():
            out[fn(x)] += w
        return out

    def kl(p, q):
        a, b = sum(p.values()), sum(q.values())
        return fsum(w/a*log((w*b)/(a*q[x])) for x, w in p.items() if w)

    def entropy(p):
        a = sum(p.values())
        return -fsum(w/a*log(w/a) for w in p.values() if w)

    N = n*n
    u = sum(1 << i for i in range(0, N, 2))
    v = (1 << N)-1-u
    for name, p in (("Bernoulli", bs), ("fixed", fs)):
        # Information across the cut as the difference of divergences
        # to the same independent reference.
        lhs, rhs = kl(p, null), -entropy(p)
        for mask in (u, v):
            f = lambda x: x & mask
            y, z = project(p, f), project(null, f)
            lhs -= kl(y, z)
            rhs += entropy(y)
        close(lhs, rhs)
        assert lhs >= -1e-10
        for mask in (u, v, u | v):
            q = project(null, lambda x: x & mask)
            a = project(p, lambda x: x & mask)
            count = lambda x: len(axial[x])
            jmax = max(map(count, q))
            tilt = {x: w*2**count(x)*3**(jmax-count(x)) for x, w in q.items()}
            ca, cq, ct = [project(law, count) for law in (a, q, tilt)]
            lost = kl(a, q)-kl(ca, cq)
            close(lost, kl(a, tilt)-kl(ca, ct))
            assert -1e-10 <= lost <= kl(a, tilt)+1e-10
            mean = sum(j*w for j, w in ca.items())/sum(ca.values())
            logz = log(sum(tilt.values())/(sum(q.values())*3**jmax))
            close(kl(a, tilt), kl(a, q)-mean*log(2/3)+logz)
            # Under two independent repetitions, tilting commutes with
            # aggregation of the two counts.
            conv = lambda law: project({(i, j): x*y for i, x in law.items()
                                        for j, y in law.items()}, sum)
            cc, cc0 = conv(ct), conv(cq)
            assert all(cc[j] == cc0[j]*2**j*3**(2*jmax-j) for j in cc)
            close(kl(cc, cc0), 2*kl(ct, cq))
        print(name, "cut MI / full KL / axial count KL in nats",
              *(f"{x:.8f}" for x in (lhs, kl(a, q), kl(ca, cq))))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for k in [3, 4]:
        check(k)
    for k in [5, 6, 9]:
        line_data(k)
    print("Primitive direction grouping, marginals and finite comparisons: OK")
