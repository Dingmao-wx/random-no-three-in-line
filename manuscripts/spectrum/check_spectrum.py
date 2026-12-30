"""Exact small cases for the exposure, first-failure and shared-clock proofs."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod, comb


def bits(n):
    return [1 << i for i in range(n)]


def covers(x, e):
    return (x & e) == e


def antichains(n):
    def visit(a, low):
        yield a
        for e in range(low, 1 << n):
            if all(not covers(e, f) for f in a):
                yield from visit(a + [e], e + 1)
    return visit([], 1)


def verify_links():
    # At s=log 2 and t=2 log 2, all initial samples and all fresh sets
    # have the same probability. Unused bits in fresh sets do not matter.
    n = 4
    U = range(1 << n)
    orders = list(permutations(bits(n)))
    count = 0
    for edges in antichains(n):
        rank = max((e.bit_count() for e in edges), default=1)
        ok = [not any(covers(x, e) for e in edges) for x in U]
        B = {x: sum(v for v in bits(n) if not ok[x | v]) for x in U if ok[x]}
        expected = [0]*len(orders)
        for x, danger in B.items():
            total = 0
            for j, order in enumerate(orders):
                y = forced = 0
                for bit in order:
                    forced += not ok[y | bit]
                    y |= x & bit
                total += forced
                expected[j] += 2**forced
            assert rank*total >= len(orders)*danger.bit_count()
        assert all(y == len(U) for y in expected)
        # Directly compare F(t), the probability of avoiding all old dangers
        # and F(s). Also check both weighted errors in the backward proof.
        later = frozen = loss = inc = 0
        for x, danger in B.items():
            for y in U:
                z = x | y
                survives = not (y & danger)
                frozen += survives
                later += ok[z]
                if ok[z]:
                    assert survives and covers(B[z], danger)
                    inc += 2**B[z].bit_count() - 2**danger.bit_count()
                elif survives:
                    loss += 2**danger.bit_count()
        start = len(U)*len(B)
        assert 0 <= 2*(frozen-later) <= (rank-1)*(start-later)
        weighted = sum(3**z.bit_count() * 2**b.bit_count() for z, b in B.items())
        assert weighted - start == inc - loss
        assert min(inc, loss) >= 0
        count += 1
    return count


def verify_shared():
    checks = 0
    for D in product(range(8), repeat=3):
        # Three possible killer vertices. Each has rung with probability 1/2.
        q = [F(1, 2**d.bit_count()) for d in D]
        moment = sum(F(1, 2**sum(not (u & d) for d in D)) for u in range(8))/8
        gap = moment - prod(1-x/2 for x in q)
        assert (gap == 0) == all(not (d & e) for d, e in combinations(D, 2))
        for i, j in combinations(range(3), 2):
            cov = F(1, 2**(D[i] | D[j]).bit_count()) - q[i]*q[j]
            assert gap >= cov/8 >= 0
        checks += 1
    return checks


def verify_order():
    # All labelled triple systems on five vertices. Compare true paths vs
    # frozen sets with actual permutation positions, before the clock step.
    n, k, h = 5, 3, 2
    edges = list(map(sum, combinations(bits(n), 3)))
    orders = list(permutations(bits(n)))
    for mask in range(1 << len(edges)):
        E = [e for j, e in enumerate(edges) if mask >> j & 1]
        iso = []
        for x in range(1 << n):
            y = x
            for e in E:
                if covers(x, e):
                    y &= ~e
            iso.append(y)
        bad = lost = born = initial = 0
        for order in orders:
            x = sum(order[:k])
            old = iso[x]
            initial += old.bit_count()
            missed = 0
            y = x
            predicted = iso[x]
            for v in order[k:k+h]:
                y |= v
                born += bool(iso[y] & v)
                predicted &= iso[x | v]
                missed |= predicted & ~iso[y]
            bad += missed.bit_count()
            lost += (old & ~iso[y]).bit_count()
        assert k*born <= h*initial
        assert (k+h-2)*bad <= (h-1)*lost
    return 1 << comb(n, 3)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print("link antichains:", verify_links())
    print("shared-clock configurations:", verify_shared())
    print("triple systems:", verify_order())
