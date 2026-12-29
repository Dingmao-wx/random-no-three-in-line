"""Finite tests for Sections 9-11. All complex arithmetic uses integer pairs."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial


def subsets(s):
    x = s
    while True:
        yield x
        if not x:
            break
        x = (x-1) & s


def bits(s):
    while s:
        x = s & -s
        yield x
        s ^= x


def trade():
    checked = 0
    # All two-sided multisets including repetitions. Empty intersections
    # and cancellations are allowed on both sides of the signed table.
    for q, labels in ((1, 5), (2, 4), (3, 3)):
        sides = list(combinations_with_replacement(range(1 << labels), 1 << (q-1)))
        joint = [tuple(sum((x & b) == b for x in side)
                       for b in range(1 << labels)) for side in sides]
        for i, j in combinations(range(len(sides)), 2):
            b = min((b for b, (a, c) in enumerate(zip(joint[i], joint[j])) if a != c),
                    key=int.bit_count)
            t = joint[i][b] - joint[j][b]
            assert 1 <= b.bit_count() <= q
            assert abs(t) * (1 << b.bit_count()) <= 1 << q
            for c in subsets(b):
                d = sum((x & b) == c for x in sides[i]) - sum((x & b) == c for x in sides[j])
                assert d == t * (-1)**((b ^ c).bit_count())
            checked += 1
    print("Distinct pairs of equal-size output multisets", checked)


V = (1 << 9)-1
sites = {1 << i: divmod(i, 3) for i in range(9)}


def collinear(a, b, c):
    x, y = sites[a]
    u, v = sites[b]
    r, t = sites[c]
    return (x-u)*(y-t) == (x-r)*(y-v)


edges = [a | b | c for a, b, c in combinations(sites, 3) if collinear(a, b, c)]


def isolate(s):
    out = s
    for e in edges:
        if s & e == e:
            out &= ~e
    return out


obs = [isolate(s) for s in range(V+1)]


def path(f, b, answer):
    seen = []
    deleted = 0

    def query(x):
        nonlocal deleted
        assert x not in seen
        seen.append(x)
        if answer(len(seen), x):
            deleted |= x
            return True
        return False

    assert f & b == b
    if any(query(x) for x in bits(b)):
        return False, seen
    for root in bits(b):
        for e in edges:
            w = e ^ root
            if not e & root or w & f != w or w & deleted:
                continue
            if not any(query(x) for x in bits(w) if x not in seen):
                return False, seen
    return True, seen


def cubes():
    checked = nonzero = replay = 0
    for f in subsets(V):
        for Q in subsets(f):
            q = Q.bit_count()
            if not 1 <= q <= 4:
                continue
            checked += 1
            signed = Counter()
            joint = Counter()
            for d in subsets(Q):
                outcome = obs[f ^ d]
                sign = (-1)**d.bit_count()
                signed[outcome] += sign
                for b in subsets(outcome):
                    joint[b] += sign
            if not any(signed.values()):
                assert not any(joint.values())
                continue
            nonzero += 1
            b = min((b for b, c in joint.items() if c), key=int.bit_count)
            assert 1 <= b.bit_count() <= q
            enc = None
            for d in subsets(Q):
                ok, seen = path(f, b, lambda t, x: d & x)
                assert ok == (obs[f ^ d] & b == b)
                assert len(seen) <= q + 2*(q+1)
                if sum(seen) & Q == Q:
                    enc = {i: bool(x & d) for i, x in enumerate(seen, 1) if x & Q}
                    break
            assert enc is not None and len(enc) == q
            _, trace = path(f, b, lambda t, x: enc.get(t, False))
            assert sum(trace[i-1] for i in enc) == Q
            replay += 1
    print("Grid cubes, nonzero laws, recovered deletion sets", checked, nonzero, replay)


def sharp():
    for q in range(1, 33):
        k = 10*q
        N = 2*k
        vs = [j*factorial(N-j)//factorial(N-j-q+1) for j in range(k, k+q+1)]
        assert sum((-1)**(q-i)*comb(q, i)*v for i, v in enumerate(vs)) == (-1)**(q-1)*factorial(q)
    print("Sharp factorial examples", 32)


def mul(x, y):
    return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def prod(seq):
    v = (1, 0)
    for x in seq:
        v = mul(v, x)
    return v


def add(seq):
    terms = list(seq)
    return tuple(sum(a[i] for a in terms) for i in range(2))


def fields():
    # p and all site weights have denominator 5. Compare direct summation
    # and expansion around all weights one, at common denominator 5^18.
    for a, t in product((1, 2, 3), range(-2, 3)):
        w = {x: (i % 5-2, (i+t) % 7-3) for i, x in enumerate(sites)}
        v = {x: (r-5, s) for x, (r, s) in w.items()}
        prob = [prod((a, t) if x & s else (5-a, -t) for x in sites) for s in range(V+1)]
        direct = add(mul(prob[s], prod(w[x] if x & obs[s] else (5, 0) for x in sites))
                     for s in range(V+1))
        joint = {b: add(prob[s] for s in range(V+1) if obs[s] & b == b) for b in subsets(V)}
        expanded = add(mul(joint[b], prod(v[x] if x & b else (5, 0) for x in sites))
                       for b in subsets(V))
        assert joint[0] == (5**9, 0)
        assert direct == expanded
    print("Complex site-weight identities", 15)


if __name__ == "__main__":
    trade()
    cubes()
    sharp()
    fields()
