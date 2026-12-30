"""Exact finite checks for Joint Boolean outputs. Standard Python 3.10+."""
from math import comb, lcm
from fractions import Fraction as F
from itertools import product, permutations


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
            for j in range(1, n):
                if 2*m <= n and 3*j <= 2*m:
                    assert m*u[j] <= 9*j*w[j]
                if 2*m <= n and 3*j >= 4*m:
                    assert u[j] <= 16*w[j+1]
            for j in range(n+1):
                # Check every coefficient, hence the identity for any event.
                assert 2*u[j]-u[j-1]-u[(j+1) % (n+1)] == (j == m)*total-w[j]
            cases += 1
    print("Binomial kernels (including noncentral means):", cases)



def reports(n=3, bits=2):
    # Check (2.3) for all tests F by summing the positive atom excesses.
    x = range(2**n)
    v = [1 << i for i in range(n)]
    inside = [[i for i in v if i & s] for s in x]
    outside = [[i for i in v if not i & s] for s in x]
    card = [s.bit_count() for s in x]
    layer = [[s for s in x if card[s] == j] for j in range(n+1)]
    unit = lcm(*range(1, n+1))
    bunit = lcm(*(len(u) for u in layer))
    values = range(2**bits)
    label = [[(j >> i) & 1 for j in values] for i in range(bits)]
    # Integer numerator of n^n times the product probability.
    mass = [(n-1)**(n-card[s]) for s in x]  # p=1/n
    for y in product(values, repeat=2**n):
        d = [sum(y[s] != y[s-i] for i in inside[s])*unit//max(1, card[s]) for s in x]
        a = [sum(y[s] != y[s+i] for i in outside[s])*unit//max(1, n-card[s]) for s in x]
        b = [[0 for _ in values] for _ in layer]
        cost = 0
        gd = [0]*(n+1)
        ga = [0]*(n+1)
        for s in x:
            j = card[s]
            scale = bunit//len(layer[j])
            b[j][y[s]] += scale*(unit-a[s])*(unit-d[s])
            if not j:
                continue
            for i in inside[s]:
                gd[j] += scale*(unit//j)*abs(d[s]-d[s-i])
                ga[j] += scale*(unit//j)*abs(a[s]-a[s-i])
                cost += mass[s]*(y[s] != y[s-i])
                for h in inside[s-i]:
                    cost += mass[s]*any(f[y[s]]-f[y[s-i]] != f[y[s-h]]-f[y[s-i-h]]
                                         for f in label)
        for j in range(1, n):
            loss = [0 for _ in values]
            for s in layer[j]:
                loss[y[s]] += (a[s]-d[s])**2*(bunit//len(layer[j]))
            err = sum(max(0, 2*b[j][z]-b[j-1][z]-b[j+1][z]+loss[z]) for z in values)
            assert err <= gd[j]+ga[j+1]
        energy = 0
        for f in label:
            for s in x:
                sensitivity = sum((n-1 if s & i else 1)*(f[y[s]] != f[y[s ^ i]]) for i in v)
                energy += mass[s]*sensitivity**2
        assert cost*n*n <= 4*energy
    print(f"All {len(values)**len(x)} maps from {n} inputs to {bits} bits, all events, and mixed differences.")


def code():
    # All satisfying families on three variables (clauses of width <=3).
    # q is the product probability numerator at p=1/3 with denominator 27.
    # For each satisfying word, average over random permutations the weight
    # of forced bits. Check normalization using exact rational weights.
    words = range(8)
    for mask in range(1, 256):
        sat = {x for x in words if mask >> x & 1}
        forced = [0]*8
        for order in permutations([1, 2, 4]):
            total = F()
            for x in sat:
                live = sat
                prob = F(1)
                for i in order:
                    new = {y for y in live if (x ^ y) & i == 0}
                    if live == new:
                        forced[x] += (2 if x & i else 1)
                    else:
                        prob *= F(1 if x & i else 2, 3)
                    live = new
                total += prob
            assert total == 1
        for x in sat:
            sens = sum((2 if x & i else 1) for i in [1, 2, 4] if (x ^ i) not in sat)
            assert 3*forced[x] >= 6*sens
    print("Forced coordinates: 255 nonempty families in all six orders.")


def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                c[i+j] += u*v
    return c


def power(a, k):
    if not k:
        return [1]
    b = power(a, k//2)
    c = mul(b, b)
    return mul(c, a) if k % 2 else c


def complement(a):
    return [comb(len(a)-1, j)-v for j, v in enumerate(a)]


def signed_test(desc, success, copies):
    # Differentiate exact bias polynomials and condition by counting words.
    failure = complement(success)
    u = copies*(len(success)-1)
    g = []
    for j in range(copies+1):
        vec = mul(power(success, j), power(failure, copies-j))
        g.append([comb(copies, j)*v for v in vec])
    assert [sum(col) for col in zip(*g)] == [comb(u, j) for j in range(u+1)]
    fair = [F(sum(a), 2**u) for a in g]
    curv = [F(sum(4*((2*j-u)**2-u)*v for j, v in enumerate(a)), 2**u) for a in g]
    assert sum(curv) == 0
    for n in [2*u, 16*u, 128*u]:
        # Probability of one specified input word under fixed-size sampling.
        w = [F(1)]
        for i in range(u):
            w[0] *= F(n//2-i, n-i)
        for j in range(u):
            w.append(w[-1]*F(n//2-j, n//2-u+j+1))
        fixed = [sum(x*v for x, v in zip(w, a)) for a in g]
        assert sum(fixed) == 1
        tv = sum(abs(x-y) for x, y in zip(fixed, fair))/2
        err = sum(abs(x-y+c/(8*n)) for x, y, c in zip(fixed, fair, curv))/2
        print(f"{desc:14s} {n:6d}  {float(tv):.8e}  {float(err/tv):.6f}")
    assert err < tv/25


if __name__ == "__main__":
    kernels()
    reports()
    code()
    print("Test                N  TV              relative residual")
    signed_test("cliques", [0, 6, 0, 0, 0, 0, 0], 6)
    signed_test("rank four", mul([0, 1], power([1, 3, 3, 0], 8)), 1)
    for d in [2, 3, 4]:
        a = [0, 0, 1]
        for _ in range(d-2):
            a = power(complement(a), 3)
        signed_test(f"depth {d}", power(complement(a), 2), 3)
