"""Finite checks of the prediction paper. Python 3.10+, standard library."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod, log, log1p, atanh
from collections import defaultdict
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def law(p):
    return {x: prod(t if x >> j & 1 else 1-t for j,t in enumerate(p))
            for x in range(1 << len(p))}


def normalize(d):
    total = sum(d.values())
    return {x:w/total for x,w in d.items() if w}


def avoid(h, x):
    return all(x & e != e for e in h)


def witness():
    p = [F(1,3),F(1,2),F(4,5),F(1,6)]
    P = law(p)
    edges = (3,5,6,9,10,12,7,14)
    queries = [(q,law(q)) for q in product([F(0),F(1,4),F(1)], repeat=4)]
    checks = 0
    for mask in range(1,1 << len(edges)):
        h = [e for j,e in enumerate(edges) if mask >> j & 1]
        l = [F(0)]*4
        a = F(0)
        for x,w in P.items():
            present = [e for e in h if x & e == e]
            if not present:
                a += w
                continue
            for i in range(4):
                l[i] += w*sum(e >> i & 1 for e in present)/len(present)
        for q,Q in queries:
            gain = sum(w for x,w in Q.items() if avoid(h,x))-a
            bound = sum(t*max(0,1-b/c) for t,b,c in zip(l,q,p))
            assert gain <= bound
            checks += 1
    print("Witness comparisons",checks)


def matching(m=4, k=2):
    p = F(k,2*m)
    pairs = [3 << (2*i) for i in range(m)]
    for t in (F(0), F(1,3), F(3,4), F(1)):
        success, fixed = set(), set()
        avg, sl = defaultdict(F), defaultdict(F)
        for signs in product((1,-1),repeat=m):
            P = law([p*(1+a*t) for sign in signs for a in (sign,-sign)])
            good = {x:w for x,w in P.items() if avoid(pairs,x)}
            sliced = {x:w for x,w in good.items() if x.bit_count() == k}
            success.add(sum(good.values()))
            fixed.add(sum(sliced.values())/sum(w for x,w in P.items() if x.bit_count()==k))
            for x,w in normalize(good).items():
                avg[x] += w/2**m
            for x,w in normalize(sliced).items():
                sl[x] += w/2**m
        assert success == {(1-p*p*(1-t*t))**m} and len(fixed)==1
        allowed = [x for x in range(1 << (2*m)) if avoid(pairs,x)]
        assert set(sl) == {x for x in allowed if x.bit_count()==k}
        assert sum(sl.values())==1 and len(set(sl.values()))==1
        u = (2*p-2*p*p*(1-t*t))/(1-p*p*(1-t*t))
        assert set(avg)==set(allowed)
        for x in allowed:
            j = x.bit_count()
            assert avg[x] == (u/2)**j * (1-u)**(m-j)
        print("Bias",t,"product and slice success",success.pop(),fixed.pop())


def cores():
    cells = list(product(range(3),repeat=2))
    def triple(i,j,k):
        (a,b),(c,d),(e,f) = cells[i],cells[j],cells[k]
        return (c-a)*(f-b)==(d-b)*(e-a)
    h = [sum(1 << i for i in T) for T in combinations(range(9),3) if triple(*T)]
    assert len(h)==8
    def core(x):
        c = 0
        for e in h:
            if x&e == e:
                c |= e
        return c
    def available(x):
        return sum(1 << i for i in range(9) if not (x >> i & 1)
                   and not (core(x | (1 << i)) >> i & 1))
    P = law([F(2,7)]*9)
    joint = defaultdict(dict)
    restored = 0
    for x,w in P.items():
        c = core(x)
        joint[c][x^c] = w
        restored += bool(available(c) & ~available(x) & ~x)
    assert restored
    slices = 0
    for c, obs in joint.items():
        V = available(c)
        residual = {e & ~c for e in h if e & ~c and (e & ~c) & ~V == 0}
        assert all(e.bit_count() >= 2 for e in residual)
        proposal = law([F(2,7) if V >> i & 1 else F(0) for i in range(9)])
        base = {x:w for x,w in proposal.items() if w and avoid(residual,x)}
        assert normalize(obs) == normalize(base)
        for k in {x.bit_count() for x in obs}:
            allowed = {x for x in base if x.bit_count()==k}
            assert allowed == {x for x in obs if x.bit_count()==k}
            assert len({obs[x] for x in allowed})==1
            slices += 1
    print("3 by 3 cores",len(joint),"core-size combinations",slices,
          "samples restoring a vacant site",restored)


def tangent():
    # Numerical diagnostics only. The proof uses exact convexity.
    def J(t):
        return ((1+t)*log1p(t)+((1-t)*log1p(-t) if t<1 else 0))/2
    worst, checks = 0.,0
    for t0 in (0.01,0.2,0.5,0.8,0.999):
        g = 2*t0/atanh(t0)
        d = 2*(1-t0*t0)+g*(1+J(t0))
        for s,t in product([0]+[2**(i/8) for i in range(-80,49)],
                           [i/100 for i in range(101)]+[t0]):
            x = s*s*(1-t*t)+g*((s*log(s) if s else 0)+s*J(t))
            y = 1-t0*t0+g*J(t0)+d*(s-1)
            worst = min(worst,x-y)
            checks += 1
    assert worst >= -1e-12
    print("Numerical tangent tests",checks,"within tolerance",1e-12)


if __name__ == "__main__":
    witness()
    matching()
    cores()
    tangent()
