"""Exact density checks for Section 23. Standard library only.

python -B check_density.py
python -B check_density.py system.json

JSON example: {"n": 6, "r": 3, "blocks": [[0,1,2,3],[3,4,5]]}
Use zero-based vertex numbers. B and D (optional) are upper bounds.
See Zhou, Hu and Sheng, arXiv:2207.08340, for convex block rewards.
The finite tests do not check any asymptotic assertion.
"""
from collections import deque
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial
from pathlib import Path
import json
import sys


def cut(n, terms, price):
    """Return the source-side ground set. Capacities are exact integers."""
    # For each c*(k-j)_+, add source->aux of capacity c*(|F|-j)
    # and aux->vertex of capacity c for every vertex in the block.
    # The better choice of side for aux saves c*(k-j)_+.
    source, sink = n, n+1
    g = [{} for _ in range(n+2+len(terms))]

    def arc(u, v, c):
        g[u][v] = c
        g[v][u] = 0

    for v in range(n):
        arc(v, sink, price.numerator)
    for node, (block, j, c) in enumerate(terms, n+2):
        cap = c*price.denominator
        arc(source, node, cap*(len(block)-j))
        for v in block:
            arc(node, v, cap)

    while True:
        parent = {source: None}
        q = deque([source])
        while q and sink not in parent:
            u = q.popleft()
            for v, c in g[u].items():
                if c > 0 and v not in parent:
                    parent[v] = u
                    q.append(v)
        if sink not in parent:
            return frozenset(x for x in parent if x < n)
        path = []
        v = sink
        while v != source:
            u = parent[v]
            path.append((u, v))
            v = u
        delta = min(g[u][v] for u, v in path)
        for u, v in path:
            g[u][v] -= delta
            g[v][u] += delta


def density(n, blocks, reward):
    """Maximize sum_F reward(|F intersect W|)/|W| for convex rewards."""
    assert n > 0 and reward(0) == 0
    terms = []
    for block in blocks:
        last = 0
        for j in range(len(block)):
            inc = reward(j+1)-reward(j)
            assert inc >= last
            if inc > last:
                terms.append((block, j, inc-last))
            last = inc
    best = frozenset(range(n))
    price = F(0)
    while True:
        chosen = cut(n, terms, price)
        if not chosen:
            return price, best
        value = F(sum(reward(len(b & chosen)) for b in blocks), len(chosen))
        if value <= price:
            return price, best
        best, price = chosen, value


def solve(data):
    n, r = data['n'], data['r']
    if type(n) is not int or n <= 0 or type(r) is not int or r < 3:
        raise ValueError('Require n>0, r>=3 integers')
    blocks, pairs, degrees = [], set(), [0]*n
    for raw in data['blocks']:
        block = frozenset(raw)
        if len(block) != len(raw) or any(type(i) is not int or i < 0 or i >= n for i in block):
            raise ValueError('Missing, repeated or out-of-range vertex')
        for pair in combinations(sorted(block), 2):
            if pair in pairs:
                raise ValueError('A vertex pair occurs twice')
            pairs.add(pair)
        for x in block:
            degrees[x] += 1
        blocks.append(block)
    size = max([1]+list(map(len, blocks)))
    degree = max([1]+degrees)
    B, D = data.get('B', size), data.get('D', degree)
    if type(B) is not int or type(D) is not int or B < size or D < degree:
        raise ValueError('Invalid B or D')
    edge, w = density(n, blocks, lambda j: comb(j, r))
    power, v = density(n, blocks, lambda j: j**r)
    den = D*B**(r-1)
    return dict(B=B, D=D, edge_density=str(edge), rho=str(factorial(r)*edge/den),
                witness=sorted(w), power_density=str(power/den), power_witness=sorted(v))


def plane(t):
    # GF(4) = GF(2)[x]/(x^2+x+1). Addition is xor.
    def mul(x, y):
        z = (x if y & 1 else 0) ^ (2*x if y & 2 else 0)
        return z ^ 7 if z & 4 else z
    return [frozenset(4*x+(mul(m, x)^b) for x in range(4 if m < t else 2))
            for m in range(4) for b in range(4)]


def test():
    systems = comparisons = tight = witnesses = 0
    base = [frozenset(b) for b in [(0,1,2,3),(0,4,5),(1,4,6),(2,5,6)]]
    for n, blocks in ([(7, [b for i,b in enumerate(base) if j >> i & 1])
                       for j in range(16)]+[(16,plane(t)) for t in range(1,5)]):
        for r in [3,4]:
            data = solve(dict(n=n, blocks=blocks, r=r))
            B, D = data['B'], data['D']
            den = D*B**(r-1)
            limits = [F(data['edge_density']), F(data['power_density'])*den]
            masks = [sum(1 << i for i in block) for block in blocks]
            exact = [False, False]
            for w in range(1,1 << n):
                sizes = [(w & m).bit_count() for m in masks]
                vals = [sum(comb(k,r) for k in sizes),sum(k**r for k in sizes)]
                for i, val in enumerate(vals):
                    delta = limits[i].numerator*w.bit_count()-val*limits[i].denominator
                    assert delta >= 0
                    exact[i] |= delta == 0
                    tight += delta == 0
                    comparisons += 1
            assert all(exact)
            for i, key in enumerate(['witness','power_witness']):
                w = frozenset(data[key])
                assert w and sum((len(b&w)**r if i else comb(len(b&w),r))
                                for b in blocks) == limits[i]*len(w)
                witnesses += 1
            if n == 16:
                a = F(sum(len(b)==4 for b in blocks),16)
                assert F(data['power_density']) == max(F(2,2**r), a+(1-a)/2**r)
            systems += 1
    print('systems, subset inequalities, equalities, returned witnesses:',
          systems, comparisons, tight, witnesses)

    dual = cell = beyond = 0
    for r in [3,4]:
        n, B, D, h = 7,4,3,r-1
        R = F(solve(dict(n=n, blocks=base, r=r))['power_density'])
        for z in product([F(i,4) for i in range(5)], repeat=4):
            L = [F(r,D)*sum(t**h for b,t in zip(base,z) if x in b) for x in range(n)]
            slack = [max(t-R,0) for t in L]
            energy = F(B,D)*sum(t**r for t in z)
            assert sum(slack) <= h*energy
            dual += 1
            # Test row densities which need not be at most one.
            for i in range(n):
                w = [F(1)]*n
                other = (i+1)%n
                if slack[i] <= slack[other]:
                    w[i], w[other] = F(3,2), F(1,2)
                assert sum(s*a for s,a in zip(slack,w)) <= sum(slack)
                for v in [w, [a if t>R else 0 for a,t in zip(w,L)]]:
                    if all(B*t <= sum(v[x] for x in b) for t,b in zip(z,base)):
                        assert energy <= sum(a*t for a,t in zip(v,L))-h*energy
                        assert sum(a*t for a,t in zip(v,L))-h*energy <= R*sum(v)
                        cell += 1
                        beyond += max(v)>1
    print('dual, admissible cell cases, cases above one:',dual,cell,beyond)
    count = 0
    for r in range(3,10):
        for a,x,y in product([F(i,10) for i in range(11)], repeat=3):
            assert a*((x+y)/2)**r+(1-a)*x/2**r <= max(F(2,2**r),a+(1-a)/2**r)*(x+y)/2
            count += 1
    print('slope inequalities:', count)
    # Translation in the second coordinate preserves every system.
    # Maximizers of reward-price*size are closed under union by
    # supermodularity. Some densest set is thus a union of column orbits.
    # Use all column subsets. Common q factors cancel before comparison.
    total = half = whole = ties = switches = 0
    for q in [4,8,16]:
        counts = [((w & ((1 << (q//2))-1)).bit_count(),w.bit_count())
                  for w in range(1,1 << q)]
        for r in [3,4]:
            for t in range(1,q+1):
                cases = []
                for reward in [lambda k: k**r, lambda k: comb(k,r)]:
                    f = [reward(j) for j in range(q+1)]
                    left = 2*q*f[q//2]
                    right = t*f[q]+(q-t)*f[q//2]
                    best = max(left,right)
                    cases.append((left>right)-(left<right))
                    half += left>right
                    whole += left<right
                    ties += left==right
                    attained = False
                    for x,k in counts:
                        diff = k*best-q*(t*f[k]+(q-t)*f[x])
                        assert diff >= 0
                        attained |= diff == 0
                    total += len(counts)
                    assert attained
                switches += cases[0]*cases[1] < 0
    assert half and whole and switches
    print('column unions, half, whole, tied, different winners:',
          total,half,whole,ties,switches)


if __name__ == '__main__':
    if len(sys.argv)==1:
        test()
    else:
        print(json.dumps(solve(json.loads(Path(sys.argv[1]).read_text(encoding='utf-8-sig'))),indent=2))
