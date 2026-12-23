"""Finite checks for Section 6. Uses exact arithmetic, Python >= 3.10."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, permutations, combinations
from math import factorial


def check(ok, *args):
    if not ok:
        raise AssertionError(args)


def forbidden_sets():
    # Every nonempty antichain of nonempty forbidden subsets of [4].
    families = [()]
    for x in range(1, 16):
        families += [a+(x,) for a in families
                     if not any(y & x == y for y in a)]
    trials = equal = 0
    for family in families[1:]:
        q = max(x.bit_count() for x in family)
        safe = {s for s in range(16) if not any(x & s == x for x in family)}
        for A, B in [(1,2), (1,3), (2,3), (3,4)]:
            total = forced = score = 0
            for s in safe:
                k = s.bit_count()
                weight = A**k*(B-A)**(4-k)
                total += weight
                forced += weight*sum((s | (1 << v)) not in safe for v in range(4))
                score += weight*(4*A-B*k)
            check(score == A*forced, 'differentiation', family)
            # log(B/(B-A)) * forced <= q*total*log(B**4/total)
            left = Q(B,B-A)**forced
            right = Q(B**4,total)**(q*total)
            check(left <= right, 'entropy', family)
            equal += left == right
            trials += 1
    check(len(families) == 167, 'antichains')
    print('Nonempty antichains, derivative/width tests, equalities:',
          len(families)-1, trials, equal)


def palm_bits(order, forbidden, t):
    # Compute every conditional success probability directly by enumeration.
    space = list(product((0,1), repeat=len(order)))
    weight = {}
    for x in space:
        present = {v for v,b in zip(order,x) if b}
        if not any(f <= present for f in forbidden):
            weight[x] = t**sum(x)*(1-t)**(len(x)-sum(x))
    pi = {}
    for x in weight:
        for j in range(len(order)):
            z = x[:j]
            if z in pi:
                continue
            rows = [y for y in weight if y[:j] == z]
            pi[z] = sum(weight[y]*y[j] for y in rows)/sum(weight[y] for y in rows)
            check(0 <= pi[z] <= t, 'thinning')
            previous = {v for v,b in zip(order,z) if b}
            cost = sum(t**len(f & set(order[j+1:])) for f in forbidden
                       if order[j] in f and f & set(order[:j]) <= previous)
            check(1-pi[z]/t <= cost, 'sequential bound')
    law = Counter()
    kernel = {}
    for x in space:
        out = {(): Q(1)}
        for bit in x:
            new = {}
            for z,r in out.items():
                keep = pi[z]/t if bit else Q(0)
                for b,prob in [(1,keep), (0,1-keep)]:
                    if prob:
                        new[z+(b,)] = r*prob
            out = new
        kernel[x] = out
        for y,prob in out.items():
            check(all(i >= j for i,j in zip(x,y)), 'order')
            law[y] += prob*t**sum(x)*(1-t)**(len(x)-sum(x))
    check(law == {x:v/sum(weight.values()) for x,v in weight.items()}, 'Palm law')
    return kernel


def pair_coupling():
    # Prescribed edges E,F. The last label of F may exceed the one of E.
    # Conditional on F the remaining labels are uniform subject to avoidance.
    # Sum a conservative loss event: thinning any F label, or creating
    # competition at F even with the other outside labels left unchanged.
    trials = states = positive = small = 0
    for r in [3,4]:
        E, F = set(range(r)), set(range(r,2*r))
        U = E | F
        h, j = 2*r, 2*r+1
        outside = [h,j]
        for ctl in range(8):
            A = [set([h,j])]
            B = [set([h,j])]
            if ctl & 1:
                A += [{r+1,h}]
            if ctl & 2:
                A += [{2*r-1,j}]
            if ctl & 4:
                B += [{1,h}]
            # A,B are constraints after the central edge is made present.
            # These are the projected constraints, after padding by central-edge vertices.
            for order in (list(range(r,j+1)), list(reversed(range(r,j+1)))):
                for T,S in product((2,3), repeat=2):
                    t, s = Q(T,4), Q(S,4)
                    kernel = palm_bits(order, A, t)
                    cost = sum(t**len(f-U) for f in A if f & F)
                    cost += sum(s**len(f-U) for f in B if f & E)
                    risk = Q(0)
                    count = 0
                    for labels in product(range(1,5),repeat=r+2):
                        lab = dict(zip(sorted(E)+outside,labels))
                        lab.update({i:1 for i in F})
                        lab[2*r-1] = S
                        if any(all(lab[i] <= S for i in f) for f in B):
                            continue
                        count += 1
                        bits = tuple(int(lab[i] <= T) for i in order)
                        extra = any(f & E and all(lab[i] <= S for i in f-E)
                                    for f in B)
                        for y,prob in kernel[bits].items():
                            if extra or any(i in F and a!=b for i,a,b in zip(order,bits,y)):
                                risk += prob
                    check(risk/count <= cost, 'pair', r,ctl,T,S,risk,count,cost)
                    trials += 1
                    states += count
                    positive += risk > 0
                    small += risk > 0 and cost < 1
    print('Pair kernels, conditioned states, positive costs realized, nontrivial:',
          trials, states, positive, small)


def bins():
    # On seven sites compare all permutations with the rule requiring
    # no competing incident edge by the end of the final bin.
    tests = kept = rejected = 0
    V = tuple(range(7))
    examples = [[(0,1,2),(0,1,3),(0,4,5),(1,5,6)],
                [(0,1,4),(0,2,5),(0,3,6),(1,2,3),(4,5,6)]]
    for H in examples:
        for m,end in [(3,5),(4,6)]:
            ranks = {}
            for perm in permutations(V):
                early = frozenset(perm[:m])
                middle = frozenset(perm[m:end])
                for a in early:
                    incident = [e for e in H if a in e and set(e) <= early|middle]
                    if any(set(e) <= early for e in incident) or not incident:
                        continue
                    times = [max(perm.index(v) for v in e) for e in incident]
                    t = min(times)
                    if times.count(t) != 1:
                        continue
                    e = incident[times.index(t)]
                    y = perm[t]
                    if not (set(e)-{y}) <= early:
                        continue
                    tests += 1
                    if len(incident) != 1:
                        rejected += 1
                        continue
                    kept += 1
                    b, = set(e)-{a,y}
                    key = (early,middle,a,b,y)
                    ranks.setdefault(key,Counter())[perm.index(a),perm.index(b),t] += 1
            for counts in ranks.values():
                check(len(counts)==m*(m-1)*(end-m) and len(set(counts.values()))==1,
                      'within-bin rank symmetry')
    check(kept > 0 and rejected > 0, 'bins must exercise both decisions')
    print('Successful records in bin, robust, removed:',tests,kept,rejected)


def examples():
    # Exact enumeration of both components from Section 7.
    cases = 0
    for d in range(1,6):
        satellites = list(range(2,2*d+2))
        pairs = list(zip(satellites[::2],satellites[1::2]))
        edges = [(a,b,c) for a in [0,1] for b,c in pairs] + list(combinations(satellites,3))
        full = [sum(1<<x for x in e) for e in edges]
        count = Counter()
        for mask in range(1<<(2*d+2)):
            isolated = mask
            for e in full:
                if e & mask == e:
                    isolated &= ~e
            count[(isolated&3).bit_count()] += 1
        check(Q(count[1]+count[2],1<<(2*d+2)) == Q(3,4)**(d+1), 'shared pairs')
        check(Q(count[1]+2*count[2],1<<(2*d+2)) == Q(3,4)**d, 'two centres')
        cases += 1
    for k in range(1,8):
        p = Q(4,5)
        expectation = factorial2 = Q(0)
        for mask in range(1<<(k+2)):
            prob = p**mask.bit_count()*(1-p)**(k+2-mask.bit_count())
            isolated = mask
            for i in range(2,k+2):
                e = 3 | (1 << i)
                if e & mask == e:
                    isolated &= ~e
            leaves = (isolated>>2).bit_count()
            expectation += prob*isolated.bit_count()
            factorial2 += prob*leaves*(leaves-1)
        check(expectation == k*p*(1-p*p)+2*p*(1-p+p*(1-p)**k),'star mean')
        check(factorial2 == k*(k-1)*p*p*(1-p*p),'star second moment')
        cases += 1
    print('Example component sizes:',cases)


def void():
    # Palm law from finite processes on three sites. Couple independently.
    # Test the integrated generating-function identity by coefficient
    # comparison and its lower bound with a rational enclosure of exp(-b).
    cases = 0
    for variant in range(1,61):
        law = {s: Q((s*s+variant*s+variant**2) % 11 + 1) for s in range(8)}
        z = sum(law.values())
        law = {s:v/z for s,v in law.items()}
        b = sum(x.bit_count()*v for x,v in law.items())
        reduced = Counter()
        for x,v in law.items():
            for j in range(3):
                if (1 << j) & x:
                    reduced[x ^ (1 << j)] += v/b
        check(sum(reduced.values()) == 1, 'Palm mass')
        for k in range(3):
            lhs = b*sum(v for x,v in reduced.items() if x.bit_count()==k)
            rhs = (k+1)*sum(v for x,v in law.items() if x.bit_count()==k+1)
            check(lhs == rhs, 'derivative coefficient')
        eta = sum(u*v for x,u in law.items() for y,v in reduced.items() if x & y != x)
        up = sum((-b)**i/factorial(i) for i in range(31))
        low = up - b**31/factorial(31)
        for l in range(4):
            gain = sum(u*v for x,u in law.items() for y,v in reduced.items()
                       if x & y == x and x != y and x.bit_count() <= l)
            check(law[0]-up+b*eta >= b*low*gain/((l+1)*(l+2)), 'integral bound')
            cases += 1
    print('Void bounds:',cases)


if __name__ == '__main__':
    forbidden_sets()
    pair_coupling()
    void()
    bins()
    examples()
