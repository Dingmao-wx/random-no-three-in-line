"""Exact checks for finite identities in blocks.tex. Python 3.10+, standard library."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, perm


def check_tail():
    """All nonempty downsets on four vertices and ten pairs of rates."""
    masks = range(16)
    size = [x.bit_count() for x in masks]
    down = [sum(1 << y for y in masks if x & y == y) for x in masks]
    weights = {p: [p**k * (6-p)**(4-k) for k in size] for p in range(1, 6)}
    families = comparisons = 0
    for family in range(1, 1 << 16, 2):
        legal = [x for x in masks if family & (1 << x)]
        if any(down[x] & ~family for x in legal):
            continue
        families += 1
        rank = [max(size[y] for y in legal if x & y == y) for x in masks]
        cdf = {(p, b): sum(w for k, w in zip(rank, weights[p]) if k <= b)
               for p in weights for b in range(5)}
        for lo, hi in combinations(weights, 2):
            for s, t in combinations(range(5), 2):
                product = (6**4 - cdf[lo, t-1]) * cdf[hi, s]
                assert product * (hi*(6-lo))**(t-s) <= 6**8 * (lo*(6-hi))**(t-s)
                comparisons += 1
    assert families == 167
    print("hereditary families, two-tail comparisons:", families, comparisons)


def check_matching():
    checks = 0
    for r in range(3, 13):
        for k in range(r, 101):
            num = sum((k-1-i)*2*perm(i, r-2) for i in range(k-1))
            assert F(num, perm(k, r)) == F(2, r*(r-1))
            checks += 1
    print("weighted adjacency identities:", checks)


def check_switch(q):
    """The switched lines are x=0 and the exchanged points are origins."""
    n = q*q
    points = range(2*n)
    lines = []
    for offset in (0, n):
        lines.extend({offset+x*q+y for y in range(q)} for x in range(q))
        lines.extend({offset+x*q+(a*x+b) % q for x in range(q)}
                     for a in range(q) for b in range(q))
    old = [line.copy() for line in lines]
    lines[0] ^= {0, n}
    lines[q+q*q] ^= {0, n}
    assert all(len(line) == q for line in lines)
    assert all(sum(x in line for line in lines) == q+1 for x in points)
    pairs = [tuple(sorted(pair)) for line in lines for pair in combinations(line, 2)]
    assert len(set(pairs)) == len(lines)*comb(q, 2)
    reached = {0}
    while True:
        ext = reached.union(*(line for line in lines if reached & line))
        if ext == reached:
            break
        reached = ext
    assert len(reached) == len(points)
    assert all(line-{0,n} == original-{0,n} for line, original in zip(lines, old))
    print("switched plane order, points, pairs:", q, len(reached), len(pairs))


def check_inverse():
    """Solve log(f)=R(z/f) coefficient by coefficient without logarithms.

    All operations use finite series modulo z^6.
    """
    order = 5
    one = [F(1)] + [F(0)] * order
    def mul(x, y):
        return [sum(x[i]*y[t-i] for i in range(t+1)) for t in range(order+1)]
    def residual(f):
        # u=f-1, v=z/f. The constant terms of u,v vanish.
        u = [F(0)] + f[1:]
        v = [F(0), F(1)]
        for t in range(2, order+1):
            v.append(-sum(f[i]*v[t-i] for i in range(1, t)))
        a = b = one
        diff = [F(0)] * (order+1)
        for m in range(1, order+1):
            a, b = mul(a, u), mul(b, v)
            for i in range(order+1):
                diff[i] += (-1)**(m+1)*a[i]/m - b[i]/(m*(m+1))
        return diff
    f = one.copy()
    for i in range(1, order+1):
        f[i] = -residual(f)[i]
    assert not any(residual(f))
    assert f[1:] == [F(1, 2), F(1, 24), 0, F(1, 1920), 0]
    print("inverse series, constant through degree 5:", *f)


def check_count_transfer():
    """Compare all nested-size layers of each downset on four vertices."""
    size = [x.bit_count() for x in range(16)]
    subsets = [[y for y in range(16) if y & x == y] for x in range(16)]
    trials = 0
    for code in range(1, 1 << 16, 2):
        rows = [x for x in range(16) if (code >> x) & 1]
        if any(y not in rows for x in rows for y in subsets[x]):
            continue
        counts = [[sum(size[y] == j and y in rows for y in subsets[x])
                   for j in range(5)] for x in range(16)]
        for u in range(16):
            for v in range(16):
                for j, k in combinations(range(1, size[u]+1), 2):
                    if size[u & ~v] <= k-j:
                        assert counts[u][k] <= counts[v][j]*comb(size[u]-j, k-j)
                        trials += 1
    print("multiplicity transfer inequalities:", trials)


def check_reverse():
    """Conditional changes are computed by enumerating the surviving sets."""
    profiles = []
    for code in range(1, 64):
        pairs = list(combinations(range(4), 2))
        profiles.append((9, 8, 2, {e: 1 for i, e in enumerate(pairs) if code >> i & 1}))
    for n, a, j in [(11, 9, 2), (14, 13, 3), (15, 14, 2)]:
        edges = list(combinations(range(n), j))
        profiles.append((n, a, j, {e: 1+sum(e) % 5 for e in edges}))
        profiles.append((n, a, j, {e: 39 if 0 in e else 1 for e in edges}))
        profiles.append((n, a, j, {e: 1 for e in edges if 1 in e}))
        profiles.append((n, a, j, {edges[0]: 13, edges[-1]: 9}))
    tests = transitions = zero = clipped = 0
    for n, a, j, law in profiles:
        Q, v = F(j, a), F(j*j, a)
        def phi(x):
            return x*x if x <= 4*Q else 8*Q*x - 16*Q*Q
        for t in range(a+1, n+1):
            q = F(j, t)
            for sample in combinations(range(n), t):
                weights = {e: w for e, w in law.items() if set(e) <= set(sample)}
                mass = sum(weights.values())
                if not mass:
                    continue
                p = {i: F(sum(w for e, w in weights.items() if i in e), mass)
                     for i in sample}
                cov = {(i, l): F(sum(w for e, w in weights.items()
                                      if i in e and l in e), mass)-p[i]*p[l]
                       for i in sample for l in sample}
                light = {i for i in sample if p[i] <= 2*Q}
                excess = sum((x-q)**2 for x in p.values())
                square = sum(cov[i, l]**2 for i in light for l in light)
                before = sum(phi(x) for x in p.values())
                after = ratio = F(0)
                for i in sample:
                    survivors = {e: w for e, w in weights.items() if i not in e}
                    total = sum(survivors.values())
                    r = F(total, mass)/(1-q)
                    assert r == (1-p[i])/(1-q)
                    ratio += r
                    if not total:
                        zero += 1
                        continue
                    new = [F(sum(w for e, w in survivors.items() if l in e), total)
                           for l in sample]
                    assert new == [p[l]-cov[i, l]/(1-p[i]) for l in sample]
                    clipped += sum(x > 4*Q for x in new)
                    after += r*sum(phi(x) for x in new)
                    transitions += 1
                assert ratio == t and after >= t*before+square
                assert before <= 8*v
                m1 = m2 = 0
                for e, w in weights.items():
                    for f, u in weights.items():
                        overlap = len(light.intersection(e).intersection(f))
                        m1 += w*u*overlap
                        m2 += w*u*overlap**2
                variance = F(m2, mass**2)-F(m1, mass**2)**2
                assert variance == square+2*sum(p[i]*p[l]*cov[i, l]
                                                for i in light for l in light)
                assert variance <= square+4*v*excess
                assert sum(p[i]**2 for i in sample if i not in light) <= 4*excess
                tests += 1
    assert clipped and zero
    print("weighted families, states, transitions, zero mass, clipped:",
          len(profiles), tests, transitions, zero, clipped)


def check_cell_reverse():
    """Different sampling fractions, a zero-quota cell, and unequal weights."""
    cases = next_states = 0
    cells = [tuple(range(5)), tuple(range(5, 16)), (16, 17)]
    cell = {i: h for h, sites in enumerate(cells) for i in sites}
    cap = (4, 9, 1)
    quota = (1, 2, 0)
    Q = {i: F(quota[h], cap[h]) for i, h in cell.items()}
    v = sum(F(c*c, m) for c, m in zip(quota, cap))
    def phi(i, x):
        return x*x if x <= 4*Q[i] else 8*Q[i]*x - 16*Q[i]**2
    def support(sample):
        return {e: w for e, w in weights.items() if sample.issuperset(e)}
    def center(sample):
        z = sum(weights.values())
        for sites, c in zip(cells, quota):
            z *= F(comb(len(sample.intersection(sites)), c), comb(len(sites), c))
        return z
    for scale in (1, 41):
        weights = {(i, j, l): (scale if (i == 0 or j == 5) else 1)*(1+(i+j+l) % 7)
                   for i in cells[0] for j, l in combinations(cells[1], 2)}
        for omit in [()] + [(i,) for i in cell]:
            sample = set(cell).difference(omit)
            t = len(sample)
            pairs = support(sample)
            mass = sum(pairs.values())
            norm = center(sample)
            p = {i: F(sum(w for e, w in pairs.items() if i in e), mass)
                 for i in sample}
            q = {i: F(quota[cell[i]], len(sample.intersection(cells[cell[i]])))
                 for i in sample}
            cov = {(i, l): F(sum(w for e, w in pairs.items() if i in e and l in e),
                             mass) - p[i]*p[l] for i in sample for l in sample}
            light = {i for i in sample if p[i] <= 2*Q[i]}
            assert sum(Q[i]*p[i] for i in sample) == v
            square = sum(cov[i, l]**2 for i in light for l in light)
            excess = sum((p[i]-q[i])**2 for i in sample)
            assert sum(p[i]*p[l]*cov[i, l] for i in light for l in light) <= 2*v*excess
            for sites in cells:
                for l in sample:
                    assert sum(cov[i, l] for i in sample.intersection(sites)) == 0
            before = sum(phi(i, p[i]) for i in sample)
            after = ratio = F(0)
            for i in sample:
                reduced = sample-{i}
                reduced_law = support(reduced)
                total = sum(reduced_law.values())
                multiplier = F(total, mass)*norm/center(reduced)
                assert multiplier == (1-p[i])/(1-q[i])
                ratio += multiplier
                new = {l: F(sum(w for e, w in reduced_law.items() if l in e), total)
                       for l in reduced}
                after += multiplier*sum(phi(l, new[l]) for l in reduced)
                next_states += 1
            assert ratio == t and after >= t*before+square
            cases += 1
    print("cell profiles, cell transitions:", cases, next_states)


def check_capacity():
    """Check the cut deficit against the tangent dual using integer arithmetic."""
    from itertools import product
    # Scale both costs by a common denominator. Inputs v and unit budgets
    # are integral. Tangents at integer block sums always suffice on corners.
    types = [((0, 1, 2), 3, 12), ((2, 3, 4, 5), 4, 1)]
    masks = range(64)
    corners = [[i for i in range(6) if mask >> i & 1] for mask in masks]
    slopes = []
    for g, h in product(range(7), range(9)):
        price, intercept = [0]*6, 0
        for (block, r, a), t in zip(types, (g, h)):
            intercept += (r-1)*a*t**r
            for x in block:
                price[x] += r*a*t**(r-1)
        slopes.append((price, intercept))
    count = deficient = 0
    for v in product(range(3), repeat=6):
        costs = [12*sum(v[i] for i in S if i <= 2)**3
                 + sum(v[i] for i in S if i >= 2)**4 for S in corners]
        for budget in [(180,)*6, (3, 220, 8, 64, 512, 91), (500,)*6]:
            primal = max(t-sum(v[i]*budget[i] for i in S)
                         for t, S in zip(costs, corners))
            dual = max(sum(a*max(0, b-c) for a, b, c in zip(v, price, budget))-u
                       for price, u in slopes)
            assert primal == dual
            count += 1
            deficient += primal > 0
    assert 0 < deficient < count
    print("mixed cut/dual tests, positive deficits:", count, deficient)

    # Affine plane of order four, represented by XOR for addition.
    # Keep two transversal directions and horizontal lines outside H.
    lines = [(4, tuple(4*z+x for z in range(4))) for x in range(4)]
    lines += [(4, tuple(4*z+(x ^ z) for z in range(4))) for x in range(4)]
    lines += [(3, tuple(4*z+x for x in range(4))) for z in (2, 3)]
    pairs = [tuple(sorted(p)) for _, L in lines for p in combinations(L, 2)]
    assert len(pairs) == len(set(pairs))
    cuts = (0, 255, 65280, 65535)
    tests = [(1, 2, 160, 700), (2, 1, 500, 120),
             (0, 3, 1, 500), (2, 0, 120, 1), (1, 1, 1000, 1000)]
    for s, t, a, b in tests:
        def deficit(mask):
            mass = [((mask >> i) & 1)*(s if i < 8 else t) for i in range(16)]
            return (sum((4 if r == 3 else 1)*sum(mass[i] for i in L)**r
                        for r, L in lines) - a*sum(mass[:8])-b*sum(mass[8:]))
        best = max(map(deficit, cuts))
        union = 0
        for mask in range(65536):
            score = deficit(mask)
            assert score <= best
            if score == best:
                union |= mask
        assert union in cuts and deficit(union) == best
    s, t = F(1, 2), F(5, 4)
    assert (s+t)**4/24+2*t**3/3 < s+t and t**4/24+2*t**3/3 > t
    print("mixed orbit tests, cuts:", len(tests), 65536*len(tests))


def check_repeated_pairs():
    """Compare the single update scan against duplicate compensation."""
    from itertools import product
    for q, h in [(3, 2), (5, 2), (7, 3), (11, 4)]:
        blocks = [frozenset(x*q+(a*x*x+b*x+c) % q for x in range(q))
                  for a, b, c in product(range(h), range(q), range(q))]
        points = range(q*q)
        assert len(set(blocks)) == h*q*q
        assert max(len(b & c) for b, c in combinations(blocks, 2)) == 2
        assert all(sum(i in b for b in blocks) == h*q for i in points)
        for i, j in combinations(points, 2):
            hit = [b for b in blocks if i in b and j in b]
            assert len(hit) == (h if i//q != j//q else 0)
            if hit:
                k = next(x for x in range(q) if x not in (i//q, j//q))
                u, v = [next(x for x in b if x//q == k) for b in hit[:2]]
                assert u != v and not any({i, u, v} <= b for b in blocks)
        if q == 3:
            plane = blocks
    # Nearly coincident blocks: no redundant constraint, yet most triples repeat.
    for q in (5, 7, 11):
        lines = []
        twins = []
        for b, c in product(range(q), repeat=2):
            line = tuple(x*q+(b*x+c) % q for x in range(q))
            lines.append(line)
            for j in (b, (b+1) % q):
                twins.append(tuple(x for x in line if x != line[j]))
        assert all(sum(x in f for f in twins) == 2*(q-1) for x in range(q*q))
        original = {k for f in lines for k in combinations(f, 3)}
        copies = {}
        for f in twins:
            for k in combinations(f, 3):
                copies[k] = copies.get(k, 0)+1
        assert set(copies) <= original
        assert len(original)-len(copies) == q*q*(q-2)
        assert sum(t == 2 for t in copies.values()) == q*q*comb(q-2, 3)
        assert all(sum(copies[k] == 1 for k in combinations(f, 3))
                   == comb(q-2, 2) for f in twins)
        print("paired line order, escaping, charged twice:",
              q, len(original)-len(copies), sum(t == 2 for t in copies.values()))
    sites = range(9)
    target = [F(i+2, 160) for i in sites]
    through = {(i, x): [b for b in plane if i in b and x in b]
               for i, x in combinations(sites, 2)}

    def audit(duplicate):
        marginal = [F(0)]*9
        mass = F(0)
        leaves = triggers = 0

        def visit(i, chosen, prob, rates):
            nonlocal mass, leaves, triggers
            if i == 9:
                assert all(len(chosen & b) <= 2 for b in plane)
                for x in chosen:
                    marginal[x] += prob
                mass += prob
                leaves += 1
                return
            p = rates[i]
            assert 0 <= p < 1
            if not p:
                visit(i+1, chosen, prob, rates)
                return
            failure, success = rates.copy(), rates.copy()
            for x in range(i+1, 9):
                if rates[x]:
                    times = sum(len(chosen & b) == 1 for b in through[i, x])
                    if times:
                        triggers += times > 1
                        success[x] = F(0)
                        failure[x] /= (1-p)**(times if duplicate else 1)
            visit(i+1, chosen, prob*(1-p), failure)
            visit(i+1, chosen | {i}, prob*p, success)

        visit(0, set(), F(1), target)
        assert mass == 1 and triggers > 0
        return leaves, triggers, marginal

    leaves, triggers, exact = audit(False)
    leaves2, triggers2, biased = audit(True)
    assert (leaves, triggers) == (leaves2, triggers2) and exact == target
    assert all(a >= b for a, b in zip(biased, target)) and biased != target
    assert leaves == sum(all(len(set(s) & b) < 3 for b in plane)
                         for k in range(10) for s in combinations(sites, k))
    print("quadratic scan leaves, repeated triggers, biased sites:",
          leaves, triggers, sum(a > b for a, b in zip(biased, target)))

    # A shared old witness can trigger several triples. There is also
    # a four-point threshold with two witnesses. Enumerate coloured histories.
    sites = range(6)
    system = [(3, {0, 1, 2, 3}), (3, {0, 1, 2, 4}),
              (4, {0, 1, 2, 3, 4, 5})]

    def legal(assignment):
        return all(sum(bool(assignment[x] & colour) for x in block) < r
                   for r, block in system for colour in (1, 2))

    comparisons = repeated = mixed = 0
    for state in product(range(4), repeat=6):
        if not legal(state):
            continue
        allowed = []
        for x in sites:
            if not state[x]:
                for c in (1, 2, 3):
                    extended = list(state)
                    extended[x] = c
                    if legal(extended):
                        allowed.append((x, c))
        for (x, c), (y, e) in combinations(allowed, 2):
            if x == y:
                continue
            full = list(state)
            full[x], full[y] = c, e
            hits = [r for r, block in system if x in block and y in block
                    and any((c & e & a) and
                            sum(bool(state[i] & a) for i in block) == r-2
                            for a in (1, 2))]
            failure = int(not legal(full))
            assert failure == int(bool(hits))
            assert 0 <= len(hits)-failure <= comb(len(hits), 2)
            comparisons += 1
            repeated += len(hits) > 1
            mixed += len(set(hits)) > 1
    assert 0 < mixed < repeated
    print("continuation pairs, repeated blocks, mixed sizes:",
          comparisons, repeated, mixed)


def check_spectrum():
    """Check the clipping step, common-core powers and the Fourier example."""
    from collections import Counter, defaultdict
    from itertools import product
    from math import prod

    choices = [(x, y, c) for x, y in product(range(3), repeat=2)
               for c in range(min(x, y)+1)]
    clips = strict = powers = 0
    for r in (3, 4):
        for cols in product(choices, repeat=r):
            x, y, c = zip(*cols)
            original = prod(x)+prod(y)-prod(c)
            clipped = prod(min(1, a) for a in x)+prod(min(1, a) for a in y)
            clipped -= prod(min(1, a) for a in c)
            assert original >= clipped >= 0
            strict += original > clipped
            clips += 1
    # Three successful core labels and one failure label, eight completions.
    for choices in product(range(4), repeat=8):
        counts = Counter(x for x in choices if x)
        if not counts:
            continue
        for h in (2, 3, 4):
            aligned = sum(b**h for b in counts.values())
            assert aligned*len(counts)**(h-1) >= sum(counts.values())**h
            powers += 1
    print("clipped products, strict improvements, core powers:", clips, strict, powers)

    masks_checked = incidences = moments = 0
    for q, e in ((3, 1), (5, 2), (7, 3)):
        field = range(q)
        g = [0 if x < e else x*x % q for x in field]
        edges = {}
        through = defaultdict(list)
        for block in product(field, repeat=3):
            t, b, i = block
            edges[block] = [(x, (t*x+b) % q, (i+t*g[x]) % q) for x in field]
            for point in edges[block]:
                through[point].append(block)
        assert len(through) == q**3 and all(len(row) == q for row in through.values())
        # Unnormalized block Gram matrix constructed directly from incidence.
        gram = {u: Counter(v for point in edge for v in through[point])
                for u, edge in edges.items()}
        assert all(row[u] == q and sum(row.values()) == q*q and
                   all(n == 1 for v, n in row.items() if u != v)
                   for u, row in gram.items())
        traces = [sum(row[u] for u, row in gram.items()),
                  sum(n*n for row in gram.values() for n in row.values()),
                  sum(n*a*gram[w][u] for u, row in gram.items()
                      for v, n in row.items() for w, a in gram[v].items())]
        eigen = []
        for alpha, beta in product(field, repeat=2):
            freq = Counter((alpha*x+beta*g[x]) % q for x in field)
            if (alpha, beta) != (0, 0):
                assert max(freq.values()) <= e+2
            eigen.extend(q*freq[t] for t in field)
        assert sorted(eigen)[-1] == q*q
        assert e*q <= sorted(eigen)[-2] <= (e+2)*q
        for j, trace in enumerate(traces, 1):
            assert trace == sum(lam**j for lam in eigen)
            moments += 1
        for mask in range(1 << q):
            u = {p for p in through if p[0] < e and (mask >> p[2]) & 1}
            v = {p for p in through if p[0] < e and not (mask >> p[2]) & 1}
            assert len(u) == e*q*mask.bit_count() and u.isdisjoint(v)
            for (_, _, i), edge in edges.items():
                label = (mask >> i) & 1
                assert len(u.intersection(edge)) == e*label
                assert len(v.intersection(edge)) == e*(1-label)
                incidences += 1
            masks_checked += 1
    print("binary labels, block checks, spectral moments:", masks_checked, incidences, moments)


def check_patterns():
    """Direct cuts for full Venn diagrams and exact sunflower frontiers."""
    from math import factorial
    from itertools import product
    from membership import limiting_power

    checks = gaps = corners = flowers = 0
    for r in (3, 4):
        for support in range(1, 128):
            weights = {i: (support+5*i*i+3*i) % 7 + 1
                       for i in range(1, 8) if support & (1 << (i-1))}
            # Inclusion-exclusion over the three individual solutions,
            # independent of the tool's ordered-word recursion.
            def ratio(labels):
                numerator = 0
                for mask in range(1, 8):
                    sign = 1 if mask.bit_count() % 2 else -1
                    s = sum(weights[i] for i in labels if i & mask == mask)
                    numerator += sign*s**r
                return F(numerator, sum(weights[i] for i in labels))

            cuts = [ratio(side) for i in range(1, len(weights)+1)
                    for side in combinations(weights, i)]
            power, witness = limiting_power(weights, r)
            assert power*max(cuts) == factorial(r)
            assert ratio(witness) == max(cuts)
            checks += 1
            corners += len(cuts)
            gaps += max(cuts) > ratio(weights)
    assert gaps
    for h, r, b in product(range(2, 7), range(3, 7), range(13)):
        a = F(b, 12)
        weights = {1 << i: 1-a for i in range(h)}
        weights[(1 << h)-1] = a
        power, _ = limiting_power(weights, r)
        assert power == factorial(r)*(h-(h-1)*a)/(h-(h-1)*a**r)
        flowers += 1
    assert limiting_power({1: F(1, 2), 2: F(1, 2), 3: F(1, 2)})[0] == F(24, 5)
    print("Venn profiles, corners, strict subset gains, sunflowers:",
          checks, corners, gaps, flowers)

    # Ordered prefix words may have several witnesses in one block.
    # Compare the single-update rule with a direct constraint test.
    labels = (1, 2, 3, 1, 2, 3, 1)
    n = len(labels)
    blocks = ((3, (0, 1, 2, 3, 4, 5)), (3, (0, 2, 5, 6)),
              (4, (0, 1, 3, 4, 5, 6)))
    edges = [set(edge) for r, block in blocks for edge in combinations(block, r)
             if any(all(labels[i] & a for i in edge) for a in (1, 2))]
    target = [F(1+(x % 3), 30) for x in range(n)]
    marginals = [F(0)]*n
    leaves = mass = multiple = increments = 0

    def walk(i, old, intensity, prob):
        nonlocal leaves, mass, multiple, increments
        if i == n:
            assert not any(e <= old for e in edges)
            for x in old:
                marginals[x] += prob
            mass += prob
            leaves += 1
            return
        q = intensity[i]
        assert 0 <= q < 1
        if not q:
            walk(i+1, old, intensity, prob)
            return
        hit = []
        for x in range(i+1, n):
            if not intensity[x]:
                continue
            cnt = sum(e <= old | {i, x} and {i, x} <= e for e in edges)
            assert bool(cnt) == any(e <= old | {i, x} for e in edges)
            if cnt:
                hit.append(x)
            multiple += cnt > 1
        for chosen in (0, 1):
            after = intensity[:]
            after[i] = F(chosen)
            for x in hit:
                after[x] *= (1-chosen)/(1-q)
            for test in ((1,)*n, (2, -3, 1, -2, 0, 3, -1)):
                diff = sum((a-b)*c for a, b, c in zip(after, intensity, test))
                coeff = test[i] - sum(intensity[x]*test[x] for x in hit)/(1-q)
                assert diff == (chosen-q)*coeff
                increments += 1
            walk(i+1, old | ({i} if chosen else set()), after,
                 prob*(q if chosen else 1-q))

    walk(0, set(), target, F(1))
    assert mass == 1 and marginals == target and multiple
    print("labelled scan leaves, duplicate updates avoided, increments:",
          leaves, multiple, increments)


def check_packing():
    """Contingency weights, core double counts and sharp algebraic thresholds."""
    from collections import Counter
    from itertools import product
    from math import factorial, prod

    tables = partitions = 0
    for sizes in ((3, 3, 3), (3, 3, 2), (4, 3), (2, 2, 2, 1)):
        h, n = len(sizes), sum(sizes)
        first = [i for i, k in enumerate(sizes) for _ in range(k)]
        freq = Counter()
        for second in product(range(h), repeat=n):
            if any(second.count(i) != k for i, k in enumerate(sizes)):
                continue
            z = Counter(zip(first, second))
            table = tuple(z[i, j] for i, j in product(range(h), repeat=2))
            freq[table] += 1
        partitions += sum(freq.values())
        for table, cnt in freq.items():
            ratio = F(prod(factorial(k)**2 for k in sizes),
                      factorial(n)*prod(factorial(x) for x in table))
            assert ratio == F(cnt, sum(freq.values()))
            cells = [(i, j) for i, j in product(range(h), repeat=2)
                     for _ in range(table[i*h+j])]
            for r in (3, 4):
                # Count forbidden words with repetitions by fixing the
                # first site and its possible companions.
                by_sites = sum(sum(1 for p, q in cells if p == i)**(r-1)
                               + sum(1 for p, q in cells if q == j)**(r-1)
                               - cells.count((i, j))**(r-1) for i, j in cells)
                assert by_sites == 2*sum(k**r for k in sizes)-sum(x**r for x in table)
            tables += 1
    print("balanced partitions and distinct tables:", partitions, tables)

    lines = [sum(1 << (3*x+(a*x+b) % 3) for x in range(3))
             for a, b in product(range(3), repeat=2)]
    lines.extend(7 << (3*i) for i in range(3))
    legal = [s for s in range(512) if all(s & line != line for line in lines)]
    assert len(lines) == 12
    layers = [[s for s in legal if s.bit_count() == i] for i in range(5)]
    checks = link_checks = pairs = 0
    for k in range(2, 5):
        original = Counter((x & y).bit_count()
                           for x, y in product(layers[k], repeat=2))
        for c in range(1, k):
            ell = k-c
            by_core = Counter()
            extensions = 0
            for core in layers[c]:
                petals = [x ^ core for x in layers[k] if (x & core) == core]
                extensions += len(petals)
                by_core.update((x & y).bit_count()
                               for x, y in product(petals, repeat=2))
                for u in petals:
                    assert all((core | (1 << i)) in legal
                               for i in range(9) if u & (1 << i))
            assert extensions == comb(k, c)*len(layers[k])
            pairs += sum(by_core.values())
            for z in range(ell+1):
                assert by_core[z] == comb(c+z, c)*original[c+z]
                # Exact factorial cancellation behind the normalized ratio.
                lhs = F(comb(c+z, c)*factorial(c)*factorial(ell)**2,
                        factorial(c+z)*factorial(ell-z)**2)
                assert lhs == F(perm(ell, z)**2, factorial(z))
                checks += 1
    for seed in range(512):
        links = sum((line & (1 << i)) != 0 and (line & seed).bit_count() == 2
                    for i in range(9) if not seed & (1 << i) for line in lines)
        assert links == comb(seed.bit_count(), 2)-3*sum(
            (line & seed) == line for line in lines)
        link_checks += 1
    print("core pairs, normalization checks and seed sets:", pairs, checks, link_checks)

    secants = transitions = 0
    for r, i, j in product(range(3, 8), range(1, 13), range(1, 13)):
        x, y = F(i, 8), F(j, 8)
        g = x**(r-1)/factorial(r-1)
        slope = ((x+y)**r-x**r)/(factorial(r)*y)
        assert g < slope < (x+y)**(r-1)/factorial(r-1)
        for z in range(1, 9):
            inc = ((x+z*y/8)**r-x**r)/(factorial(r)*z*y/8)
            assert g < inc <= slope
            secants += 1
        a = x/(x+y)
        limit = factorial(r)*(1-a)/(1-a**r)
        threshold = 1-a**(r-1)*limit/factorial(r-1)
        assert 0 < threshold < 1
        for rho in (threshold/2, threshold, (1+threshold)/2):
            cap = factorial(r-1)*(1-rho)/a**(r-1)
            assert (cap < limit) == (rho > threshold)
            assert (cap == limit) == (rho == threshold)
            transitions += 1
        if r == 3 and i == j:
            assert limit == F(24, 7) and threshold == F(4, 7)
    print("secant comparisons and transition cases:", secants, transitions)


def check_local_colour():
    """Local table costs, smoothing in graphs, and connected seed certificates."""
    from itertools import product
    tables = cells = 0
    # Each row and column is uniform in each block, but the intersection
    # may vary. Compute union of violations directly over ordered tuples.
    for b, k in ((2, 3), (3, 2), (4, 2)):
        n = b*k
        first = [i//k for i in range(n)]
        seen = set()
        for second in product(range(b), repeat=n):
            if any(second.count(i) != k for i in range(b)):
                continue
            pairs = list(zip(first, second))
            z = tuple(pairs.count((i, j)) for i, j in product(range(b), repeat=2))
            if z in seen:
                continue
            seen.add(z)
            for r in (3, 4):
                direct = sum(len({a for a, _ in t}) == 1 or len({b0 for _, b0 in t}) == 1
                             for t in product(pairs, repeat=r))
                assert direct == 2*b*k**r-sum(x**r for x in z)
                # Clipping before and after deletion. Sum losses separately
                # in both margins so that each removed site is charged twice.
                for u in range(n+1):
                    rem = pairs[u:]
                    row = [sum(a == i for a, _ in rem) for i in range(b)]
                    col = [sum(a == i for _, a in rem) for i in range(b)]
                    cost = sum(t**r for t in row+col)
                    assert 0 <= 2*b*k**r-cost <= 2*r*k**(r-1)*u
                    cells += 1
            tables += 1

    smooth = 0
    for n, jumps in ((5, (1,)), (6, (2,)), (8, (1, 3)), (9, (1, 2))):
        nb = [{(i+sign*j) % n for j in jumps for sign in (-1, 1)} for i in range(n)]
        degree = len(nb[0])
        def walk(x):
            return [sum(x[j] for j in nn)/degree for nn in nb]
        def dot(x, y):
            return sum(a*b for a, b in zip(x, y))
        for mask in range(1, 1 << n):
            x = [F((mask >> j) & 1) for j in range(n)]
            p = max(F(1, 2), sum(x)/n)
            y = [v/p for v in walk(x)]
            z = walk(y)
            w = [(a+b)/4 for a, b in zip(y, z)]
            four = dot(x, walk(walk(walk(walk(x)))))
            assert four == p*p*dot(y, walk(z))
            assert four <= 8*p*p*dot(w, walk(w))
            assert max(w) <= 1 and sum(w) == sum(x)/(2*p)
            assert dot(x, walk(x))**4 <= sum(x)**3*four
            smooth += 1

    lines = [{3*x+(a*x+b) % 3 for x in range(3)}
             for a, b in product(range(3), repeat=2)]
    lines.extend([{3*x+j for j in range(3)} for x in range(3)])
    seeds = batches = 0
    for code in product(range(3), repeat=9):
        S = {x for x, a in enumerate(code) if a}
        U = {x for x, a in enumerate(code) if a == 2}
        if not U:
            continue
        edges = [e for e in lines if e <= S]
        if not all(any(x in e and e-{x} <= U for e in edges) for x in S-U):
            continue
        adj = {x: {x} | set().union(*(e for e in edges if x in e)) for x in S}
        def step(V):
            return set().union(*(adj[x] for x in V))
        def reach(V, pool, steps):
            V = set(V)
            while True:
                W = V
                for _ in range(steps):
                    W = step(W)
                W &= pool
                if V == W:
                    return V
                V = W
        if reach({min(U)}, S, 1) != S:
            continue
        assert reach({min(U)}, U, 3) == U
        V = {min(U)}
        queue = [min(U)]
        for x in queue:
            for e in edges:
                if x in e and e-V:
                    new = sorted(e-V)
                    old_count = len((e & V)-{x})
                    assert len(new)+old_count == 2
                    assert old_count in (0, 1)
                    queue.extend(new)
                    V.update(new)
                    batches += 1
        assert V == S and len(queue) == len(S)
        seeds += 1
    print("local tables, deletion costs, smoothing, connected seeds and batches:",
          tables, cells, smooth, seeds, batches)


def check_sparse_chain():
    """Sparse affine copies, parallel disjoint switches, and row perturbations."""
    from collections import Counter
    from math import isqrt
    cases = rows = 0
    for q in (11, 17, 23, 29, 37):
        D = isqrt(q)
        for copies in (2, 3, 5, 7):
            n = copies*q*q
            lines = [
                {i*q*q+x*q+(a*x+b) % q for x in range(q)}
                for i in range(copies) for a in range(D) for b in range(q)
            ]
            def adjacency(blocks):
                nb = [set() for _ in range(n)]
                count = Counter()
                for line in blocks:
                    assert len(line) == q
                    count.update(line)
                    for x in line:
                        assert not (nb[x] & line)
                        nb[x].update(line-{x})
                assert len(count) == n and all(k == D for k in count.values())
                return nb
            old = adjacency(lines)
            for j in range(copies-1):
                a, b = j*D*q+1, (j+1)*D*q
                x, y = min(lines[a]), min(lines[b])
                lines[a] ^= {x, y}
                lines[b] ^= {x, y}
            new = adjacency(lines)
            reached = {0}
            todo = [0]
            for x in todo:
                fresh = new[x] - reached
                reached.update(fresh)
                todo.extend(fresh)
            assert len(reached) == n
            assert max(len(A ^ B) for A, B in zip(old, new)) == 2*(q-1)
            assert sum(len(A-B) for A, B in zip(new, old)) == 4*(q-1)*(copies-1)
            rows += n
            cases += 1
    print("sparse chains and row comparisons:", cases, rows)


def check_omission():
    """Layer loads, monochromatic coincidences and irregular block costs."""
    from itertools import product, permutations
    import math
    # A vertex in two 3-blocks. Each layer is an arbitrary omission
    # mask on its four neighbours. A mixed-layer ordered witness
    # consumes one unit at each of two indices.
    budgets = (1, 2, 3)
    links = ((0, 1), (1, 0), (2, 3), (3, 2))
    def witnesses(mask, other):
        return sum((mask >> x) & (other >> y) & 1 for x, y in links)
    def packed(counts, budget):
        a, b, c = counts
        return max(i+j+min(c, budget-i, budget-j)
                   for i in range(min(a, budget)+1)
                   for j in range(min(b, budget-i)+1))
    loads = swaps = 0
    values = {}
    for layers in product(range(16), repeat=3):
        union = layers[0] | layers[1] | layers[2]
        counts = [2*witnesses(layers[i], layers[j])
                  for i, j in combinations(range(3), 2)]
        degrees = [sum(counts)-m for m in counts]
        repeat = sum(witnesses(m, m) for m in layers)
        assert witnesses(union, union) <= repeat+sum(counts)
        for budget in budgets:
            optimum = packed(counts, budget)
            assert optimum <= sum(counts)
            if max(degrees) <= budget:
                assert optimum == sum(counts)
            values[layers, budget] = optimum
            loads += 1
    for j in range(3):
        for pair in product(range(16), repeat=2):
            for budget in budgets:
                options = [values[pair[:j]+(m,)+pair[j:], budget] for m in range(16)]
                assert max(options)-min(options) <= budget
                swaps += 1
    # Exact expectation for iid uniform masks (independence between
    # layers, no use of independence within a layer). Each site in
    # a layer has probability 1/2. Distinct lists give 6*4/4.
    mixed = sum(witnesses(v[i], v[j]) for v in product(range(16), repeat=3)
                for i, j in permutations(range(3), 2))
    assert F(mixed, 16**3) == 6

    perms = 0
    for b in range(2, 5):
        sigma = list(permutations(range(b)))
        for parts in ((1, 2), (1, 1, 1), (2, 2), (1, 2, 1)):
            for colours in product(range(b), repeat=len(parts)):
                # All members within a part have the specified colour.
                # Unused images of a permutation give (b-1)! choices.
                counts = [[sum(s[c] == image for s in sigma) for image in range(b)]
                          for c in colours]
                same = 0
                for image in range(b):
                    term = 1
                    for hist in counts:
                        term *= hist[image]
                    same += term
                assert F(same, len(sigma)**len(parts)) == F(1, b**(len(parts)-1))
                perms += 1

    terms = comparisons = 0
    for r, b, B in product((3, 4, 5), (2, 3, 4), range(2, 10)):
        for counts in product(range(B+1), repeat=b):
            n = sum(counts)
            if n > B:
                continue
            # Check the bound before replacing the largest domain count.
            assert math.factorial(r)*sum(comb(a, r) for a in counts) <= n*max(counts)**(r-1)
            terms += 1
        if r != 3 or b != 2:
            continue
        for a in range(1, B+1):
            # Positive row and negative cell estimates in the product
            # step, including actual values above the cap.
            for factors in product(range(B+1), repeat=3):
                x, y, z = factors
                target = min(a, (x+2*y+3*z)//6)
                loss = sum(max(0, a-t) for t in factors)
                assert x*y*z >= a**3-a*a*loss
                excess = sum(max(0, t-target) for t in factors)
                above = sum(max(0, t-a) for t in factors)
                assert x*y*z <= target**3 + a*a*excess + B*B*above
                comparisons += 1
    print("layer loads, replacement ranges, palette coincidences:", loads, swaps, perms)
    print("irregular charges and clipped product tests:", terms, comparisons)


def check_link_extraction():
    """All links on five sites, with arbitrary dependencies inside a point."""
    links = [sum(1 << i for i in pair) for pair in combinations(range(5), 2)]
    p = F(2, 5)
    weights = [p**s.bit_count() * (1-p)**(5-s.bit_count()) for s in range(32)]
    samples = checks = 0
    for mask in range(1 << len(links)):
        family = [e for i, e in enumerate(links) if mask >> i & 1]
        total_pairs = F(0)
        for s, prob in enumerate(weights):
            present = [e for e in family if e & s == e]
            maxmult = max(sum(e >> j & 1 for e in present) for j in range(5))
            used = chosen = 0
            for e in present:
                if not used & e:
                    chosen += 1
                    used |= e
            assert all(e & used for e in present)
            assert len(present) <= 2*maxmult*chosen
            total_pairs += prob*sum(not (e & f) for e, f in combinations(present, 2))
            samples += 1
        expected = len(family)*p*p
        assert total_pairs <= expected**2/2
        assert total_pairs == p**4*sum(not (e & f) for e, f in combinations(family, 2))
        checks += 1
    print("link families and induced samples:", checks, samples)


def check_tilt():
    """Verify normalization, the last-pair identity and the signed scan."""
    from itertools import permutations
    params = orders = paths = 0
    for r in range(3, 9):
        for b in range(2, 15):
            z = F(1, b**(r-1))
            theta = 1/(1-z)
            assert theta*(1-z) == 1
            assert theta**2-1-2*theta**2*z+theta**2*z*z == 0
            for q in (F(1, 7), F(1, 5), F(1, 2)):
                for v in (0, 1, theta):
                    f = (1-q*v)/(1-q)
                    assert f > 0 and q*v+(1-q)*f == 1
                    params += 1
    for r in (3, 4, 5):
        for n in range(r, 8):
            edges = list(combinations(range(n), r))[::3]
            edges = [sum(1 << x for x in e) for e in edges]
            charged = 0
            for order in permutations(range(n)):
                orders += 1
                seen = 0
                for i in range(n-1):
                    pair = (1 << order[i]) | (1 << order[i+1])
                    charged += (n-1-i)*sum(
                        e & pair == pair and not (e & ~(pair | seen)) for e in edges)
                    seen |= 1 << order[i]
            assert charged == perm(n, n)*len(edges)

    n = 6
    blocks = ((0, 1, 3, 5), (1, 2, 4))
    mu, theta = F(1, 8), F(4, 3)
    for labels in range(1 << n):
        marginals = [F(0)]*n
        mass = F(0)
        def visit(i, chosen, probs, successes, weight):
            nonlocal mass, paths
            if i == n:
                paths += 1
                mass += weight
                for x in chosen:
                    marginals[x] += weight
                for block in blocks:
                    present = set(block) & chosen
                    assert len(present) <= 3
                    if len(present) == 3:
                        assert len({labels >> x & 1 for x in present}) == 2
                assert sum(successes[x] for x in chosen) == sum(
                    comb(len(set(block) & chosen), 3) for block in blocks)
                return
            q = probs[i]
            assert 0 <= q < 1
            for take in (0, 1):
                if take and not q:
                    continue
                new = probs.copy()
                hits = successes.copy()
                for block in blocks:
                    if i not in block:
                        continue
                    old = set(block) & chosen
                    for x in block:
                        if x <= i or not new[x]:
                            continue
                        v = 1
                        if len(old) == 1:
                            v = 0 if len({labels >> j & 1 for j in old | {x, i}}) == 1 else theta
                        elif len(old) == 2:
                            v = 0
                        new[x] *= v if take else (1-q*v)/(1-q)
                        hits[x] += int(take and v == theta)
                visit(i+1, chosen | ({i} if take else set()), new, hits,
                      weight*(q if take else 1-q))
        visit(0, set(), [mu]*n, [0]*n, F(1))
        assert mass == 1 and marginals == [mu]*n
    print("tilt multipliers, orderings and scan paths:", params, orders, paths)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all assertions are active.")
    check_tail()
    check_matching()
    for q in (3, 5, 7, 11, 13):
        check_switch(q)
    check_inverse()
    check_count_transfer()
    check_reverse()
    check_cell_reverse()
    check_capacity()
    check_repeated_pairs()
    check_spectrum()
    check_patterns()
    check_packing()
    check_local_colour()
    check_sparse_chain()
    check_omission()
    check_link_extraction()
    check_tilt()
