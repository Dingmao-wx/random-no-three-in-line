"""Exact finite checks for profiles, pairs and insertion formulas. Requires Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from collections import Counter


def masks(n, k):
    return [sum(1 << i for i in a) for a in combinations(range(n), k)]


def check_correction():
    """Check cancellation for a nonuniform law on sets and nonconstant targets."""
    trials = corrections = 0
    for n, k in [(6, 1), (11, 2), (16, 3)]:
        sets = masks(n, k)
        weights = [11 + x % 3 for x in sets]
        total = sum(weights)
        pi = [F(sum(w for w, x in zip(weights, sets) if x >> i & 1), total)
              for i in range(n)]
        assert max(pi) <= F(1, 4)
        both = [[F(sum(w for w, x in zip(weights, sets)
                       if not (x >> i & 1 or x >> j & 1)), total)
                 for j in range(n)] for i in range(n)]
        for size in range(k+1, n):
            t = [F(size, n) + F(2*i-n+1, 20*n*n) for i in range(n)]
            assert sum(t) == size
            a = [(t[i]-pi[i])/(1-pi[i]) for i in range(n)]
            us = [(size-k-sum(a[i] for i in range(n) if not x >> i & 1))/(n-k)
                  for x in sets]
            e = [sum(u*w for u, w, x in zip(us, weights, sets)
                     if not x >> i & 1)/total for i in range(n)]
            assert sum(e) == 0
            mean = list(pi)
            for x, w, u in zip(sets, weights, us):
                free = [i for i in range(n) if not x >> i & 1]
                mass = F(0)
                for i in free:
                    c = u + sum((e[j]-e[i])/both[i][j] for j in free if j != i)/n
                    assert abs(c) <= 8*k*max(map(abs, a))/n
                    rate = a[i]+c
                    assert 0 < rate < 1
                    mean[i] += rate*w/total
                    mass += rate
                    corrections += 1
                assert mass == size-k
            assert mean == t
            trials += 1
    print("target vectors, site corrections:", trials, corrections)


def hypergeom(n, c, z):
    return F(comb(c, z)*comb(n-c, c-z), comb(n, c))


def check_intersection():
    """Compute the two sides separately by sampling masks and by pair counts."""
    families = checks = 0
    for n1, n2, c1, c2 in [(3, 3, 1, 1), (5, 4, 2, 1), (4, 5, 0, 2)]:
        def layer(k1, k2):
            return [x | y << n1 for x, y in product(masks(n1, k1), masks(n2, k2))]
        atoms = layer(c1, c2)
        split = (1 << n1) - 1
        if len(atoms) <= 10:
            choices = ([x for i, x in enumerate(atoms) if bits >> i & 1]
                       for bits in range(1, 1 << len(atoms)))
        else:
            choices = ([x for i, x in enumerate(atoms) if (i+seed) % 7 <= seed % 7]
                       for seed in range(14))
        samples = {(a,b): layer(a,b) for a in range(2*c1,n1+1)
                   for b in range(2*c2,n2+1)}
        for subfamily in choices:
            for weighted in (False, True):
                w = {x: 1+x % 7 if weighted else 1 for x in subfamily}
                total = sum(w.values())
                counts = Counter()
                for x, y in product(subfamily, repeat=2):
                    z = x & y
                    counts[(z & split).bit_count(), (z >> n1).bit_count()] += w[x]*w[y]
                families += 1
                for (a, b), ground in samples.items():
                    zvals = [sum(t for x, t in w.items() if x & s == x) for s in ground]
                    left = F(len(ground)*sum(v*v for v in zvals), sum(zvals)**2)
                    right = sum(F(num,total**2)
                                *hypergeom(a,c1,i)/hypergeom(n1,c1,i)
                                *hypergeom(b,c2,j)/hypergeom(n2,c2,j)
                                for (i,j), num in counts.items())
                    assert left == right
                    checks += 1
    print("family laws, exact second moment comparisons:", families, checks)


def check_unions():
    """All 3-uniform hypergraphs on five labelled vertices and all samples."""
    n = 5
    edges = masks(n, 3)
    sets = [masks(n, k) for k in range(n+1)]
    identities = deletions = survivors = 0
    for code in range(1 << len(edges)):
        forbidden = [e for i, e in enumerate(edges) if code >> i & 1]
        legal = [all(x & e != e for e in forbidden) for x in range(1 << n)]
        for sample in range(1 << n):
            size = sample.bit_count()
            rows = [[x for x in row if legal[x] and x & sample == x] for row in sets]
            for k in range(1, size+1):
                row = rows[k]
                freq = Counter(k-(x & y).bit_count() for x in row for y in row
                               if legal[x | y])
                for s in range(k+1):
                    count = len(rows[k+s]) if k+s <= size else 0
                    assert freq[s] == count*comb(k+s, s)*comb(k, s)
                    identities += 1
                for h in (1, 2):
                    # Two rational size profiles, both at least 1/5.
                    limit = {b: (b//5 if h == 1 else max(b//5, (b*b)//(2*k)))
                             for b in range(h, k+1)}
                    keep = []
                    for x in row:
                        if not any((y & ~x).bit_count() in limit and
                                   (x & ~y).bit_count() <= limit[(y & ~x).bit_count()]
                                   for j in range(k+1, size+1) for y in rows[j]):
                            keep.append(x)
                    bound = sum(len(rows[k+b-t])*comb(k+b-t, b)
                                *comb(size-k-b+t, t)
                                for b in limit for t in range(limit[b]+1)
                                if k+b-t <= size)
                    assert len(row)-len(keep) <= bound
                    deletions += 1
                    for x, y in product(keep, repeat=2):
                        u = x | y
                        # At most one triple fits disjointly on five vertices.
                        nu = int(not legal[u])
                        diff = y & ~x
                        for b in range(h, diff.bit_count()+1):
                            for part in sets[b]:
                                if part & diff != part:
                                    continue
                                tau = k-max(j for j in range(k+1)
                                            if any(z & x == z and legal[z | part]
                                                   for z in rows[j]))
                                assert tau > limit[b]
                        if diff.bit_count() > 2*h:
                            assert 11*nu >= diff.bit_count()
                        survivors += 1
    print("union identities, loss bounds, retained pairs:", identities, deletions, survivors)


def check_exchange():
    """Two 9-sets share three sites. Triple i uses private i on each side
    and a specified shared site. The two directions are symmetric."""
    passed = failed = checks = 0
    for labels in product(range(3), repeat=6):
        # On the first side, bits 0..5 are private and 6..8 shared.
        pairs = [(1 << i) | (1 << (6+j)) for i, j in enumerate(labels)]
        tau = {}
        nu = 0
        for part in range(1, 64):
            constraints = [p for i, p in enumerate(pairs) if part >> i & 1]
            b = part.bit_count()
            if sum(p.bit_count() for p in constraints) == sum(
                    any(p >> i & 1 for p in constraints) for i in range(9)):
                nu = max(nu, b)
            tau[part] = min(z.bit_count() for z in range(512)
                            if all(z & p for p in constraints))
            assert tau[part] == len({j for i, j in enumerate(labels) if part >> i & 1})
            checks += 1
        assert nu == len(set(labels))
        for numerator in (1, 2, 3):
            if all(5*t > numerator*x.bit_count() for x, t in tau.items()):
                assert 4*nu >= 6 or (10+numerator)*nu >= 6*numerator
                passed += 1
            else:
                failed += 1
    assert passed and failed
    print("exchange costs, accepted and rejected profiles:", checks, passed, failed)


def check_common_layer():
    """Two cells in a six-point universe, with all possible omission counts."""
    checks = 0
    for a in range(7):
        first = (1 << a)-1
        for u in range(64):
            m = ((u & first).bit_count(), (u & ~first).bit_count())
            for c in product(*(range(t+1) for t in m)):
                row = [x for x in masks(6, sum(c)) if x & u == x
                       and (x & first).bit_count() == c[0]]
                observed = sum(x | y == u for x in row for y in row)
                expected = 1
                for total, kept in zip(m, c):
                    expected *= comb(total, total-kept)*comb(kept, total-kept)
                assert observed == expected
                checks += 1
    print("cell-wise union decompositions:", checks)


def check_insertions():
    """Compare the exact coefficients of the derivative, treating every
    sample log weight as a separate variable. Also check the joint tilt.
    """
    n = 4
    samples = list(range(1 << n))
    bits = [1 << i for i in range(n)]
    size = [x.bit_count() for x in samples]
    sub = [[x for x in samples if x & r == x] for r in samples]
    states = inserts = comparisons = families = 0
    for code in range(1, 1 << 16, 2):
        legal = {r for r in samples if (code >> r) & 1}
        if any(any(x not in legal for x in sub[r]) for r in legal):
            continue
        families += 1
        for k in range(1, n+1):
            permitted = {x for x in legal if size[x] <= k}
            rows = [[x for x in sub[r] if x in permitted] for r in samples]
            for p, t, z in [(F(1, 5), F(1, 3), 2), (F(1, 2), F(3, 4), 11)]:
                y = z*p/t
                mass = [y**size[x] / z**k for x in samples]
                W = [sum(mass[x] for x in row) for row in rows]
                wt = [t**m*(1-t)**(n-m) for m in size]
                full = sum((z*p)**size[x] for x in permitted)/z**k
                assert sum(w*r for w, r in zip(W, wt)) == full
                deriv = [wt[r]*(size[r]/t-(n-size[r])/(1-t)) for r in samples]
                coeff = [F(0) for r in samples]
                explicit = posterior = F(0)
                joint = Counter()
                for r in samples:
                    explicit += (wt[r]/(t*W[r]))*sum(mass[x]*size[x] for x in rows[r])
                    for x in rows[r]:
                        joint[x] += wt[r]*mass[x]
                    for bit in bits:
                        if bit & r:
                            continue
                        plus = r | bit
                        background = wt[r]/(1-t)
                        coeff[plus] += background
                        coeff[r] -= background
                        odds = W[plus]/W[r]-1
                        can_add = sum(mass[x] for x in rows[r] if x | bit in permitted)
                        assert odds == y*can_add/W[r] and 0 <= odds <= y
                        included = sum(mass[x] for x in rows[plus] if x & bit)
                        assert odds/(1+odds) == included/W[plus]
                        for s in (F(1, 7), F(1)):
                            assert s*odds/(1+s*odds) == s*included/(W[r]+s*included)
                        posterior += background*odds/(1+odds)
                        inserts += 1
                assert coeff == deriv and posterior == explicit
                assert all(joint[x] == (z*p)**size[x]/z**k for x in permitted)
                for r in samples:
                    gap = k-max(size[x] for x in rows[r])
                    def endpoint(activity):
                        return sum(F(1, activity**(k-size[x])) for x in rows[r])
                    assert F(1, 11**gap) <= endpoint(11) <= endpoint(2)*F(2, 11)**gap
                    comparisons += 1
                states += 1
    assert families == 167
    print("flow laws, derivative tests, insertions, two-weight bounds:",
          families, states, inserts, comparisons)


def check_flow_integral():
    """Independent numerical integration including sites with large odds."""
    from math import log, log1p
    def simpson(f, a, b, m=1024):
        step = (b-a)/m
        return step/3*(f(a)+f(b)+sum((2 if j % 2 == 0 else 4)*f(a+j*step)
                                      for j in range(1, m)))
    n = 5
    samples = list(range(1 << n))
    size = [x.bit_count() for x in samples]
    err = 0.
    trials = 0
    for forbidden in [(), (7, 28), (3, 6, 12, 24), (1, 14, 26)]:
        for k, p, z in [(2, 0.25, 3.), (4, 0.45, 19.)]:
            rows = [[x for x in samples if x & r == x and size[x] <= k
                     and all(x & e != e for e in forbidden)] for r in samples]
            def partition(t):
                return [sum((z*p/t)**size[x] for x in row) for row in rows]
            def flow(t):
                w = partition(t)
                def contribution(r, bit):
                    ratio = w[r | bit]/w[r]
                    return log(ratio) + 1/ratio - 1
                return sum(t**size[r]*(1-t)**(n-1-size[r])*contribution(r, 1 << i)
                           for r in samples for i in range(n) if not r & (1 << i))
            initial = log(partition(1.)[-1])
            endpoint = sum(p**size[r]*(1-p)**(n-size[r])*log(w)
                           for r, w in enumerate(partition(p)))
            err = max(err, abs(initial-endpoint-simpson(flow, p, 1.)))
            trials += 1
    for odds in (0., 0.03, 1., 4., 20.):
        direct = simpson(lambda s: s*(odds/(1+s*odds))**2, 0., 1., 8192)
        err = max(err, abs(direct-log1p(odds)+odds/(1+odds)))
        trials += 1
    # Integrate the rescaled one-site experiment in U and S independently.
    n, p, k, z = 3, 0.5, 2, 3.
    rows = [[x for x in range(8) if x & r == x and x.bit_count() <= k
             and x & 3 != 3] for r in range(8)]
    def scalar_second(u):
        t = p/u
        w = [sum((z*u)**x.bit_count() for x in row) for row in rows]
        mean = 0.
        for i in range(n):
            for r in range(8):
                if r & (1 << i):
                    continue
                odds = w[r | (1 << i)]/w[r]-1
                def response_sq(s):
                    return 2*s*(n*t/k*odds/(1+s*odds))**2
                b = r.bit_count()
                mean += t**b*(1-t)**(n-1-b)*simpson(response_sq, 0., 1., 256)
        return mean/n/(1-p)
    second = simpson(scalar_second, p, 1., 256)
    endpoint = sum(p**r.bit_count()*(1-p)**(n-r.bit_count())
                   *log(sum(z**x.bit_count() for x in row))
                   for r, row in enumerate(rows))
    initial = log(sum((z*p)**x.bit_count() for x in rows[-1]))
    err = max(err, abs((1-p)*k*k/(2*n*p)*second - (initial-endpoint)))
    trials += 1
    assert err < 1e-8
    print("numerical integrals, max absolute discrepancy:", trials, err)


def check_planting():
    """Compare the planted law with the size-biased null on a 3 by 3 grid."""
    sites = [(i, j) for i in range(3) for j in range(3)]
    def collinear(a, b, c):
        x, y = sites[a]
        u, v = sites[b]
        r, s = sites[c]
        return (x-u)*(y-s) == (x-r)*(y-v)
    triples = [sum(1 << x for x in t) for t in combinations(range(9), 3)
               if collinear(*t)]
    samples = list(range(512))
    comparisons = 0
    for k in (3, 4, 5, 6):
        legal = [x for x in masks(9, k) if all(x & t != t for t in triples)]
        assert legal
        for size in [None] + list(range(k, 10)):
            if size is None:
                p = F(1, 3)
                base = {s: p**s.bit_count()*(1-p)**(9-s.bit_count()) for s in samples}
            else:
                base = {s: F(1,comb(9,size)) for s in masks(9,size)}
            count = {s: sum(x & s == x for x in legal) for s in base}
            mean = sum(base[s]*count[s] for s in base)
            planted = Counter()
            for x in legal:
                valid = [s for s in base if x & s == x]
                normalizer = sum(base[s] for s in valid)
                for s in valid:
                    planted[s] += base[s]/(normalizer*len(legal))
            for s in base:
                assert planted[s] == base[s]*count[s]/mean
                comparisons += 1
            assert sum(planted.values()) == 1
    print("planted sample likelihood comparisons:", comparisons)


def check_coloured():
    """Check the line charge in Section 10 using exact conditional counts."""
    from collections import defaultdict
    from itertools import permutations
    pts = list(product(range(3), repeat=2))
    lines = []
    for x, y, z in combinations(range(9), 3):
        a, b, c = pts[x], pts[y], pts[z]
        if (b[0]-a[0])*(c[1]-a[1]) == (c[0]-a[0])*(b[1]-a[1]):
            lines.append((x, y, z))
    assert len(lines) == 8
    legal = [x for x in combinations(range(9), 3) if x not in lines]
    triples = {tuple(sorted(line)) for line in lines}
    # Values 1, 2, 3 are membership masks for X only, Y only, and both.
    pairs = prefixes = witnesses = cubic = shift = 0
    for z in range(4):
        K = 6-z
        counts = Counter()
        for X, Y in product(legal, repeat=2):
            if len(set(X) & set(Y)) != z:
                continue
            union = tuple((x, (x in X)+2*(x in Y)) for x in sorted(set(X)|set(Y)))
            pairs += 1
            for size in range(K+1):
                counts.update(combinations(union, size))
        # For unordered prefix H, next-point weights are completion counts
        # of H+a. The normalizing sum is (K-|H|) times completions of H.
        succ = defaultdict(dict)
        for H, number in counts.items():
            for i, a in enumerate(H):
                succ[H[:i]+H[i+1:]][a] = number
        for H, row in succ.items():
            assert sum(row.values()) == (K-len(H))*counts[H]
            if not 1 <= len(H) <= K-2:
                continue
            prefixes += 1
            # Check independent predictions against true joint support.
            direct = Counter()
            for u, v in permutations(row, 2):
                if u[0] == v[0] or not u[1] & v[1]:
                    continue
                for a in H:
                    if a[1] & u[1] & v[1] and tuple(sorted((a[0], u[0], v[0]))) in triples:
                        assert counts[tuple(sorted(H+(u,v)))] == 0
                        direct[a] += row[u]*row[v]
                        witnesses += 1
            # Recover that mass by inclusion-exclusion, using the unique anchor.
            via_lines = Counter()
            for line in lines:
                anchors = [a for a in H if a[0] in line]
                if len(anchors) != 1:
                    continue
                a, = anchors
                b, c = (x for x in line if x != a[0])
                for mask, sign in ((1,1),(2,1),(3,-1)):
                    if a[1] & mask != mask:
                        continue
                    via_lines[a] += 2*sign*sum(row.get((b,j),0) for j in (1,2,3)
                                              if j & mask == mask)*sum(
                        row.get((c,j),0) for j in (1,2,3) if j & mask == mask)
            assert direct == via_lines
            # Removing each anchor recovers the same transition by Bayes.
            for i, a in enumerate(H):
                pred = H[:i]+H[i+1:]
                assert succ[pred][a] == counts[H]
                assert F(succ[pred][a],sum(succ[pred].values())) == F(
                    counts[H],(K-len(pred))*counts[pred])
                shift += 1
    assert pairs == len(legal)**2 and witnesses > 0
    for u,x,y in product(range(21), repeat=3):
        for c in range(min(x,y)+1):
            assert x**3+y**3-c**3 >= (2*u**3-u*u*c
                         -3*u*u*(max(u-x,0)+max(u-y,0)))
            cubic += 1
    print(f'coloured pairs={pairs}, prefixes={prefixes}, exclusions={witnesses}, '
          f'anchor reversals={shift}, cubic bounds={cubic}')


def check_allocations():
    """Exhaust small ordered triple systems, all cuts and two line groups."""
    from functools import lru_cache
    from itertools import combinations_with_replacement
    cells = range(3)
    types = list(combinations_with_replacement(cells, 3))
    cuts = [set(i for i in cells if mask & (1 << i)) for mask in range(8)]

    @lru_cache(None)
    def assign(supplies, capacity):
        if not supplies:
            return True
        for i in set(supplies[0]):
            if capacity[i]:
                new = list(capacity)
                new[i] -= 1
                if assign(supplies[1:], tuple(new)):
                    return True
        return False

    good = bad = 0
    for mask in range(1 << len(types)):
        supply = tuple(t for i,t in enumerate(types) if mask & (1 << i))
        load = [sum(set(t) <= A for t in supply) for A in cuts]
        for capacity in product(range(4), repeat=3):
            feasible = all(r <= sum(capacity[i] for i in A)
                           for A, r in zip(cuts, load))
            assert feasible == assign(supply, capacity)
            good += feasible
            bad += not feasible
    # Test the split cubic inequality by allocating each ordered index triple amongst
    # positions with varying rational fractions (denominator six).
    tests = 0
    for u in product(range(4), repeat=2):
        B = [0,0]
        for t in product(range(2),repeat=3):
            weights = [1,2,3]
            if t[1]:
                weights.reverse()
            if t[0]:
                weights = [6,0,0]
            for i in range(3):
                B[t[i]] += weights[i]*u[t[(i+1)%3]]*u[t[(i+2)%3]]
        assert sum(m*b for m,b in zip(u,B)) == 6*sum(u)**3
        for x,y in product(product(range(4),repeat=2),repeat=2):
            error = sum(abs(u[i]-x[i])+abs(u[i]-y[i]) for i in range(2))
            for c in product(*(range(min(x[j],y[j])+1) for j in range(2))):
                lhs = 6*(sum(x)**3+sum(y)**3-sum(c)**3)
                rhs = (12*sum(u)**3-sum(m*b for m,b in zip(c,B))
                       -36*sum(u)**2*error)
                assert lhs >= rhs
                tests += 1
    print(f'triple allocation feasible={good}, infeasible={bad}, split cubics={tests}')


def check_grid_mixing():
    """Exact periodic character bound and conversion to line sums."""
    from math import gcd
    n = 6
    points = list(product(range(n), repeat=2))
    weights = {r: sum(gcd(i, r) == 1 for i in range(1, r+1))
               for r in (2, 3, 6)}
    # Characters shared by several moduli must be identified before charging.
    cost = Counter()
    for r, w in weights.items():
        for i, j in product(range(r), repeat=2):
            cost[F(i, r), F(j, r)] += F(w, r*r)
    total = cost.pop((0, 0))
    loss = max(cost.values())
    assert len(cost) == n*n-1 and 0 < loss < total
    lines = {}
    pairs = 0
    for a, b in combinations(points, 2):
        dx, dy = b[0]-a[0], b[1]-a[1]
        g = gcd(dx, dy)
        height = max(abs(dx), abs(dy))//g
        assert sum(w for r, w in weights.items() if not g % r) <= g
        assert height*g <= n
        key = (dx//g, dy//g, (dx*a[1]-dy*a[0])//g)
        lines.setdefault(key, set()).update((a, b))
        pairs += 1
    assert sum(comb(len(l), 2) for l in lines.values()) == pairs
    cases = 0
    for periodic in (True, False):
        for mask in range(512):
            selected = {a for i, a in enumerate(points)
                        if (mask >> (3*(a[0] % 3)+a[1] % 3 if periodic
                                    else (i*i+3*a[0]+2*a[1]) % 9)) & 1}
            bound = len(selected)*(n*n-len(selected))*(total-loss)
            crossing = 0
            for r, w in weights.items():
                c = Counter((i % r, j % r) for i, j in selected)
                crossing += w*sum(h*((n//r)**2-h) for h in c.values())
            line, mixed, norm, gap = F(0), 0, F(0), 0
            for (i, j, _), sites in lines.items():
                h = max(abs(i), abs(j))
                v = len(sites & selected)
                u = len(sites)-v
                line += F(n*v*u, h)
                mixed += (u+v)*v*u
                norm += F(n*n*min(u, v), h*h)
                gap += (u+v)**2*v-v**3
            assert bound <= crossing <= line
            assert line**2 <= mixed*norm and gap >= mixed
            cases += 1
    print(f'Grid mixing: {cases} splits, {pairs} pair charges, {len(cost)} frequencies')


def check_gap_cost():
    """Line inequality with clipping, cubic tangent, and threshold dual."""
    cases = dual = 0
    for x, y, u in product(range(9), repeat=3):
        for c in range(min(x, y)+1):
            h = min(c, u)
            assert x**3+y**3-c**3 >= 2*u**3-h**3-3*u*u*(max(0,u-x)+max(0,u-y))
            for g in range(u+1):
                assert h**3 <= 3*g*g*c-2*g**3+(h-g)**2*(h+2*g)
                cases += 1
    for weights in product(range(3), repeat=4):
        caps = list(product(*(range(w+1) for w in weights)))
        for costs in product(range(3), repeat=4):
            exact = [-1]*(1+sum(weights))
            for v in caps:
                exact[sum(v)] = max(exact[sum(v)], sum(x*y for x, y in zip(v, costs)))
            for m, val in enumerate(exact):
                assert val == min(m*t+sum(w*max(0,y-t) for w, y in zip(weights,costs))
                                  for t in (0,)+costs)
                dual += 1
    print(f'Clipped tangent: {cases}, threshold dual: {dual}')


def check_slice_noise():
    """Evaluate the retain-and-refill operator on harmonic products."""
    tests = links = 0
    for n in range(2, 10):
        for p in range(1, n//2+1):
            sets = list(masks(n, p))
            for keep in range(p+1):
                # Number of possible common retained cores for each ordered pair.
                counts = [[comb((s & t).bit_count(), keep) for t in sets] for s in sets]
                den = comb(p, keep)*comb(n-keep, p-keep)
                assert all(sum(row) == den for row in counts)
                links += sum(sum(row) for row in counts)
                for j in range(p+1):
                    val = []
                    for s in sets:
                        z = 1
                        for i in range(j):
                            z *= ((s >> i) & 1)-((s >> (i+j)) & 1)
                        val.append(z)
                    assert any(val)
                    eig = F(comb(keep, j)*comb(n-p, j), comb(p, j)*comb(n-keep, j))
                    assert eig >= 0
                    for s0, row in enumerate(counts):
                        assert sum(a*b for a, b in zip(row, val)) == den*eig*val[s0]
                        tests += 1
    print(f'Slice eigenfunction checks: {tests}, ordered transitions with cores: {links}')


def check_sharp():
    """Check the two tangents and the distributional shortening argument."""
    from itertools import permutations
    from functools import lru_cache

    tangents = moves = norms = 0
    for u, c, r, v in product(range(13), repeat=4):
        x, y = c+r, c+v
        cost = x**3+y**3-c**3
        assert cost >= 3*u*u*(x+y)-4*u**3-16*u*min(c,u)**2
        assert cost >= 3*u*u*(x+y-c)-2*u**3-16*u*(min(r,u)**2+min(v,u)**2)
        tangents += 2

    for n, k in [(4, 3), (5, 3), (6, 5)]:
        family = masks(n, k)
        for bits in range(1,1 << len(family)):
            selected = [x for i,x in enumerate(family) if bits >> i & 1]
            weights = {x: 1+(x % 5) for x in selected}
            total = sum(weights.values())
            mass = [sum(weights[x] for x in selected if x >> i & 1) for i in range(n)]
            assert sum(p*p for p in mass) == sum(
                weights[x]*weights[y]*(x & y).bit_count()
                for x in selected for y in selected)
            norms += 1
            for t in range(1,k):
                short = [y for y in masks(n,k-t) if any(y & x == y for x in selected)]
                for S in range(1 << n):
                    count = sum(y & S == y for y in short)
                    if 2*count*comb(n,t)*max(weights.values()) < total:
                        assert 2*sum(p for i,p in enumerate(mass)
                                     if not (S >> i & 1)) >= t*total
                    moves += 1

    # A non-uniform exchangeable order. The matching of the unordered
    # configuration varies with the full configuration. Check both
    # private colours and two distinct possible common sites.
    configs = []
    for a,b,c in product(range(3), repeat=3):
        blocks = [sorted(set(range(3*j,3*j+3))-{3*j+z})
                  for j,z in enumerate((a,b,c))]
        matches = [frozenset(block[(h+j*a+b*c)%2] for j,block in enumerate(blocks))
                   for h in (0,1)]
        configs.append((tuple(sorted(matches[0]|matches[1])),
                        matches,1+(a+2*b+3*c)%7))
    K = 6
    @lru_cache(None)
    def mass_containing(subset):
        return sum(w for config,_,w in configs if subset.issubset(config))

    @lru_cache(None)
    def pred(pre,x):
        return F(mass_containing(pre|{x}), (K-len(pre))*mass_containing(pre))

    @lru_cache(None)
    def ratio(pre,x,y):
        return pred(pre|{x},y)/pred(pre,y)

    # Integrate over unordered prefixes. A given set of i-1 prefix
    # sites has (i-1)! orders and each triple has (K-i-2)! tails.
    from math import factorial
    totals = Counter()
    factorizations = witnesses = checks = 0
    cuts = [F(1),F(5,4),F(3,2),F(2),F(3)]
    for config, matching, weight in configs:
        for i in range(1,K-1):
            for pre_tuple in combinations(config,i-1):
                pre = frozenset(pre_tuple)
                mult = weight*factorial(i-1)*factorial(K-i-2)
                for x,y,z in permutations(set(config)-pre,3):
                    ratio1,ratio2,ratio3 = ratio(pre,x,y),ratio(pre,x,z),ratio(pre|{x},y,z)
                    true_prob = F(mass_containing(pre|{x,y,z}),
                                  mass_containing(pre)*(K-i+1)*(K-i)*(K-i-1))
                    independent = pred(pre,x)*pred(pre,y)*pred(pre,z)
                    assert true_prob == independent*ratio1*ratio2*ratio3
                    factorizations += 1
                    witness = frozenset((x,y,z)) in matching
                    witnesses += witness
                    for cut in cuts:
                        for j,value in enumerate((ratio1,ratio2,ratio3)):
                            if value > cut:
                                totals[i,cut,j,0] += mult
                                if witness:
                                    totals[i,cut,j,1] += mult
                                    totals[i,cut,j,2] += mult*(i if j==2 else K-i-1)
    strict = 0
    for i,cut,j in product(range(1,K-1),cuts,range(3)):
        assert totals[i,cut,j,2] <= totals[i,cut,j,0]
        strict += 0 < totals[i,cut,j,2] < totals[i,cut,j,0]
        checks += 1
    assert strict
    loadtests = factortests = nonzero = 0
    for r in [4,5,6]:
        left,right = Counter(),Counter()
        # Integer weights in quarter units, with arbitrary overlapping edges.
        D2 = 0
        data = []
        for config,_,weight in configs:
            edges = {frozenset(e):1+((sum(e)**2+sum(config))%4)
                     for e in combinations(config,r)}
            D2 = max(D2,max(sum(v for E,v in edges.items() if x in E and y in E)
                            for x,y in combinations(config,2)))
            data.append((config,edges,weight))
        for config,edges,weight in data:
            for i in range(K-r+1):
                mult = weight*factorial(i)*factorial(K-i-r)
                for prefix in combinations(config,i):
                    pre = frozenset(prefix)
                    for tup in permutations(set(config)-pre,r):
                        now = pre
                        ratios = F(1)
                        for a,x in enumerate(tup):
                            for b in range(a+1,r):
                                R = ratio(now,x,tup[b])
                                ratios *= R
                                if R > F(5,4):
                                    left[i,a,b] += mult*edges[frozenset(tup)]
                                    right[i,a,b] += mult*D2
                            now = now|{x}
                        exact = F(mass_containing(now)*factorial(K-i-r),
                                  mass_containing(pre)*factorial(K-i))
                        for x in tup:
                            exact /= pred(pre,x)
                        assert ratios == exact
                        factortests += 1
        for i in range(K-r+1):
            for a,b in combinations(range(r),2):
                denom = (factorial(i+a)//factorial(i)) * (
                    factorial(K-i-a-2)//factorial(K-i-r))
                assert left[i,a,b]*denom <= factorial(r-2)*right[i,a,b]
                nonzero += left[i,a,b] > 0
                loadtests += 1
    assert nonzero
    print('Weighted ranks 4-6, factorizations, pair bounds, nonzero:',
          factortests,loadtests,nonzero)
    print('Sharp tangents, squared norms, shortening checks:', tangents,norms,moves)
    print('Triple factorizations, marked triples, partner bounds, strict positive cases:',
          factorizations,witnesses,checks,strict)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_sharp()
    check_grid_mixing()
    check_gap_cost()
    check_slice_noise()
    check_correction()
    check_intersection()
    check_unions()
    check_exchange()
    check_common_layer()
    check_insertions()
    check_flow_integral()
    check_coloured()
    check_allocations()
    check_planting()
