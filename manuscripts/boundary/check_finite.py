"""Exact finite checks for Boundary isolation and anti-concentration.
Run with python -B check_finite.py (Python 3.10+). No external packages.
These are identities on finite grids, not checks of asymptotic error terms.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, gcd


def require(condition, *case):
    if not condition:
        raise ArithmeticError(case)


def line_counts(points, x):
    rays = Counter()
    for y in points:
        a, b = y[0] - x[0], y[1] - x[1]
        d = gcd(a, b)
        if d:
            rays[a // d, b // d] += 1
    lines = Counter()
    for v, m in rays.items():
        lines[max(v, (-v[0], -v[1]))] += m
    return rays, lines


def verify_rays(n):
    points = list(product(range(n), repeat=2))
    phi = [sum(gcd(j, d) == 1 for j in range(1, d + 1)) for d in range(n + 1)]
    for x in points:
        rays, _ = line_counts(points, x)
        rhs = sum(phi[d] * (sum((a-x[0]) % d == (b-x[1]) % d == 0
                                for a, b in points) - 1) for d in range(2, n+1))
        require(sum(comb(m, 2) for m in rays.values()) == rhs, n, x, 'rays')


def collinear(x, y, z):
    return ((x[0]-y[0]) * (x[1]-z[1]) == (x[1]-y[1]) * (x[0]-z[0]))


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask -= b


def verify_subsets(n):
    points = list(product(range(n), repeat=2))
    N = n*n
    edges = [sum(1 << i for i in t) for t in combinations(range(N), 3)
             if collinear(*(points[i] for i in t))]
    # Compute the rank recursively using a forbidden triple. Removing
    # one of its three bits always produces a smaller integer mask.
    rank = bytearray(1 << N)
    core = [0] * (1 << N)
    iso = [0] * (N+1)
    births = [0] * (N+1)
    by_site = [[0] * (N+1) for x in points]
    incident = [[e ^ (1 << i) for e in edges if (e >> i) & 1] for i in range(N)]
    for S in range(1 << N):
        m = S.bit_count()
        covered = edge = 0
        for e in edges:
            if S & e == e:
                covered |= e
                edge = e
        rank[S] = m if not edge else max(rank[S ^ b] for b in bits(edge))
        core[S] = covered
        free = S ^ covered
        require(rank[S] == free.bit_count()+rank[covered], n, S, 'rank')
        iso[m] += free.bit_count()
        for b in bits(free):
            by_site[b.bit_length()-1][m] += 1
        # Count successful one-step extensions directly from predecessor sets.
        for b in bits(((1 << N)-1) ^ S):
            if all(S & pair != pair for pair in incident[b.bit_length()-1]):
                births[m+1] += 1
    for i, x in enumerate(points):
        # The coefficient of z^m in z product_v (1+m_v z) counts
        # exactly the size-m sets in which x is present and isolated.
        coeff = [0, 1] + [0] * (N-1)
        for d in line_counts(points, x)[1].values():
            for k in range(N, 1, -1):
                coeff[k] += d * coeff[k-1]
        require(coeff == by_site[i], n, i, 'pencil')
    for m in range(1, N+1):
        # births[m] / (C(N,m-1)*(N-m+1)) = E I(S_m)/m
        require(births[m]*comb(N, m)*m == iso[m]*comb(N, m-1)*(N-m+1),
                n, m, 'arrival')
    if n >= 3:
        verify_relaxed(n, edges, rank)
    moves = verify_moves(N, edges, rank, core, True)
    print(f'n={n} exchanges={moves} triples={len(edges)} sets={1<<N} full_rank={rank[-1]} '
          f'sum_I_by_size={iso}')




def verify_relaxed(n, edges, rank):
    """Finite test of the directed comparison with marks that can fail.

    On small grids use a boundary strip of one column. A triple through
    the anchor is ignored only when both partners lie strictly to its
    right and the slope has magnitude at most one. These parameters
    exercise the finite identities, not the asymptotic sector estimates.
    """
    N = n*n
    full = (1 << N)-1
    anchors = (1 << n)-1
    allowed = {}
    rejected = {}
    for x in bits(anchors):
        v = x.bit_length()-1
        allowed[x], rejected[x] = [], []
        for e in edges:
            if not (x & e):
                continue
            pair = e ^ x
            ok = True
            for y in bits(pair):
                a, b = divmod(y.bit_length()-1, n)
                ok &= a > 0 and abs(b-v) <= a
            (allowed[x] if ok else rejected[x]).append(pair)

    mark = [0] * (1 << N)
    optimum = [0] * (1 << N)
    for S in range(1 << N):
        mark[S] = sum(x for x in bits(anchors)
                      if all(S & pair != pair for pair in rejected[x]))
        optimum[S] = S if rank[S] == S.bit_count() else next(
            optimum[S ^ y] for y in bits(S) if rank[S ^ y] == rank[S])
    J = [(S & mark[S]).bit_count() for S in range(1 << N)]
    incoming = [0] * (1 << N)
    net, failed, degree = Counter(), Counter(), Counter()
    drops, rises, total = 0, 0, 0
    for S in range(1 << N):
        m, k, T = S.bit_count(), rank[S], optimum[S]
        candidates = mark[S] & (full ^ S)
        blocked = sum(x for x in bits(candidates)
                      if any(T & pair == pair for pair in allowed[x]))
        loads = Counter()
        for x in bits(candidates):
            partners = 0
            for pair in allowed[x]:
                if pair & S == pair:
                    partners |= pair
            loads.update(bits(partners))
        require(blocked.bit_count() <= sum(loads[y] for y in bits(T)),
                n, S, 'endpoint bound')
        out = bad = 0
        for y in bits(S):
            P = S ^ y
            for x in bits(mark[P] & (full ^ S)):
                A = P | x
                out += 1
                incoming[A] += 1
                change = rank[A]-k
                require(abs(change) <= 1, S, A, 'rank exchange')
                bad += change != 1
                drops += change == -1
                rises += change == 1
                if (x & candidates) and not (x & blocked or y & T):
                    require(change == 1, n, S, A, 'sufficient move')
        require(bad <= out-m*candidates.bit_count()+k*candidates.bit_count()
                + m*blocked.bit_count(), n, S, 'failure cost')
        net[m, k] += (N-m)*J[S]-out
        degree[m, k] += out
        failed[m, k] += bad
        total += out
    for S, count in enumerate(incoming):
        require(count == (N-S.bit_count())*J[S], n, S, 'mark balance')
    for m in range(N+1):
        cut = 0
        for k in range(m, -1, -1):
            require(0 <= degree[m, k]-cut <= failed[m, k]+failed[m, k+1],
                    n, m, k, 'two-sided cut')
            cut += net[m, k]
        require(cut == 0, n, m, 'total balance')
    require(drops > 0 and rises > 0, n, 'nontrivial tests')
    print(f'Relaxed n={n} exchanges={total} +1={rises} '
          f'0={total-rises-drops} -1={drops}')


def verify_moves(N, edges, rank, core, is_grid):
    """Count all directed exchanges independently of the incoming formula."""
    all_pts = (1 << N) - 1
    incoming = [0] * (1 << N)
    # Work at each size m with the common denominator N-m cleared.
    moment_I = Counter()
    moment_R = Counter()
    net = Counter()
    up = Counter()
    low = Counter()
    high = Counter()
    total = 0
    for S in range(1 << N):
        m, k = S.bit_count(), rank[S]
        u = [x for x in bits(all_pts ^ S) if not (x & core[S | x])]
        for x in u:
            require(core[S | x] == core[S] and rank[S | x] == k+1, S, x, 'add')
        I = (S ^ core[S]).bit_count()
        moment_I[m] += (N-m)*I*I
        moment_R[m] += (N-m)*I*(k-I)
        diff = out = rises = 0
        for y in bits(S):
            T = S ^ y
            after = (T ^ core[T]).bit_count()
            diff += abs(after-I)
            allowed = sum(not (core[T | x] & x) for x in bits(all_pts ^ T))
            allowed -= int(not (core[S] & y))
            moment_I[m] -= allowed*(after+1)
            moment_R[m] -= allowed*(rank[T]-after)
            for x in bits(all_pts ^ S):
                A = T | x
                if x & core[A]:
                    continue
                out += 1
                incoming[A] += 1
                require(rank[A] == 1+rank[T] and k <= rank[A] <= k+1,
                        S, A, 'exchange')
                rises += rank[A]-k
        if is_grid:
            once = twice = 0
            for e in edges:
                if S & e == e:
                    twice |= once & e
                    once |= e
            J = (once ^ twice).bit_count()
            require(diff <= I+2*J, S, 'deletion')
        require(out >= m*len(u) and (m-k)*len(u) <= rises <= out, S, 'bounds')
        low[m, k] += (m-k)*len(u)
        up[m, k] += rises
        high[m, k] += out
        total += out
        net[m, k] += (N-m)*I-out
    for S, count in enumerate(incoming):
        require(count == (N-S.bit_count())*(S ^ core[S]).bit_count(), S, 'incoming')
    for m in range(N+1):
        require(moment_I[m] == moment_R[m] == 0, m, 'weighted moments')
        cut = 0
        for k in range(m, -1, -1):
            require(low[m, k] <= cut == up[m, k] <= high[m, k], m, k, 'cut')
            cut += net[m, k]
        require(cut == 0, m, 'balance')
    return total


def verify_hereditary():
    # Every nonempty hereditary family is specified by an antichain of
    # nonempty minimal forbidden subsets. Include singleton constraints.
    N = 4
    nfamilies = moves = 0
    for mask in range(1 << ((1 << N) - 1)):
        edges = [x for x in range(1, 1 << N) if mask & (1 << (x-1))]
        if any((a & b) in (a, b) for a, b in combinations(edges, 2)):
            continue
        nfamilies += 1
        core = [0] * (1 << N)
        for S in range(1 << N):
            for e in edges:
                if S & e == e:
                    core[S] |= e
        rank = [max(T.bit_count() for T in range(1 << N)
                    if T & S == T and not core[T]) for S in range(1 << N)]
        moves += verify_moves(N, edges, rank, core, False)
    require(nfamilies == 167, 'family count')
    print(f'All {nfamilies} nonempty hereditary families on four points, '
          f'{moves} directed exchanges verified.')



def verify_affine(q, r):
    """Check affine planes over F3 and F4, including nontriple edges."""
    require(q in (3, 4), q)

    def add(x, y):
        return (x+y) % 3 if q == 3 else x ^ y

    def mul(x, y):
        if q == 3:
            return x*y % 3
        # Binary polynomial representatives modulo X^2+X+1.
        z = (x if y & 1 else 0) ^ (x << 1 if y & 2 else 0)
        return z ^ 7 if z & 4 else z

    N = q*q
    lines = [[q*x+add(mul(a, x), b) for x in range(q)]
             for a in range(q) for b in range(q)]
    lines += [[q*x+y for y in range(q)] for x in range(q)]
    pairs = Counter(pair for line in lines for pair in combinations(line, 2))
    require(len(pairs) == comb(N, 2) and set(pairs.values()) == {1}, q, 'lines')
    verify_permission_means([sum(1 << j for j in line) for line in lines], N, r)
    edges = [sum(1 << j for j in edge) for line in lines
             for edge in combinations(line, r)]
    core = [0] * (1 << N)
    rank = bytearray(1 << N)
    total = 0
    for S in range(1 << N):
        forbidden = 0
        for e in edges:
            if S & e == e:
                core[S] |= e
                forbidden = e
        total += (S ^ core[S]).bit_count()
        rank[S] = (max(rank[S ^ b] for b in bits(forbidden))
                   if forbidden else S.bit_count())
    # Sum of all free-point counts = 2^N times their Bernoulli(1/2) mean.
    pencil = sum(comb(q-1, j) for j in range(r-1))
    require(total == N*pencil**(q+1), q, r, 'exact mean')
    moves = verify_moves(N, edges, rank, core, False)
    print(f'Affine q={q} r={r} sets={1<<N} exchanges={moves} sum_I={total}')



def verify_permission_means(blocks, n, r):
    """Integrate the independent incidence permissions exactly at delta=1/3.

    All site masks are equally likely. Conditional on the site mask a
    mark needs one independent permission per saturated incident block.
    The two powers below clear all denominators in the single-site sums.
    """
    b = blocks[0].bit_count()
    incident = [[B for B in blocks if B & x] for x in bits((1 << n)-1)]
    d = len(incident[0])
    require(all(len(row) == d for row in incident), n, 'regularity')
    full = (1 << n)-1
    focus = blocks[0]
    fixed = sum(list(bits(focus))[:r-1])
    mark_sum = load_sum = 0
    for S in range(1 << n):
        cs = S & fixed == fixed
        for x in bits(S | ((focus ^ fixed) if cs else 0)):
            masked = S & ~x
            need = sum((B & masked).bit_count() >= r-1
                       for B in incident[x.bit_length()-1])
            if S & x:
                mark_sum += 3**(d-need)
            elif cs and focus & x:
                load_sum += 3**(d-need)
    den = 3 * (1 << (b-1))
    num = den - 2*sum(comb(b-1, i) for i in range(r-1, b))
    require(2*mark_sum*den**d == (1 << n)*3**d*n*num**d,
            n, r, 'permission mark mean')
    require(6*load_sum*den**(d-1) == (1 << (n-r+1))*3**d*(b-r+1)*num**(d-1),
            n, r, 'conditional block load')
    print(f'Permission means n={n} b={b} d={d} r={r} '
          f'mark_sum={mark_sum} load_sum={load_sum}')


def verify_permissions():
    """Every permission mask on the four stars of K4, with its edges as sites."""
    sites = list(combinations(range(4), 2))
    blocks = [sum(1 << i for i, pair in enumerate(sites) if v in pair)
              for v in range(4)]
    verify_permission_means(blocks, 6, 3)
    full = 63
    incidences = [(x, B) for B in blocks for x in bits(B)]
    legal = [T for T in range(64) if all(T & B != B for B in blocks)]
    opt = [max((T for T in legal if S & T == T), key=int.bit_count)
           for S in range(64)]
    rank = [T.bit_count() for T in opt]
    # Use an unchanging optimum of the original constraint for every mask.
    total = failed = drops = 0
    mark_sum = load_sum = 0
    focus = blocks[0]
    fixed = sum(list(bits(focus))[:2])
    for flags in range(1 << len(incidences)):
        mark = [full] * 64
        for i, (x, B) in enumerate(incidences):
            if not flags & (1 << i):
                for S in range(64):
                    if (S | x) & B == B:
                        mark[S] &= ~x
        incoming = [0] * 64
        for S in range(64):
            T = opt[S]
            vacancies = mark[S] & ~S
            mark_sum += (mark[S] & S).bit_count()
            if S & fixed == fixed:
                load_sum += (vacancies & focus).bit_count()
            load = sum((B & vacancies).bit_count() for B in blocks
                       if (B & T).bit_count() == 2)
            m = S.bit_count()
            out = bad = 0
            for y in bits(S):
                for x in bits(mark[S ^ y] & ~S):
                    target = S ^ y ^ x
                    incoming[target] += 1
                    out += 1
                    step = rank[target]-rank[S]
                    bad += step != 1
                    drops += step == -1
            require(bad <= out-m*vacancies.bit_count()+rank[S]*vacancies.bit_count()
                    + m*load, S, flags, 'permission failure weight')
            total += out
            failed += bad
        for S in range(64):
            require(incoming[S] == (6-S.bit_count())*(mark[S] & S).bit_count(),
                    S, flags, 'fixed permission balance')
    # At p=delta=1/2, f=7/8, E J=3 f^2, conditional E L=f/4.
    require(mark_sum*64 == (1 << 18)*3*49, 'exhaustive mark mean')
    require(load_sum*32 == (1 << 16)*7, 'exhaustive load mean')
    require(drops > 0 and failed > drops, 'nontrivial permission test')
    print(f'Permission masks=4096 states={1<<18} exchanges={total} '
          f'failures={failed} drops={drops}')


def verify_predecessor():
    """Check the two laws in (9.3) against every point-mass test of W."""
    from fractions import Fraction as Q
    pts = list(product(range(3), repeat=2))
    grid = [sum(1 << i for i in t) for t in combinations(range(9), 3)
            if collinear(*(pts[i] for i in t))]
    affine = [sum(1 << i for i in t) for t in combinations(range(9), 3)
              if all(sum(pts[i][a] for i in t) % 3 == 0 for a in range(2))]
    require(len(grid) == 8 and len(affine) == 12, "line models")
    checks = arrivals = 0
    for model, edges in (("grid", grid), ("affine", affine)):
        rank, free = {}, {}
        for s in range(512):
            covered = 0
            for edge in edges:
                if s & edge == edge:
                    covered |= edge
            free[s] = s ^ covered
            rank[s] = s.bit_count() if not covered else max(rank[s ^ x] for x in bits(s))
        for masks in ((0, 1, 6, 504), (1, 16, 256, 238), (511,)):
            require(sum(masks) == 511 and all(not (a & b) for a, b in combinations(masks, 2)))
            states = {s: tuple((free[s] & c).bit_count() for c in masks) +
                      (rank[s] - free[s].bit_count(),) for s in free}
            for i, region in enumerate(masks):
                for m in [None, *range(1, 10)]:
                    incoming, intended = Counter(), Counter()
                    for s, w in states.items():
                        j = s.bit_count()
                        # Unnormalised Bernoulli weights at p=2/5, or uniform probabilities.
                        mass = 2**j * 3**(9-j)
                        if m is None or j == m:
                            incoming[w] += (mass if m is None else Q(1, comb(9, m))) * w[i]
                        if m is not None and j != m-1:
                            continue
                        weight = (Q(2*mass, 3) if m is None else
                                  Q(m, (10-m)*comb(9, m-1)))
                        goal = tuple(v + (k == i) for k, v in enumerate(w))
                        for x in bits(region & ~s):
                            if free[s | x] & x:
                                require(states[s | x] == goal, model, s, i, x)
                                intended[goal] += weight
                                arrivals += 1
                    require(incoming == intended, model, masks, m, i)
                    checks += 1
    print('Predecessor: %d vector identities, %d free arrivals' % (checks, arrivals))


def verify_joint():
    """Two classes, plus the residual rank. Use all arrivals as the third test.
    Clear the common probability and exchange denominators. This checks the
    lattice bookkeeping even when the asymptotic small-error hypotheses fail.
    """
    pts = list(product(range(3), repeat=2))
    edges = [sum(1 << i for i in t) for t in combinations(range(9), 3)
             if collinear(*(pts[i] for i in t))]
    left = sum(1 << i for i, (a, b) in enumerate(pts) if a == 0)
    state, rank, free = {}, {}, {}
    for S in range(512):
        covered = 0
        for edge in edges:
            if edge & S == edge:
                covered |= edge
        free[S] = S ^ covered
        rank[S] = (S.bit_count() if not covered else
                   max(rank[S ^ bit] for bit in bits(S)))
        state[S] = ((free[S] & left).bit_count(), (free[S] & ~left).bit_count(),
                    rank[S] - free[S].bit_count())

    def shift(w, j, step=1):
        return tuple(x + step * (i == j) for i, x in enumerate(w))

    def norm(a):
        return sum(map(abs, a.values()))

    moves = paths = bounds = 0
    for m in range(1, 9):
        for i in range(3):
            # Use theta=i+1 to check non-unit normalizations.
            den = (9-m)*(i+1)
            P, F = Counter(), Counter()
            E = [Counter() for _ in range(3)]
            incoming = Counter()
            cost = 0
            for S, w in state.items():
                if S.bit_count() != m:
                    continue
                goal = shift(w, i)
                P[w] += den
                F[w] += den-(9-m)*(w[i] if i < 2 else m)
                F[goal] -= den
                for y in bits(S):
                    for x in bits(511 ^ S):
                        target = S ^ y ^ x
                        if i < 2 and not (free[target] & x & (left if i == 0 else ~left)):
                            continue
                        incoming[target] += 1
                        F[goal] += 1
                        moves += 1
                        pos = state[target]
                        cost += sum(abs(a-b) for a, b in zip(pos, goal))
                        for j in range(3):
                            while pos[j] != goal[j]:
                                sign = 1 if pos[j] < goal[j] else -1
                                nxt = shift(pos, j, sign)
                                E[j][pos if sign == 1 else nxt] += sign
                                pos = nxt
            paths += cost
            for S, w in state.items():
                if S.bit_count() == m:
                    require(incoming[S] == (9-m)*(w[i] if i < 2 else m),
                            'incoming', i, S)
            residual = P.copy()
            residual.subtract(F)
            for w, mass in P.items():
                residual[shift(w, i)] -= mass
            for j in range(3):
                for w, mass in E[j].items():
                    residual[w] -= mass
                    residual[shift(w, j)] += mass
            require(norm(residual) == 0 and sum(map(norm, E)) <= cost, 'path', i, m)
            if i == 2:
                for h in range(-5, 6):
                    projected = Counter()
                    for w, mass in P.items():
                        projected[w[-1]] += mass
                        projected[w[-1]+h] -= mass
                    require(norm(projected) <= abs(h)*norm(F)+2*norm(E[-1]),
                            'projected', m, h)
                    bounds += 1
    print(f'Joint directions=24 moves={moves} unit steps={paths} shifts={bounds}')


def verify_sites():
    """Exact layer transport, anchor differences, and stopped label tests."""
    from fractions import Fraction as F
    pts = list(product(range(3), repeat=2))
    edges = [sum(1 << i for i in a) for a in combinations(range(9), 3)
             if collinear(*(pts[i] for i in a))]
    isolate = {}
    for mask in range(512):
        used = 0
        for e in edges:
            if mask & e == e:
                used |= e
        isolate[mask] = mask ^ used

    # Mixed difference of the avoidance indicator at one or two anchors.
    mixed = pairs = deaths = 0
    for a in (1, 2):
        for anchors in combinations(range(9), a):
            h = sum(1 << i for i in anchors)
            for mask in range(512):
                if mask & h or isolate[mask | h] & h != h:
                    continue
                for u, v in combinations(bits(511 ^ (mask | h)), 2):
                    old = mask | h
                    f, g, both = [int(isolate[old | z] & h == h)
                                  for z in (u, v, u | v)]
                    double = 1-f-g+both
                    conflicts = any(e & h and e & u and e & v for e in edges)
                    require(double == (1-f)*(1-g)-int(f and g and conflicts),
                            'anchor difference', old, h, u, v)
                    mixed += 1
                    pairs += double == 1
                    deaths += double == -1
    require(pairs and deaths, 'both mixed signs')

    # Construct all layers independently from the anchor's line partition.
    layers = transports = nonuniform = corrections = 0
    for i, pt in enumerate(pts):
        h = 1 << i
        groups = set()
        for j, q in enumerate(pts):
            if j != i:
                groups.add(sum(1 << k for k, r in enumerate(pts)
                               if i != k and collinear(pt, q, r)))
        require(sum(groups) == 511 ^ h, 'groups', i)
        rich = [g for g in groups if g.bit_count() >= 2]
        for flags in range(1 << len(rich)):
            off = sum(g for j, g in enumerate(rich) if flags >> j & 1)
            allowed = 511 ^ (h | off)
            sizes = [[] for _ in range(len(groups)-flags.bit_count()+1)]
            for mask in range(512):
                if mask & ~allowed:
                    continue
                if all((mask & g).bit_count() <= 1 for g in groups):
                    require(isolate[mask | h] & h, 'line characterization', i, mask)
                    sizes[mask.bit_count()].append(mask)
            for k, (lower, upper) in enumerate(zip(sizes, sizes[1:])):
                incoming, unweighted, degree = Counter(), Counter(), {}
                for low in lower:
                    choices = [up for up in upper if low & up == low]
                    degree[low] = len(choices)
                    for up in choices:
                        incoming[up] += 1
                        unweighted[up] += F(1, len(lower)*len(choices))
                        transports += 1
                require(all(incoming[v] == k+1 for v in upper), 'arrival count')
                total = sum(degree.values())
                require(total == (k+1)*len(upper), 'layer count')
                cost = sum(abs(F(v, total)-F(1, len(lower))) for v in degree.values())
                avg = F(total, len(lower))
                for degree_value in degree.values():
                    plain, weighted = F(1, len(lower)), F(degree_value, total)
                    common = min(plain, weighted)
                    require(plain-common == plain*max(0, 1-degree_value/avg), 'forward correction')
                    require(weighted-common == weighted*max(0, 1-avg/degree_value), 'reverse correction')
                    corrections += 2
                error = sum(abs(unweighted[v]-F(1, len(upper))) for v in upper)
                require(error <= cost, 'contraction', i, k)
                nonuniform += error > 0
                layers += 1
    require(nonuniform > 0, 'reweighting required')

    # Expose a product input from the last coordinate to the first.
    # Stop over all rank arguments simultaneously, including future shifts.
    d, limit, T, K = 6, 7, 3, 2
    rho = [F(1, 2+i) for i in range(d)]
    full = range(1 << d)
    tests = {(s, w): F((s*s+3*w+5*s*w+7*s) % 13 < 6)
             for s in full for w in range(limit+T)}
    f = tests.copy()
    deriv = {}
    for i in range(d):
        u = 1 << i
        for s in range(0, 1 << d, 2*u):
            for w in range(limit+T):
                diff = f[s | u, w]-f[s, w]
                deriv[i, s, w] = diff
                f[s, w] += rho[i]*diff
    cases = stopped = endpoints = 0
    for s in full:
        for cut in (F(1, 3), F(1), F(3)):
            terms = []
            energy = [F(0)]*(limit+T)
            for i in reversed(range(d)):
                tail = s & ~((2 << i)-1)
                values = [deriv[i, tail, w] for w in range(limit+T)]
                after = [a+rho[i]*b*b for a, b in zip(energy, values)]
                if max(after) > cut:
                    stopped += 1
                    break
                energy = after
                terms.append((i, values))
            for w in range(limit+T):
                partial = sum((((s >> i) & 1)-rho[i])*v[w] for i, v in terms)
                err = abs(tests[s, w]-f[0, w]-partial)
                require(err <= 1 and (len(terms) < d or err == 0), 'stopping')
                lhs = sum(rho[i]*abs(v[w]) for i, v in terms)
                require(lhs**2 <= sum(rho)*cut, 'energy')
                cases += 1
            for w in range(limit+1):
                for j in range(max(0, w-K), min(limit, w+K)+1):
                    gap = sum(rho[i]*abs(sum(v[w:w+T])-sum(v[j:j+T]))
                              for i, v in terms)
                    require(gap**2 <= (2*K)**2*sum(rho)*cut, 'endpoints')
                    endpoints += 1
    require(0 < stopped < 3*len(full), 'nontrivial stopping')
    print(f'Layer correction checks={corrections}')
    print(f'Anchor differences={mixed} positive={pairs} negative={deaths}')
    print(f'Layers={layers} additions={transports} unweighted errors={nonuniform}')
    print(f'Stopped test checks={cases} stops={stopped} endpoint checks={endpoints}')


def verify_columns():
    """Compare direct column counts with anchor restrictions at each size."""
    from fractions import Fraction as F
    samples = anchors = layers = ratios = 0
    for n in (3, 4):
        pts = list(product(range(n), repeat=2))
        N = n*n
        cols = [sum(1 << (n*i+j) for j in range(n)) for i in range(n)]
        edges = [sum(1 << i for i in triple) for triple in combinations(range(N), 3)
                 if collinear(*(pts[i] for i in triple))]
        direct, via = Counter(), Counter()
        for mask in range(1 << N):
            hit = 0
            for edge in edges:
                if mask & edge == edge:
                    hit |= edge
            isolated = mask ^ hit
            h = sum((col & isolated).bit_count() >= 2 for col in cols)
            scale = 1
            for j in range(1, n+1):
                scale *= h-j+1
                direct[mask.bit_count(), j] += scale
            samples += 1
        # Count unordered sets of columns, then order them by j!.
        factor = 1
        for j in range(1, n+1):
            factor *= j
            for indices in combinations(range(n), j):
                outside = ((1 << N)-1) ^ sum(cols[i] for i in indices)
                for pairs in product(*(combinations(bits(cols[i]), 2) for i in indices)):
                    ab = sum(x+y for x, y in pairs)
                    tests = [e for e in edges if e & ab]
                    sub = outside
                    while True:
                        mask = ab | sub
                        if all(mask & e != e for e in tests):
                            via[mask.bit_count(), j] += factor
                        anchors += 1
                        if not sub:
                            break
                        sub = (sub-1) & outside
            for m in range(N+1):
                require(via[m, j] == direct[m, j], 'column moment', n, m, j)
                layers += 1
        for p in (F(1, 9), F(1, 4), F(1, 2)):
            f = sum(comb(n-1, i)*p**i*(1-p)**(n-1-i) for i in (0, 1))
            require((1-p)**(n-2)/f**2 == (1-p)**(2-n)/(1+(n-2)*p)**2,
                    'two vertical tests', n, p)
            ratios += 1
    print(f'Column samples={samples} anchored states={anchors} moments={layers} ratios={ratios}')


def verify_interpolation():
    """Exact thinning derivatives, Poisson coefficients and ordered completions."""
    from fractions import Fraction as F
    from math import factorial, prod
    # For product generating tests remove the common Poisson exponential.
    law = [F(1+i, 36) for i in range(8)]
    rho = [sum(law[m] for m in range(8) if m >> i & 1) for i in range(3)]
    derivatives = coefficients = prefixes = layers = 0
    for t in [F(1, 9), F(1, 3), F(1, 2), F(5, 6)]:
        s = 1-t
        for u in product([F(0), F(1, 3), F(2, 3), F(1)], repeat=3):
            rank_test = [F(1, 1+(m*m+3*m) % 5) for m in range(8)]
            pol = [prod(1+t*(u[i]-1) for i in range(3) if m >> i & 1)
                   for m in range(8)]
            exp_derivative = sum(rho[i]*(1-u[i]) for i in range(3))
            lhs = rhs = 0
            for m in range(8):
                weight = law[m]*rank_test[m]
                lhs += weight*pol[m]*(exp_derivative + sum(
                    (u[i]-1)/(1+t*(u[i]-1)) for i in range(3) if m >> i & 1))
                for i in range(3):
                    rhs += weight*(u[i]-1)*(
                        (pol[m ^ (1 << i)] if m >> i & 1 else 0)-rho[i]*pol[m])
            require(lhs == rhs, 'interpolation derivative', t, u)
            derivatives += 1
        # Compactly supported tests, again cancel the exponential exactly.
        mean = [s*p for p in rho]
        box = list(product(range(3), repeat=3))
        wt = {v: prod(mean[i]**v[i]/factorial(v[i]) for i in range(3)) for v in box}
        for k in range(9):
            f = {v: F((v[0]*v[1]+3*v[2]+k*v[0]+k) % 7, 6) for v in box}
            energy = F(0)
            for ids in [(0,), (1,), (2,), (0, 1), (1, 2), (0, 2)]:
                val = sum(wt[v]*f[v]*prod(v[i]-mean[i] for i in ids) for v in box)
                diff = 0
                for v in box:
                    for signs in product(range(2), repeat=len(ids)):
                        w = list(v)
                        for i, sign in zip(ids, signs):
                            w[i] += sign
                        diff += wt[v]*(-1)**(len(ids)-sum(signs))*f.get(tuple(w), 0)
                mu = prod(mean[i] for i in ids)
                require(val == mu*diff, 'Poisson coefficient', ids)
                energy += val*val/mu
                coefficients += 1
            # The coefficient energy after rescaling is bounded by exp(2*sum(mean)).
            x = 2*sum(mean)
            require(energy <= 1+x+x*x/2, 'finite energy check')
    pts = list(product(range(3), repeat=2))
    for size in (1, 2):
        for centres in combinations(range(9), size):
            mask = sum(1 << i for i in centres)
            conflicts = [((1 << i) | (1 << j)) for i, j in combinations(range(9), 2)
                         if i not in centres and j not in centres and
                         any(collinear(pts[i], pts[j], pts[x]) for x in centres)]
            valid = {m for m in range(512) if not mask & m and
                     all(m & e != e for e in conflicts)}
            for k in range(1, 5):
                target = {m for m in valid if m.bit_count() == k}
                if not target:
                    continue
                lower = {m for m in valid if m.bit_count() == k-1}
                prob = Counter({0: F(1)})
                for _ in range(k):
                    out = Counter()
                    for pre, p in prob.items():
                        proposals = Counter()
                        for m in lower:
                            if m & pre == pre:
                                for bit in bits(511 ^ m):
                                    if m | bit in valid:
                                        proposals[bit] += 1
                        require(sum(proposals.values()) > 0, 'prefix completion')
                        for bit, count in proposals.items():
                            out[pre | bit] += p*count/sum(proposals.values())
                        prefixes += 1
                    prob = out
                require(set(prob) == target and set(prob.values()) == {F(1, len(target))},
                        'uniform target', centres, k)
                layers += 1
    print(f'Interpolation derivatives={derivatives} coefficients={coefficients} '
          f'prefixes={prefixes} uniform layers={layers}')


def verify_transition():
    """Signed axial witnesses, pair tilt and Poisson deletion at finite support."""
    from fractions import Fraction as F
    from math import factorial, prod
    pts = list(product(range(3), repeat=2))
    axis = lambda i, j: i != j and any(u == v for u, v in zip(pts[i], pts[j]))
    lines = {(i, j): sum(1 << k for k in range(9)
                         if collinear(pts[i], pts[j], pts[k]))
             for i in range(9) for j in range(9) if i != j}
    def test(mask, i):
        return all((mask & line & ~(1 << i)).bit_count() <= 1
                   for (a, b), line in lines.items() if a == i)
    witnesses = active = blocked = 0
    for x in range(9):
        axes = sum(1 << y for y in range(9) if axis(x, y))
        for ordinary in range(512):
            if ordinary & (axes | 1 << x) or not test(ordinary, x):
                continue
            for outside in range(512):
                if outside & (ordinary | 1 << x):
                    continue
                for y in range(9):
                    if not axis(x, y) or not (1 << y) & outside:
                        continue
                    direct = test(ordinary | outside, y)
                    clear = 0
                    for z in range(9):
                        if z != y and outside & (1 << z):
                            clear |= lines[y, z]
                    restricted = test(outside, y) and test(ordinary, y) and not ordinary & clear
                    require(direct == restricted, 'conditional axis witness', x, y, ordinary, outside)
                    witnesses += 1
                    active += direct
                    blocked += test(ordinary, y) and test(outside, y) and not direct
    require(active and blocked, 'axis checks nontrivial')
    # Four sites in a square. Counting vectors may have multiplicities.
    edges = [(0, 1), (0, 2), (1, 3), (2, 3)]
    def pairs(v):
        return sum(v[i]*v[j] for i, j in edges)
    mass = [F(1, d) for d in (2, 3, 5, 7)]
    def weight(v):
        return prod(p**k/factorial(k) for k, p in zip(v, mass))
    coefficients = collapsed = 0
    for eta in (F(1, 2), F(2, 3), F(9, 10)):
        box = list(product(range(3), repeat=4))
        raw = {v: weight(v) for v in box}
        tilted = {v: raw[v]*eta**pairs(v) for v in box}
        U, V = sum(raw.values()), sum(tilted.values())
        whole = sum(abs(raw[v]/U-tilted[v]/V) for v in box)
        diffs = Counter()
        for v in box:
            diffs[pairs(v)] += raw[v]/U-tilted[v]/V
        require(whole == sum(abs(d) for d in diffs.values()), 'pair sufficiency')
        collapsed += 1
        for v in box:
            for i in range(4):
                w = tuple(x+int(j == i) for j, x in enumerate(v))
                neighbours = sum(v[b if a == i else a] for a, b in edges if i in (a, b))
                require(w[i]*weight(w)*eta**pairs(w) ==
                        mass[i]*eta**neighbours*tilted[v], 'tilted deletion', i, v)
                coefficients += 1
    print(f'Axis witnesses={witnesses} active={active} extra exclusions={blocked} '
          f'tilted deletions={coefficients} distance projections={collapsed}')


def verify_signed_correction():
    """Exact two-sided correction on a 3 by 3 grid, using a short common prefix."""
    from fractions import Fraction as F
    from math import factorial
    from functools import lru_cache
    from collections import defaultdict
    grid = frozenset(product(range(3), repeat=2))

    @lru_cache(None)
    def isolated(h):
        return frozenset(x for x in h if not any(collinear(x, y, z)
                         for y,z in combinations(h-{x}, 2)))

    def layers(g,k):
        return [frozenset(h) for h in combinations(g,k)]

    checks = endpoints = pairs = signs = 0
    for x in grid:
        axes = frozenset(y for y in grid-{x} if x[0]==y[0] or x[1]==y[1])
        def legal(h):
            return not any(collinear(x,y,z) for y,z in combinations(h,2))

        @lru_cache(None)
        def completion(g,s,u):
            nonlocal checks, endpoints
            initial = [v for v in layers(g,s) if legal(v)]
            final = [v for v in layers(g,u) if legal(v)]
            counts = Counter()
            # Enumerate every successful ordered proposal list. Each step
            # has denominator 9, including all the ways it could fail.
            def extend(v):
                if len(v)==u:
                    counts[v] += 1
                    return
                for y in g-v:
                    if legal(v|{y}):
                        extend(v|{y})
            for v in initial:
                extend(v)
            h = u-s
            require(set(counts)==set(final) and final, 'support', x,g,s,u)
            denom = len(initial)*9**h
            fail = 1-F(sum(counts.values()),denom)
            require(0<=fail<=1,'fail')
            for v in final:
                require(counts[v]==comb(u,s)*factorial(h), 'orders')
                require(F(counts[v],denom)+fail/len(final)==F(1,len(final)), 'reset')
                endpoints += 1
            checks += 1
            return frozenset(final)

        for m in (2,3,4):
            raw = layers(grid,m)
            absent = [v for v in raw if x not in v]
            target = [v-{x} for v in raw if x in isolated(v)]
            groups = defaultdict(set)
            for v in absent:
                rich = set(axes)
                for y,z in combinations(v,2):
                    if collinear(x,y,z):
                        rich.update(w for w in grid-{x} if collinear(x,y,w))
                ext = frozenset(rich)
                groups[ext,v&ext].add(v-ext)
            minus = Counter()
            plus = Counter()
            for (ext,p1),vs in groups.items():
                out = defaultdict(set)
                for w in target:
                    out[w&ext].add(w-ext)
                g = grid-ext-{x}
                for p2,ws in out.items():
                    u1,u2 = m-len(p1),m-1-len(p2)
                    s = min(u1,u2,1)
                    f1,f2 = completion(g,s,u1),completion(g,s,u2)
                    require(vs==f1 and ws==f2, 'conditional layers',x,m,p1,p2)
                    weight = F(len(vs)*len(ws),len(absent)*len(target))
                    for v in f1:
                        minus[v|p1] += weight/len(f1)
                    for v in f2:
                        plus[v|p2] += weight/len(f2)
                    pairs += 1
            require(minus=={v:F(1,len(absent)) for v in absent}, 'source')
            require(plus=={v:F(1,len(target)) for v in target}, 'target')
            # Restore the component with x present in the original source.
            rx = F(len(target),len(raw))
            for y in axes:
                py = sum(w for v,w in plus.items() if y in isolated(v))
                sy = F(len(absent),len(raw))*sum(
                    w for v,w in minus.items() if y in isolated(v))
                sy += F(sum(x in v and y in isolated(v) for v in raw),len(raw))
                joint = F(sum({x,y}<=isolated(v) for v in raw),len(raw))
                ry = F(sum(y in isolated(v) for v in raw),len(raw))
                require(rx*(py-sy)==joint-rx*ry,'signed coefficient',x,y,m)
                signs += 1
    print(f'Correction layers={checks} endpoints={endpoints} restrictions={pairs} '
          f'signed coefficients={signs}')


def verify_repulsive_pairs():
    """Full enumeration of source and target line events on the 3 by 3 grid."""
    from fractions import Fraction as F
    from math import factorial
    points = tuple(product(range(3), repeat=2))
    subsets = []
    for mask in range(512):
        s = frozenset(x for j,x in enumerate(points) if mask >> j & 1)
        isolated = frozenset(x for x in s if all(
            not collinear(x,y,z) for y,z in combinations(s-{x},2)))
        subsets.append((s,isolated))
    nchecks = 0
    for size,p in [(None,F(1,5)),(None,F(1,3)),(2,None),(3,None),(4,None),(5,None)]:
        law = [(s,b,p**len(s)*(1-p)**(9-len(s)) if size is None
                else F(1,comb(9,size))) for s,b in subsets if size in (None,len(s))]
        def mass(test):
            return sum((w for s,b,w in law if test(s,b)),F(0))
        for x in points:
            absent = mass(lambda s,b: x not in s)
            rx = mass(lambda s,b: x in b)
            if rx==0:
                continue
            for y in points:
                if x==y:
                    continue
                line = frozenset(z for z in points if z!=x and collinear(x,y,z))
                j = len(line)
                ry = mass(lambda s,b: y in b)
                rxy = mass(lambda s,b: x in b and y in b)
                rich = mass(lambda s,b: x not in s and len(line&s)>=2)/absent
                source = mass(lambda s,b: x not in s and len(line&s)>=2 and y in b)/absent
                target = rich*rxy/rx
                if size is None:
                    cap = (1-p)**(j-1)*(1+(j-1)*p)
                    require(1-rich==cap,'capacity',x,y,p)
                    expected = ry*(j-1)*p*(1-p)**(j-2)/cap
                    require(source==expected,'rich source',x,y,p)
                    join = (1-p)**(j-1)/cap**2
                    require(rxy>=rx*ry*join,'off-line comparison',x,y,p)
                    # Exact finite correction to the limiting signed coefficient.
                    require((target-source)/ry ==
                            rxy/(rx*ry)-1-cap*(rxy/(rx*ry)-join)-
                            (j-1)*p**2/((1-p)*(1+(j-1)*p)),'rich sign',x,y,p)
                else:
                    z0 = F(comb(8-j,size),comb(8,size))
                    z1 = F(j*comb(8-j,size-1),comb(8,size))
                    require(1-rich==z0+z1,'hypergeometric',x,y,size)
                    if 9-j-size>0:
                        require(z1==z0*F(j*size,9-j-size),'one/zero ratio',x,y,size)
                    unique = sum((mass(lambda s,b: x not in s and y in b and z in s)
                                  for z in line-{y}),F(0))/absent
                    require(unique==source,'unique rich partner',x,y,size)
                nchecks += 1

    # Unnormalised Janossy masses, with repeated particles included.
    activities = (F(2,7), F(3,11), F(1,4))
    u = ((F(1), F(1,2), F(4,5)), (F(1,2), F(1), F(2,3)),
         (F(4,5), F(2,3), F(1)))
    def weight(b):
        w = F(1)
        for i,t in enumerate(b):
            w *= activities[i]**t/factorial(t)
            for j in range(i):
                w *= u[i][j]**(t*b[j])
        return w
    count = 0
    for b in product(range(3),repeat=3):
        for order in range(1,7):
            for extra in product(range(order+1),repeat=3):
                if sum(extra)!=order:
                    continue
                c = tuple(x+y for x,y in zip(b,extra))
                lhs,rhs = weight(c),weight(b)
                for i,t in enumerate(extra):
                    lhs *= factorial(c[i])//factorial(b[i])
                    rhs *= activities[i]**t
                    for j in range(3):
                        rhs *= u[i][j]**(t*b[j])
                        if j<i:
                            rhs *= u[i][j]**(t*extra[j])
                require(lhs==rhs,'iterated Gibbs insertion',b,extra)
                count += 1
    print(f'Rich-line identities={nchecks} Gibbs insertions through order six={count}')


def verify_second_window():
    from fractions import Fraction as F
    from math import prod

    # A lattice intersection forces a divisor of the centre-to-line determinant.
    def det(v,w):
        return v[0]*w[1]-v[1]*w[0]

    def step(x,z):
        a,b = z[0]-x[0],z[1]-x[1]
        g = gcd(a,b)
        return a//g,b//g

    divisors = 0
    for n in range(2,8):
        pts = tuple(product(range(n),repeat=2))
        for x,y in combinations(pts,2):
            for z in pts:
                if collinear(x,y,z):
                    continue
                v,w = step(x,z),step(y,z)
                num = det(v,(y[0]-x[0],y[1]-x[1]))
                require(num and det(v,w) and num%det(v,w)==0,'divisor',x,y,z)
                divisors += 1
    # Compare moving one label at a time with the increment of a
    # centred quadratic test. Use the actual nonuniform site means.
    grid = tuple(product(range(3),repeat=2))
    def isolates(s):
        return frozenset(y for y in s if all(
            not collinear(y,v,w) for v,w in combinations(s-{y},2)))
    states = [frozenset(x for j,x in enumerate(grid) if mask>>j&1)
              for mask in range(512)]
    labels = {s:isolates(s) for s in states}
    means = Counter()
    for s,b in labels.items():
        for x in b:
            means[x] += F(2**(9-len(s)),3**9)
    steps,changes = 0,0
    for s,b in labels.items():
        for x in set(grid)-s:
            after = labels[s|{x}]
            current = set(b)
            delta = Counter()
            for y in sorted(b^after):
                sign = 1 if y in after else -1
                for z in set(grid)-{y}:
                    delta[tuple(sorted((y,z)))] += sign*(int(z in current)-means[z])
                current.symmetric_difference_update({y})
                changes += 1
            for y,z in combinations(grid,2):
                def test(v):
                    return (int(y in v)-means[y])*(int(z in v)-means[z])
                require(test(after)-test(b)==delta[y,z],'centred step',s,x,y,z)
                steps += 1

    # Normalised third coefficient and the two birth terms in the window comparison.
    identities = 0
    for a,b,c in product([F(0),F(1,9),F(1,3),F(1,2)],repeat=3):
        pair = (1-a)*(1-b)*(1-c)
        for forbidden in (0,1):
            central = (1-forbidden)*pair - ((1-a)+(1-b)+(1-c))+2
            births = a*b*(1-c)+(a+b)*c
            require(central==births-forbidden*pair,'mixed coefficient',a,b,c)
            identities += 1

    # Exact finite comparison of a tilted law restricted to legal support
    # with a product of an activity multiplier and a zero-triple test.
    base,tilt = {},{}
    for s in states:
        base[s] = prod((F(1,4) for x in s),start=F(1))*prod(
            F(3,4) if x[0]==y[0] else F(4,5) for x,y in combinations(s,2))
        ratio = prod(F(9+x[0],8) for x in s) if labels[s]==s else F(0)
        tilt[s] = base[s]*ratio
    z0,z1 = sum(base.values()),sum(tilt.values())
    tv = sum(abs(base[s]/z0-tilt[s]/z1) for s in states)/2
    overlap = sum(base[s]*min(1,tilt[s]*z0/(base[s]*z1)) for s in states)/z0
    require(tv==1-overlap,'tilted overlap')
    print('Window divisors=%d centred increments=%d changed labels=%d '
          'mixed coefficients=%d overlap states=%d' %
          (divisors,steps,changes,identities,len(states)))


def verify_layer_bias():
    # On each partial test, untested sites form singleton blocks.
    grid = tuple(product(range(3), repeat=2))
    cases = edges = 0
    for x in grid:
        rest = set(grid)-{x}
        rays = {frozenset(z for z in rest if collinear(x,y,z)) for y in rest}
        pairs = sorted((r for r in rays if len(r)>1), key=sorted)
        subsets = [frozenset(v) for k in range(9) for v in combinations(sorted(rest),k)]
        iso = {v:{y for y in v if not any(collinear(y,z,w)
                                          for z,w in combinations(v-{y},2))}
               for v in subsets}
        means = Counter(y for v in subsets for y in iso[v])
        for choose in product((0,1), repeat=len(pairs)):
            tested = [r for r,flag in zip(pairs,choose) if flag]
            length = {v:next((len(r) for r in tested if v in r),1) for v in rest}
            legal = {v for v in subsets if all(len(v&r)<=1 for r in tested)}
            for r in tested:
                y,z = sorted(r)
                require(frozenset((y,z)) not in legal
                        and all(any(len(w)==2 and a in w for w in legal)
                                for a in (y,z)), x,r)
            for k in range(8):
                lower = [v for v in legal if len(v)==k]
                upper = [v for v in legal if len(v)==k+1]
                if not upper:
                    continue
                links = [(v,v|{z}) for v in lower for z in rest-v if v|{z} in legal]
                a,b = Counter(v for v,w in links),Counter(w for v,w in links)
                require(all(a[v]==8-sum(length[z] for z in v) for v in lower)
                        and all(b[w]==k+1 for w in upper),x,k,choose)
                edges += len(links)
                n = len(lower)
                for y,z in combinations(sorted(rest),2):
                    g = {v:(256*(y in iso[v])-means[y])*(256*(z in iso[v])-means[z])
                         for v in lower+upper}
                    total = sum(g[v] for v in lower)
                    lhs = n*(k+1)*sum(g[w] for w in upper)-len(links)*total
                    inc = n*sum(g[w]-g[v] for v,w in links)
                    bias = sum(length[u]*sum(n*g[v]-total for v in lower if u in v)
                               for u in rest)
                    require(lhs==inc-bias,x,k,y,z,choose)
                    cases += 1
    print('Layer bias: %d edges, %d centred identities' % (edges,cases))


def verify_field_arithmetic():
    from fractions import Fraction as Q
    tested = 0
    for a,b in ((-18,-2),(-7,-7),(1,14),(5,19)):
        for j,k in ((1,1),(11,17),(22,81),(37,39)):
            lhs = sum(Q(gcd(i,h),h) for i in range(a,b+1) for h in range(j,k+1))
            rhs = 0
            for d in range(1,max(abs(a),abs(b))+1):
                phi = sum(gcd(d,t)==1 for t in range(1,d+1))
                rhs += (Q(phi,d)*(b//d-(a-1)//d)*
                        sum(Q(1,t) for t in range((j+d-1)//d,k//d+1)))
            require(lhs==rhs,a,b,j,k)
            tested += 1
    print('Field arithmetic: %d signed intervals' % tested)


def verify_modal():
    """Crossings with different source/target labels, and interval-local energy."""
    from fractions import Fraction as F
    crossings = stops = trials = 0
    for k, r, step, a, b in product(range(5), range(5), (-1, 0, 1), range(2), range(2)):
        s = r + step
        err = b*(s > k) - a*(r > k) - a*(r == k)
        require(abs(err) <= (a != b) + (step != 1 and r in (k, k+1)), k, r, s, a, b)
        crossings += 1
    # Enumerate all tests on the cube. Actual bits have dependent weights.
    # Ranks and tests may use the same bits. Tiny cutoffs exercise stopping.
    states = list(product(range(2), repeat=3))
    p = [F(1, 3), F(1, 4), F(1, 2)]
    for mask in range(256):
        avg = [dict(zip(states, ((mask >> i) & 1 for i in range(8))))]
        for i, pi in enumerate(p):
            last = avg[-1]
            avg.append({x: pi*last[(1,)+x]+(1-pi)*last[(0,)+x]
                        for x in product(range(2), repeat=2-i)})
        for limit in (F(1, 18), F(1, 5), F(3, 2)):
            paths = []
            for x in states:
                energy = drift = first = second = F(0)
                for i in reversed(range(3)):
                    tail = x[i+1:]
                    v, w = avg[i][(1,)+tail], avg[i][(0,)+tail]
                    d = v-w
                    if energy+p[i]*d*d > limit:
                        stops += 1
                        break
                    energy += p[i]*d*d
                    drift += p[i]*(1-p[i])*d*d
                    first += (x[i]-p[i])*d
                    second += (x[i]-p[i])*d*(v+w)
                start = avg[-1][()]
                finish = start + first
                residual = avg[0][x]-finish
                require(finish**2-start**2 == drift+second, mask, limit, x)
                require(energy <= 2*drift and (limit-1)*abs(residual) <= energy)
                paths.append((sum(x), 1+x[0]+3*x[1]*x[2], first, second, residual, energy))
            for k in range(3):
                band = [row for row in paths if k <= row[0] <= k+1]
                mass = sum(row[1] for row in band)
                a, b, r, e = (sum(row[1]*row[i] for row in band) for i in range(2, 6))
                require(e <= 2*(mass+abs(b)), mask, k)
                if limit > 1:
                    require(abs(a+r) <= abs(a)+2*(mass+abs(b))/(limit-1))
                trials += 1
    print(f"Local flux cases={crossings} stopped paths={stops} interval tests={trials}")


def verify_modal_strip():
    """Exact local balance, with failed moves and unequal marginals."""
    rank = (0, 1, 1, 2, 3, 4)
    n = len(rank)
    ii = range(n)
    moves = [(i, j, (11*i+7*j+i*j+3) % 13)
             for i, j in product(ii, repeat=2) if abs(rank[i]-rank[j]) <= 1]
    out = [sum(w for i, j, w in moves if i == v) for v in ii]
    inc = [sum(w for i, j, w in moves if j == v) for v in ii]
    require(inc != out and sum(inc) == sum(out))
    trials = saved = boundaries = 0
    for k, l in combinations(range(-1, 6), 2):
        for a in product((0, 1), repeat=n):
            def mass(x):
                return sum(out[i]*a[i] for i in ii if rank[i] == x)
            def fails(x):
                return sum(w for i, j, w in moves if rank[j] != rank[i]+1
                           and rank[i] in (x, x+1))
            def inside(x):
                return int(k < x <= l)
            drift = sum((inc[i]-out[i])*inside(rank[i])*a[i] for i in ii)
            incoming = sum(w*(inside(rank[j])*a[j]-inside(rank[i])*a[i])
                           for i, j, w in moves)
            require(incoming == drift)
            local = sum(w*abs(a[i]-a[j]) for i, j, w in moves
                        if k-1 < rank[i] <= l+1)
            global_cost = sum(w*abs(a[i]-a[j]) for i, j, w in moves)
            saved += local < global_cost
            require(abs(drift - (mass(k)-mass(l))) <= local + fails(k)+fails(l))
            trials += 1
        for r, s, K in product(range(-4, 9), range(-4, 9), range(4)):
            if abs(s-r) <= K and min(abs(r-k), abs(r-l)) > K:
                require((k < r <= l) == (k < s <= l))
                boundaries += 1
    print(f"Local strip identities={trials} smaller charges={saved} endpoint checks={boundaries}")


if __name__ == '__main__':
    verify_modal_strip()
    verify_modal()
    verify_layer_bias()
    verify_field_arithmetic()
    verify_second_window()
    verify_repulsive_pairs()
    verify_signed_correction()
    verify_transition()
    verify_interpolation()
    verify_columns()
    verify_sites()
    verify_predecessor()
    verify_joint()
    verify_permissions()
    verify_hereditary()
    for side in range(2, 11):
        verify_rays(side)
    print('Same-ray totient identity verified for every site, n=2,...,10.')
    for side in range(2, 5):
        verify_subsets(side)
    for order, capacity in [(3, 3), (4, 3), (4, 4)]:
        verify_affine(order, capacity)
    print('Exact site counts, rank, arrivals, exchange cuts and weighted moments verified.')
