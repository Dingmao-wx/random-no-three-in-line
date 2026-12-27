"""Exhaustive checks of the true vertex-order law in Sections 6 and 7."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations
from math import perm, prod
from pair_score import Host

if not __debug__:
    raise RuntimeError("enable assertions")


def check(G, m, H):
    N = G.N
    assert G.q == 2 and G.d == N-1 and 2*(m+H) <= N+1
    steps = range(m, m+H)
    # Anchor ranks tested here have positive survival probabilities.
    u = {i: F(i-1, N-i) for i in steps}
    vacant = {i: F(i, N-i-1) for i in steps}
    paths = prefixes = scheduled = visible = cells = hidden = shared = 0
    failures = late_kills = 0
    for anchors in combinations(range(N), m):
        S = frozenset(anchors)
        V = G.V - S
        full = [e for e in G.edges if e <= S]
        O = S.difference(*full)
        candidates = frozenset(y for y in V if not any(e <= S | {y}
                               and y in e for e in G.edges))
        tracked = O | candidates
        marks = {x: Counter() for x in tracked}
        pools = defaultdict(Counter)
        prefixes += 1
        for order in permutations(V, H):
            paths += 1
            schedule = tuple(z if z in candidates else None for z in order)
            A = set(schedule) - {None}
            current = S
            alive = set(O | A)
            births = {x: m for x in O}
            died = {}
            for step, z in zip(steps, order):
                if z not in candidates:
                    pools[schedule, current][z] += 1
                extended = current | {z}
                # Recompute every threatened label directly from its incident blocks.
                lost = {x for x in alive if any(x in e and e-{x} <= extended
                                                for e in G.edges)}
                if z in candidates:
                    scheduled += 1
                    if z in alive:
                        visible += 1
                        births[z] = step+1
                        assert not lost.intersection(O)
                    else:
                        failures += 1
                        late_kills += bool(lost.intersection(O))
                # Check the eligibility correction before this arrival.
                eligible = (V - candidates) - current
                K = {x: {v for v in G.V-current if v != x and
                         any(x in e and e-{x} <= current | {v} for e in G.edges)}
                     for x in alive}
                for x, killers in K.items():
                    assert len(killers) == step-int(x in current)
                    assert (x in lost) == (z in killers)
                    if x in O and step == m:
                        assert not killers.intersection(candidates)
                if z in eligible:
                    for x, y in combinations(alive, 2):
                        shared += 1
                        naive = K[x] & K[y]
                        allowed = naive & eligible
                        hidden += bool(naive - allowed)
                        assert (z in allowed) == ({x,y} <= lost)
                for x in lost:
                    died[x] = step+1
                alive -= lost
                current = extended
            for x in tracked:
                mark = (births[x], died.get(x, None)) if x in births else None
                marks[x][mark] += 1
        for (schedule, current), counts in pools.items():
            assert counts.keys() == V - candidates - current
            assert len(set(counts.values())) == 1
            cells += 1
        # True conditional laws. An arriving label cannot be killed on its birth step.
        for x in tracked:
            expected = Counter()
            for i in ([m-1] if x in O else steps):
                mass = F(1) if x in O else prod((1-vacant[j] for j in range(m, i)),
                                                start=F(1)) / (N-m)
                for j in range(i+1, m+H):
                    expected[i+1, j+1] = mass*u[j]
                    mass *= 1-u[j]
                expected[i+1, None] = mass
            expected[None] = 1-sum(expected.values())
            assert set(marks[x]) == {e for e,p in expected.items() if p}
            assert all(F(marks[x][e],perm(N-m,H)) == p for e,p in expected.items())
    print(f"N={N:2} m={m} H={H} prefixes={prefixes} orders={paths} "
          f"pools={cells} scheduled={scheduled} births={visible} failures={failures}")
    print(f"   common lists={shared} eligible corrections={hidden} "
          f"failed arrivals killing old isolates={late_kills}")
    return late_kills, hidden


if __name__ == "__main__":
    fano = [(x-1,y-1,(x ^ y)-1) for x,y in combinations(range(1,8),2) if y < x ^ y]
    affine = [e for e in combinations(range(9),3)
              if all(sum(x//d for x in e) % 3 == 0 for d in [1,3])]
    cyclic = [[(x+a) % 13 for a in e] for x in range(13)
              for e in [(0,1,4),(0,2,7)]]
    results = [check(Host(7,fano),2,2), check(Host(9,affine),3,2),
               check(Host(9,affine),2,3),
               check(Host(13,cyclic),3,2)]
    assert all(sum(counts) > 0 for counts in zip(*results))
    print("True-order checks passed. All counts include multiplicity over ordered continuations.")
