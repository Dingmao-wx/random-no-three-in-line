"""Exact load and pair certificates for Sections 7 and 8. Python 3.10+.

Use finite positive rational weights and a rational inclusion oracle. Check
log-submodularity of inclusion probabilities separately before using capped().
No optimization and no enumeration of edge pairs are needed.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from packing import subsets, product_law


@dataclass
class LoadTable:
    weights: dict
    pi: dict
    a: dict
    loads: dict
    pair_scores: dict
    mobius: dict
    pair_mass: Q
    incidences: int

    def cap_rows(self, t):
        """Remaining subset capacities in (7.5). Always keep 0 <= t*z_X <= a_X."""
        t = Q(t)
        if t <= 0:
            raise ValueError("positive cap required")
        return {s: self.pi[s] for s, load in self.loads.items() if load > t}

    def capped(self, t):
        """Equation (8.3), under log-submodular inclusion probabilities."""
        t = Q(t)
        if t <= 0:
            raise ValueError("positive cap required")
        low = sum(a*(1-h/(4*t) if h <= 2*t else t/h)
                  for x, a in self.a.items() for h in [self.pair_scores[x]])
        high = min(t, sum(a*min(1, t/self.weights[x]) for x, a in self.a.items()))
        return low, high

    def exceptional(self, cutoff, limit):
        """Prior mass of edges containing more than limit high-load subsets."""
        if cutoff < 0 or limit < 0:
            raise ValueError("negative cutoff or list size")
        return sum((a for x, a in self.a.items()
                    if sum(self.loads[s] > cutoff for s in subsets(x)) > limit),
                   Q(0))/sum(self.a.values())


def load_table(weights, pi):
    w = {x: Q(b) for x, b in weights.items()}
    if not w or any(not isinstance(x, frozenset) or b <= 0 for x, b in w.items()):
        raise ValueError("nonempty family with frozenset keys and positive weights required")
    family = {s for x in w for s in subsets(x)}
    p = {s: Q(pi(s)) for s in family}
    if p[frozenset()] != 1 or any(v <= 0 or v > 1 for v in p.values()):
        raise ValueError("invalid inclusion probabilities or impossible edges")
    a = {x: w[x]*p[x] for x in w}
    up = {s: a.get(s, Q(0)) for s in family}
    c = {s: 1/p[s] for s in family}
    by_vertex = {}
    for s in family:
        for i in s:
            by_vertex.setdefault(i, []).append((s, s-{i}))
    for rows in by_vertex.values():
        for s, below in rows:
            up[below] += up[s]
            c[s] -= c[below]
    score = {s: c[s]*up[s] for s in family}
    mass = sum(score[s]*up[s] for s in family)
    for rows in by_vertex.values():
        for s, below in rows:
            score[s] += score[below]
    H = {x: score[x] for x in w}
    assert mass == sum(a[x]*H[x] for x in a)
    return LoadTable(w, p, a, {s: up[s]/p[s] for s in family},
                     H, c, mass, sum(map(len, by_vertex.values())))


if __name__ == "__main__":
    w = {frozenset({0, 1}): 3, frozenset({0, 2}): 2, frozenset({1, 2}): 1}
    t = load_table(w, product_law([Q(1, 2)]*3))
    print("pair bound", t.pair_mass)
    print("cap at 2", t.capped(2))
    print("capacity rows retained", len(t.cap_rows(2)), "of", len(t.pi))
