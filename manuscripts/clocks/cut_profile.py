"""Section 15. Exact adjacency statistics for a proposed vertex set.

Python 3.10+. A finite value alone does not establish a limiting condition.
All sizes refer to distinct vertices. All incidences are ordered.
"""
from fractions import Fraction as F
from itertools import combinations
from typing import NamedTuple


class Profile(NamedTuple):
    uniformity: int
    degree: int
    density: F
    gamma: F
    discrepancy: F
    maximizing_side: frozenset


def cut_profile(vertices, edges, patch):
    """Compute Gamma and max_R discrepancy with patch held fixed.

    Reject hosts outside the finite structural hypotheses of Theorem 15.1.
    A maximizer for the positive discrepancy also maximizes absolute error.
    """
    host, P = frozenset(vertices), frozenset(patch)
    if not P or not P <= host:
        raise ValueError("expected a nonempty patch of host vertices")
    counts = dict.fromkeys(host, 0)
    degrees = dict.fromkeys(host, 0)
    pairs = set()
    r = None
    for raw in edges:
        edge = frozenset(raw)
        if r is None:
            r = len(edge)
        if not edge <= host or r < 3 or len(edge) != r:
            raise ValueError("expected a uniform host of rank at least three")
        for x, y in combinations(edge, 2):
            pair = frozenset((x, y))
            if pair in pairs:
                raise ValueError("two edges share a pair")
            pairs.add(pair)
        total = len(edge & P)
        for z in edge:
            degrees[z] += 1
            counts[z] += total - int(z in P)
    if r is None or len(set(degrees.values())) != 1:
        raise ValueError("expected positive regular degree")
    D = next(iter(degrees.values()))
    degree = (r-1)*D
    N = len(host)
    mean = F(len(P)*degree, N)
    R = frozenset(z for z in host if counts[z] > mean)
    gamma = F(sum(b*b for b in counts.values()), N) / mean**2
    cut = (sum(counts[z] for z in R) - len(R)*mean)/(N*degree)
    return Profile(r, D, F(len(P), N), gamma, cut, R)
