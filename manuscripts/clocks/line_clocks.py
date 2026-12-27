"""Independent predictions for the original isolates in a linear space.

Python 3.10+. A line forbids every triple of its vertices. No line
incidence beyond the initial prefix and the host is used in predictions.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import gcd


@dataclass(frozen=True)
class LineClock:
    vacant: int                 # N - m
    blockers: int              # K_x(m)
    lengths: tuple[tuple[int, int], ...]  # (punctured length, multiplicity)

    def risk(self, k: int) -> Fraction:
        """Equation (22) for step m+k -> m+k+1, conditional on survival."""
        if not isinstance(k, int) or not 0 <= k < self.vacant:
            raise ValueError("k must be a rank increment in [0, N-m)")
        extra = sum((Fraction(count*l*(l-1), self.vacant + k*l)
                     for l, count in self.lengths), Fraction())
        return min(Fraction(1), (self.blockers + k*extra)/(self.vacant-k))


def _clock(vacant, prefix, groups):
    blockers = 0
    sizes = Counter()
    for group in groups:
        occupied = len(prefix.intersection(group))
        if occupied > 1:
            return None
        if occupied == 1:
            blockers += len(group)-1
        elif len(group) > 1:
            sizes[len(group)] += 1
    return LineClock(vacant, blockers, tuple(sorted(sizes.items())))


def clocks_from_lines(vertices, lines, prefix):
    """Map each original isolate to its clock. Uncovered pairs are allowed."""
    host, sample = frozenset(vertices), frozenset(prefix)
    if not sample <= host:
        raise ValueError("prefix contains a site outside the host")
    links = defaultdict(list)
    seen = set()
    for line in lines:
        line = frozenset(line)
        if not line <= host:
            raise ValueError("line contains a site outside the host")
        for a, b in combinations(line, 2):
            pair = frozenset((a, b))
            if pair in seen:
                raise ValueError("a pair belongs to more than one line")
            seen.add(pair)
        for x in sample & line:
            links[x].append(line-{x})
    result = {}
    for x in sample:
        clock = _clock(len(host)-len(sample), sample, links[x])
        if clock is not None:
            result[x] = clock
    return result


def square_clocks(n, prefix):
    """Square grid with zero-based coordinate pairs. No triple list needed."""
    sample = frozenset(prefix)
    if not isinstance(n, int) or n <= 0:
        raise ValueError("the side length must be a positive integer")
    if not all(isinstance(a, int) and isinstance(b, int) and 0 <= a < n and 0 <= b < n
               for a, b in sample):
        raise ValueError("coordinates must be integers in [0,n)")
    result = {}
    for x, y in sample:
        groups = defaultdict(list)
        for a in range(n):
            for b in range(n):
                dx, dy = a-x, b-y
                if dx == dy == 0:
                    continue
                g = gcd(dx, dy)
                if dx < 0 or (dx == 0 and dy < 0):
                    g = -g
                groups[dx//g, dy//g].append((a, b))
        clock = _clock(n*n-len(sample), sample, groups.values())
        if clock is not None:
            result[x, y] = clock
    return result


def predict(clocks, steps, rng):
    """Generate one independent path through the requested number of steps.

    Supply a random.Random instance. For the manuscript cutoff, take
    steps=b-m and set all subsequent sets to empty. No later births are added.
    """
    if not isinstance(steps, int) or steps < 0 or any(steps > c.vacant for c in clocks.values()):
        raise ValueError("invalid number of steps")
    live = dict(clocks)
    yield frozenset(live)
    for k in range(steps):
        for x in list(live):
            p = live[x].risk(k)
            if rng.randrange(p.denominator) < p.numerator:
                del live[x]
        yield frozenset(live)
