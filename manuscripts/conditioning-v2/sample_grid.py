"""One-pass conditional sampling on a square grid (Python 3.10+).

This is an asymptotic sampler. A failure is reported, never silently retried.
Coordinates run from 0 to n-1. Use the functions with a random.Random instance.
"""
from itertools import combinations
from math import gcd
from random import Random


def classify(n, selected):
    """Return (isolates, vacant sites that would be isolated on insertion)."""
    occupied = set(selected)
    if not all(0 <= x < n and 0 <= y < n for x, y in occupied):
        raise ValueError('outside the grid')
    isolates = occupied.copy()
    available = {(x, y) for x in range(n) for y in range(n)} - occupied
    lines = set()
    for (x, y), (u, v) in combinations(sorted(occupied), 2):
        a, b = u-x, v-y
        g = gcd(a, b)
        a, b = a//g, b//g
        key = a, b, a*y-b*x
        if key in lines:
            continue
        lines.add(key)
        while 0 <= x-a < n and 0 <= y-b < n:
            x -= a
            y -= b
        hits = []
        while 0 <= x < n and 0 <= y < n:
            if (x, y) in occupied:
                hits.append((x, y))
            else:
                available.discard((x, y))
            x += a
            y += b
        if len(hits) >= 3:
            isolates.difference_update(hits)
    return isolates, available


def fill(n, selected, rng):
    """Rule 1 on a given sample. The removed sites may be selected again."""
    isolates, _ = classify(n, selected)
    core = set(selected) - isolates
    complement = [(x, y) for x in range(n) for y in range(n) if (x,y) not in core]
    return core | set(rng.sample(complement, len(isolates)))


def sample(n, m, k, rng):
    """Return (sample, isolates) or None if this one trial fails."""
    if n < 1 or not 0 <= k <= m <= n*n:
        raise ValueError('require n >= 1 and 0 <= k <= m <= n*n')
    initial = {divmod(i, n) for i in rng.sample(range(n*n), m-k)}
    base = fill(n, initial, rng)
    old, available = classify(n, base)
    if old or len(available) < k:
        return None
    new = set(rng.sample(sorted(available), k))
    result = base | new
    if classify(n, result)[0] != new:
        return None
    return result, new


def sample_path(n, m, b, rng):
    """One trial on levels 0,...,b. Return [(sites, isolates), ...] or None.

    The joint law approximates one coupling, not independent draws.
    This reference implementation checks every prefix directly.
    """
    if n < 1 or not 0 <= b <= m <= n*n:
        raise ValueError('require n >= 1 and 0 <= b <= m <= n*n')
    initial = {divmod(i, n) for i in rng.sample(range(n*n), m)}
    base = fill(n, initial, rng)
    old, available = classify(n, base)
    if old or len(available)<b:
        return None
    tail = rng.sample(sorted(base), b)
    added = rng.sample(sorted(available), b)
    if classify(n, base | set(added))[0] != set(added):
        return None
    result = [(base.copy(), set())]
    new = set()
    for x, y in zip(tail, added):
        base.remove(x)
        if classify(n, base)[0]:
            return None
        new.add(y)
        result.append((base | new, new.copy()))
    return result


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('n','m','k'):
        parser.add_argument(key, type=int)
    parser.add_argument('--seed', type=int)
    parser.add_argument('--path', action='store_true', help='use k as the last level')
    args = parser.parse_args()
    function = sample_path if args.path else sample
    out = function(args.n, args.m, args.k, Random(args.seed))
    if out is None:
        print('Failure in one trial. No resampling was performed.')
    elif args.path:
        for k,(sites,isolates) in enumerate(out):
            print('Level', k, 'Sites:', sorted(sites), 'Isolates:', sorted(isolates))
    else:
        print('Sites:', sorted(out[0]))
        print('Isolates:', sorted(out[1]))
