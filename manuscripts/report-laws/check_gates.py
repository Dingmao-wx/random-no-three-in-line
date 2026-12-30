"""Finite checks for Sections 5 and 6, standard Python 3.10+."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod


def derivatives():
    cases = 0
    for r in range(8, 65):
        for u in range(1, r//8+1):
            for x in [F(r, 4), F(r, 3), F(r, 2), F(3*r, 4), F(2*r+1, 5)]:
                norm = total = first = second = 0
                for a in range(u+1):
                    factors = [x-h for h in range(a)]+[r-x-h for h in range(u-a)]
                    signs = [1]*a+[-1]*(u-a)
                    H = comb(u, a)*prod(factors)/prod(r-h for h in range(u))
                    score = sum(s/z for s, z in zip(signs, factors))
                    cost = sum(1/z**2 for z in factors)
                    total += H
                    first += H*score
                    second += H*(score**2-cost)
                    norm += H*abs(score**2-cost)
                assert total == 1 and first == second == 0
                assert norm*r*r <= 128*u
                cases += 1
    print("Exact real-parameter transcript checks:", cases)


# Each literal is a signed one-based variable index. A star is -1.
FAMILY = [
    [(1, 2), (-2, 3), (-1, -4), (5, -6)],
    [(2, -3), (4, 5), (-2, -6), (-4, 1)],
    [(-3, -4), (-1, 6), (3, 5), (-6, 2)],
    [(1, -2), (2, 4), (3, 6), (-5, 1)],
]


def index(lit):
    return abs(lit)-1


def val(lit):
    return int(lit > 0)


def first_live(formula, state):
    for term in FAMILY[formula]:
        if all(state[index(a)] in (-1, val(a)) for a in term):
            return term
    return ()


def query(formula, state, actual, limit):
    """Canonical path, stopping only at block boundaries."""
    work = list(state)
    blocks = []
    length = 0
    while length < limit:
        term = first_live(formula, work)
        positions = tuple(i for i, a in enumerate(term) if work[index(a)] < 0)
        if not positions:
            return blocks, int(bool(term))
        ids = tuple(index(term[i]) for i in positions)
        blocks.append((term, positions, tuple(actual[i] for i in ids)))
        length += len(ids)
        for i in ids:
            work[i] = actual[i]
    return blocks, None


def completions(state):
    free = [i for i, x in enumerate(state) if x < 0]
    for answers in product(range(2), repeat=len(free)):
        work = list(state)
        for i, x in zip(free, answers):
            work[i] = x
        yield tuple(work)


@lru_cache(None)
def depth(formula, state):
    if len({bool(first_live(formula, w)) for w in completions(state)}) == 1:
        return 0
    return 1+min(max(depth(formula, state[:i]+(b,)+state[i+1:]) for b in (0, 1))
                 for i in range(len(state)) if state[i] == -1)


def update(stage, encoded, state, actual):
    data = []
    for term, positions, witness in stage:
        real = []
        for pos in positions:
            i = index(term[pos])
            assert state[i] == encoded[i] == -1
            encoded[i] = val(term[pos])
            state[i] = actual[i]
            real.append(actual[i])
        data.append((positions, witness, tuple(real)))
    return tuple(data)


def choose(history):
    return (len(history)+sum((i+1)*b for i, b in enumerate(history))) % len(FAMILY)


def encode(restriction, actual, adaptive, width, stop):
    state, encoded = list(restriction), list(restriction)
    history, advice = [], []
    used = 0
    while used < stop:
        if adaptive:
            if len(history) == 4:
                return None
            j = len(history)
            stage, result = query(choose(history), state, actual, stop-used)
            history.append(0 if result is None else result)
        else:
            j = next((i for i in range(len(FAMILY)) if depth(i, tuple(state)) > width), None)
            if j is None:
                return None
            for path in completions(state):
                stage, result = query(j, state, path, width)
                if result is None:
                    break
            assert result is None
        if stage:
            data = update(stage, encoded, state, actual)
            if advice:
                assert j >= advice[-1][0]
            advice.append((j, data))
            used += sum(len(z[0]) for z in data)
    if adaptive:
        history += [0]*(4-len(history))
    return tuple(encoded), tuple(advice), tuple(history)


def decode(packet):
    encoded, advice, history = packet
    work = list(encoded)
    all_ids = set()
    for j, blocks in advice:
        formula = choose(history[:j]) if history else j
        corrections = {}
        for positions, witness, answers in blocks:
            # No term index is part of the advice.
            term = first_live(formula, work)
            assert term and all(work[index(a)] == val(a) for a in term)
            for pos, x, y in zip(positions, witness, answers):
                i = index(term[pos])
                assert i not in all_ids
                all_ids.add(i)
                corrections[i] = y
                work[i] = x
        for i, x in corrections.items():
            work[i] = x
    for i in all_ids:
        work[i] = -1
    return tuple(work)


def roundtrips():
    for adaptive, width, stop in [(False, 1, 3), (False, 2, 3), (True, 1, 4)]:
        count = mismatch = multiple = 0
        for restriction in product([-1, 0, 1], repeat=6):
            for actual in completions(restriction):
                packet = encode(restriction, actual, adaptive, width, stop)
                if packet:
                    assert decode(packet) == restriction
                    count += 1
                    multiple += len(packet[1]) >= 2
                    mismatch += any(w != v for _, stage in packet[1] for _, w, v in stage)
        assert count and multiple and (adaptive or mismatch)
        print("Round trips, multi-stage, witness differs:",
              ("adaptive" if adaptive else "common"), width, count, multiple, mismatch)


def wiring():
    n = 4
    all_inputs = list(product(range(2), repeat=n))
    middle = [x for x in all_inputs if sum(x) == 2]
    laws = []
    for i, j, k, l in product(range(n), repeat=4):
        def dist(inputs):
            counts = [0]*3
            for x in inputs:
                counts[x[i]*x[j]+x[k]*x[l]] += 1
            return [F(c, len(inputs)) for c in counts]
        laws.append((dist(middle), dist(all_inputs)))
    def bin2(q):
        return ((1-q)**2, 2*q*(1-q), q*q)
    null = bin2(F(1, 4))
    mixed = [sum(bin2(F(sum(x), n)**2)[a] for x in all_inputs)/2**n for a in range(3)]
    for model, target in enumerate([null, mixed]):
        for a in range(3):
            assert sum(x[model][a] for x in laws)/len(laws) == target[a]
    event = [a for a in range(3) if mixed[a] > null[a]]
    avg = sum(mixed[a]-null[a] for a in event)
    best = max(sum(cube[a]-slice_law[a] for a in event) for slice_law, cube in laws)
    assert best >= avg > 0
    print("Wirings, signed mean and best for the chosen event:", len(laws), avg, best)


def expansion():
    # Template F(x)=x^2. Differentiate the count polynomial at 1/2.
    print("Copies, N, averaged TV, relative signed residual")
    for j in (1, 4, 12):
        base = []
        deriv = []
        for a in range(j+1):
            p = F(comb(j, a)*3**(j-a), 4**j)
            dl = 4*a-F(4, 3)*(j-a)
            ddl = -8*a-F(40, 9)*(j-a)
            base.append(p)
            deriv.append(p*(dl**2+ddl))
        assert sum(base) == 1 and sum(deriv) == 0
        for n in (32, 128, 512, 2048):
            coeff = [0]*(j+1)
            for x in range(n+1):
                w = comb(n, x)
                for a in range(j+1):
                    coeff[a] += w*comb(j, a)*x**(2*a)*(n*n-x*x)**(j-a)
            law = [F(c, 2**n*n**(2*j)) for c in coeff]
            assert sum(law) == 1
            tv = sum(abs(x-y) for x, y in zip(law, base))/2
            error = sum(abs(x-y-z/(8*n)) for x, y, z in zip(law, base, deriv))/2
            if j == 1:
                assert error == 0
            print(f"{j:2} {n:5} {float(tv):.9f} {float(error/tv):.6f}")
        assert error < tv/50


if __name__ == "__main__":
    derivatives()
    roundtrips()
    wiring()
    expansion()
