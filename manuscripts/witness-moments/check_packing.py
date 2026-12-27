"""Exact small-law checks, including deliberate early termination of the solver."""
from packing import Q, subsets, solve, product_law, fixed_size
from math import comb, prod
from random import Random


def check(w, pi, atoms, steps):
    C = solve(w, pi, steps=steps)
    assert sum(atoms.values()) == 1
    for S in C.pi:
        assert C.pi[S] == sum(p for R, p in atoms.items() if S <= R)
    m = sum(C.a.values())
    assert sum(C.expected_parts().values()) == m
    Z = {R: sum((b for X, b in w.items() if X <= R), Q(0)) for R in atoms}
    assert m == sum(Z[R]*p for R, p in atoms.items())
    local = {X: max(sum(a for Y, a in C.a.items() if S <= Y)/pi(S)
                    for S in subsets(X)) for X in w}
    for scores, upper, reverse in [
        (C.D, C.factor*C.B, 1), (local, C.B, 2**max(map(len, w)))]:
        v = sum(p*w[X]*Z[R]/scores[X]
                for R,p in atoms.items() for X in w if X <= R)
        r = sum(p*w[X]*scores[X]/Z[R]
                for R,p in atoms.items() for X in w if X <= R)
        assert v <= upper*m and r <= reverse*m
    a, b = C.hit()
    assert a <= sum(p for R,p in atoms.items() if Z[R]) <= b
    a, b = C.second()
    assert a <= sum(p*Z[R]**2 for R,p in atoms.items()) <= b
    for t in (Q(1,3), m, 5*m):
        a, b = C.capped(t)
        assert a <= sum(p*min(t,Z[R]) for R,p in atoms.items()) <= b
    return C.factor


def main():
    rng = Random(88143)
    cases, worst = 0, {}
    for steps in (1, 250):
        worst[steps] = Q(1)
        for n in range(2, 7):
            V = range(n)
            for _ in range(8):
                l = rng.randrange(1,n+1)
                p = [Q(rng.randint(1, 5), 5) for i in V]
                prod_atoms = {R: prod(p[i] if i in R else 1-p[i] for i in V)
                              for R in subsets(V)}
                fixed_atoms = {R: Q(1,comb(n,l)) for R in subsets(V) if len(R)==l}
                allowed = [X for X in subsets(V) if len(X) <= min(3,l)]
                w = {X: Q(rng.randint(1,40), rng.randint(1,8)) for X in
                     rng.sample(allowed, rng.randint(1,min(len(allowed),12)))}
                for pi, atoms in [(product_law(p),prod_atoms),(fixed_size(n,l),fixed_atoms)]:
                    worst[steps] = max(worst[steps],check(w,pi,atoms,steps))
                    cases += 1
    print(cases, "exact law checks passed (product and fixed size).")
    print("Largest certified factors by iteration limit:",
          {k:round(float(v),6) for k,v in worst.items()})
    # Rank-one obstruction to charging the greedy cover.
    for n in range(1,25):
        weights = [Q(1,3**i) for i in range(n)]
        assert all(w > sum(weights[i:])/2 for i,w in enumerate(weights))
        assert Q(n,2) >= 1-Q(1,2**n)
    print("Greedy singleton counterexample checked for n = 1,...,24.")


if __name__ == "__main__":
    main()
