"""Check the intersection entropy comparison on finite probability spaces.

All masses, including the coded reference, use fractions. Entropies use
natural logarithms in double precision. No third-party modules required.
"""
from collections import defaultdict
from math import comb, fsum, log, prod
from random import Random
from packing import Q, subsets, solve, product_law, fixed_size


def divergence(p, q):
    return fsum(float(v)*log(v/q[i]) for i, v in p.items() if v)


def experiment(atoms, edges, pi, z, joint, depth):
    """joint[R,i] is the mass of the sample and one conditional draw."""
    marginal, prior = defaultdict(Q), defaultdict(Q)
    for (r, i), p in joint.items():
        assert i <= r and p > 0 and atoms[r] > 0 and z[i] > 0
        marginal[r] += p
        prior[i] += p
    assert sum(prior.values()) == 1
    C = divergence(joint, {(r,i): prior[i]*atoms[r]/pi(i) for r,i in joint})
    D, J = divergence(marginal, atoms), divergence(prior, z)
    law = {(r, (i,)): p for (r,i), p in joint.items()}
    ref = {(r, (i,)): atoms[r]*prior[i]/pi(i) for r in atoms
           for i in prior if i <= r}
    assert sum(ref.values()) == 1
    costs = []
    for j in range(1, depth+1):
        nxt, counts, mass = {}, defaultdict(Q), defaultdict(Q)
        for (r, hist), prob in law.items():
            union = frozenset.union(*hist)
            for i in edges:
                if (r,i) in joint:
                    x = prob * joint[r,i]/marginal[r]
                    nxt[r, hist+(i,)] = x
                    counts[hist, i & union] += x
                    mass[hist] += x
        costs.append(fsum(-float(x)*log(x/mass[h]) for (h,_), x in counts.items()))
        # Include histories absent under the true law. A default code
        # on those histories puts all mass at the empty intersection.
        newref = {}
        for (r, hist), prob in ref.items():
            union = frozenset.union(*hist)
            for i in edges:
                if i <= r and z[i]:
                    code = (counts[hist, i & union]/mass[hist] if mass[hist]
                            else Q(not (i & union)))
                    if code:
                        newref[r, hist+(i,)] = prob*code*z[i]/pi(i)
        law, ref = nxt, newref
        assert sum(law.values()) == 1 and sum(ref.values()) <= 1
        gap = (j+1)*C + fsum(costs) - j*(D-J)
        assert gap >= -1e-11 and abs(divergence(law, ref)-gap) < 1e-11
    return costs


def tests():
    rng = Random(54123)
    cases = 0
    for n in range(2, 6):
        for _ in range(4):
            l = rng.randrange(1, n+1)
            p = [Q(rng.randrange(1,6), 6) for _ in range(n)]
            space = list(subsets(range(n)))
            pool = [i for i in space if len(i) <= l]
            edges = rng.sample(pool, min(4, len(pool)))
            weights = {i: Q(rng.randrange(1,8)) for i in edges}
            models = [(product_law(p), {r: prod(p[i] if i in r else 1-p[i]
                       for i in range(n)) for r in space}),
                      (fixed_size(n,l), {r: Q(1,comb(n,l)) for r in space if len(r)==l})]
            for pi, atoms in models:
                z = solve(weights, pi, steps=3).z
                Z = {r: sum(w for i,w in weights.items() if i <= r) for r in atoms}
                a = {i: weights[i]*pi(i) for i in edges}
                for q in (1,2,3,4):
                    M = sum(atoms[r]*Z[r]**q for r in atoms)
                    joint = {(r,i): atoms[r]*Z[r]**(q-1)*weights[i]/M
                             for r in atoms for i in edges if i <= r}
                    H = experiment(atoms, edges, pi, z, joint, 3)
                    value = sum(a[i]**q*z[i]**(1-q) for i in edges)
                    assert log(M/value) <= sum(H[:q-1])+1e-11
                    cases += 1
                # A non-optimal feasible packing already suffices for
                # the lower estimate at zero. Remove one edge on purpose.
                sub = dict(z)
                sub[edges[-1]] = Q(0)
                mass = sum(sub.values())
                joint = {(r,i): atoms[r]*sub[i]/(mass*pi(i))
                         for r in atoms for i in edges if i <= r and sub[i]}
                H = experiment(atoms, edges, pi, sub, joint, 3)
                hit = sum(atoms[r] for r in atoms if Z[r])
                assert log(mass/hit) <= H[0]+1e-11
                cases += 1
                # Arbitrary joint law with some zero conditional probabilities.
                raw = {(r,i): Q(rng.randrange(5)) for r in atoms for i in edges if i <= r}
                raw[next(iter(raw))] = Q(1)
                total = sum(raw.values())
                experiment(atoms, edges, pi, z, {u: v/total for u,v in raw.items() if v}, 3)
                cases += 1
    print(cases, "joint laws, three intersection steps each, passed.")


def bell():
    print("One-row sharpness, n=1000000. Natural logarithms.")
    print(" q   Bell(q)  log moment    code entropy    log Bell(q)")
    n = 10**6
    stirling = [1]
    for q in range(1, 9):
        stirling = [0]+[stirling[b-1]+(b*stirling[b] if b < q else 0)
                       for b in range(1,q+1)]
        if q < 2:
            continue
        w = [prod(Q(n-i,n) for i in range(b)) for b in range(q+1)]
        M = sum(c*v for c,v in zip(stirling,w))
        H = fsum(-float(c*v/M)*log(v/M) for c,v in zip(stirling,w))
        B = sum(stirling)
        assert log(M) <= H+1e-12 and H <= log(B)+1e-12
        print(f"{q:2d} {B:9d} {log(M):12.8f} {H:15.8f} {log(B):14.8f}")


if __name__ == "__main__":
    tests()
    bell()
