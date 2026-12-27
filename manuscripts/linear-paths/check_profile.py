"""Exact checks for the finite decompositions in Sections 6-9. Run without -O."""
from fractions import Fraction as F
from itertools import combinations, product
from math import exp, pi, prod, sqrt
from pair_score import Host
from steiner_profile import pasch_counts, critical_errors

if not __debug__:
    raise RuntimeError("enable assertions")


def check_designs():
    def binary(N):
        return Host(N, [(x-1, y-1, (x ^ y)-1) for x, y in combinations(range(1, N+1), 2)
                        if y < (x ^ y)])

    affine = Host(9, [e for e in combinations(range(9), 3)
                      if all(sum(x//d for x in e) % 3 == 0 for d in [1, 3])])
    cyclic = Host(13, [[(x+a) % 13 for a in e] for x in range(13)
                       for e in [(0, 1, 4), (0, 2, 7)]])
    for host in (binary(7), affine, cyclic, binary(15)):
        N = host.N
        count, rho = pasch_counts(host)
        # In a linear triple system four triples on six points form a Pasch.
        direct = sum(len(frozenset.union(*four)) == 6
                     for four in combinations(host.edges, 4))
        assert count == direct
        total = 0
        for x, y in host.A:
            _, edges = host.witnesses(x, y)
            total += sum(n*n for n in edges.values())
        assert total == len(host.A)*(N-3)*(1+rho)
        if N == 13:
            assert 0 < rho < 1
        else:
            assert rho == int(N != 9)
        print(f"STS({N:2d}) Pasches={count:3d} rho={str(rho):5s} squared weights={total}")
    try:
        pasch_counts(Host(6, [(0,1,2), (3,4,5)]))
    except ValueError:
        return
    raise AssertionError("non-Steiner host accepted")


def check_schedule():
    # Independent toy parameters, deliberately allowing schedule collisions.
    H, U, k, n = 3, 8, 3, 2
    steps = range(H)
    marks = range(H+1)  # H is null
    hazards = [F(1, 6), F(1, 4), F(1, 3)]
    weights = {(0, 1): F(1, 5), (1, 2): F(-1, 4), (0, 2): F(1, 3)}
    R = [prod((1-u for u in hazards[:i]), start=F(1)) for i in marks]
    r = [R[i]*hazards[i] for i in steps] + [R[H]]
    schedule = [F(1,U)]*H + [F(U-H,U)]
    birth = [R[i]/U for i in steps]
    null = 1 - sum(birth)
    birth.append(null)
    assert sum(birth) == sum(schedule) == sum(r) == 1
    checked = projected = 0
    total = 0
    for old in product(marks, repeat=k):
        D = set(old) - {H}
        qold = prod(r[i] for i in old)
        base = []
        norm = []
        for i, u in enumerate(hazards):
            active = [x for x in range(k) if old[x] >= i]
            loss = tuple(x for x in active if old[x] == i)

            def mass(e):
                return u**len(e)*(1-u)**(len(active)-len(e))*(1+weights.get(e, 0))

            Z = sum(mass(e) for j in range(len(active)+1) for e in combinations(active, j))
            assert Z == 1 + u*u*(1-u)**(len(active)-2)*sum(
                weights[e] for e in combinations(active, 2))
            norm.append(Z / mass(()))
            base.append(mass(loss)/Z)
        L0 = prod(base) / qold
        reduced = {}
        for sched in product(marks, repeat=n):
            J = set(sched) - {H}
            p_sched = prod(schedule[i] for i in sched)
            kernel = prod((int(i not in D) if i in J else base[i]) for i in steps)
            formula = qold * L0 * int(D.isdisjoint(J)) * prod(norm[i] for i in J)
            assert formula == kernel
            checked += 1
            total += p_sched * kernel
            # Integrate the unnormalized avoidance event over the hidden clocks.
            for times in product(marks, repeat=n):
                obs = tuple(i if i <= t else H for i, t in zip(sched, times))
                prob = p_sched * prod(r[i] for i in times)
                reduced[obs] = reduced.get(obs, 0) + prob * int(D.isdisjoint(J))
        assert sum(reduced.values()) == (1-F(len(D),U))**n
        qD = sum(((1-R[i])/U for i in D), F(0))/null
        for obs in product(marks, repeat=n):
            ref = prod(birth[i] for i in obs)
            projected += 1
            assert reduced[obs] == ref * int(D.isdisjoint(obs)) * (1-qD)**obs.count(H)
    assert total == 1
    print("Schedule likelihood cells:", checked, "total mass:", total)
    print("Projected avoidance cells:", projected, "(exact rational arithmetic)")


def check_integrals():
    # Integrate the positive part of the likelihood difference, splitting at the cut.
    for lam, rho in product((0.25, 1.0, 4.0), (0, 0.5, 1)):
        sig = sqrt(lam*(1+rho)/4)
        result = critical_errors(lam, rho)
        for alpha, answer in zip((0, lam/2), result):
            lo = sig/2 - alpha/sig
            step = (12-lo)/25000
            integral = 0
            for j in range(25000):
                z = lo + (j+0.5)*step
                integral += (exp(sig*z-sig**2/2+alpha)-1)*exp(-z*z/2)
            estimate = exp(-alpha)*integral*step/sqrt(2*pi)
            assert abs(estimate-answer) < 1e-7
        time_series = [critical_errors(lam, rho, t) for t in (0, .05, .5, 2, 8)]
        assert time_series[0] == (0, 0)
        for values in zip(*time_series, result):
            assert all(a <= b for a, b in zip(values, values[1:]))
        print(f"lambda={lam:.2f} rho={rho:.1f} old={result[0]:.7f} all={result[1]:.7f}")


if __name__ == "__main__":
    check_designs()
    check_schedule()
    check_integrals()
    print("Finite identities and numerical profile checks passed.")
