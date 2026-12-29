"""Exact finite checks for Section 9. Python 3.10+, no dependencies."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial


def powerset(s):
    for k in range(len(s)+1):
        for a in combinations(s, k):
            yield frozenset(a)


def cubes(n=3):
    board = frozenset(product(range(n), repeat=2))
    lines = []
    for a, b, c in combinations(board, 3):
        if (b[0]-a[0])*(c[1]-a[1]) == (b[1]-a[1])*(c[0]-a[0]):
            lines.append(frozenset((a, b, c)))
    iso, law = {}, [Counter() for _ in range(len(board)+1)]
    for S in powerset(board):
        bad = frozenset().union(*(e for e in lines if e <= S))
        iso[S] = S-bad
        law[len(S)][iso[S]] += 1
    for q in range(1, 5):
        sums = [Counter() for _ in range(len(board)+1-q)]
        total = active = mixed = 0
        for tup in combinations(board, q):
            new = frozenset(tup)
            for S in powerset(board-new):
                total += 1
                delta = Counter()
                relevant = set()
                for A in powerset(new):
                    key = iso[S|A]
                    delta[key] += (-1)**(q-len(A))
                    for x in new-A:
                        if key != iso[S|A|{x}]:
                            relevant.add(x)
                sums[len(S)].update(delta)
                if any(delta.values()):
                    mixed += 1
                    assert relevant == new
                if relevant != new:
                    continue
                active += 1
                D = frozenset(x for x in new if x in iso[S|{x}])
                O = set()
                for x in new-D:
                    old = [y for A in powerset(new-{x})
                           for y in iso[S|A]-iso[S|A|{x}]]
                    assert old and old[0] in iso[S] | D
                    if old[0] in S:
                        O.add(old[0])
                anchors = O | D
                assert len(anchors) <= q
                for x in new-D:
                    assert any(x in e and e <= S|new and e & anchors for e in lines)
        for j, row in enumerate(sums):
            scale = comb(len(board), j)*comb(len(board)-j, q)
            for key in set(iso.values()):
                exact = sum((-1)**(q-i)*comb(q, i)*
                            Q(law[j+i][key], comb(len(board), j+i)) for i in range(q+1))
                assert Q(row[key], scale) == exact
        print(f"order {q}: cubes={total}, all coordinates active={active}, nonzero mixed signed measures={mixed}")
    return law


def discrete(law):
    N = len(law)-1
    checks = 0
    for p in [Q(1, 6), Q(1, 3), Q(1, 2), Q(2, 3)]:
        m = int(N*p)
        theta = N*p-m
        weights = [comb(N,k)*p**k*(1-p)**(N-k) for k in range(N+1)]
        assert sum(weights) == 1
        for key in set().union(*law):
            f = [Q(row[key],comb(N,k)) for k,row in enumerate(law)]
            d = f[m+1]-f[m]
            d2 = f[m+2]-2*f[m+1]+f[m]
            d3 = max(abs(f[k+3]-3*f[k+2]+3*f[k+1]-f[k]) for k in range(N-2))
            error = 0
            for k, w in enumerate(weights):
                u = k-m
                rem = f[k]-f[m]-u*d-Q(u*(u-1),2)*d2
                assert abs(rem) <= abs(u*(u-1)*(u-2))*d3/6
                error += w*rem
            left = sum(x*y for x,y in zip(weights,f))-f[m]
            assert left == theta*d+(N*p*(1-p)+theta**2-theta)*d2/2+error
            for step in range(1,(N-m)//2+1):
                assert f[m+2*step]-2*f[m+step]+f[m] == sum(
                    f[m+i+j+2]-2*f[m+i+j+1]+f[m+i+j]
                    for i in range(step) for j in range(step))
            checks += 1
    print(f"binomial averages with signed remainders and step identities={checks}")


def mul(x, y):
    # Coefficients through degree two, including the factorial denominator.
    return tuple(sum(x[i]*y[k-i] for i in range(k+1)) for k in range(3))


def scores():
    checks = 0
    for j in range(1,6):
        for mass in (Q(7,4),Q(j)):
            probs = (Q(1,5),Q(3,10),Q(1,2))
            slopes = (Q(-7,3),Q(2,3),Q(4,5))
            curv = (Q(-5,2),Q(-1,2),Q(1,5))
            means = [mass*p for p in probs]
            jets = [(m,m*l,m*(l*l+r)/2) for m,l,r in zip(means,slopes,curv)]
            b = sum(p*x for p,x in zip(probs,slopes))
            b2 = sum(p*x for p,x in zip(probs,curv))
            var = sum(p*(x-b)**2 for p,x in zip(probs,slopes))
            d1, d2 = sum(x[1] for x in jets), sum(x[2] for x in jets)
            for theta, c in [(Q(0),Q(5,4)),(Q(7,10),Q(13,10))]:
                rows = []
                for seq in product(range(3), repeat=j):
                    f = (Q(1),-d1,d1*d1/2-d2)
                    for i in seq:
                        f = mul(f,jets[i])
                    Z = sum(slopes[i]-b for i in seq)
                    Z2 = sum(curv[i]-b2 for i in seq)
                    rhs = (theta+c*b*(j-mass))*Z+c*(Z*Z-j*var+Z2)/2
                    rows.append((f[0], theta*f[1]+c*f[2], rhs))
                avg = sum(y for _,y,_ in rows)/sum(x for x,_,_ in rows)
                for x,y,target in rows:
                    assert y/x-avg == target
                    checks += 1
    print(f"centred scores checked from independent series products={checks}")


def constants():
    assert sum(Q(1,j) for j in range(1,51))-Q(3933,1000)>Q(9,16)
    assert sum(Q(3933,1000)**i/factorial(i) for i in range(20))>51
    assert Q(5,3)+Q(129,100)**3*(Q(5,3)-Q(3,8))<Q(9,2)
    print("rational bounds on slope and Euler constant passed")
    print("Finite checks only. No asymptotic estimates are inferred.")


if __name__ == "__main__":
    discrete(cubes())
    scores()
    constants()
