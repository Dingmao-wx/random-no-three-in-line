"""Exact tests for Section 16. Run with Python 3.10+ and assertions enabled."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb


class Form(dict):
    """Linear combination of 1 (key 0) and logs of primes."""
    def __add__(self, other):
        ans = Form(self)
        if not isinstance(other, Form):
            other = Form({0: other})
        for i,c in other.items():
            ans[i] = ans.get(i,0)+c
            if not ans[i]:
                del ans[i]
        return ans

    __radd__ = __add__

    def __mul__(self, c):
        return Form({i:w*c for i,w in self.items() if w*c})

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + other*(-1)


@cache
def logint(n):
    assert n >= 1
    out = defaultdict(int)
    p = 2
    while p*p <= n:
        while n % p == 0:
            out[p] += 1
            n //= p
        p += 1
    if n > 1:
        out[n] += 1
    return Form(out)


def log(q):
    assert q > 0
    return logint(q.numerator)-logint(q.denominator)


def trial(n, k, weights, f):
    pop = frozenset(range(n))
    def value(s):
        return sum(f[i] for i in s)
    total = sum(weights.values())
    data = {}
    mean, inside, outside = [], [], []
    cases = forced = zero_pairs = 0
    for m in range(n-k+1):
        current = noise = rest = Form()
        for sites in combinations(pop,k+m):
            s = frozenset(sites)
            support = {x:w for x,w in weights.items() if x<=s}
            z = sum(support.values())
            if not z:
                continue
            cases += 1
            prob = F(z,total*comb(n-k,m))
            pr = {x:F(w,z) for x,w in support.items()}
            q = {i:sum((p for x,p in pr.items() if i not in x),F()) for i in s}
            g = {i:(log(a)*a if a else Form())+(1-a) for i,a in q.items()}
            af = sum(f[i]*g[i] for i in s)*F(1,k)
            v = {x:sum((log(q[i]) for i in s-x),Form())*F(1,k)+1 for x in pr}
            a = sum(v[x]*pr[x] for x in pr)
            assert a == sum(g.values())*F(1,k)
            data[s] = af,v
            current += prob*af
            noise += prob*sum(v[x]*pr[x]*value(s-x) for x in pr)
            rest += prob*a*value(pop-s)
            if m == 0:
                continue
            lhs = mid = rhs = Form()
            for i in s:
                if not q[i]:
                    forced += 1
                    continue
                small, old = data[s-{i}]
                lhs += q[i]*(small-af)
                for x,p in pr.items():
                    if i not in x:
                        mid += f[i]*p*(old[x]-v[x])
                for j in s:
                    joint = sum((p for x,p in pr.items() if i not in x and j not in x),F())
                    if not joint:
                        zero_pairs += 1
                    prod = q[i]*q[j]
                    term = log(joint/prod)*joint if joint else Form()
                    rhs += (term+(prod-joint))*(f[i]*F(1,k))
            assert lhs == mid == rhs
        if m:
            assert mean[-1]-current == outside[-1]*F(1,n-k-m+1)-noise*F(1,m)
        mean.append(current)
        inside.append(noise)
        outside.append(rest)

    for p in (F(1,100),F(1,4),F(1,2),F(3,4),F(99,100)):
        d = score = Form()
        for j in range(n-k+1):
            mass = comb(n-k,j)*p**j*(1-p)**(n-k-j)
            d += mean[j]*(mass*((n-k)*p-j))
            score += (outside[j]*p-inside[j]*(1-p))*mass
        assert d == score
    return cases,forced,zero_pairs


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    totals = [0,0,0]
    trials = 0
    for n,k in [(2,1),(4,2),(5,2),(6,3),(7,4),(8,5)]:
        edges = [frozenset(x) for x in combinations(range(n),k)]
        for kind in range(4):
            weights = {x:(1 if not kind else 1+(j*j+3*j)%13)
                       for j,x in enumerate(edges) if kind<2 or j%(kind+1)==0}
            for shift in (0,3):
                f = [F(2*i-n+1+shift,n) for i in range(n)]
                nums = trial(n,k,weights,f)
                totals = [a+b for a,b in zip(totals,nums)]
                trials += 1
    print(trials,"prior and test combinations,",5*trials,"independent mixtures.")
    print(*totals,"(observations, forced rows skipped, zero joint entries in remaining rows).")
    print("All three conditional expressions, both global identities and E[V|S] agree exactly.")


if __name__ == "__main__":
    main()
