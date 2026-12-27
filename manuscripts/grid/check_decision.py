"""Posterior deletion checks on finite hypergraphs. Python 3.10+, standard library."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from check_critical import legal


def dot(a, b):
    return sum((x*y for x,y in zip(a,b)), F(0))


def curve(n, weights, f):
    """Return the mean overlap u[T] for all T, checking the finite identities."""
    k = len(next(iter(weights)))
    assert k < n and k > 0 and sum(f) == 0 and max(map(abs,f)) <= 1
    assert all(len(x)==k and w>0 and x<=set(range(n)) for x,w in weights.items())
    total = sum(weights.values())
    alpha = sum(w*sum(f[i] for i in x) for x,w in weights.items()) / (k*F(total))
    error = sum(w*abs(sum(f[i] for i in x)/k-alpha) for x,w in weights.items()) / total
    u, ed, data = {}, {}, {}
    count = forced = steps = 0
    for t in range(k,n+1):
        m = t-k
        u[t] = ed[t] = mass = defect = weighted = F(0)
        for sites in combinations(range(n),t):
            s = frozenset(sites)
            support = {x:w for x,w in weights.items() if x<=s}
            z = sum(support.values())
            if not z:
                continue
            count += 1
            prob = F(z, total*comb(n-k,m))
            mass += prob
            mu = [F(sum(w for x,w in support.items() if i in x),z) for i in range(n)]
            cov = [[F(sum(w for x,w in support.items() if i in x and j in x),z)
                    -mu[i]*mu[j] for j in range(n)] for i in range(n)]
            q = dot(mu,mu)/k
            data[s] = (mu,q)
            # Count pairs using intersections directly, independently of covariance.
            raw = sum(wx*wy*len(x&y)*(k-len(x&y))
                      for x,wx in support.items() for y,wy in support.items())
            delta = F(raw,z*z*k*k)
            tr = sum(dot(v,v) for v in cov)/k**2
            cross = dot(mu,[dot(v,mu) for v in cov])/k**2
            assert q*(1-q) == delta+tr+2*cross
            costs = [dot(v,v)/(k*k*(1-a)) if a < 1 else F(0)
                     for a,v in zip(mu,cov)]
            d = sum(costs)
            df = dot(costs,f)
            assert 0 <= d <= 1 and q*(1-q) <= 2*delta+6*d
            assert cross**2 <= q*(1-q)*d
            local_error = sum(w*abs(sum(f[i] for i in x)/k-alpha)
                              for x,w in support.items()) / z
            assert abs(df-alpha*d) <= 48*delta+local_error
            u[t] += prob*q
            ed[t] += prob*d
            defect += prob*delta
            if not m:
                continue
            dl = fl = F(0)
            for i in s:
                if mu[i] == 1:
                    forced += 1
                    assert not any(cov[i])
                    continue
                steps += 1
                prev, old = data[s-{i}]
                assert all(prev[j] == mu[j]-cov[i][j]/(1-mu[i]) for j in range(n))
                diff = (old-q)*(1-mu[i])/k
                dl += diff
                fl += f[i]*diff
            assert dl == d
            assert fl == df - 2*dot(mu,[dot(v,f) for v in cov])/k**2
            weighted += prob*fl
        assert mass == 1
        if m:
            assert u[t-1]-u[t] == F(k,m)*ed[t]
            rest = F(m,k)*(F(t-1,n-t+1)+F(k,n-k))
            # Compare the remainder to sqrt(m)/k by squaring its positive part.
            assert max(0,abs(weighted)-rest)**2 <= F(m,k*k)
            assert max(0,abs(alpha)*ed[t]-48*defect-3*error-rest)**2 <= F(m,k*k)
    assert u[k] == 1
    a = n-k
    for p in (F(1,100),F(1,4),F(1,2),F(3,4),F(99,100)):
        law = [comb(a,j)*p**j*(1-p)**(a-j) for j in range(a+1)]
        dp = sum(law[j]*u[k+j]*(a*p-j)/(1-p) for j in range(a+1))
        assert dp == k*sum(law[j]*ed[k+j] for j in range(a+1))
        assert 4*dp*dp <= a*p/(1-p)
        # Smoothing by an independent cutoff variable K.
        pmf = {t:u[t]-u.get(t+1,0) for t in u}
        assert min(pmf.values()) >= 0 and sum(pmf.values()) == 1
        assert sum(law[j]*u[k+j] for j in range(a+1)) == sum(
            pmf[t]*sum(law[:t-k+1]) for t in pmf)
    return u,(count,steps,forced)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    totals = [0,0,0]
    trials = 0
    for n,k in [(4,1),(5,2),(6,3),(7,4),(9,3),(9,4),(9,5),(9,6)]:
        edges = [frozenset(x) for x in combinations(range(n),k) if n!=9 or legal(x)]
        for kind in range(3):
            weights = {x:(1 if kind == 0 else (sum(i*i+3 for i in x)%7+1))
                       for j,x in enumerate(edges) if kind < 2 or j%4 == 0}
            f = [F(2*i-n+1,n-1) for i in range(n)]
            if n==9:
                f = [F(1,8) if i!=4 else F(-1) for i in range(n)]
            u,nums = curve(n,weights,f)
            if n==9 and kind==0:
                print("3x3 grid k =",k,"mean overlap in order T=k,...,9:",
                      " ".join(f"{float(v):.5f}" for v in u.values()))
            totals = [a+b for a,b in zip(totals,nums)]
            trials += 1
    print(trials,"priors,",5*trials,"binomial mixtures.")
    print(*totals,"(observations, positive deletion steps, forced sites skipped).")
    print("All finite comparisons passed in rational arithmetic.")


if __name__ == '__main__':
    main()
