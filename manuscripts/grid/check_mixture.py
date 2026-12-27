"""Finite tests of Section 17. Python 3.10+, no external packages."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from check_window import Form, log


def g(q):
    return (q*log(q) if q else Form()) + (1-q)


def trial(n,k,w,label):
    total = sum(w.values())
    f = [F(2*i+1-n,n) for i in range(n)]
    def score(x):
        return sum(f[i] for i in x)
    def test(s,b):
        y = score(s)-b
        return len(s)*y+y*y+1
    def entropy(masses):
        return sum((a*log(1/a) for a in masses if a),Form())
    def qvals(s,prior):
        z = sum(prior.values())
        return {i:F(sum(a for x,a in prior.items() if i not in x),z) for i in s}
    joint = {}
    cumulative = prev = Form()
    observations = updates = forced = 0
    for m in range(n-k+1):
        cond = info = gain = Form()
        for sites in combinations(range(n),k+m):
            s = frozenset(sites)
            a = {x:v for x,v in w.items() if x<=s}
            z = sum(a.values())
            if not z:
                continue
            observations += 1
            prob = F(z,total*comb(n-k,m))
            q = qvals(s,a)
            groups = {}
            for x,v in a.items():
                groups.setdefault(label(x),{})[x] = v
            cond += prob*entropy([F(sum(group.values()),z) for group in groups.values()])
            for b,group in groups.items():
                mass = sum(group.values())
                part = prob*F(mass,z)
                r = qvals(s,group)
                gain += part*sum(g(r[i])-g(q[i]) for i in s)
                af = sum(f[i]*g(r[i]) for i in s)*F(1,k)
                v = {x:1+sum((log(r[i]) for i in s-x),Form())*F(1,k) for x in group}
                joint[s,b] = af,v
                if not m:
                    continue
                # Mutual information directly from the joint law of (label, J).
                for i in s:
                    joint_mass = F(sum(vv for x,vv in group.items() if i not in x),z*m)
                    if not joint_mass:
                        forced += 1
                        continue
                    info += prob*joint_mass*log(joint_mass/(F(mass,z)*q[i]/m))
                # Moving-test identity conditional on S and label.
                lhs = rhs = Form()
                psi = test(s,b)
                for x,wt in group.items():
                    for i in s-x:
                        updates += 1
                        old,oldv = joint[s-{i},b]
                        before = test(s-{i},b)
                        lhs += wt*(before*old-psi*af)
                        rhs += wt*(psi*f[i]*(oldv[x]-v[x])+(before-psi)*old)
                assert lhs == rhs
        if m:
            assert info == cond-prev == gain*F(1,m)
            cumulative += info
        else:
            assert not cond and not gain
        prev = cond
    assert cumulative == prev
    return observations,updates,forced


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    stats = [0,0,0]
    cases = 0
    for n,k in [(3,1),(4,2),(5,3),(6,2),(7,4),(8,5)]:
        edges = list(map(frozenset,combinations(range(n),k)))
        for kind in range(3):
            w = {x:1 if not kind else 1+(7*t+t*t)%11
                 for t,x in enumerate(edges) if kind<2 or t%3==0}
            # Include full revelation and a constant label as endpoint checks.
            for lab in [lambda x:0, lambda x:int(0 in x),
                        lambda x:sum(2*i+1-n for i in x)//n,
                        lambda x:sum(2**i for i in x)]:
                stats = [a+b for a,b in zip(stats,trial(n,k,w,lab))]
                cases += 1
    print(cases,"prior and label combinations.")
    print(*stats,"(observations, plant and deletion updates, forced label-site rows).")
    print("Label information, entropy increments, total cost and moving-test identities agree exactly.")


if __name__ == "__main__":
    main()
