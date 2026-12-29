"""Finite checks for Section 8.7. Python standard library and critical.py."""
from fractions import Fraction as F
from itertools import product
from critical import _A, _log

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

A, B = _A()
S = 10**9


def bounds(q):
    # Round outwards before the nested logarithm. D=1 in (8.24).
    low, high = _log(F(q))
    a, b = F(int(S*low), S), F(int(S*high)+1, S)
    m = int(2*A*(a+_log(a)[0]+1))
    assert m == int(2*B*(b+_log(b)[1]+1))
    return m, 2*A*a, 2*B*b


def tail(t, j):
    return (1+t)/(1+t+j)


def tree():
    # A prefix of six ones has consecutive denominators 13 and 8.
    # Two distinct weights correspond to the two signs of the mark.
    states = [(13, 8, F(1), F(1), F(1))]
    nodes = 0
    for n in range(6, 10):
        nxt = []
        for q, v, original, tilted, compensator in states:
            t = F(v, q)
            m, x, y = bounds(q)
            accepted = 1-tail(t, m)
            probs, labels = [], []
            for k in range(1, m+1):
                p = (1+t)/((t+k)*(t+k+1))/accepted
                # Independent cylinder length ratio.
                d = k*q+v
                assert p == F(q*(q+v), d*(d+q))/accepted
                a, b = max(0, (x/k-1)/2), max(0, (y/k-1)/2)
                assert (0 < a <= 1) == (0 < b <= 1) and (a == 0) == (b == 0)
                probs.append(p)
                labels.append(0 if not a else 1 if a <= 1 else 2)
            i, j = int(x/3), int(x)
            assert i == int(y/3) and j == int(y)
            assert 0 <= i <= j <= m and sum(probs) == 1
            assert sum(p for p,l in zip(probs,labels) if l == 1) == (
                tail(t,i)-tail(t,j))/accepted
            assert sum(p for p,l in zip(probs,labels) if l == 0) == (
                tail(t,j)-tail(t,m))/accepted
            w = [F(1,2 if n%2 else 3) if l == 1 else F(1) for l in labels]
            mean = sum(p*r for p,r in zip(probs,w))
            assert 0 < mean <= 1
            for k,(p,r) in enumerate(zip(probs,w),1):
                nxt.append((k*q+v, q, original*p*r, tilted*p*r/mean, compensator*mean))
            nodes += 1
        assert sum(s[3] for s in nxt) == 1
        assert all(z == u*c for _,_,z,u,c in nxt)
        states = nxt
    print("Adaptive parents", nodes, "leaves", len(states), "normalised mass", sum(s[3] for s in states))


def intervals():
    # 0 absent, 1 retained, 2 too large. Independent sweep of unit cells.
    tested = 0
    M = 10
    for labels in product(range(3), repeat=M-1):
        keep = [i for i,a in enumerate(labels,1) if a == 1]
        big = [i for i,a in enumerate(labels,1) if a == 2]
        for delta in range(1,6):
            close = [(i,j) for i,j in zip(keep,keep[1:]) if j-i <= delta]
            if not all(any(i < k < j for k in big) for i,j in close):
                continue
            actual = sum(any(z < k <= z+delta for k in keep) for z in range(M-delta))
            assert len(close) <= len(big)
            assert delta*(len(keep)-len(big)-2) <= actual <= delta*len(keep)
            tested += 1
    print("Clipped unions passing the successive-pair hypothesis", tested)


if __name__ == "__main__":
    tree()
    intervals()
