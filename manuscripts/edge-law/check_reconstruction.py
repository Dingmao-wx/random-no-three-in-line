"""Check the binary reconstruction lemma against direct finite linear programs.

Requires SciPy. All score and prior calculations use rational arithmetic.
The independent minimax programs use floating point with absolute tolerance
2e-8 for the comparison. These checks do not test the grid asymptotics.
"""
from fractions import Fraction as F
from random import Random
from scipy.optimize import linprog


def law(raw):
    return [F(v, sum(raw)) for v in raw]


def push(p, labels):
    return [sum(x for x, l in zip(p, labels) if l == j)
            for j in range(max(labels)+1)]


def program(b, p, labels, preserve):
    # Variables K[j,i], two arrays of absolute errors and a TV radius.
    n, m = len(b), max(labels)+1
    off = n*m
    size = off+2*n+1
    eq, le, rhs = [], [], []
    bounds = [(0, None)]*size
    for j in range(m):
        row = [0]*size
        for i in range(n):
            row[j*n+i] = 1
            if preserve and labels[i] != j:
                bounds[j*n+i] = (0, 0)
        eq.append(row)
    for d, f in enumerate((b, p)):
        masses = push(f, labels)
        radius = [0]*size
        radius[-1] = -2
        for i in range(n):
            radius[off+d*n+i] = 1
            for sign in (-1, 1):
                row = [0]*size
                row[off+d*n+i] = -1
                for j in range(m):
                    row[j*n+i] = float(masses[j])*sign
                le.append(row)
                rhs.append(float(f[i])*sign)
        le.append(radius)
        rhs.append(0)
    res = linprog([0]*(size-1)+[1], le, rhs, eq, [1]*m,
                  bounds=bounds, method="highs")
    assert res.success, res.message
    return res.fun


def check(b, p, labels):
    u, v = push(b, labels), push(p, labels)
    h = [(x+y)/2 for x, y in zip(b, p)]
    s = [(x-y)/z if z else F(0) for x, y, z in zip(b, p, h)]
    a = [2*(x-y)/(x+y) if x+y else F(0) for x, y in zip(u, v)]
    def gain(t):
        return sum(z*(abs(x+t)-abs(a[j]+t))
                   for x, z, j in zip(s, h, labels))/4
    delta = max(gain(-x) for x in a)
    assert gain(0) <= delta
    upper = sum(z*abs(x-a[j]) for x, z, j in zip(s, h, labels))/4
    lower = sum(z*abs(x-a[j])/(1+abs(a[j])/2)
                for x, z, j in zip(s, h, labels))/4
    # Direct minimax on classwise conditional TV distances. The weighted
    # minimum is attained by choosing the more heavily weighted law per class.
    tv = [sum(abs(b[i]/x-p[i]/y) for i in range(len(b)) if labels[i] == j)/2
          if x*y else F(0) for j, (x, y) in enumerate(zip(u, v))]
    same = max(sum(min(t*x, (1-t)*y)*d for x, y, d in zip(u, v, tv))
               for t in (y/(x+y) for x, y in zip(u, v) if x+y))
    assert lower <= same <= upper and delta <= same
    for preserve, expected in enumerate((delta, same)):
        assert abs(program(b, p, labels, preserve)-float(expected)) < 2e-8
    return delta, same, gain(0)


if __name__ == "__main__":
    rng = Random(183)
    cases = [([4, 3, 3, 0], [0, 3, 3, 4], [0, 0, 1, 1]),
             ([1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 1]),
             ([1, 1, 0, 0], [0, 0, 1, 1], [0, 0, 1, 1])]
    for _ in range(117):
        n = rng.randint(3, 10)
        m = rng.randint(1, n)
        labels = list(range(m))+[rng.randrange(m) for _ in range(n-m)]
        rng.shuffle(labels)
        raw = [[rng.randrange(10) for _ in range(n)] for _ in range(2)]
        cases.append((*raw, labels))
    out = [check(law(x), law(y), z) for x, y, z in cases]
    print("Finite binary experiments:", len(out))
    print("Direct minimax linear programs:", 2*len(out))
    print("Strict cost of preserving the statistic:", sum(a < b for a, b, _ in out))
    print("Zero gain at equal priors but positive deficiency:",
          sum(c == 0 < a for a, b, c in out))
    print("First example (free, preserving, equal-prior gain):",
          *(str(v) for v in out[0]))
