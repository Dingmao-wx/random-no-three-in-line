"""Section 7. Exact block tests and numerical positivity checks (mpmath 1.3.0)."""
from fractions import Fraction as Q
from math import comb, factorial
from random import Random
import mpmath as mp


def trim_checks():
    rng = Random(271828)
    for _ in range(500):
        n = rng.randrange(2, 31)
        p = [rng.randint(1, 23) for _ in range(n)]
        a = [rng.randint(-80, 80) for _ in p]
        b = [rng.randint(-20, 20) for _ in p]
        mask = [rng.randrange(2) for _ in p]

        def cost(f):
            z = [x*w for x, w in zip(f, p)]
            return sum(map(abs, z))+abs(sum(z))

        first = cost([x+y for x, y in zip(a, b)])
        after = cost([(1-d)*x+y for x, y, d in zip(a, b, mask)])
        assert after-first <= 2*sum(w*abs(y)*d for w, y, d in zip(p, b, mask))
    print("500 exact deletion checks for norm plus absolute mass.")


def matmul(A, B):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*B)] for row in A]


def inverse(A):
    n = len(A)
    Z = [row+[Q(i == j) for j in range(n)] for i, row in enumerate(A)]
    for i in range(n):
        assert Z[i][i]
        Z[i] = [z/Z[i][i] for z in Z[i]]
        for j in range(n):
            if i != j:
                Z[j] = [x-Z[j][i]*y for x, y in zip(Z[j], Z[i])]
    return [row[n:] for row in Z]


def run(k, W):
    # Unscaled e_i basis. E[e_i(Exp(1))]=1. The signed perturbation
    # H has mean zero and exercises both mixed orientations and the low block.
    n = 2*k+1
    T = [Q(factorial(i), (4*W)**i) for i in range(n)]
    K = [[sum(T[j]*comb(j, i)*comb(j, l) for j in range(max(i, l), n))
          for l in range(n)] for i in range(n)]
    # Independently convert back to the monomial basis.
    L = [[Q((-1)**(i+j)*comb(i, j)*2**j, factorial(j)) if j <= i else Q(0)
          for j in range(n)] for i in range(n)]
    assert all(sum(c*factorial(j) for j, c in enumerate(row)) == 1 for row in L)
    original = matmul(matmul(list(zip(*L)), K), L)
    for i in range(n):
        for j in range(n):
            assert original[i][j] == (Q(1, W**i*factorial(i)) if i == j else 0)
    H = [[Q(0) for _ in range(n)] for _ in range(n)]
    H[k][k], H[k+1][k-1] = Q(1), Q(2)
    H[k-1][k+2], H[k-2][k-1] = -Q(3, 2), -Q(3, 2)
    assert sum(map(sum, H)) == 0
    C = [[x-T[k]*y for x, y in zip(r, s)] for r, s in zip(K, H)]
    U = [r[:k] for r in C]
    B = matmul(inverse(U[:k]), C[:k])
    F = matmul(U, B)
    assert F[:k] == C[:k] and [r[:k] for r in F] == U
    assert matmul(matmul([r[:k] for r in F], inverse(U[:k])), F[:k]) == F
    err = sum(abs(x-y) for r, s in zip(F, C) for x, y in zip(r, s))/T[k]
    assert err < 20*Q(k**3, W)

    # Bound every rotated factor on [0,R] by summing absolute
    # nonconstant monomial coefficients at R. This part is numerical.
    def real(q):
        return mp.mpf(q.numerator)/q.denominator

    R = 12*k*mp.log(mp.mpf(W)/k)
    O = mp.matrix([[mp.sqrt(mp.mpf(2 if j else 1)/k) *
                    mp.cos(mp.pi*j*(i+mp.mpf('0.5'))/k)
                    for j in range(k)] for i in range(k)])
    assert mp.norm(O.T*O-mp.eye(k)) < mp.mpf('1e-85')
    bounds = []
    for side, A in enumerate([list(zip(*U)), B]):
        # Insert reciprocal scalings into the two unscaled factors.
        power = matmul(A, L)
        D = O*mp.matrix([[real(q)*mp.sqrt(real(T[i]))**(1 if side else -1)
                          for q in row] for i, row in enumerate(power)])
        bounds.append(min(D[i, 0]-sum(abs(D[i, j])*R**j for j in range(1, n))
                          for i in range(k))*mp.sqrt(k))
    assert min(bounds) > 0
    print(f"k={k:2d}  W={W:12d}  residual/tau={mp.nstr(real(err), 8):>13}  "
          f"scaled lower bounds {mp.nstr(bounds[0], 8)}, {mp.nstr(bounds[1], 8)}")


if __name__ == "__main__":
    trim_checks()
    with mp.workdps(100):
        for k in (3, 5, 9, 14):
            for scale in (10**5, 10**6):
                run(k, scale*k**4)
