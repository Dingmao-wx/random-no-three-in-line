"""Section 7. Rational centred blocks and numerical rotations (mpmath 1.3)."""
from math import comb, factorial as fac
from fractions import Fraction as Q
import mpmath as mp
from check_relative import matmul, inverse, trim_checks


def tr(A):
    return list(map(list, zip(*A)))


def real(x):
    return mp.mpf(x.numerator)/x.denominator


def block_test(k, W):
    # Remove sqrt(tau_j) from columns of b, and sqrt(tau_i) from g.
    n = 2*k+1
    T = [Q(fac(i), (4*W)**i) for i in range(n)]
    I = [[Q(i == j) for j in range(n)] for i in range(n)]
    D = [[sum(Q((-k)**h * comb(j-h, i), fac(h)) for h in range(j-i+1))
          for j in range(n)] for i in range(n)]
    E = [[sum(Q((-1)**(j-i-h)*k**h * comb(j, i+h), fac(h)) for h in range(j-i+1))
          for j in range(n)] for i in range(n)]
    assert matmul(E, D) == matmul(D, E) == I and D[k-1][k] == 0
    # Rows of L and B are polynomials in the original variable x.
    L = [[Q((-1)**(i+j)*comb(i, j)*2**j, fac(j)) if j <= i else Q(0)
          for j in range(n)] for i in range(n)]
    B = [[Q((-k)**(i-j)*2**j, fac(i-j)*fac(j)) if j <= i else Q(0)
          for j in range(n)] for i in range(n)]
    assert matmul(tr(D), L) == B
    S = [row[:k]+[Q(0)]*(k+1) for row in E[:k]]+I[k:]
    mixed = B[:k]+L[k:]
    assert matmul(tr(S), mixed) == L
    A = matmul(S, D)
    assert [row[:k] for row in A] == [row[:k] for row in I]
    assert [row[k] for row in A[k:]] == [Q(1)] + [Q(0)]*k
    K = matmul([[r[j]*T[j] for j in range(n)] for r in A], tr(A))
    assert matmul(matmul(tr(mixed), K), mixed) == matmul(
        tr(B), [[x*T[i] for x in row] for i, row in enumerate(B)])
    # A nonsymmetric residual with mean zero for Exp(1) marginals.
    H = [[Q(0) for _ in range(n)] for _ in range(n)]
    H[k][k], H[k+1][k-1] = Q(1), Q(2)
    H[k-1][k+2], H[k-2][k-1] = -Q(3, 2), -Q(3, 2)
    assert sum(map(sum, H)) == 0
    Hm = matmul(matmul(S, H), tr(S))
    C = [[x-T[k]*y for x, y in zip(r, s)] for r, s in zip(K, Hm)]
    U = [row[:k] for row in C]
    V = matmul(inverse(U[:k]), C[:k])
    F = matmul(U, V)
    assert F[:k] == C[:k] and [row[:k] for row in F] == U
    assert matmul(matmul([row[:k] for row in F], inverse(U[:k])), F[:k]) == F
    err = sum(abs(x-y) for r, s in zip(F, C) for x, y in zip(r, s))/T[k]
    assert err < 20*Q(k*k, W)
    return tr(U), V, T, mixed, B, err


def rotation(k, W):
    X, Y, T, mixed, B, err = block_test(k, W)
    # Upper bounds for perturbing either factor away from centred b.
    R = 12*k*mp.log(mp.mpf(W)/k)
    u = mp.mpf(k)/(2*mp.sqrt(W))
    delta = mp.exp(-k)
    J = mp.zeros(k)
    for i in range(1, k):
        J[i, i-1] = mp.sqrt(i)
        J[i-1, i] = -mp.sqrt(i)
    e = mp.eye(k)[:, 0]
    h = mp.matrix([0]+[1/mp.sqrt(k-1)]*(k-1))
    O = (mp.eye(k)+(mp.cos(delta)-1)*(e*e.T+h*h.T)
         + mp.sin(delta)*(h*e.T-e*h.T))*mp.expm(u*J)
    assert mp.norm(O.T*O-mp.eye(k)) < mp.mpf('1e-78')
    low = []
    for side, A in enumerate((X, Y)):
        power = matmul(A, mixed)
        scale = [mp.sqrt(real(x)) for x in T[:k]]
        F = mp.matrix([[real(q)*scale[i]**(1 if side else -1)
                        for q in row] for i, row in enumerate(power)])
        baseline = mp.matrix([[real(q)*scale[i] for q in row] for i, row in enumerate(B[:k])])
        diff = F-baseline
        pert = mp.norm(mp.matrix([sum(abs(diff[i,j])*R**j for j in range(2*k+1))
                                  for i in range(k)]))
        # Duhamel plus the last rotation, uniformly on the interval.
        size = mp.exp(R**2/(2*W))
        tail = size*mp.sqrt(k)*u*(R/mp.sqrt(W))**k/mp.sqrt(fac(k))
        first = mp.exp(-u*R/mp.sqrt(W))
        gain = min(mp.cos(delta)*first-mp.sin(delta)*size,
                   (mp.sin(delta)*first-(1-mp.cos(delta))*size)/mp.sqrt(k-1))
        # A second, independent interval estimate uses Bernstein coefficients.
        degree = 2*k
        power_rot = O*F
        bern = min(sum(power_rot[i,j]*R**j*comb(r,j)/comb(degree,j)
                       for j in range(r+1))
                   for r in range(degree+1) for i in range(k))
        coarse = gain-tail-pert
        if coarse <= 0:
            print(f"k={k} W={W} side={side} coarse bound {mp.nstr(coarse,5)} inconclusive")
        low.append(max(coarse, bern))
        assert low[-1] > 0
        for j in range(21):
            val = O*F*mp.matrix([(R*j/20)**l for l in range(2*k+1)])
            assert min(val) >= low[-1]-mp.mpf('1e-80')
    print(f"k={k:2d} W={W:12d} residual/tau={mp.nstr(real(err), 6):>11} "
          f"factor margins {mp.nstr(low[0], 5)} {mp.nstr(low[1], 5)}")


def large(k, W):
    # Only the displacement of the unperturbed columns in these large tests.
    t = 12*k*mp.log(mp.mpf(W)/k)/mp.sqrt(W)
    u = mp.mpf(k)/(2*mp.sqrt(W))
    norm = mp.exp(t*t/2)
    tail = norm*mp.sqrt(k)*u*t**k/mp.sqrt(fac(k))
    delta = mp.exp(-k)
    first = mp.exp(-u*t)
    # sin(delta)>=delta/2, 1-cos(delta)<=delta^2/2
    margin = (delta*first-delta**2*norm)/(2*mp.sqrt(k-1))
    assert 0 < tail < margin and first/2 > delta*norm+margin
    print(f"k={k} k^3/W={k**3/W:g} k^2/W={k*k/W:g} "
          f"log10(tail/margin)={mp.nstr(mp.log10(tail/margin), 7)}")


if __name__ == "__main__":
    trim_checks()
    with mp.workdps(120):
        for k in (3, 5, 9, 14):
            for scale in (10**5, 10**6):
                rotation(k, scale*k**4)
        for k in (4096, 16384, 65536):
            large(k, 16*int(mp.sqrt(k))*k**2)
