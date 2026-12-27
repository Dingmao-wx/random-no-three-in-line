"""Finite audits of the growing-rank argument. Requires mpmath 1.3.0."""
from fractions import Fraction as F
from math import comb, factorial
from mpmath import mp


def lower():
    # Exact Gram matrix of L_i(2x) under exp(-2x) dx and coefficient ratios.
    p = [[F(comb(i, j) * (-2)**j, factorial(j)) for j in range(i+1)]
         for i in range(19)]
    for i, a in enumerate(p):
        for j, b in enumerate(p):
            s = sum(x*y*F(factorial(l+h), 2**(l+h+1))
                    for l, x in enumerate(a) for h, y in enumerate(b))
            assert s == F(int(i == j), 2)
        for j, x in enumerate(a):
            l = i-j
            term = x*x*factorial(j)*factorial(i)/4**i
            assert term == F(factorial(i)**3, factorial(j)**3*4**l*factorial(l)**2)
            assert term <= F(i**(3*l), 4**l*factorial(l)**2)
    for k in range(30):
        for l in range(35):
            lhs = F(factorial(k)*comb(k+l, l)**2, factorial(k+l))
            rhs = sum(F(comb(k, j), factorial(j)*factorial(l-j))
                      for j in range(min(k, l)+1))
            assert lhs == rhs
    print("1050 exact coefficients of the nodal-error majorant.")
    print("361 exact Laguerre inner products and 190 coefficient comparisons.")


def upper(k, W):
    # Build the Gram matrix without truncating the exponential series.
    W = mp.mpf(W)
    R = 12*k*mp.log(W/k)
    r = R**2/W
    d = int(mp.floor(64*r))
    m = k-d
    assert m > 0
    alpha = 1-mp.mpf(d+1)/k  # delta = 0 for the test
    nodes = [x/(2*alpha) for x in mp.gauss_quadrature(m, 'laguerre')[0]]
    assert 0 < min(nodes) <= max(nodes) < R

    def kernel(x, y):
        return mp.hyp1f1(1, d+1, x*y/W)

    def v(j, x):
        return x**j*mp.sqrt(factorial(d)/(W**j*factorial(d+j)))

    gram = mp.matrix([[kernel(x, y) for y in nodes] for x in nodes])
    V = mp.matrix([[v(j, x) for x in nodes] for j in range(m)])
    bridge = V * gram**-1
    # The Cholesky factor gives Gram--Schmidt in the projected e_j order.
    B = mp.cholesky(bridge*V.T)**-1 * bridge
    O = mp.matrix([[mp.sqrt(mp.mpf(2 if i else 1)/m) *
                    mp.cos(mp.pi*i*(l+mp.mpf('0.5'))/m)
                    for i in range(m)] for l in range(m)])
    assert mp.norm(O.T*O-mp.eye(m)) < mp.mpf('1e-90')
    scaled_min = mp.inf
    data = []
    for x in nodes+[R*j/16 for j in range(17)]:
        z = O*B*mp.matrix([kernel(t, x) for t in nodes])
        scaled_min = min(scaled_min, min(z)*mp.sqrt(m))
        assert min(z) > 0
        w = [x**j/mp.sqrt(W**j*factorial(j)) for j in range(d)]
        w.extend(x**d*u/mp.sqrt(W**d*factorial(d)) for u in z)
        assert len(w) == k and min(w) >= 0
        q = mp.fprod(x-t for t in nodes)
        err = kernel(x, x)-mp.fdot(z, z)
        bound = factorial(d)*q**2/(W**m*factorial(k))*mp.exp(r+2*mp.sqrt(k*r))
        tol = mp.mpf('1e-100')
        assert -tol <= err <= bound+tol
        data.append((x, w, x**(2*d)*max(0, err)/(W**d*factorial(d))))
    for x, v1, e1 in data:
        for y, v2, e2 in data:
            assert abs(mp.exp(x*y/W)-mp.fdot(v1, v2)) <= mp.sqrt(e1*e2)+tol
    print(f"k={k:2d}  W={int(W):9d}  d={d}  m={m:2d}  pairs={len(data)**2:4d}"
          f"  min rotated coordinate times sqrt(m) = {mp.nstr(scaled_min, 8)}")


if __name__ == '__main__':
    mp.dps = 230
    lower()
    for case in [(3, 10**9), (5, 10**8), (8, 10**8), (12, 10**8)]:
        upper(*case)
