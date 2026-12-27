"""Finite LP in Proposition 5.2. Requires NumPy, SciPy and plot_edge.py.
All printed constants are discretisations, without certified error bounds.
"""
from math import factorial
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import eye, hstack, kron
from plot_edge import edge_values


def constant(t, p, z, q, k):
    """Return half the weighted L1 minimum and check both LP objectives."""
    if k < 1 or k != int(k):
        raise ValueError("k must be a positive integer")
    t, p, z, q = (np.asarray(x, dtype=float) for x in (t, p, z, q))
    if (t.ndim != 1 or z.ndim != 1 or p.shape != t.shape or q.shape != z.shape
            or not np.all(p > 0) or not np.all(q > 0)):
        raise ValueError("use matching vectors and strictly positive weights")
    tpow = np.vander(t, k, increasing=True)
    zpow = np.vander(z, k, increasing=True)
    design = hstack((kron(eye(len(t)), zpow), kron(tpow, eye(len(z)))), format="csr")
    weights = np.outer(p / p.sum(), q / q.sum()).ravel()
    target = np.outer(t**k, z**k).ravel() / factorial(k)
    # Maximise E[(u-b)G] subject to E[(u-b)S]=0 for all S and |u|<=1.
    # This is the LP dual of approximation with the prescribed mean.
    mass = np.asarray(design.T @ weights)
    mat = hstack((design.T.multiply(weights), -mass[:, None]), format="csr")
    obj = np.r_[-weights * target, weights @ target]
    res = linprog(obj, A_eq=mat, b_eq=np.zeros(len(mass)), method="highs",
                  bounds=[(-1, 1)]*len(target) + [(None, None)],
                  options={"primal_feasibility_tolerance": 1e-9,
                           "dual_feasibility_tolerance": 1e-9})
    if not res.success:
        raise RuntimeError(res.message)
    # Equality multipliers recover the primal fit, checking the mean constraint too.
    fit = -design @ res.eqlin.marginals
    value = weights @ np.abs(target-fit)
    if (abs(value + res.fun) > 1e-6 or abs(weights @ (target-fit)) > 1e-7
            or np.max(np.abs(mat @ res.x)) > 1e-7):
        raise ArithmeticError("finite primal-dual discrepancy")
    return value / 2


def run():
    # Closed check. Under uniform binary marginals the k=1 residual has
    # absolute value 1/4, witnessed by the product of two alternating signs.
    for k, reference in [(1, .125), (2, 0)]:
        got = constant([0, 1], [1, 1], [0, 1], [1, 1], k)
        if abs(got-reference) > 1e-9:
            raise ArithmeticError("binary example")
    print("Uniform binary example: C1=1/8, C2=0")
    print("N   height   marginal product    C1         C2")
    for N in (16, 32, 64):
        # t=-2 log(u), y=u^2/2 on the reflected half edge.
        u = (np.arange(N) + .5) / N
        t, y = -2*np.log(u), u*u/2
        z = (1-2*y)*np.log((1-y)/y)
        mesh = 16*N
        grid, weight, _ = edge_values(mesh, mesh)
        p = u/u.sum()
        q = u*np.interp(y, grid, weight)
        q /= q.sum()
        marginal = (p @ abs(t-t@p)) * (q @ abs(z-z@q)) / 2
        c1, c2 = [constant(t, p, z, q, k) for k in (1, 2)]
        if not (0 < c2 and marginal/3 - 1e-7 <= c1 < marginal):
            raise ArithmeticError("unexpected coefficient")
        print(f"{N:2}  {mesh:5}       {marginal:.6f}       {c1:.6f}   {c2:.6f}")
    print("Finite LP checks passed. Rows are numerical approximations.")


if __name__ == "__main__":
    run()
