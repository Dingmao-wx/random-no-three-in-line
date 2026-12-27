"""Finite binomial tilt for the transversal manuscript (standard library only).

Everything here is floating point. The predicted log hit from saddle() is an
asymptotic expression, not a fixed-size error bound. Supply log(number of edges)
so that very large orthogonal arrays need never be materialized.
"""
from math import exp, log, fsum, lgamma, pi, sqrt


class Tilt:
    def __init__(self, k, q, log_edges, p):
        if not (k >= 1 and q >= 2 and 0 < p < 1):
            raise ValueError("require k >= 1, q >= 2, 0 < p < 1")
        self.k, self.q, self.p = k, q, p
        self.lam = q*p
        self.h = k*(1-p)/self.lam
        self.log_m = log_edges+k*log(p)
        mode = min(int((q+1)*p), q)
        # Compute relative binomial probabilities out from a mode. Keep the
        # zero term for normalization, but omit it at every tilt, including 0.
        weights = [0.]*(q+1)
        weights[mode] = 1.
        for j in range(mode, 0, -1):
            weights[j-1] = weights[j]*(j/(q-j+1))*((1-p)/p)
            if weights[j-1] == 0:
                break
        for j in range(mode, q):
            weights[j+1] = weights[j]*((q-j)/(j+1))*(p/(1-p))
            if weights[j+1] == 0:
                break
        self.norm = fsum(weights)
        self.rows = [(log(i/self.lam), w) for i, w in enumerate(weights) if i and w]

    def cumulants(self, t):
        """Return K(t), K'(t), K''(t)."""
        b = [(x, v*exp(t*x)) for x, v in self.rows]
        mass = fsum(w for x, w in b)
        mu = fsum(x*w for x, w in b)/mass
        var = fsum((x-mu)**2*w for x, w in b)/mass
        return (t*self.log_m + self.k*log(mass/self.norm),
                self.log_m + self.k*mu, self.k*var)

    def saddle(self):
        if not self.cumulants(0)[1] < 0 < self.cumulants(1)[1]:
            raise ValueError("no interior saddle")
        t = root(lambda t: self.cumulants(t)[1], 0., 1.)
        K, _, V = self.cumulants(t)
        return t, K + lgamma(1-t)-log(t)-0.5*log(2*pi*V)


def root(f, lo, hi):
    if not f(lo) <= 0 <= f(hi):
        raise ValueError("root not bracketed")
    for _ in range(48):
        mid = (lo+hi)*0.5
        if f(mid) > 0:
            hi = mid
        else:
            lo = mid
    return (lo+hi)*0.5


def centre(k, q, log_edges, j):
    """Solve K'_p(j)=0 for j=0 (existence) or j=1 (recovery)."""
    if j not in (0, 1):
        raise ValueError("choose 0 or 1")
    return root(lambda p: Tilt(k, q, log_edges, p).cumulants(j)[1],
                1e-8/q, 1-1e-10)


if __name__ == "__main__":
    print("Mean one, k=q, d=(q-1)/2. Saddle predictions, not observed frequencies.")
    print(" q    h        tilt      log hit   lambda_rec  lambda_0   lambda_hit")
    for q in [101, 401, 1601, 64007]:
        d = (q-1)//2
        a = d*log(q)
        law = Tilt(q, q, a, exp(-a/q))
        t, lh = law.saddle()
        low, high = [q*centre(q, q, a, j) for j in (1, 0)]
        print(f"{q:5} {law.h:8.3f}  {t:.6f}  {lh:9.4f}   "
              f"{low:9.5f} {law.lam:10.5f} {high:10.5f}")
