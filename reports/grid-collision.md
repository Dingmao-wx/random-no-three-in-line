# A polynomial bound for the spatial correction

[Section 19, pp. 88–91](../manuscripts/grid/grid.pdf#page=88) · [Proof](../manuscripts/grid/collision.tex) · [Numerical checks](../manuscripts/grid/check_collision.py) · [Output](grid-collision-checks.txt)

## What this changes

The second moment χ_D of the regularized spatial density enters both the second term for the random maximum and the Gaussian component of the recovery window. Section 2 gave log χ_D = o(D). Theorem 19.1 gives χ_D = o(D^(3/2)). Corollary 19.2 expands the denominator of the second term with the same additive error as Theorem 13.1. When the expected number of retained sites is n, the displacement from the variational root is o(n (log log n)^(3/2) / log n) almost surely, under either sampling scheme.

The [Gaussian scales](grid-window.md) are o(√n (log log n)^(3/4)). The [plant-dependent centre](grid-plantcentre.md) can still fluctuate. No upper bound on the full recovery width follows here. Boundedness of χ_D and square integrability of the unregularized limit remain open.

## How to check the argument

1. Average the minimizer with a translate before contracting. The entropy gap is at least one quarter of the squared Hellinger distance in the convention without the factor one half. Retain the **weight** r + r′ in the cubic gap. Dropping it would lose the sampling law needed in Lemma 19.3.
2. In the signed-radius Fourier integral the plane is counted twice. Formula (19.7) is Gaussian filtered backprojection with the zero integral of the ramp kernel subtracted. For the standard inversion method see [Bryan, The Mathematics of CT Scanners](https://www.rose-hulman.edu/~bryan/invprobs/talk4.pdf). The proof gives all normalization factors. A displacement of a planar measure projects to different offsets in different directions. Averaging over a disk gives the scalar interval estimate (19.8).
3. The smoothing estimate integrates the square **against the original measure**. Combining it with the entropy cost at h = 1/(t√D) bounds the probability of density above t. The final layer integral uses the separate maximum-density estimate of Lemma 2.1 for the square. Only the tail inequalities are claimed for a general fixed convex body.
4. Proposition 19.4 takes the strip thickness to zero with D fixed. The trace relative to uniform area on a flat side is 1 + aD J(μ_D). The zero-extended area density can jump across the side. Apply the Sobolev estimate only inside the square and use compactness of the projection operator for the strip contribution. The growing trace does not decide the limiting second moment.

## Numerical tests

Run `python -B manuscripts/grid/check_collision.py` from the repository root. The recorded output used SciPy 1.15.3. The first test uses an analytic Gaussian projection and an independently evaluated spatial convolution. Its density has unbounded support and serves only to check the inversion and weight. The second integrates the projected trapezoids of a square and its compressed image, with a degree-three exact rule between knots and adaptive integration in slope. The entropy remainder is −log(1−ε)−ε. The square is uniform here, so no stationarity at positive D is used or tested. Numerical tolerances refer to these examples. The variational and asymptotic proofs await independent review.
