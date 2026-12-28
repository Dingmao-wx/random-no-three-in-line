# Random exposure and moments above one

[Section 25, pp. 112–115](../manuscripts/grid/grid.pdf#page=112) · [Source](../manuscripts/grid/reveal.tex) · [Section 24](grid-change.md)

## Two results to check separately

Theorem 25.1 uses the range and sampling laws of Theorem 22.1. For the full solution count the error in log(E Z^(1+t) / (μ h^t)) is at most t k exp(−b d) up to t = c / log(e + log log d). Here h = max(1,μ). This includes critical ratios where the mean alone gives no useful hit probability. Size bias gives the exponential tail in uniform planting. The prior change in Corollary 23.2 costs at most the relative entropy multiplied by log(e + log log d)/c. The denominator still diverges.

Theorem 25.2 is independent of the geometry. Consider any finite vector and a binary label of probability σ in (0,1/2]. Reveal a subset of the coordinates independently of the data and of each other, with rates at most 1/64 and sum J. Fix any full-support product reference on the same alphabets. Let δ be the expected chi-squared divergence of the observed marginal from the corresponding reference marginal. A predictor with average error at most σ/64 forces

    δ log(64(1+J)) ≥ σ/65536.

The coordinates in the data can be dependent. The predictor sees the mask. The divergence concerns just the coordinates it sees and does not include the label.

## Proof checks

1. Mix in the reference with label zero. This puts the density above 1/2 on every observation and divides the divergence by four. Keep posterior moments under the mixture and density norms under the reference.
2. In (25.4) sum over **ordered** missing pairs. Conditional centering under the reference kills the cross terms of the density differences. The posterior increments are centered under the conditional mixture. Subtracting the product of the two conditional marginals gives both terms of the off-diagonal estimate.
3. In (25.5) use the weight 1−t until the final interval of length 1/(64(1+J)). The integral of the reciprocal weight over that first interval produces the logarithm. The trivial derivative bound covers the rest. Compare the resulting posterior upper bound with the predictor lower bound, keeping σ in each estimate.
4. For the grid, reuse (24.9). Excluding primes up to 64 and all repeated small factors costs a probability bounded away from zero. Transfer the **event** of small relative error. The optimal error divided by σ is bounded by one. Compute the divergence directly under the independent prime mask, whose squarefree divisibility probabilities agree with the spectral weights. Equations (24.3) and (24.7) cover the two denominator ranges.
5. For a fixed positive t one possible sufficient condition is a uniform bound on the sum of square roots of the dyadic masses in (25.7) by a constant times √δ for the grid laws. Establishing such a bound remains open. A high degree by itself causes no loss in (25.7) when all the mass lies in one band.

## Exact finite examples

[Calculator](../manuscripts/grid/exposure.py) · [Checks](../manuscripts/grid/check_reveal.py) · [Output](reveal-checks.txt)

From manuscripts/grid run `python -B check_reveal.py` with Python 3.10 or later. The calculator enumerates masks and uses a Boolean Möbius transform to compute the polynomials of the proof. Use small alphabets and dimensions. For example, with two identical fair bits and the first bit as label, the divergence is one only when both bits are seen. The optimal prediction error is half the probability of seeing neither.

~~~python
from fractions import Fraction as R
from exposure import Exposure, at
half, p = R(1, 2), R(1, 64)
law = {((0, 0), 0): half, ((1, 1), 1): half}
x = Exposure(law, [(half, half)] * 2, [p, p])
assert x.delta == p**2 and at(x.error) == half*(1-p)**2
assert x.derivative_bounds(half)
~~~

The test compares the polynomial derivatives against direct differences on masks, checks parity laws and rare labels, and verifies the prime divisibility calculation. A separate symmetric example with 384 repeated bits meets the prediction hypothesis. These finite examples do not verify the limiting grid argument.

## Lean coverage

[Source](../lean/RandomExposure.lean) · [16 statements](reveal-statements.txt) · [Axiom report](reveal-axioms.txt)

The module checks finite identities for the posterior gain, the difference of pair densities, bounds on diagonal and off-diagonal contributions, and the numerical contradiction. In `prediction_cost`, d denotes δ and L denotes the logarithmic factor. The integrated upper bound, transfer and Cauchy–Schwarz inequalities are hypotheses. The mask differentiation, integration, arithmetic estimates and Theorem 25.1 remain paper proofs.

With the pinned toolchain and dependencies, run from lean

~~~sh
lake build RandomExposure
lake env lean --trust=0 CheckRandomExposure.lean
lake env lean --trust=0 PrintRandomExposure.lean
~~~
