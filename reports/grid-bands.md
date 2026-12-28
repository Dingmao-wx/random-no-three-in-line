# How many scales must carry information about a label?

[Section 26, pp. 115–118](../manuscripts/grid/grid.pdf#page=115) · [Source](../manuscripts/grid/bands.tex) · [Random exposure](grid-reveal.md)

## What can be tested

Suppose independent coordinate selections, independent also of the data, allow accurate prediction of a binary label. The data can have arbitrary dependence. Section 25 tests their distance from a full-support product law. Section 26 also tests how the positive label is distributed across degrees.

Write σ for the label probability in (0,1/2], δ for the mean chi-squared divergence of the observed coordinates from the product reference, and p for the largest selection rate, at most 1/64. Multiply each rate by t. Let U(t) be the mean squared reference density of half the subprobability of seeing the coordinates and the positive label. The factor one half agrees with the auxiliary mixture in Section 25. The coefficient of degree j is the weighted squared norm on coordinate sets of size j.

Measure the gains in U over consecutive intervals with endpoints 0, 1/2, 3/4, 7/8, … . From each gain subtract the interval length times 4pσ/(1−p), taking the positive part. Call the resulting sequence R.

* For δ ≤ σ, the sum of squares of R is at most 256σδ. No prediction assumption enters this bound.
* If δ ≤ σ/65536 and the mean prediction error is at most σ/64, the sum of R is at least σ/100. Any H intervals carrying half this sum satisfy Hδ ≥ σ/10240000.
* Along a sequence with error and δ both o(σ), assume that for each η > 0 only a bounded number of rates exceed η. Then every collection of o(σ/δ) dyadic **degree** bands together carries o(σ). The full nonconstant mass is σ(1−σ)/4 + o(σ). The rate assumption is used in passing from interval excesses to this last conclusion.

In the grid application the degrees count distinct prime divisors of Fourier denominators. A failure of mixing in the proposed fixed-order argument would force any o(sd/u) bands of the positive label to carry o(s). A proof of concentration on a bounded number of bands in this regime would suffice. The grid moment interval remains the one in Section 25.

## Checks on the proof

1. Condition on the reveal clocks. The density and label subdensity are martingales under the reference. The posterior is a martingale under the mixture. Use the density **after** the jump to change measure.
2. Include the first jump across 4/3 in the earlier part. For the strictly later jumps use only one terminal bound over all intervals. Applying a separate full divergence budget on each interval would invalidate the square-sum conclusion.
3. The degree expansion has nonnegative terms. Setting finitely many large rates to zero decreases every coefficient. The endpoint estimate for the label before and after this operation bounds their combined loss.
4. Proposition 26.3 gives the sharp leading constant one for the logarithm in the normalized integral over nonnegative-coefficient polynomials. Nested products on prime residues realize the lower bound. This only shows the limitation of that integral estimate. The example does not exhibit accurate prediction in the small-divergence regime.

## Exact calculations

[Calculator](../manuscripts/grid/bands.py) · [Checks](../manuscripts/grid/check_bands.py) · [Transcript](bands-checks.txt)

From manuscripts/grid run `python -B check_bands.py` with Python 3.10 or later. The test includes a branch with strictly positive post-stop energy, enumerates ordered prefix schedules and checks three rational analogues of the nested-product example. The calculator is exponential in dimension. For an individual law use

~~~python
from fractions import Fraction as R
from bands import LabelSpectrum
half, p = R(1, 2), R(1, 64)
law = {((0, 0), 1): half, ((1, 1), 0): half}
x = LabelSpectrum(law, [(p, 1-p), (half, half)], [p, p])
assert x.delta <= x.sigma
mass, squares = x.bounds(depth=12)
assert mass[0] > 0 and squares[1] <= 256*x.sigma*x.delta
band, gain, excess = x.interval(0)
assert band <= 12*gain
~~~

The bounds include the entire uncomputed tail via U(1) minus the last computed value of U. The example illustrates the unconditional square-sum estimate. It does not meet the accurate prediction hypothesis.

## Formal coverage

[LabelSpectrum.lean](../lean/LabelSpectrum.lean) · [13 statements](bands-statements.txt) · [Axioms](bands-axioms.txt)

The module covers the jump bound, the conditional terminal estimate on a stopped branch, the finite square-sum bound for arbitrary selections of intervals, and numerical steps in the mass and degree estimates. In `band_bound` the integrated curvature and error budgets are hypotheses. The clock process, passage to infinitely many intervals, asymptotic corollary, arithmetic application and sharpness construction are paper proofs.

From lean with the pinned toolchain and dependencies, run

~~~sh
lake build LabelSpectrum
lake env lean --trust=0 CheckLabelSpectrum.lean
lake env lean --trust=0 PrintLabelSpectrum.lean
~~~
