# A common mixing law for two recovery experiments

[Section 17, pp. 79–83](../manuscripts/grid/grid.pdf#page=79) · [Source](../manuscripts/grid/mixture.tex) · [Finite checks](../manuscripts/grid/check_mixture.py) · [Output](grid-mixture-checks.txt) · [Width lower bounds](grid-window.md)

### What the representation predicts

Use the planted grid with the common k of Section 15. Write u for the expected fraction shared by two posterior solutions. Theorem 17.1 approximates the whole curve in each of two experiments with a single distribution of shifts D. The errors are uniform and additive in u.

| Experiment | Horizontal coordinate y | Gaussian variance v | Approximation |
|---|---|---|---|
| Fixed sample size | T | n(χ−1) | E Φ((D−y)/√v) |
| Independent noise | k + (N−k)p | nχ | E Φ((D−y)/√v) |

The independent coordinate is the expected **total** number of observed sites under planting. The shift by the plant size matters. The independent experiment adds n to the asymptotic variance of the Gaussian component. No variance of D is specified.

For any one pair of distinct fixed interior levels, equality in the Section 16 width lower bound along a subsequence is equivalent to concentration of D within o in probability of the fixed-size Gaussian scale about the fixed-size median crossing. If this holds, both full mean curves have single Gaussian profiles and every interior pair attains its bound. The proof does not establish that this occurs in the grid. A broad distribution of D is still possible. The statement concerns a planted sample and makes no claim of a simultaneous cutoff along every trajectory. [Section 18](grid-plantcentre.md) gives a realization of the shift as a function of the plant.

### How to use the argument in another hypergraph

Theorem 17.3 separates the general argument from all lattice estimates. Check the population size and plant size assumptions, exhibit a centred unit-variance test with concentrated plant average, and verify the quantitative binary-overlap condition (17.5) on the enlarged intervals. The test can have signed values. Under those hypotheses the common law also describes the decision jointly with the normalized spatial noise score in (17.8).

1. Given the observed set, the score of noise alone depends on the hidden plant. Lemma 17.2 pays for revealing its rounded plant contribution. Summing the information from each possible deletion over sample sizes gives the entropy of the label. Monotonicity and the slope estimate from Section 16 then give a pointwise bound on the benefit of the label.
2. Use conditional entropy exchange with the revealed label and a moving test. The characteristic test ρ(x+z)/φ(z) cancels the first-order terms. The sign is essential. A higher noise score corresponds to a larger effective sample size.
3. Localize the spatial score near zero, take the decreasing envelope of the weighted decision probabilities, then integrate the translation identity. Taking the localization radius to zero slowly gives a single law over the entire transition. The Gaussian component from random sample size is added only at the end.
4. The strictly convex function Φ(Φ⁻¹(v)−h) turns equality for one pair into concentration, even if a priori some shifts might escape to infinity in Gaussian units.

### Independent checks of the finite steps

Run `python -B manuscripts/grid/check_mixture.py`. For each exact observation, labels range from a constant to full revelation. The program computes the change in the entropy functional, conditional mutual information from the joint label and deletion law, and successive label entropies separately. It checks telescoping and a moving polynomial test for the exchange step. Constants and prime logarithm coefficients are compared exactly with the arithmetic in [check_window.py](../manuscripts/grid/check_window.py).

These checks do not test convergence, the size of the asymptotic error, or the concentration of the mixing law. See the [Section 16 discussion](grid-window.md) for related work. No claim of priority is made.

### Lean coverage

[Module](../lean/LogRefinement.lean) · [14 statements](log-refinement-statements.txt) · [Axiom audit](log-refinement-axioms.txt)

* `label_cost` starts from the label probabilities w, the refined absence probabilities r and their mixture q at a given observation. It equates the change of the G sum, the information sum and the label entropy drop after clearing the common denominator. The posterior after deletion has masses w r / q on positive rows. Zero-mass terms are covered.
* `quadratic` proves the scalar lower bound on the logarithmic divergence by differentiating the remainder in its second argument. `label_gain` sums the resulting bound to give both inequalities in (17.4) at one observation, multiplied by k. `cost_sum` is the discrete telescoping step.
* `moving_test` applies [conditional entropy exchange](../lean/EntropyExchange.lean) to a test that changes upon deletion. `characteristic` proves the derivative cancellation for a differentiable numerator and a nonzero denominator satisfying the normal density derivative identity.

The probabilistic identification of the smaller-sample posterior, averaging over the sample law, the error estimates in transport, localization, the central limit argument and the equality-case limit remain paper arguments.

From `lean/` in a configured environment, run

```sh
lake build EntropyExchange LogRefinement
lake env lean --trust=0 CheckLogRefinement.lean
lake env lean --trust=0 PrintLogRefinement.lean
```
