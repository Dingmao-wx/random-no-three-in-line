# Posterior overlap at the recovery centre

[Paper, Section 15](../manuscripts/grid/grid.pdf#page=71) · [Source](../manuscripts/grid/decision.tex) · [Exact checks](../manuscripts/grid/check_decision.py) · [Output](grid-decision-checks.txt) · [Section 14 and notation](grid-critical.md)

### What varies at the centre?

Under planting, let Q(S) be the expected fraction of shared sites in two conditionally independent posterior solutions given the observed sample S. Theorem 14.2 gives two possible ranges for the actual overlap. Theorem 15.1 shows that Q(S) itself approaches the set {0,1} in probability. The decision Q(S) > 1/2 then predicts which range occurs with error tending to zero, even for all pairs among any fixed number of posterior draws. Computing Q can require enumerating the solutions.

The condition R* = o(B) does not determine a mixing weight. For each number in [0,1] there is a sequence satisfying that condition for which the high-overlap probability tends to that number. The construction fixes k at the nearest integer to the first-moment root for density 1/n and tunes the noise, separately in the two sampling models. It does not assign a weight to a particular finer centring, such as the exact real zero followed by rounding. It does not concern an ordinary sample conditioned only on existence.

### Finite comparison for reuse

* For any prior on k-sets, grow the sample by a uniform ordering of the unplanted sites. Deleting the last noise site gives the exact decrease (15.2) in the mean overlap as the sample grows. The conditional deletion probability at site i is proportional to one minus its posterior inclusion probability. A site of posterior probability one cannot be deleted.
* The defect Δ in (15.3) is the conditional expectation of r(1−r) for the normalized overlap r. Small Δ alone need not imply concentration given the sample. The missing term D measures the effect of one deletion. In independent noise (15.4) bounds its mean by a binomial score calculation.
* Theorem 15.3 treats a single fixed sample size. Use a bounded test with population mean zero and approximately constant nonzero average on a typical plant. The test need not be an optimal statistic. The estimate uses an expected absolute error under the original prior and still needs the two-range input.
* The conditionally averaged overlap is measured by Q. A small conditional error 1−Q gives approximate recovery in normalized squared error. Exact recovery is a separate question.

### Where a proof review can fail

1. In (15.6) keep the linear covariance term. Conditional on the smaller set the added site is uniform outside it. Conditional on the larger set the deleted site is generally nonuniform.
2. The formula for the factor in (15.7) must include both endpoints. Its variational representation is Lipschitz on the stated domain. The normalized covariance for a whole solution is the average of the site covariances over that solution.
3. For fixed size the test exists because the unique limiting measure differs from uniform. The quantitative rate for the width uses a moving finite target, so no quantitative weak convergence of the variational minimizers is assumed.
4. Corollary 15.4 concerns level crossings of the mean overlap for this sequence of k. In units of the sample size parameter, the fixed-size width is at least (log n)^(1−o(1)), and the independent width is at least the corresponding normal quantile gap times √n asymptotically. Both are o(k). These lower bounds alone do not order the actual widths. The auxiliary cutoff variable describes the mean curve and finite-dimensional limits. No pathwise threshold for all integer sizes is asserted. [Section 16](grid-window.md) improves both lower bounds using the spatial variance of the noise.

### Checks and references

Run `python -B manuscripts/grid/check_decision.py` from the repository root with Python 3.10 or later. All assertions use rational arithmetic. Only the displayed grid curves are rounded. The checks cover weighted, sparse and uniform priors, forced sites, the covariance decomposition, the weighted deletion identity, the conditional averaging error and binomial smoothing. They do not establish any asymptotic statement.

Related work includes [Barbier on overlap concentration](https://doi.org/10.1093/imaiai/iaaa008) and [Lee, Pernice, Rajaraman and Zadik on recovery](https://arxiv.org/abs/2503.15723). Section 15 addresses conditional selection between two ranges without adding side information. The paper and its dependencies await independent review. No priority claim is made.

### What Lean verifies

[Module](../lean/PosteriorDeletion.lean) · [16 statements](posterior-deletion-statements.txt) · [Axiom lists](posterior-deletion-axioms.txt)

* `posterior_step` starts with normalized masses on a finite space and fixed total coordinate sum. It proves the conditional squared-norm identity underlying (15.2) before division by the noise count and plant size. `forced` proves that the covariance row vanishes at a site with inclusion probability one. The corresponding deletion has mass zero.
* `weighted_deletion` retains the linear term for arbitrary weights in the expansion underlying (15.6). `phi_lipschitz` proves the scalar norm version of (15.7), including the endpoints. The vector inequality then follows on paper from the reverse triangle inequality.
* `pair_square` expands the second moment of the inner product under the product of the posterior with itself. `posterior_variance` proves (15.3) multiplied by k² from finite posterior masses, using coordinatewise completion of squares. The coordinates can even take values throughout [0,1] provided their sum is fixed.
* `bit_deviation` counts deviations for a binary restriction. `binary_error` bounds the error of thresholding a conditional mean at 1/2.

The Lean module does not derive the observation law from the prior, formalize the full spatial comparison in Theorem 15.3, or certify the grid asymptotics and quantile limits.

To reproduce in a configured Lean environment, run these commands from `lean/`.

```sh
lake build PosteriorDeletion
lake env lean --trust=0 CheckPosteriorDeletion.lean
lake env lean --trust=0 PrintPosteriorDeletion.lean
```
