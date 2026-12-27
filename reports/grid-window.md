# Spatial lower bounds on recovery widths

[Section 16](../manuscripts/grid/grid.pdf#page=76) · [Source](../manuscripts/grid/window.tex) · [Exact finite checks](../manuscripts/grid/check_window.py) · [Output](grid-window-checks.txt) · [Section 15](grid-decision.md)

### What changed

Take the fixed plant size of Corollary 15.4, a nearest integer to the first-moment root at retention 1/n. For the planted grid, let the expected normalized posterior overlap fall from a fixed interior level λ₁ to a smaller fixed interior level λ₂. Write Δz for Φ⁻¹(λ₁) − Φ⁻¹(λ₂). The new lower bounds in Theorem 16.1 use χ, the squared norm of the regularized profile at this plant size.

| Sampling model | Parameter | Previous lower bound | Section 16 lower bound |
|---|---|---|---|
| Fixed | Total sample size | (log n)^(1−o(1)) | (Δz − o(1)) √[n(χ−1)] |
| Independent | Np | (Δz − o(1)) √n | (Δz − o(1)) √(nχ) |

The fixed-size model has no random sample-count fluctuations. Its bound uses the variance of a spatial test over the noise sites. The hypothesis liminf χ > 1 is essential for this particular fixed-size test. Both upper bounds remain o(k). The result leaves the exact widths and finer centring open. [Section 17](grid-mixture.md) gives a common Gaussian mixture representation and an equivalent criterion for attaining either bound.

### Applying the argument to other hypergraphs

1. Start with any prior on k-sets. Condition on an observation, and put qᵢ equal to the chance that i is a noise site. For qᵢⱼ use the joint probability, including the diagonal. The kernel in (16.2) is the nonnegative divergence of qᵢⱼ relative to qᵢqⱼ for two scalar masses. The constant size of the noise set cancels the linear terms. Symmetry exchanges which index carries the test weight.
2. Use the logarithmic loss V evaluated on the true noise sites. A forced plant site never occurs in that sum. Lemma 16.3 controls the second moment even when positive qᵢ are arbitrarily small. Once the conditional overlap is asymptotically binary, the loss approaches the same decision in mean square.
3. Check the hypotheses of Proposition 16.4. The model-specific work includes a test whose weighted entropy average tracks the mean overlap, a central limit theorem for the noise score, and the outside-population correction at fixed size. In the grid these use h−1 and h respectively for the fixed and independent models, normalized in population mean square.
4. The exact slope identity gives an upper bound on the speed of the inverse-normal transform of the curve. The pointwise slack in (16.7) also describes equality. If a pair of crossings attains the bound asymptotically, every interior crossing must select the lower tail of the corresponding noise score with vanishing error. The score depends on the plant. This is a necessary condition, and supplies no observation-only algorithm.

### Verification

Run `python -B manuscripts/grid/check_window.py`. The test compares all three conditional expressions in (16.2) and checks the fixed-size and independent identities separately using signed weights. Logarithms of positive rationals are expanded into prime logarithms with rational coefficients. The constant term is stored separately. No floating point tolerances are used. The experiment tests finite formulas only.

For context on entropy derivatives see [Méasson, Montanari, Richardson and Urbanke](https://arxiv.org/abs/cs/0511039). For recovery of planted structures see [Lee, Pernice, Rajaraman and Zadik](https://arxiv.org/abs/2503.15723). No priority claim is made. The draft awaits independent review.

### Lean coverage

[Source](../lean/EntropyExchange.lean) · [17 statements](entropy-exchange-statements.txt) · [Axiom audit](entropy-exchange-axioms.txt)

* `conditional_exchange` proves equality of the three finite sums in (16.2) multiplied by mk. Its inputs are nonnegative normalized posterior masses, nonnegative noise coordinates with constant total, and arbitrary real test weights. It derives the zero-mass and row-sum properties used to transpose the weights. Here G(q) denotes g(1−q), and the score is kV.
* `deleted_coordinate` handles the coordinate removed from the observation for indicator data. `score_mean` verifies the conditional expectation given the observation, with the cardinality hypothesis. `nonneg_step` proves the conditional inequality for nonnegative weights.
* `threshold_slack` checks the pointwise identity behind (16.7), including ties.

The probabilistic interpretation of conditioning, (16.3)–(16.4), the second moment estimates on V, and the asymptotic width and equality arguments remain paper proofs. To reproduce in a configured Lean environment, run the following commands from `lean/`.

```sh
lake build EntropyExchange
lake env lean --trust=0 CheckEntropyExchange.lean
lake env lean --trust=0 PrintEntropyExchange.lean
```
