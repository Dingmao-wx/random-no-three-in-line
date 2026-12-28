# One fractional packing for weighted hypergraph counts

[27-page draft](../manuscripts/witness-moments/witness-moments.pdf) · [Source](../manuscripts/witness-moments/witness-moments.tex) · [Calculator](../manuscripts/witness-moments/packing.py) · [Checks](../manuscripts/witness-moments/check_packing.py)

The input is any finite family of candidate sets with positive weights. For each subset of a candidate, the total assigned mass of candidates containing that subset cannot exceed its inclusion probability. Maximize a weighted sum of logarithms under these constraints. One resulting list of numbers gives moment bounds, likelihood estimates under planting and tests for every cost ratio. Section 3.2 also covers incomplete optimization. The law must have log-submodular **inclusion probabilities** for the two-sided bounds. The program only queries those probabilities, so the caller must check this assumption. Both uniform fixed-size sampling and independent retention qualify.

### Reuse

Run from the repository root with Python 3.10 or later, using only the standard library.

```sh
python -B manuscripts/witness-moments/packing.py
python -B manuscripts/witness-moments/check_packing.py
python -B manuscripts/witness-moments/check_entropy.py
```

Pass a dictionary of positive rational weights keyed by frozensets of integers to `solve(weights, pi)`. The callback takes a frozenset and returns an exact rational inclusion probability. Remove edges of probability zero first. The vertex labels used with `product_law` index the supplied probability vector starting at zero. The output `factor` is at least one. Its logarithm bounds the normalized objective gap. Only at factor one is the score certified optimal. The reported intervals for the hit probability, capped count and second moment are valid regardless of the factor. Very small inputs may exceed floating-point range during search. All edges must be listed and the algorithm visits all their subsets.

The checker enumerates the full probability space of 160 small instances, including nonuniform sampling, repeated incidences, empty witnesses and early stopping. It checks both likelihood ratios, their local counterparts, hit bounds, three caps and second moments in rational arithmetic. The test does not certify the real-order or asymptotic results.

### Scope and dependencies

- The bounded-rank hit comparison using a fractional cover and a second moment is already in [Friedgut, Kahn and Shikhelman, Section 5](https://arxiv.org/abs/1312.2432). The logarithmic optimization has antecedents in [proportional fairness](https://doi.org/10.1057/palgrave.jors.2600523). The proposed contribution is the common moment and information comparison, including tensorization and cost-dependent testing. No global priority claim is made.
- Section 5 records why a greedy cover can fail even at rank one. The transversal example shows that logarithmic losses of order the rank are unavoidable for these deterministic formulas.
- Theorem 6.2 is a deterministic completion estimate through almost every legal grid set. It uses the order-one count and the **critical** intersection estimate in Section 4 of the [overlap manuscript](../paper/RandomGridOverlap.tex). Its conclusion controls all subsets of a typical set simultaneously. The proof needs only Lemma 6.1 from this draft. It does not require solving a packing problem over all grid configurations.
- This manuscript does not resolve the deterministic maximum in a square grid or the width of the critical overlap transition. It awaits independent review.

### Posterior intersections and the grid

Theorem 4.1 concerns the **order-specific** optimum. On the low side, draw a planted edge from the normalized optimizing summands, then draw a second edge from the posterior for that prior. On the high side, bias the sample by its count to the power q and take conditionally independent draws with weights proportional to the realized edge weights. At one use the usual planting experiment. In particular the entropy is conditioned on earlier edges alone. Conditioning on the sample as well can reduce it and invalidate the bound.

Equation (4.4) describes a measure on samples and sequences of edges. For each overlapping subset the new edge can multiply the conditional mass by at most one before charging the probability assigned to that subset. Check this after integrating out the sample, not for one fixed sample. The relative entropy calculation gives (4.3). For noninteger q above one, interpolate two inequalities under the **same** tilted law. The Bell-number example shows sharpness of the coefficient in (4.2) at every integer q ≥ 2.

Theorem 6.3 uses the companion overlap estimates and Theorem 7.1. For each fixed limiting ratio strictly on either side of the threshold, both grid sampling models admit one packing with log error o(k) times |q−1| from zero through some 1+ε. At one, the log likelihood is approximated in mean absolute error under planting.

### How to apply Sections 7 and 8

1. Set a(X) = w(X)π(X), m = ∑a(X) and h = max(1,m). Use weights at least one for the asymptotic criteria. Count the subsets S of each X whose load ∑_{Y ⊇ S} a(Y)/π(S) exceeds the chosen cutoff. Measure the exceptional edges by a(X)/m. Check the quantifiers in (7.1), including k = o(v), and the raw moment hypothesis (7.2) at **one** r > 1. For large h also check the small-cap condition in Theorem 7.1. These hypotheses give simultaneous bounds through every fixed r' strictly below r. In case (ii) the nested tests always reject when cost times m is less than t₀.
2. Alternatively compute H(X) from (8.2). The score D(X) is at most H(X) for any inclusion law. The high-order raw moment comparison in (8.1) needs an additional pair inequality, with constant one under independent sampling. Fixed-size sampling can have impossible unions. Do not transfer that constant to it by default.
3. If large pair contributions concentrate on a small exceptional family, use (8.4) with the retained family in **both** sums. The lower-order estimate of Theorem 8.2 keeps the full optimizer. To continue through order two for the original family the direct argument uses the corresponding full pair estimate.
4. Corollary 8.3 uses [grid](../manuscripts/grid/grid.pdf) Proposition 12.3 and the count estimate. For d tending to infinity with d ≤ C₀ log L and k/m₀ in a compact positive interval, it includes the critical ratio for orders zero through one, log scores and concave functions. [Section 9](../manuscripts/witness-moments/transfer.tex) extends this range for moments to 1 + c/d on the full family. The order-two extension uses a deterministic subfamily with its own mean and packing. Corollary 8.4 uses [blocks](../manuscripts/blocks/blocks.pdf) under its regularity, spectral and growth hypotheses. It covers the full family through order two, including the affine plane example. Both applications depend on research drafts.

[Load calculator](../manuscripts/witness-moments/loads.py) · [Checks](../manuscripts/witness-moments/check_loads.py) · [Recorded output](sparse-loads-checks.txt)

```sh
python -B manuscripts/witness-moments/loads.py
python -B manuscripts/witness-moments/check_loads.py
```

Use `tab = load_table(weights, pi)` with the inputs above. The subset transforms compute all loads and pair scores without listing edge pairs. Their cost still depends on the entire downward closure. The coefficients may be signed. Use `tab.exceptional(cutoff, limit)` for a finite list check and `tab.capped(t)` for (8.3) under (1.1). For (7.5), `tab.cap_rows(t)` returns only subset capacities with load above t. **Keep all box constraints 0 ≤ t z(X) ≤ a(X)**, even if this dictionary is empty.

On 48 rational optimizer examples the checker compares 144 cap optima before and after pruning and verifies 864 cap and risk comparisons. The 336 deletion checks use floating-point logs. These finite checks do not verify the asymptotic hypotheses.

The [entropy checker](../manuscripts/witness-moments/check_entropy.py) and [expected output](intersection-entropy-checks.txt) exercise 192 joint laws, with the coded reference measure built directly for three successive intersections. Tests include arbitrary conditionals with zeros, a packing with a deleted edge, and tilts of orders one through four under independent and uniform sampling. Reference masses are rational. Checks of logarithms and of the entropy identity use floating point. The Bell table uses exact partition weights and floating-point logarithms. These finite tests do not verify the grid asymptotics.

The Bayesian overlap method has prior uses in [Mossel, Niles-Weed, Sun and Zadik](https://doi.org/10.1002/rsa.70008) and [Lee, Pernice, Rajaraman and Zadik](https://arxiv.org/abs/2503.15723). The specific claims for further review are the conditional entropy bound for optimized moments, its sharpness and the sublinear grid comparison.

### Lean verification of (1.8)

[Lean module](../lean/WitnessPacking.lean) · [Nine statements](witness-moments-statements.txt) · [Axiom lists](witness-moments-axioms.txt)

`planted_comparison` proves both finite ratio inequalities multiplied by the total mass. Its input consists of an edge-event incidence relation, finite outcome weights, the four-term joint inclusion inequality, and a feasible positive score with nonnegative prices and complementary slackness. In the paper `g i j` is the intersection, `covered i s` means that the edge contains the subset, and `present i w` means that the sample contains the edge. `reverse_from_prices` needs no four-term inclusion assumption. The file does not formalize existence of the optimizer, the higher moment induction, or the grid application.

With the repository's pinned toolchain run `lake build WitnessPacking` inside `lean/`, followed by `lake env lean --trust=0 CheckWitnessPacking.lean` and `lake env lean --trust=0 PrintWitnessPacking.lean`. The recorded results are from Lean 4.19.0 with cached Mathlib, using two output directories and trust level zero on the second pass.

### Lean verification of finite steps in Section 4

[IntersectionEntropy.lean](../lean/IntersectionEntropy.lean) · [Nine statements](intersection-entropy-statements.txt) · [Axiom lists](intersection-entropy-axioms.txt)

* `coded_row`, `tree_bound` and `reference_mass` verify the mass bound for (4.4) after integrating out the sample. The state may hold a full ordered history, so the conditional code may depend on every previous edge. The capacity inequality is multiplicative and covers zero-probability unions.
* `reference_kl` and `code_cost` compare the actual path law with the reference, allowing zero masses away from the actual support. `interpolate` verifies the cancellation of the conditional divergence at noninteger orders in (4.2).
* `pair_mass`, `pair_reference` and `pair_entropy` give the order-one calculation on samples and two edge indices. Use the normalized inclusion density f, posterior d and score ratio L = Z/D. The hypothesis d(w,j)L(w,j) = z(j)f(j,w) is needed only when a first draw has positive mass. Choose b(i,j) to be the conditional probability of the observed intersection given the first edge. Then the right side is the conditional entropy in Theorem 4.1.

The formalization does not derive the posterior formulas from the optimizer, identify the arbitrary-depth path divergence with the terms of (4.3), or formalize the variational argument, sharpness limit or grid asymptotics. The earlier module's header refers to the original section numbering. Its grid lemma now appears in Section 6.

From `lean/` use `lake build IntersectionEntropy`, then `lake env lean --trust=0 CheckIntersectionEntropy.lean` and `lake env lean --trust=0 PrintIntersectionEntropy.lean`. Two Lean 4.19.0 builds with cached dependencies used separate output directories and trust level zero for the module and both inspection files.

### Lean verification of the finite inequalities in Sections 7 and 8

[SparseLoads.lean](../lean/SparseLoads.lean) · [Eleven statements](sparse-loads-statements.txt) · [Axiom lists](sparse-loads-axioms.txt)

* `drop_row` and `prune_iff` prove equivalence of the row constraints of (7.5) with their pruned version under the coordinate upper bounds. Equality at the cutoff permits deletion. The same lower bounds and objective are used on each side.
* `price_sum`, `price_mass`, `pair_bound` and `score_le_pairs` derive D(X) ≤ H(X) from the stationarity and tightness identities. Substitute the incidence matrix of subsets within edges for u, π(S) for cap and π(X ∩ Y) for meet. This step needs no inequality involving unions.
* `conditional_bound`, `moment_bound` and `moment_from_prices` give (8.1) for real q = r + 1 ≥ 2. Take p to be the outcome law and f the inclusion indicator divided by the inclusion probability. The product expectation in the pair hypothesis is then π(X ∪ Y)/(π(X)π(Y)). Zero counts are allowed. The last theorem takes price identities and the pair inequality directly.
* `transform_row` and `transform_mass` prove both contractions in (8.2) given the kernel expansion. The coefficients can be signed.

The module assumes the price identities, the incidence hypotheses and, where used, the kernel expansion or pair inequality. It does not construct an optimizer, verify the transform algorithm or formalize the asymptotic and geometric applications.

From `lean/` run `lake build SparseLoads`, then `lake env lean --trust=0 CheckSparseLoads.lean` and `lake env lean --trust=0 PrintSparseLoads.lean`. For these logs Lean 4.19.0 used cached Mathlib and two separate output directories with trust level zero for all three files.

### One bound at a higher order

[Theorem 9.1 and Corollary 9.2](../manuscripts/witness-moments/witness-moments.pdf#page=18) · [Full grid proof](grid-strata.md)

For every r > 1, a bound on the order-specific optimum at r gives the same normalized log error per unit of order above one for the single logarithmic optimizer up to 2 − 1/r. No four-term probability comparison is required for this implication. The proof uses the directional derivative against any feasible packing. A bound on the sample moment can replace the optimized input. If r ≤ 2, (9.3) needs just the means and within-part second moment bounds. Under (1.1), run the pair calculator separately on each part to supply them.

For example, at r = 2 this route alone gives 3/2 for the common packing. For the full grid, Theorem 22.1 of the companion draft supplies r = 1 + c₀/d and permits any sufficiently small positive constant c in the endpoint 1 + c/d. Neither argument restores the second moment of the deleted grid solutions.

In [StratifiedMoments.lean](../lean/StratifiedMoments.lean), `price_budget` derives the inequality ∑ z(X)D(X) ≤ m from feasibility and the price identities. The theorem `transfer` proves the first comparison of (9.1) for **every** positive feasible competitor before taking the infimum. The exponent on D is 1 − 1/r. Its hypotheses only require the budget and elementary sign conditions. The infimum, assignment step, partition estimate and application to the grid remain paper arguments. See the [statements](strata-statements.txt), [axioms](strata-axioms.txt) and [reproduction commands](grid-strata.md).

### The sharp range and the role of sampling

[Section 10](../manuscripts/witness-moments/witness-moments.pdf#page=19) · [Source](../manuscripts/witness-moments/laws.tex) · [Checks](../manuscripts/witness-moments/check_laws.py) · [Output](sampling-law-checks.txt)

For r > 1, suppose the input is at most m h^(r−1) times U, where h = max(1,m) and the weights are at least one. The table lists the upper endpoint for the common score moment at q, with normalised log error per q−1 at most log(U)/(r−1) plus the indicated cost.

| Input | Sampling assumption | Endpoint | Additional cost |
| --- | --- | --- | --- |
| Order-specific packing Pᵣ | Any law | 2 − 1/r | 0 |
| Raw moment E Zʳ | Any law | 2 − 1/r | 0 |
| Raw moment E Zʳ | Independent retention | r | 0 |
| Raw moment E Zʳ | Uniform sample of l ≥ 2k sites | r | ≤ k²/(l−2k+1) |

Theorem 10.1 uses a coupling of the conditional sample laws. In independent retention, the price sum V has a smaller q-th moment than the count and D ≤ V on a realised edge. The exact identity (10.4) bounds the mean squared error of V by E Z² − M₂. A three-site example shows why this comparison does not suffice for every convex loss.

Theorem 10.2 makes the first two endpoints sharp, including within the log-submodular class. It uses one simple uniform hypergraph, with unit weights, for both laws. All individual marginals equal one half. The laws agree on every subset of every edge. The paired law chooses one site per pair, which is different from a uniform sample of the same total size. At q = r, even the complete table of probabilities used in the packing cannot determine the moment within a subexponential factor in rank. The upper endpoint for an independent raw moment cannot be extended in general, as shown by a weighted example on one site.

Run `python -B manuscripts/witness-moments/check_laws.py`. The compact n = 2 test uses p = 1/4 to keep the binary expansion small. It checks all capacities and all paired outcomes, and computes the independent second moment by summing over ordered edge pairs. This miniature example checks the transformations. Its own paired moment exceeds its packing score. The separate exact n = 1024 calculation uses the parameters of the proof and verifies the strict inequalities A > 4 > B **before** amplification. Further tests check conditional survival on uniform slices. These finite calculations do not replace the proof for arbitrary real orders.

### Lean verification in Section 10

[SamplingLaw.lean](../lean/SamplingLaw.lean) · [Fifteen statements](sampling-law-statements.txt) · [Axioms](sampling-law-axioms.txt)

* `common_price`, `retained` and `transition` turn a conditional lower bound for common price mass into the fractional-power comparison when 0 < s ≤ 1. Here s = q−1.
* `exchange`, `mixture`, `edge_bound`, `tangent` and `absorb` yield `same_order` from prescribed incidence masses, mixture identities, support and the conditional test inequality. The conclusion is δ^s M_(1+s) ≤ E Z^(1+s). The tangent at δV avoids any division by the mixed moment. `nested` proves the conditional comparison for every s > 0 from monotonicity on the support of the transition. The paper supplies the concrete couplings for independent and uniform sampling.
* `square_gap` proves the finite squared-error estimate. `signed_row`, `split_row` and `explicit_gap` cover the signed capacity of a tight row, averaging with nonnegative splitting fractions and the scalar separation at order two. The formal proof assumes the indicated estimates for the inputs. The construction of the laws, tensorisation and the exponential separation in full generality remain paper proofs.

From `lean/` run `lake build SamplingLaw`, then `lake env lean --trust=0 CheckSamplingLaw.lean` and `lake env lean --trust=0 PrintSamplingLaw.lean`. The logs use Lean 4.19.0 with cached Mathlib and trust level zero for all three files in two separate output directories.

### Comparing any two optimizing orders

[Section 11](../manuscripts/witness-moments/orders.tex) · [Check program](../manuscripts/witness-moments/check_orders.py) · [Output](order-range-checks.txt)

Fix the order b > 0 at which the packing was optimized, using the log optimizer at b = 1. Write T for its edge scores and H(t) for the resulting moment at order t. Compare H(b + λ(q−b)) with P(b)^(1−λ) P(q)^λ. Here λ > 0 and q differs from b and 1.

| Second order | Score at most comparison | Score at least comparison |
| --- | --- | --- |
| q > 1 | λ ≤ 1/q | λ ≥ 1 |
| 0 < q < 1 | λ ≤ 1 | λ ≥ 1/q |
| q = 0 | λ ≤ 1 | never universally |

Between the two boundaries either strict sign can occur. Outside any listed range, even fair independent retention on simple uniform hypergraphs with unit weights allows exponentially large failures. For q below one, including zero, the last column is unchanged if the raw moment replaces P(q) in the comparison. For q above one the distinction in Section 10 is essential. The endpoint proof works on convex sets of subprobabilities. See [Larsson, Ramdas and Ruf, Section 6](https://arxiv.org/abs/2402.18810) for reverse Rényi projection. The sharpness proof needs actual hypergraph realizations.

### Certified intervals without reoptimizing

From the manuscript directory try

```python
from fractions import Fraction as F
from itertools import combinations
from packing import solve, product_law

family = {frozenset(X): 64 if r == 4 else 1
          for r in (3, 4) for X in combinations(range(5), r)}
cert = solve(family, product_law([F(1, 2)]*5))
for q in (F(1, 2), F(2, 3), F(1), F(2)):
    lo, hi = cert.optimized(q, bits=64)
    print(q, lo, hi)
```

The endpoints enclose the **order-specific optimum** P(q). For the raw moment only the upper endpoint for q < 1 or the lower endpoint for q > 1 follows in general. At one both give the mean. Use positive integers or fractions with modest numerator and denominator. Large integer powers can be expensive. The bits parameter controls the dyadic step for each root, with each enclosure verified by integer comparisons. It does not prescribe the width of the final interval. Raising the precision reduces rounding error. More iterations may reduce the stopping error. Neither removes the cost of using prices from a different order.

Corollary 11.2 bounds the interval width in divergence units before outward rounding. For the calculator the bound is log(factor) + (q−1)² R²/(8q), where R is the range of log scores. With exact optimization the precise worst price error at a given range is attained by two independent singleton edges. Its scalar maximization is the classical [generalized Kantorovich constant](https://www.mathnet.ru/eng/pa286).

Run `python -B manuscripts/witness-moments/check_orders.py` from the repository root. It checks every row in two small blocks, a rank-17 hit gap, 1,575 power enclosures and 36 comparisons with explicit order-specific optima. Larger examples use rational bounds on the two types of cores without constructing their edge sets. They test both signs of q−b above and below order one, and the hit case. The full continuum and tensor argument are proved in the manuscript.

### Lean verification in Section 11

[OrderRange.lean](../lean/OrderRange.lean) · [Statements](order-range-statements.txt) · [Axioms](order-range-axioms.txt)

The file treats finite positive arrays. `price_bound` proves the budget inequality from a row certificate. `cancel`, `holder`, `interpolate`, `extend_up` and `extend_down` yield `above` and `below` for any positive competitor. Take the order-q optimizer for the theorem. The other two comparisons follow from `left_boundary` and `right_boundary` given the same-order optimality inequality. At q = 0 only the first of these is used. The final five statements cover the scalar row formula and capacity recurrence for the adjacent levels, including the two group sizes.

From `lean/` run `lake build OrderRange`, then `lake env lean --trust=0 CheckOrderRange.lean` and `lake env lean --trust=0 PrintOrderRange.lean`. We built all three files with Lean 4.19.0 at trust level zero twice using a cached Mathlib. The 23 statements do not formalize optimizer existence, the construction and amplification of examples, the divergence identity with logarithms, Corollary 11.2 or the calculator.
