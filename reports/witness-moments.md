# One fractional packing for weighted hypergraph counts

[13-page draft](../manuscripts/witness-moments/witness-moments.pdf) · [Source](../manuscripts/witness-moments/witness-moments.tex) · [Calculator](../manuscripts/witness-moments/packing.py) · [Checks](../manuscripts/witness-moments/check_packing.py)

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
- Section 4 records why a greedy cover can fail even at rank one. The transversal example shows that logarithmic losses of order the rank are unavoidable for these deterministic formulas.
- Theorem 6.2 is a deterministic completion estimate through almost every legal grid set. It uses the order-one count and the **critical** intersection estimate in Section 4 of the [overlap manuscript](../paper/RandomGridOverlap.tex). Its conclusion controls all subsets of a typical set simultaneously. The proof needs only Lemma 6.1 from this draft. It does not require solving a packing problem over all grid configurations.
- This manuscript does not resolve the deterministic maximum in a square grid or the width of the critical overlap transition. It awaits independent review.

### Posterior intersections and the grid

Theorem 4.1 concerns the **order-specific** optimum. On the low side, draw a planted edge from the normalized optimizing summands, then draw a second edge from the posterior for that prior. On the high side, bias the sample by its count to the power q and take conditionally independent draws with weights proportional to the realized edge weights. At one use the usual planting experiment. In particular the entropy is conditioned on earlier edges alone. Conditioning on the sample as well can reduce it and invalidate the bound.

Equation (4.4) describes a measure on samples and sequences of edges. For each overlapping subset the new edge can multiply the conditional mass by at most one before charging the probability assigned to that subset. Check this after integrating out the sample, not for one fixed sample. The relative entropy calculation gives (4.3). For noninteger q above one, interpolate two inequalities under the **same** tilted law. The Bell-number example shows sharpness of the coefficient in (4.2) at every integer q ≥ 2.

Theorem 6.3 controls the log moment error divided by |q−1|, using a relative entropy gap at one. It obtains o(k) uniformly from zero through some 1+ε in both grid sampling models for each fixed limiting ratio strictly on either side of the threshold. It uses the companion manuscript's moment and intersection bounds. The exceptional pair probability has to be controlled under planting even below threshold. Typical samples under the null alone do not justify that step. At low orders, (6.4) changes the prior, with a separate direct estimate when qv < 1 below threshold.

The [entropy checker](../manuscripts/witness-moments/check_entropy.py) and [expected output](intersection-entropy-checks.txt) exercise 192 joint laws, with the coded reference measure built directly for three successive intersections. Tests include arbitrary conditionals with zeros, a packing with a deleted edge, and tilts of orders one through four under independent and uniform sampling. Reference masses are rational. Checks of logarithms and of the entropy identity use floating point. The Bell table uses exact partition weights and floating-point logarithms. These finite tests do not verify the grid asymptotics.

The Bayesian overlap method has prior uses in [Mossel, Niles-Weed, Sun and Zadik](https://doi.org/10.1002/rsa.70008) and [Lee, Pernice, Rajaraman and Zadik](https://arxiv.org/abs/2503.15723). The specific claims for further review are the conditional entropy bound for optimized moments, its sharpness and the sublinear grid comparison.

### Lean verification of (1.8)

[Lean module](../lean/WitnessPacking.lean) · [Nine statements](witness-moments-statements.txt) · [Axiom lists](witness-moments-axioms.txt)

`planted_comparison` proves both finite ratio inequalities multiplied by the total mass. Its input consists of an edge-event incidence relation, finite outcome weights, the four-term joint inclusion inequality, and a feasible positive score with nonnegative prices and complementary slackness. In the paper `g i j` is the intersection, `covered i s` means that the edge contains the subset, and `present i w` means that the sample contains the edge. `reverse_from_prices` needs no four-term inclusion assumption. The file does not formalize existence of the optimizer, the higher moment induction, or the grid application.

With the repository's pinned toolchain run `lake build WitnessPacking` inside `lean/`, followed by `lake env lean --trust=0 CheckWitnessPacking.lean` and `lake env lean --trust=0 PrintWitnessPacking.lean`. The recorded results are from Lean 4.19.0 with cached Mathlib, using two output directories and trust level zero on the second pass.
