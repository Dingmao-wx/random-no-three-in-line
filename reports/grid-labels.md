# Predicting the uncovered part of a random grid

[11-page draft](../manuscripts/grid-labels/grid-labels.pdf) · [Source](../manuscripts/grid-labels/grid-labels.tex) · [Exact checks](../manuscripts/grid-labels/check_labels.py) · [Transcript](grid-labels-check.txt)

### What the observer sees

Expose the sampled points in all fully sampled collinear triples. Given this set, simulate the remaining points with a label drawn from at most $K$ values, followed by independent decisions at the available sites. The total-size experiment conditions each component separately. Both experiments permit completely different weights and site probabilities after each observation.

In the first pair window of [Theorem 1.1](../manuscripts/grid-labels/grid-labels.pdf#page=1), put $R=\lim\log K/(\mu\log n)$ where $\mu$ is the independent expected isolate count. The base error tends to $1-e^{-\theta}$ with contributions from axis and oblique lines.

| Rate | Limiting conditional error |
| --- | --- |
| $R=0$ | Full base error, including for $\log K$ of order $\mu$ |
| $0<R<1/2$ | Bounded away from zero with high probability, asymptotically at most $1-e^{-\theta(1-2R)^2}$ |
| $R\ge 1/2$ | Zero in probability and in mean |

These are asymptotic statements about the conditional law, not exact recovery of a realised set. The [subsequent curve draft](grid-curve.md) addresses the intermediate interval.

### Independent review

* [Pages 2–3](../manuscripts/grid-labels/grid-labels.pdf#page=2) give a graph construction. Flags only cost likelihood on the selected part. Check the partition weights, the exponential correction from repeated neighbour requirements and the swap argument for conditioning on size.
* [Pages 4–6](../manuscripts/grid-labels/grid-labels.pdf#page=4) give the converse tests. The general upper bound is sharp for growing disjoint cliques. Check entropy truncation, induced support after deleting high degrees, and uniform integrability in the quadratic test.
* [Pages 6–7](../manuscripts/grid-labels/grid-labels.pdf#page=6) state the exact inputs from [the covered-set calculation](../manuscripts/prediction/prediction.pdf#page=7) and [boundary estimates](../manuscripts/boundary/boundary.pdf). The [repeated hypergraphs draft](../manuscripts/motif-rates/motif-rates.pdf) concerns a different rate scale. Check the change of proposal density on the slice, and the weighted line cover after deleting isolated pivots.
* [Pages 8–11](../manuscripts/grid-labels/grid-labels.pdf#page=8) treat the full error at zero rate. Audit the independent colour split before compression, the offset integral normalisation, the truncated totient sum and the order of the rectangle, exponent and probability tolerances.

Run `python -B manuscripts/grid-labels/check_labels.py` with assertions enabled. The checks are finite. Rebuild with three passes of `pdflatex -no-shell-escape -halt-on-error grid-labels.tex` in the manuscript folder. The draft is for independent verification. It does not claim priority or solve the deterministic grid problem.

### Lean scope

[Lean source](../lean/GridLabels.lean) · [16 statements](grid-labels-statements.txt) · [Axiom report](grid-labels-axioms.txt)

- `permission` proves the finite unnormalised weight in (2.3) by summing over independent flags. The term for repeated requirements is a power of the reciprocal vacancy probability. Flags on sites outside the marked set are unused. `enabled_iff` identifies the conflict condition on a symmetric neighbourhood system. `repeated_neighbours` bounds the surplus by the count of pairs with a common required vacancy.
- `clique_test` proves the finite weighted inequality in Proposition 3.3 using ordered pairs. For distinct sites it requires the number of common cliques to be bounded by the adjacency entry. Its diagonal correction uses a uniform cap on the site probabilities and on the number of cliques incident at a site.
- `gram_cs` and `gram_tangent` give the finite Gram inequalities used in Proposition 3.4.

The module does not establish the analytic estimates, label reduction, geometric comparisons or asymptotic threshold. In the pinned environment, run from `lean/` as follows.

```sh
lake build GridLabels
lake env lean --trust=0 CheckGridLabels.lean
lake env lean --trust=0 PrintGridLabels.lean
```
