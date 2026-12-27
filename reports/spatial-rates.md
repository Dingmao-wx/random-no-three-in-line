# Spatial rates in the random no-three-in-line problem

[14-page research draft](../manuscripts/spatial-rates/spatial-rates.pdf) · [Source](../manuscripts/spatial-rates/spatial-rates.tex) · [Finite allocation checker](../manuscripts/spatial-rates/check_allocation.py)

### What the draft adds

At a prescribed spatial measure, the logarithmic rate of the expected count is the sampling budget less the cubic energy. The proposed log hitting rate is the negative of the **largest deficit on any submeasure**. Theorem 1.1 joins these two quantities for every moment of order zero through one. Equation (1.4) shows how many witnesses one can require without a further penalty at exponential scale. Theorem 1.2 gives almost sure local counts on the feasible set. The field in (1.1) may change sign. Uniform sampling of a prescribed number of sites is treated only in the homogeneous case.

The [earlier counting and overlap paper](../paper/RandomGridOverlap.pdf) already has the scalar formulas over the full sublinear range, with [Lean statements](../lean/RandomGrid/PaperRates.lean). Section 7 recovers these as a check. The [long paper](../manuscripts/grid/grid.pdf) already has the homogeneous attainable set in a narrower range, a scan, sign tests and an allocation for feasible measures. The new draft reuses parts of the scan proof. These overlaps should be disclosed in any submission. This is a working manuscript for independent review. It makes no claim to solve the full deterministic problem.

### Checks for reviewers

1. Section 2 uses a signed budget. For a finite tuple measure, send mass to its vertices up to their positive capacities, allocate any remainder, then add the total negative part to the deficit. The supremum on arbitrary submeasures reduces to restrictions by a level-set inequality. Weak limits of allocations avoid assuming uniform pointwise convergence of cell loads.
2. Section 4 allows a deterministic list of exponentially many tests. The simultaneous bound uses a common retirement error and a separate bounded-increment estimate for each test. The retirement threshold is polynomial in the grid side.
3. Section 5 controls the second moment only **after restricting the family**. Check the factor of the common colour in the line bound and the subtraction of its sampling weight. A bound for arbitrary pairs without the tests would be stronger than the proof requires.
4. Section 6 uses two limits for a local rate. A probability with the same exponent as the hit event can still be a vanishing fraction of that event. No conditional probability tending to one is inferred from this comparison.

Run `python -B manuscripts/spatial-rates/check_allocation.py` from the repository root. In the two-cell example the full budget exceeds the total cost by 4, but one cell has deficit 2. The checker compares an integer flow with every cut for 1,280 further signed examples on up to eight vertices and arities one through five. This checks the finite identity on those inputs only.

### Lean supplement

[Source](../lean/SpatialRates.lean) · [Statements](spatial-rates-statements.txt) · [Axiom lists](spatial-rates-axioms.txt)

- `charge_lower`, `scalar_bound` and `line_bound` prove (5.3) for every finite label set. The charge is written as an ordered triple sum, expanding the paper's contracted expression. Removing the common excess before taking the tangent only charges deficits below the target. This strengthens the [first draft](https://github.com/Dingmao-wx/random-no-three-in-line/blob/b1209188bb63fdc7f12de5f599a84a333097111c/manuscripts/spatial-rates/spatial-rates.pdf) with coefficient 6 and absolute discrepancies.
- `coefficient_sharp` proves that the one-label special case already forces coefficient at least 3.
- `overload` proves the lower bound on the excess for any given finite assignment, signed budgets and dominated edge tests. It does not construct an optimal assignment.
- `many_witnesses` proves the finite truncated second moment step using a hit bound, a threshold and a guaranteed lower bound on the remaining expectation.

From `lean/` run `lake build SpatialRates`, then `lake env lean CheckSpatialRates.lean` and `lake env lean PrintSpatialRates.lean`. The checks here used Lean 4.19.0 directly with cached Mathlib dependencies in two separate output directories. They agree on all six signatures and axiom lists. The measure allocation existence argument, the scan, the entropy estimates and the asymptotic spatial limits remain outside this supplement.
