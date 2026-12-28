# How far can the recovery defect be from zero?

[Theorem 21.1, pp. 95–98](../manuscripts/grid/grid.pdf#page=95) · [Source](../manuscripts/grid/obstacle.tex) · [Numerical checks](../manuscripts/grid/check_obstacle.py) · [Output](grid-obstacle-checks.txt) · [Finite duality](grid-dirichlet.md)

At half height, r(X) is the chance of high posterior overlap given the plant. Write V for the upper limit of its variance. The limiting defect B measures the failure of the one-observation energy inequality in Section 20. Keep the normalisation, binary overlap and mean-square deletion estimates of that section. Take the size limit and penalty limit within each experiment first. As V decreases to zero across experiments the following leading terms are sharp.

| Extreme | Leading term for B | Success probabilities r and their masses |
|---|---|---|
| Smallest | V / log(1/V) | s with mass 2s and 1/2+s with mass 1−2s |
| Largest | √V / (2 log(1/V)) | 1/2−s and 1/2+s with equal mass |

Here s tends to zero. These are limiting laws of r in the [vertex-transitive construction](recovery-profiles.md), using the inverse Gaussian distribution function to choose the centre law. The sharpness assertion relies on that companion draft. It does not show that either extreme occurs for collinearity constraints. The two inequalities apply to the grid and leave V = 0 open.

## Evaluating a given distribution

For r ≤ 1/2 use J(r) = 0. For 1/2 < r < 1 set a = Φ⁻¹(r) and solve (21.1) for the unique b < a. Then J(r) = Φ(b), with J(1) = 1. The upper limit of the mean of J(r) always bounds B from above. Equality holds when the plant weight sum differs from a deterministic value by o in probability on scale Λ. For the grid this asks for concentration of the sum of the spatial weights h over the plant on scale W₀. The current grid estimates do not establish this extra condition.

* The Gaussian obstacle is constant up to b. On (b,a) the solution has zero weighted integral of its squared value minus its squared derivative. This gives J. Its expansion at 1/2 supplies the logarithm in the upper bound.
* Under the extra concentration assumption, the observed score approximates the noise score. During the transition its deletion increments cancel those of the forecast. A smoothed square mean combines local approximations to the optimiser while controlling their derivative cost. This avoids differentiating a hidden threshold.
* For the lower bound, Gaussian integration by parts and the second moment of the negative half of a standard normal give M(a) ≥ 2Φ(a)². A clipping radius 3 + √(2 log(1/V)) controls the error at the required scale.

Run `python -B manuscripts/grid/check_obstacle.py` with Python 3.10+ and mpmath 1.3.0. The script checks boundary values, the differential equation, the integral on the transition interval and the two examples at 105 decimal digits of working precision. The normalised values need not approach their limits monotonically. The checks are numerical. They do not establish the probabilistic limit or literature priority.

## Lean verification

[GaussianObstacle](../lean/GaussianObstacle.lean) · [17 statements](gaussian-obstacle-statements.txt) · [Axiom dependencies](gaussian-obstacle-axioms.txt)

For a > 0, `root_unique` and `root_lt` give a unique solution b < a to (21.1). The module uses the Gaussian density without its constant factor. It defines v by the formula on the free interval, extended analytically for differentiation. Only its values on [b,a] are used in the candidate.

* `deriv_v`, `deriv_slope`, `initial`, `terminal`, `decreasing` and `in_box` give the differential equation, the two endpoint conditions and the shape on the transition interval.
* `transition_integral` evaluates the weighted integral of v² − (v′)² on [b,a] exactly as zero by the fundamental theorem of calculus.
* `deriv_boundary` gives the identity with a square remainder. `transition_bound` integrates up to c < a with f(c) = 0 to avoid dividing by zero. `obstacle_bound` gives the resulting upper bound on [l,c] by the Gaussian mass of [l,b] for l ≤ b ≤ c < a. For a smooth compactly supported test below a, l and c can be chosen outside its support.

The passage to smooth compact approximations on the entire half-line, the a ≤ 0 case, the normal tail asymptotics, the transfer to the observation experiment and the optimal constants in Theorem 21.1 remain paper arguments. For finite reversible chains see the [separate Lean module](grid-dirichlet.md#lean-verification).

Reproduce in a configured checkout using the pinned dependencies.

```sh
cd lean
lake build GaussianObstacle
lake env lean --trust=0 -o .lake/build/lib/lean/GaussianObstacle.olean GaussianObstacle.lean
lake env lean --trust=0 CheckGaussianObstacle.lean
lake env lean --trust=0 PrintGaussianObstacle.lean
```

The local checks used Lean 4.19.0 with a cached copy of the pinned Mathlib revision in two separate output directories. Both statement lists and both dependency lists matched byte for byte.
