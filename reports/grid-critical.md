# Critical moments, testing and recovery in random grids

[Paper, Section 14](../manuscripts/grid/grid.pdf#page=66) · [Proof](../manuscripts/grid/critical.tex) · [Calculator and checks](../manuscripts/grid/check_critical.py) · [Output](grid-critical-checks.txt)

### Scope

Write L = log n, P = n²p, d = log(n√L p), B = k²/P. Assume d tends to infinity, d ≤ (1−δ) log L for fixed δ > 0 and |k−k₀| ≤ k₀ exp(−d+o(d)), with k₀ the positive zero of F in Section 1. The case p = 1/n is included. The sampling law is independent retention (b = 0) or uniform sampling of exactly P sites (b = 1). Planting chooses a uniform legal k-set and then samples conditionally on its inclusion.

The calculator needs A = F−χB/2 and C = (χ−b)B, where χ is the squared density integral of the **regularized** minimizer. It does not compute that minimizer. C is bounded below by a positive multiple of B. No finite limit of χ is assumed. The paper gives additive o(B) errors in logarithms.

| Centre | Question | Conclusion away from the centre |
| --- | --- | --- |
| A = 0 | Is a typical sample rich in solutions? | For A ≥ εB the typical log count is A+o(B). For A ≤ −εB the hit exponent is given by (14.4). |
| G = A+C/2 = 0 | Does a linear test attain the best exponent? | At G ≥ 0 the best additive threshold has optimal exponent. For G ≤ −εB testing existence improves log risk by at least εB/2+o(B). |
| R* = A+C = 0 | Is approximate recovery possible under planting? | On the positive side two posterior solutions share about χB sites. On the negative side they differ by o(B/d) sites per side. Both claims require a fixed εB margin. |

At the recovery centre the two overlap ranges still capture probability tending to one under planting. [Section 15](grid-decision.md) shows why R* = o(B) does not specify their weights and how the sample selects a range. The profile on finer scales is open. A zero exponent for exact recovery gives no guarantee that its probability tends to one. Conditioning the null on existence changes the sampling law differently from planting. The deterministic grid problem remains open here.

### Suggested proof audit

1. Check the two-moment argument of Section 14.1 separately. The lower bound uses a possibly different restricted count at each x. In the case of a cap below one the answer is exactly the cap times the hit probability.
2. In (14.10) the residual uniform sample is compared with weighted sampling with replacement via the probability of no repetition. The error is O(P²/N), negligible only in the stated range. The score concentration needs errors smaller than B²/C. The proof retains an exponential margin in d here.
3. In Section 14.3 the auxiliary higher density dominates joint inclusions of specified extra sites, also under a bounded score tilt after forcing the plant. Count witnesses with multiplicity. Retain a large deterministic family **before** restricting to the band. An exceptional fraction tending to zero need not stay small under an exponential tilt.
4. The principal dependency is the extension of the deterministic estimates (13.13) and (13.17) to pairs without common cell counts. Check the proofs from the deletion maximum through the matching cost. The cell constraint is used when returning to the cell sampling law in Section 13. Section 14 uses the deterministic inequalities before that return. For the middle range use the increased density so that the nonnegativity assumption on F in Proposition 12.3 is satisfied.
5. In (14.13) check both the union penalty −2bB and the Poisson cost centred at χB, not C. In (14.14) the penalty is −bB/2. At the last endpoint the logarithmic cost must be made arbitrarily small compared with B by the choice of the pruning threshold.
6. In Section 14.5 one power of Z cancels in the posterior pair bound. The discarded posterior mass is small in expectation under planting. Neither this step nor the two-point alternative identifies an ordinary sample conditioned only on a hit.

### Reproduction

Run with Python 3.10 or later from the repository root.

```sh
python -B manuscripts/grid/check_critical.py
python -B manuscripts/grid/check_critical.py --parameters -3/4 1 --order 1/2 --log-cost 0
```

The first command checks the optimizations, finite sample identities and a tilted inclusion inequality with exact rational arithmetic. The last table uses C = 1 as a normalization. The second command returns log-scale predictions and minimizing parameters. These are not certified finite-size estimates. To build the full paper run pdfLaTeX three times on grid.tex inside manuscripts/grid.

The general planted recovery question has substantial prior work, including [Lee, Pernice, Rajaraman and Zadik](https://arxiv.org/abs/2503.15723). The assertions for review here concern the spatially corrected transition and critical exponents for a uniform grid prior under both sampling laws. There is no priority or peer-review claim.

### Finite Lean supplement

[CriticalGrid.lean](../lean/CriticalGrid.lean) · [12 statements](critical-grid-statements.txt) · [Axiom lists](critical-grid-axioms.txt)

* `cap_bound` proves the capped second moment comparison for any finite space, nonnegative weights and 0 ≤ U ≤ Z. The weights need not sum to one. `cap_exponential` retains the factor 1/2 when using exponential moment bounds.
* `clipped` and `minimal` give the minimizer of the quadratic on a closed interval. `moment_contact` and `cap_contact` verify the matching algebra for the two lower bounds.
* `critical_cap` combines both steps. With e the absolute log error in each input in (14.8), it gives twice the capped expectation at least exp(minimum − 3e). Here l is nonnegative.
* `pair_shift`, `single_shift` and `test_midpoint` verify the changes of variables in (14.13), (14.12) and the midpoint evaluation for testing.

The file does not prove the grid count estimates, score concentration, pruning, fractional Hölder bound, asymptotic optimization or posterior limit laws. Build with the pinned dependencies under `lean/` using `lake build CriticalGrid`, then `lake env lean --trust=0 CheckCriticalGrid.lean` and `lake env lean --trust=0 PrintCriticalGrid.lean`. The recorded statements and axiom lists were compared in two separate output directories with cached dependencies and Lean 4.19.0 at trust level zero.
