# Moments above one at the critical ratio

[Theorem 22.1 and Proposition 22.2](../manuscripts/grid/grid.pdf#page=98) · [Proof source](../manuscripts/grid/strata.tex) · [Checks](../manuscripts/grid/check_strata.py) · [Output](grid-strata-checks.txt)

Take d → ∞, d ≤ C₀ log L and keep k/m in a compact positive interval in the notation of the grid draft. In both sampling models write μ for the mean number of legal k-sets and h = max(1,μ). Section 22 bounds the log of the (1+t)-moment divided by μ h^t between zero and t k exp(−bd), for 0 < t ≤ c/d. The full family is used even at the critical ratio. Under planting, this gives an upper tail above log h + k exp(−bd) with decay exp(−cx/d) for an additional displacement x.

### What needs checking in the proof

- (22.4) uses both losses from the proof of Lemma 6.2. Conversion through Hellinger distance is essential for the second-moment term in (22.2). A uniform bound on absolute test errors would lose a square root.
- (22.5) clips a log density and restricts only the *charge* to good sites. No solution is discarded. The loss of bad sites is controlled by the indicator test.
- For the lower quantile split the shift changes at half overlap. Close to complete overlap, the test is bounded in magnitude by the potential difference. Its second moment is controlled by the private mass and the exact quadratic remainder of the cubic tangent. This remainder is kept until (22.7).
- In (22.8) the common mass is clipped only in the tangent. The predicted common mass multiplying the test need not be below the reference line mass. This requires the finer net in the proof.
- The layer sum uses the first moment loss of exceptional levels and the second moment bound *within* each level. Minkowski allows arbitrary dependence across levels. Interpolation with the full first moment is performed last so that the log error vanishes linearly at one.

Run `python -B manuscripts/grid/check_strata.py` from the repository root. It checks finite scalar inequalities and exact rational examples including ties, masked sites, zero and complete overlap. It does not verify the entropy argument or asymptotics. The result is coarser than the spatial estimates of Section 14. The upper endpoint tends to one. The full second moment at criticality remains open here.

### Lean scope

[StratifiedMoments.lean](../lean/StratifiedMoments.lean) · [Statements](strata-statements.txt) · [Axioms](strata-axioms.txt)

The module contains eleven finite theorems shared with [Section 9 of the packing draft](witness-moments.md). The grid steps are the tangent identity, positivity and monotonicity of its remainder, (22.8), the scalar cost of shifting the test, the quantile comparison with mass loss, the summed tangent identity, cancellation of the spatial constants, and the sign and size of the exceptional-level exponent. The quantile lemma takes as input the filling identity for a lower quantile and a test error. The rare-level lemma uses c/d ≤ 1/4 and Cc ≤ 1/8. The module does not derive the entropy or net estimates, carry out the asymptotic argument or verify Theorem 22.1 end to end.

From `lean/` run `lake build StratifiedMoments`, then `lake env lean --trust=0 CheckStratifiedMoments.lean` and `lake env lean --trust=0 PrintStratifiedMoments.lean`. The two recorded checks use Lean 4.19.0, cached Mathlib, trust level zero for all three files and separate output directories.
