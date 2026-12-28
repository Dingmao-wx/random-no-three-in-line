# Full grid moments from the cost of a histogram

[Paper, pp. 102–106](../manuscripts/grid/grid.pdf#page=102) · [Section 23](../manuscripts/grid/priced.tex) · [Section 22 proof guide](grid-strata.md) · [Exact checks](../manuscripts/grid/check_priced.py) · [Output](priced-checks.txt)

Let L = log n and d = log(n p √L) tend to infinity with d ≤ C₀ log L. The ratio of k to n √(d/L) stays in a fixed compact subinterval of (0,∞). In either independent retention or a fixed-size sample of p n² points, let Z count all legal k-sets, μ = E Z and h = max(1,μ).

Theorem 23.1 uses D = k²L/n² and T = √d + log ‖g_D‖∞, where g_D minimizes the entropy plus the cubic projection energy of Section 2. It gives

    0 ≤ log (E Z^(1+t) / (μ h^t)) ≤ t k exp(−bd)       for 0 < t ≤ c/T.

Since D is comparable to d, Lemma 2.1 gives T/d → 0. This improves the length of the interval in Theorem 22.1 by an unbounded factor. The theorem does not give a fixed t or justify replacing T by √d. It retains exponentially small error in d per site, on a coarser scale than Section 14.

For arbitrary priors, Corollary 23.2 controls expected log list size, hence conditional entropy. If the prior is uniform on a fraction at least exp(−ku) of the family, the increase in the upper bound is at most kTu/c. The observation law conditional on the planted edge must stay unchanged.

## How to audit the argument

1. In (23.2) cap the potential from **above**. The uniform lower bound follows by joint lower semicontinuity applied to the smooth scan law, using its weak limit. The cap costs exponentially little in density. Both the first-point law and the reference prices are needed.
2. In Lemma 23.3 select a histogram class for one test only. The cost of one class gives the energy budget in (23.5). The number of histograms times the number of tests enters the union bound. No simultaneous histogram class is required. Use the average of the good predictions with discarded predictions replaced by zero. Renormalizing the retained predictions could violate domination in the bins.
3. For Lemma 23.4, the smaller part may be very different from a submeasure of w. Its truncation at s^(−1/8) w loses o(s) in the specified regime. Truncate the larger part separately at 2w. Bound the low denominator characters by the total mass and the high denominators by the Bessel estimate in Lemma 12.2. The error is O(s^(9/16) √(u+s)) = o(s).
4. Check the sign and coefficient of the potential correction in each branch of (23.8)–(23.9). When α > 1/2 the term is +z(Vˣ−V), where z is the private part. When α ≤ 1/2 it is −v(Vˣ−V), where v is the common part. The cost in (23.9) includes √(su/d). For s ≤ C₁u this fits Tu/d. Only if s log(e/s) > Tu is the small-part mixing lemma required. The earlier Proposition 22.2 handles s > C₁u.
5. Use the last crude level only above δd. A level of probability exp(−k) alone would not suffice there. Interpolate to order one after summing the levels.

The [packing paper](witness-moments.md) can use this new input in its Theorem 10.1. Under independent sampling M_(1+t) ≤ E Z^(1+t). For a uniform sample the extra cost in log units divided by t is O(k²/(pn²)) = O(k√d exp(−d)), which is absorbed by decreasing b. Assignment gives the corresponding upper bound for P_(1+t). Jensen and the packing mass bound give the same normalized lower bound of one. This application uses no reverse implication from the packing back to the raw moment.

Run `python -B manuscripts/grid/check_priced.py`. The checks include both exact line identities with positive, zero and negative corrections, histogram mixtures, finite incidence systems and an asymmetric prior on all 76 legal triples on a 3 by 3 grid. In the prior test, the square root of each count is rounded up to multiples of 10⁻⁶ and all remaining comparisons use integer powers of rationals. This checks the rounded finite entropy bound. It does not prove the asymptotic theorem.

## Lean verification

[PricedFamilies.lean](../lean/PricedFamilies.lean) · [16 statements](priced-statements.txt) · [Axioms](priced-axioms.txt)

* `lost_bins` and `bin_value` handle the mass and test cost in the binwise minimum. `tangent` and `price_cancel` verify the cubic and price identities used in the single-class estimate.
* `common_small`, `common_large`, `mix_gain`, `small_bound` and `large_bound` handle both branches of the overlap argument.
* `error_charge`, `shift_point`, `shift` and `shift_scale` give an alternative proof of the required potential error by Young's inequality with scale 1/T. The latter assumes the small-colour and residual budgets and T ≥ 1, d ≤ T².
* `paid_split`, `rare` and `old_window` handle the scalar absorption, interpolation exponent and order comparison. The entropy chain, Fourier estimates, asymptotic passages and the complete theorem remain paper proofs.

From `lean/` run `lake build PricedFamilies`, then `lake env lean --trust=0 CheckPricedFamilies.lean` and `lake env lean --trust=0 PrintPricedFamilies.lean`. The recorded checks use two separate output directories with Lean 4.19.0 and cached Mathlib.
