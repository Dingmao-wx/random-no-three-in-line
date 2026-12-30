# Derivative jumps in the boundary law for isolated lattice points

[50-page draft](../manuscripts/edge-law/edge-law.pdf) · [Proofs](../manuscripts/edge-law/edge-law.tex) · [Edge plot](../manuscripts/edge-law/profile.pdf) · [Lean](../lean/EdgeJump.lean)

### What does the count miss?

[36-page version](../manuscripts/edge-law/edge-count.pdf) · [Main source](../manuscripts/edge-law/edge-count.tex) · [Exact checks](../manuscripts/edge-law/check_count.py) · [Lean scope](edge-count.md)

This is an alternative version of the same paper for review, with Sections 6–8 on count projection, shifted gcd weights and dependence. It draws on Sections 2–4 and 9 of the extended version. The proofs do not require that version, the companion paper on finite differences or numerical certificates. The overlapping texts should be considered together in any publication plan.

[Reconstructing the locations](edge-count.md#reconstructing-the-locations) gives a different comparison. A simulator given only the count has optimal worst-case total variation error of order $(\log n)/n$ uniformly on bounded windows. At fixed window coordinate the leading constant is a maximum over counts. For a simulator required to preserve the count, the corresponding constant is a sum.

Let $G_n$ be the distance in total variation between the two isolate processes minus the distance between the two count laws. Under equal priors $G_n/2$ is the improvement in optimal classification probability. This differs from the distance between two laws conditioned on having exactly $j$ isolates.

* Both distances have order $(\log n)^2/n$. For each fixed window coordinate, $nG_n$ decays faster than every inverse power of $\log n$.
* At actual Bernoulli mean $x$ with $(j-x)^2=x$ for a positive count $j$, the gain is of order $(\log n)/n$. The limiting mean differs from the actual mean by more than the width of the effect.
* Formula (1.3) gives the vague limit of $nG_n(v)\,dv$. The fractional part of the expected sample size moves the local profile. Its integrated contribution is independent of the phase. At $x=4$ two count classes contribute separately.

Run `python -B manuscripts/edge-law/check_count.py` from the repository root. It compares direct differentiation of finite marked Poisson likelihoods with the projected and centered scores on 7,320 ordered configurations. It integrates 28 piecewise linear profiles by exact rational trapezoids for a two-valued mark. The grid limits, averaging of rounding phases and nonvanishing drift require the analytic arguments. All are research claims awaiting independent review.

### Visibility of two isolates

[Theorems 1.2 and 1.3](../manuscripts/edge-law/edge-count.pdf) · [Spatial expansion](../manuscripts/edge-law/arithmetic.tex) · [Pair and list](../manuscripts/edge-law/locations.tex) · [Exact checks](../manuscripts/edge-law/check_arithmetic.py) · [Check output](edge-arithmetic-check.txt)

Given a fixed count of at least two, order the isolates uniformly. Compare the first two sites with independent draws from the same conditional one-site law, in either sampling model. The segment statistic is the gcd of the two coordinate differences, with value zero on equality. A primitive segment has gcd one.

After multiplication by $n/(\log n)^2$, the signed difference of these gcd laws tends in absolute mass to $\kappa$ times the difference between the laws of $D_0 H$ and $D_0$. Here $D_0$ has probabilities $6/(\pi^2 k^2)$, and the independent multiplier $H$ has independent prime exponents with divisibility probabilities specified in the paper. Only the probability at one decreases to first order. Thus testing visibility attains the leading total variation **for this statistic**. Theorem 1.3 proves a strict gain from adding the two boundary projections. The coefficient of the excess probability of agreeing modulo two in both coordinates is $\kappa/12$.

### Sharp mean error for shifted gcd weights

[Theorem 7.1, pages 26–31](../manuscripts/edge-law/edge-count.pdf#page=26) considers the sum over integer vectors $a$ of
$U(a/n)V((a-r)/n)g(a)g(a-r)$, where $g$ is the gcd of the absolute coordinates, zero at the origin. Divide by $n^2(\log n)^2$. The main term is a continuous correlation multiplied by $A^2\chi(g(r))$ as in (1.6). Measure the absolute error with weight $1/n^2$ at each shift.

For continuous compactly supported tests the error tends to zero. For Lipschitz tests it is $O(\log\log n/\log n)$ and the matching lower bound holds when both functions are nonnegative and neither vanishes identically. The statement gives an order of magnitude. It gives neither a leading constant nor a rate for the boundary experiment.

* The proof uses an estimate with divisor cutoffs. A frequency can have a single shortest direction that contributes to one of two transverse supports. The exceptional terms then cannot multiply each other. The joint volume estimate now has an explicit logarithm.
* The middle range of divisors has averaged error $O((\log n)^{-2})$ after adjusting its mass in (7.9). For the full sum, large divisors in the first factor and moderate divisors in the second give a determinant with many distinct prime factors. The set of such shifts has negligible density. Check (7.10) together with the subtraction of the approximate main term on this set. This uses the idea of [Erdős's multiplication table argument](https://ecroot.math.gatech.edu/8803/erdos_mult.pdf).

### What survives when every pair is measured?

[Shifted gcd estimate](../manuscripts/edge-law/shifts.tex) · [Exact checks](../manuscripts/edge-law/check_shifts.py) · [Output](edge-shifts-check.txt)

For each fixed $j\ge2$, compare the conditional list with $j$ independent draws from the true conditional marginal. Corollary 8.3 gives a signed approximation in total absolute mass. At scale $(\log n)^2/n$ its density relative to the product of the normalized Bernoulli intensities is a sum of pair scores. The sign of this sum uses only the boundary projections and the labelled segment counts. It attains the leading total variation. Even with every segment count, omitting the projections incurs a strict loss.

The reference array uses one random residue vector per point at each modulus, shared by all incident pairs. [Martineau, Section 3.2](https://arxiv.org/pdf/1804.06486#page=16) gives the visibility limit for independent uniform samples under his hypotheses and explicitly describes its extension to the gcd profile under tightness after Proposition 3.6. We take this construction as prior work. Here the site weights concentrate near the boundary, and the question is the signed correction at the scale of the isolation dependence. Some array has negative mean score, yet two sufficiently close points along one side can give a positive score on that same array. This sign change proves the strict loss. The claim concerns an integrated error. It does not assert a uniform pointwise expansion at prescribed sites.

* Section 4 proves the one-site potential bound and the expansion before conditioning. Section 8.1 handles the actual marginals. The merging argument overlaps with the [rare-count draft](../manuscripts/slices/rare.tex).
* Theorem 7.1 is a deterministic mean absolute estimate for shifted products of two gcd weights. Lemma 7.2 handles the nonuniform shifts needed for the grid with transverse supports and a smooth cutoff. Check the joint volume bound (7.7) and the choice of a single shortest vector in (7.8).
* Proposition 8.2 uses the total mass in (4.4) to recover the part outside the cutoffs. Fixed-modulus tests on their own would not justify taking absolute values. Sections 8.3 and 8.4 then take the projections.

Compile from `manuscripts/edge-law/` with three runs of `pdflatex -no-shell-escape edge-count.tex`. Keep `count-lattice.tex`, `reconstruction.tex`, `arithmetic.tex`, `shifts.tex` and `locations.tex` beside it. From the repository root run `python -B manuscripts/edge-law/check_arithmetic.py` and `python -B manuscripts/edge-law/check_shifts.py`. The latter checks finite periodic correlations, congruence counts and a finite list model with shared residues and the omitted weight in a divisor expansion. Neither script checks the analytic estimates or the limiting constants.

### Scope and relationship to other drafts

In the model of this note a point must be sampled and lie in no sampled collinear triple to be counted. The law concerns locations of these points, with no optimization or conditioning on the maximum. In particular the peaks describe a limiting density, not exact maximizers on a finite board.

The [earlier long manuscript](https://github.com/Dingmao-wx/random-no-three-in-line/blob/a937c453914e9f52e9b67477d2ba13bfa1817e32/manuscripts/boundary/boundary.pdf) already contains the leading weight, its constant, the Poisson limit and the leading last-rank distribution. Its Sections 2 and 3 are the source of the square-grid calculations. The [convex-domain draft](../manuscripts/convex/convex.pdf) gives an angular third-derivative argument for the disk. The [prediction paper](../manuscripts/clocks/clocks.pdf) studies entire paths conditional on an observed prefix. None of those later conclusions is used in the proofs here. The new focused edition and the overlapping sections of the longer paper should be disclosed together in a publication plan.

### Proof map

| Claim | Argument | Points to check independently |
| --- | --- | --- |
| 1.1, pp. 4–5 | The slope of the log weight jumps at every reduced rational. | Integrating the floor functions with a common lower cutoff leaves an entropy term. Canceling separate divergent harmonic sums loses it. The two reflected terms at the midpoint must both be included. |
| 1.2, pp. 5–6 | Every interior local maximum has irrationality exponent two. | Truncate both series at the same height. The jumps must stay nonnegative, the negative curvature is bounded by a logarithm, and the discarded derivative is uniformly small on compact interior intervals. |
| 1.3, pp. 6–8 | Expansion of the entire intensity for both sample laws. | Check the opposite-ray integral (3.5), the contribution of the corners and the truncated Taylor argument (3.6)–(3.7). Integrating the untruncated exponential correction over the whole half-line would be invalid. |
| 1.4, pp. 9–11 | First-order total variation, loss of independence and last occurrence. | Check the growth in the number of anchors in (4.2), the exact-pattern inclusion-exclusion remainder, and the signed convolution identity (4.3). The total variation comparison with a continuous process uses uniform spreading inside cells. |
| 1.5, pp. 11–14 | Sharp coefficient for each fixed mixture size. | Check the singular component reduction, block inverse bound, positivity after perturbation and the mean constraint. |
| 1.6, pp. 14–22 | Logarithmic and relative estimates for a growing number of products. | Check the inverse cost, the positive rotation and the cutoff before transferring to the grid. |
| 8.1, 8.5 and 8.6, pp. 22–28 | A second-order limit superior and a test at the threshold. | Check the two block sums and the reflected displacement. |
| 8.8, pp. 29–30 | Both critical behaviours have parameter sets of Hausdorff dimension one. | Check the uniform slope gap, the midpoint argument and the cost of prescribed digits. |
| 8.9–8.10, pp. 30–34 | Typical digit laws and exactly two global peaks almost everywhere. | Verify the restricted path probabilities, multiple zeros and analytic separation of tied peaks. |
| 8.11, pp. 34–35 | Exact gauge for the union of left global peak locations. | Check the uniform cutoff, the last bad prefix and the modulus between arbitrary peak positions. |
| 8.12, pp. 35–38 | Exact jump count and range measure, with a certified interval containing the extinction parameter. | Check (8.29) at gap endpoints and the smoothing scale in (8.33). |
| 8.13–8.16, pp. 38–41 | Packing dimension zero for ties, a visit formula and sharp covering bounds. | Separate the graph pieces and check the determinant at successive uses of a coordinate. |
| 8.17–8.18, pp. 41–45 | A Poisson law for jumps and the displacement tail. | Verify the signed digit marks, the two-way gap correspondence and the clipped intervals. |
| 9.1–9.4, pp. 45–50 | Effect of the sampling law and of conditioning on the count. | Check repeated witnesses and the distinction between the finite and limiting means. |

The large solution of $W=\log((\log n)W)$ satisfies $W=\log\log n+\log\log\log n+o(1)$. The depth multiplier in this note is $(\log n)W$. The existing [Lean mean theorem](grid-mean.md) uses the asymptotically equivalent $(\log n)\log\log n$. Interchanging those normalizations in the correction terms changes their values.

### Best approximation by mixtures

Given exactly one isolate, suppose a hidden label has at most $k$ values, with independent depth and side position conditional on that label. Components, mixing weights and even their supports can depend on $n$. Theorem 1.5 gives a sharp error $(C_k+o(1))/W^k$ in total variation for every fixed $k$. This concerns the location after spreading within a cell. For $k=1$ the true marginal product is strictly worse at first order than the best possible product. This statement concerns the singleton location law. The [Steiner result](linear-paths.md) concerns prediction of entire binary paths in a different model.

The reusable part is Proposition 5.1. Start with a sum of $k$ weighted products with weights of successive orders $1,\epsilon,\ldots,\epsilon^{k-1}$. The limiting factors must be strictly positive almost everywhere and separately linearly independent. At order $\epsilon^k$ the optimal coefficient reduces to an $L^1$ approximation by sums where one factor per term is free and the other is fixed. The zero-mass constraint matters. In the lower bound the top block has inverse norm $O(\epsilon^{1-k})$. Each mixed block is $O(\epsilon^k)$, so the remaining block is $O(\epsilon^{k+1})$. The upper bound takes positive parts before normalisation. Vanishing factors on a set of positive measure would require another argument.

Proposition 5.2 bounds $C_k$ within a factor of two using the product of two best monic polynomial norms. This gives $C_k\asymp k\,k!/4^k$ and $(C_k/k!)^{1/k}\to 1/4$. Check the mean constraint in the upper construction, the logarithmic potential on $[0,2k]$ and the square-root singularity of the folded tangential law. The order in $k$ describes coefficients after taking the board limit separately for every $k$. No uniform approximation for $k=k(n)$ follows. For one product the residual using the exponential median $\log 2$ gives an explicit improvement over the product of the true marginals.

Proposition 5.3 justifies finite linear programmes when marginal laws and their absolute moments of order $k$ converge. Run `python -B manuscripts/edge-law/mixture_lp.py` with NumPy, SciPy and Matplotlib installed. The [solver](../manuscripts/edge-law/mixture_lp.py) checks a binary example, the mean constraint, dual residuals and agreement of primal and dual objectives. On the finest of the [three reported meshes](edge-mixture-check.txt) the coefficients for the true marginal product, best single product and best two-product mixture are approximately 0.307743, 0.266738 and 0.213407 respectively. The first two multiply $W^{-1}$ and the third multiplies $W^{-2}$. These are finite calculations without rigorous error bars for the continuum constants.

[Mixture.lean](../lean/Mixture.lean) checks the matrix cancellation in (5.2) given the two inverse identities, the weak duality bound for finite feasible fits and the scalar centering identity. See the [statements](mixture-statements.txt) and [axioms](mixture-axioms.txt). It does not establish invertibility, projection convergence, linear programming strong duality or the asymptotic theorems.

### Allowing more components as the board grows

[Theorem 1.6](../manuscripts/edge-law/edge-law.pdf#page=3) and [Section 6](../manuscripts/edge-law/edge-law.pdf#page=14) treat every sequence k → ∞ with k/W → 0. Write D for the best total variation error conditional on a single isolated point. Then (W^k D/k!)^(1/k) tends to 1/4. The theorem gives a logarithmic error estimate. The relative result below uses a smaller range. For target error exp(−s), with log W ≪ s ≪ W in the little-o sense, the minimum component count is asymptotic to s/log(W/s).

1. The transfer error at the end of Lemma 4.1 is exponentially small in W. Keep the exponential correction on the central rectangle of (3.6) before folding the two halves of the edge. The square cutoff R = 12k log(W/k) is much smaller than W. Extending exp(tz/W) to the entire quadrant would destroy integrability.
2. For the lower bound take a degree-at-most-k polynomial annihilating the k first component marginals after reweighting. Its squared moments control the distance. In (6.2), at j = k − l, the ratio to the highest coefficient bound involves **three** falling factorials. The sum can grow as exp(√(k³/W)). Its logarithm is within the error allowed in (1.13).
3. For the upper bound keep d = floor(64 R²/W) terms as products. The remaining features decay geometrically. Gram–Schmidt applied to the projected coordinate vectors and a cosine rotation give positive factors in exactly the remaining m = k − d coordinates. Orthogonality makes the kernel error a product of two interpolation errors. Both polynomial norms matter for the factor 4.
4. The [finite audit](../manuscripts/edge-law/check_growing.py) checks the Laguerre and factorial algebra with exact fractions and constructs the projected factors with mpmath 1.3.0 at 230 decimal digits. [Results](edge-growing-check.txt) include four examples with d = 0, 1 or 3. The kernel matrices use the full exponential series via a hypergeometric function. The checks concern the analytic kernel, without simulating grids of the implied sizes.

[Micchelli and Pinkus (1978)](https://doi.org/10.1016/0021-9045(78)90036-9) study best approximation by sums of products for totally positive kernels in mixed norms. For priority review, compare the moving cutoff, growing rank, probability normalisation and nonnegativity constraints together. The base method of separable approximation is classical. No priority for the joint rate is asserted pending independent checks.

### Relative error with a growing number of components

[Equation (1.14)](../manuscripts/edge-law/edge-law.pdf#page=3) and [Section 7](../manuscripts/edge-law/relative.tex) give D = Cₖ W⁻ᵏ (1 + O((k² + k log² W)/W)) when k grows with k²/W tending to zero. This retains the constrained variational coefficient in (1.10). For example k = floor(W^(2/5)) is covered, beyond the [earlier k³ = o(W) range](https://github.com/Dingmao-wx/random-no-three-in-line/blob/92693465ad3ee437a58d27184422346155686215/manuscripts/edge-law/relative.tex). It does not cover every k = o(W).

Proposition 7.1 on [pp. 17–21](../manuscripts/edge-law/edge-law.pdf#page=17) applies to two probability densities between c exp(−x) and C(1 + x^(−1/2)) exp(−x) on the positive half-line. Multiply their product on the square of side 12k log(W/k) by exp(xy/W) and normalise. The relative error is O((k² + k log W)/W) for this kernel. The additional k log² W/W term in the application comes from tilting one marginal.

1. Translate the monomial features by k/2. The entry crossing from k−1 to k vanishes. The bound (7.4) is local in the distance to k. Uniform proximity of the entire triangular matrix to the identity is not assumed. Check the cross block in (7.5) and the dual tests in (7.8) separately.
2. The translation gives a separable weight A ≥ 1. For the lower bound (7.9) pays for the unweighted mass discrepancy using the weighted error. After testing a competing mixture, remove the terms in the approximation space before bounding the remaining product.
3. For the upper bound, first trim the two coefficients in (7.11) on their respective strips. Use the L² bound outside a square of side O(k + log W) for (7.13), then return to the original larger square. Moving the small uniform weight estimate to the entire larger square would cost more.
4. A common orthogonal transformation preserves the completed product. The truncated displacement in (7.15) is related to [Miranowicz et al.](https://arxiv.org/abs/1307.6950). Integrating its last-coordinate error precedes a second, small rotation. Check that both errors decay faster than exp(−ck) for every fixed c and that the new positive margin dominates them.

Run `python -B manuscripts/edge-law/check_centered.py` with mpmath 1.3.0. The [output](edge-centered-check.txt) covers 500 deletion checks and eight exact rational calculations of the triangular inverses, mixed basis, nonsymmetric residual and rank completion. The residual need not be optimal. The positivity bounds use 120 decimal digits without directed rounding. In one case the coarse norm bound is inconclusive and the computed Bernstein coefficients give a positive margin. The three larger tests with k³/W equal to 4, 8 and 16 cover only the displacement error for unperturbed features. The [old script](../manuscripts/edge-law/check_relative.py) supplies shared helpers and [tests for the uncentred construction](edge-relative-check.txt).

A further search for product approximation of totally positive kernels, nonnegative rank and mixtures of product laws located the [Micchelli–Pinkus abstract](https://cris.technion.ac.il/en/publications/some-problems-in-the-approximation-of-functions-of-two-variables-/). It gives best sums of products in mixed norms for totally positive kernels. The point to compare here is relative precision for a varying exponential kernel with growing rank, nonnegative factors and prescribed mass. The search did not settle priority.

### Formalization and finite checks

[CenteredMixture.lean](../lean/CenteredMixture.lean) adds eleven [statements](centered-statements.txt) with [axiom lists](centered-axioms.txt). They establish exponential centring, (7.9) for finite signed arrays, skew cancellation, the square root and derivative recurrences of the normalised exponential features including (7.15) coordinate by coordinate, preservation of the planar product, and positivity under explicit margin hypotheses. They do not establish the analytic block bounds, the integrated translation error, or the existence of sufficient asymptotic margins. Two builds use Lean 4.19.0 with cached Mathlib and trust level zero for the proof and both inspection files.

The [Section 7 module](../lean/RelativeMixture.lean) covers eight new [statements](relative-mixture-statements.txt) with recorded [axiom dependencies](relative-mixture-axioms.txt). The rectangular matrix identities prove reconstruction (7.10), the expansion modulo low-coordinate terms and completion (7.14). The finite signed-array bounds cover deletion with mass correction, normalisation and the effect of a common tilt. The row estimate relates to the earlier cosine rotation. The module header uses the previous numbering. Weights in the finite inequalities are absorbed into the entries. The Hahn–Banach extensions, uniform estimates on the scaled polynomial blocks, passage to continuous mixtures and grid asymptotics are paper proofs. Two direct Lean 4.19.0 runs with the pinned Mathlib cache and separate build directories produced matching statement and dependency reports.

The [eight declarations](../lean/CheckEdgeJump.lean) in the new module evaluate the divisor and primitive-ray series, combine them into the positive jump formula, and establish a dominated limit argument for prescribed termwise limits. Here the fraction is written $a/(a+d)$ so that $d=b-a$. The functions called `arith` and `ray` are the magnitudes of the downward contributions before their signs and prefactors in $\log H_c$ are inserted. The `peak_avoidance` lemma gives the finite inequality at a maximum from the midpoint convexity and Lipschitz hypotheses used on pages 5–6. See the [statements](edge-jump-statements.txt) and [axioms](edge-jump-axioms.txt).

The termwise analytic limits of the actual weight, the derivative majorants, the regularity estimates for the truncated weight, the asymptotic intensity expansion and the process results remain paper proofs. The two Lean 4.19.0 compilations used separate output directories and the same cached Mathlib revision. The trust-zero outputs matched.

[GrowingMixture.lean](../lean/GrowingMixture.lean) checks ten finite steps in Section 6. [Statements](growing-mixture-statements.txt) and [axioms](growing-mixture-axioms.txt) are supplied. The module verifies the cubic falling-factorial identity and bound in (6.2), the weighted Cauchy--Schwarz step, the coefficient comparison in (6.4), and the finite sum-of-squares majorant. It verifies the residual identity under orthogonality, the geometric tail and strict dominance for q ≤ 1/8, positivity of a rotated row under entry bounds and preservation of inner products under orthonormal columns. Construction of the polynomial test and the Hilbert space projection, orthogonality of the specific cosine matrix, interpolation, infinite summation and asymptotic transfer are manuscript arguments.

From the repository root run the following commands in a checkout with the pinned Lean and Mathlib versions.

```sh
python -B manuscripts/edge-law/check_edge.py
python -B manuscripts/edge-law/check_growing.py
cd lean
lake build EdgeJump Mixture GrowingMixture RelativeMixture CenteredMixture
lake env lean --trust=0 CheckMixture.lean
lake env lean --trust=0 PrintMixture.lean
lake env lean --trust=0 CheckEdgeJump.lean
lake env lean --trust=0 PrintEdgeJump.lean
lake env lean --trust=0 CheckGrowingMixture.lean
lake env lean --trust=0 PrintGrowingMixture.lean
lake env lean --trust=0 CheckRelativeMixture.lean
lake env lean --trust=0 PrintRelativeMixture.lean
lake env lean --trust=0 CheckCenteredMixture.lean
lake env lean --trust=0 PrintCenteredMixture.lean
```

The [standard-library script](../manuscripts/edge-law/check_edge.py) checks all 66,064 subsets of grids with side 2, 3 or 4, plus 447 fraction and parameter combinations. It compares a direct floor integral with a separate integrated series at 21 points, and checks the sign of the centered interaction in six finite models. The [output](edge-law-check.txt) reports the numerical truncation discrepancy. These checks do not establish asymptotic claims.

The figure source [plot_edge.py](../manuscripts/edge-law/plot_edge.py) uses NumPy, SciPy and Matplotlib and writes `profile.pdf` beside the script. The figure is illustrative. For each primitive direction the code counts capped and linear lengths separately, including slope ties on the appropriate side. The logarithmic weight is evaluated relative to the endpoint, so the unknown additive constant in a direct numerical evaluation of $D$ cancels. Compile `edge-law.tex` in that directory with pdfLaTeX and the supplied `profile.pdf`, repeating until references settle.

### Literature and priority check

The search on 27 December 2026 covered arXiv titles, abstracts and available full text, public web results and indexed rStation notes. Query families included *isolated collinear triples*, *random no-three-in-line grid*, *boundary layer*, *Davenport series*, *rational jumps* and *irrationality exponent at a local maximum*. These comparisons identify related mechanisms. They are not a certification of priority.

- [Haukkanen and Merikoski](https://arxiv.org/abs/1108.1041) count lines and segments in rectangular grids. The local opposite-ray term here also keeps the position of the specified site.
- [Ghosal](https://arxiv.org/abs/2605.07000) treats an extensible set by a random construction. The present law uses independent or uniform retention in one finite board. The [rStation random-support note](https://rstation.ai/problems/no_three_in_line/papers/4) instead relabels a bounded-degree support by row and column permutations.
- [Penrose](https://arxiv.org/abs/1311.3897) treats isolated vertices for independent connection trials in a geometric graph. The present factorial moment argument uses intersections among the pencils of lines through designated anchors.
- [Durand and Jaffard, Section 4](https://arxiv.org/pdf/1205.2343#page=7) develop the jump operator for Davenport series. Summing coefficients over multiples therefore has clear precedent. The specific candidate contribution here is the cancellation with the primitive chord terms, the bound on locations of peaks and the spatial correction in the grid model.
- [Vandermeulen and Ledent](https://papers.nips.cc/paper_files/paper/2021/hash/6591d327f6f731e589b0e869adadf940-Abstract.html) study estimation with product mixtures. The Schur complement argument for fixed rank is classical, as explained in [Uschmajew and Vandereycken, Chapter 9](https://link.springer.com/chapter/10.1007/978-3-030-31351-7_9). Here the proposed contribution concerns optimal total variation error along a degenerating sequence of mixtures, with nonnegative factors and a specified perturbation.
- [Mhaskar and Saff](https://www.math.vanderbilt.edu/saffeb/texts/59.pdf) study extremal polynomial problems with Laguerre weights. Our claim concerns the use of two monic norms for the constrained mixture coefficient. The discrete checker verifies six brackets using independent one-variable fits. Finite laws can have atoms at polynomial zeros, where the LP dual allows fractional signs.

No independent review or journal acceptance is recorded here. The publication date of any external version and its precise theorem scope must be assessed separately from repository timestamps.

### Local test for the peaks

[Section 8, pp. 22–28](../manuscripts/edge-law/edge-law.pdf#page=22) · [Source](../manuscripts/edge-law/local.tex) · [Exact checks](../manuscripts/edge-law/check_local.py) · [Transcript](edge-local-check.txt)

For irrational x, write κ for the limit inferior of b² log b times the distance to a reduced fraction a/b as b grows. Subtract the tangent of the log density at x and divide by c² h² log(1/|h|) / (x(1−x)). Theorem 8.1 gives the two-sided limit superior −A/4 + 1/(8κ), with A = 6/π². Every interior local maximum has κ ≥ π²/12. For an irrational stationary point strict inequality suffices for a strict local maximum.

1. The sawtooth in Section 8 is evaluated with one-sided values. For small displacement the first block must run out to order 1/(m|v|). Its logarithm produces the refinement in Section 8.1. On later full blocks bound the signed sum before replacing the weights, and the absolute sum for the weight error.
2. The reflected argument 1/(1−y) has the opposite sign of displacement from 1/y. Both terms add to the curvature. Bound all other ray jumps by dyadic spacing away from the selected rational.
3. The nearby rational used for the upper bound depends on the increment. The choice of Q in the proof ensures the uniform error in slope is little-o of |h| log(1/|h|). Reflection across a rational attaining the limit inferior gives equality in the geometric bound on the jump. The cases κ = 0 and κ = infinity require separate arguments.
4. At equality κ = π²/12, subtract log b + log log b from 1/(2A b² |x−a/b|). A limit superior of positive infinity excludes a peak. Negative infinity suffices for a strict peak at a stationary point. For finite values see the exact comparison below. This result does not locate the global maxima.

Run `python -B manuscripts/edge-law/check_local.py` from the root. The script checks finite mesh bounds and hinge identities using rational arithmetic. It cannot establish uniform asymptotics. The existing Davenport-series reference concerns the surrounding regularity theory. No priority claim for (8.1) is made here.

[EdgeLocal.lean](../lean/EdgeLocal.lean) · [12 statements](edge-local-statements.txt) · [Axiom report](edge-local-axioms.txt)

The new module checks a weighted finite block inequality, the tail budget, the two reciprocal changes of slope, a ray remainder estimate, the rescaled jump and both hinge directions with the optimal crossing. The final two results take the finite upper-limit identity for the stationary-point quotient as a hypothesis and derive the conclusions on either side of the threshold. The series estimates, the identity itself, infinite limits and the refinement in Section 8.1 remain paper proofs. Run the following in lean with the pinned dependencies.

~~~sh
lake build EdgeLocal
lake env lean --trust=0 CheckEdgeLocal.lean
lake env lean --trust=0 PrintEdgeLocal.lean
~~~

### What happens at equality?

[Paper, pp. 24–28](../manuscripts/edge-law/edge-law.pdf#page=24) · [Proofs](../manuscripts/edge-law/critical.tex) · [Calculator](../manuscripts/edge-law/critical.py) · [Checks](../manuscripts/edge-law/check_critical.py) · [Transcript](edge-critical-check.txt)

The case κ = π²/12 admits a second test. Let D be the limit superior over reduced fractions of 1/(2A b² |x−a/b|) − log b − log log b. Write F for log(2A) + B_c(x) with B_c given by (8.6). After subtracting the tangent, the upper limit on the ordinary quadratic scale in (8.7) is exactly D − F. At a stationary point negative values force a strict peak, and positive values exclude one.

**Theorem 8.6 tests sharpness for the original density.** In every open subinterval of the positive parameter axis there are uncountably many parameters admitting a strict peak at equality in both tests. There are also uncountably many parameters admitting a stationary point at equality that is neither a maximum nor a minimum. The two sets of parameters may differ. The construction gives no classification at a prescribed value of c, including the limiting extinction parameter.

1. In (8.5) use the one-sided starting value for the whole translated mesh. Both endpoint conventions are permitted at the end. Bound the exceptional blocks by two per positive integer and compare the tail sum with the integral of the fractional part divided by the squared argument. Omitting the tail changes the constant.
2. In (8.6) keep the change of both prefactors in the reciprocal series, the smooth entropy term, the polynomial term and the active rays. The odd logarithmic integral cancels at reflection. In (8.12) the quadratic loss in the jump absorbs the error from imperfect reflection.
3. In Lemma 8.7, positivity near zero and negativity to the left of the midpoint force a sign change as the parameter varies somewhere in the irrational domain. Check the unique longest active ray before using analyticity. The argument with minimum multiplicity gives continuity of the selected parameter only on an interval with the rationals removed.
4. In the construction, the varying parameter is fixed at the final irrational point when testing increments. The oscillation bound on each continued fraction interval compensates for not knowing that point in advance. To avoid any prescribed countable parameter list, insert only ones and twos at the beginning of each stage. This preserves the estimates on every unselected convergent.

Run `python -B manuscripts/edge-law/check_critical.py`. The translated meshes and continued fraction endpoints use exact fractions. A separate floating-point test compares the constant in (8.5) against direct sums including an analytic bound on the omitted tail.

From manuscripts/edge-law, the following gives an enclosure of F for an irrational point in the indicated interval.

~~~python
from fractions import Fraction as Q
from critical import threshold, decimal_bounds
bounds = threshold(Q(41421356, 10**8), Q(41421357, 10**8), Q(1), n=128)
print(decimal_bounds(bounds))
~~~

For each branch with coordinate y, only positive integers u < j/y coprime to j contribute to the smooth curvature. The count is at most j/y and g″(cy/j) ≤ 2cy/j. Thus truncating at j = n costs at most 2c/n per branch, and each sawtooth tail costs at most 1/n. The calculator uses rational intervals for the logarithms and Machin's identity with alternating series bounds for π. It encloses the threshold value only. The example interval contains √2−1 and tests the arithmetic evaluation without assuming criticality or stationarity.

[EdgeCritical.lean](../lean/EdgeCritical.lean) · [12 statements](edge-critical-statements.txt) · [Axioms](edge-critical-axioms.txt)

The module verifies bounds for exceptional block weights and mesh errors, the normalization of the slope constant, monotonicity and a tail estimate for individual rays, the loss away from reflection, determinant and digit identities for continued fractions, and a length comparison for the dominant ray. It assumes the corresponding inputs from the proof. The series limits, parameter selection, infinite construction and Theorems 8.5 and 8.6 are not fully formalized.

~~~sh
lake build EdgeCritical
lake env lean --trust=0 CheckEdgeCritical.lean
lake env lean --trust=0 PrintEdgeCritical.lean
~~~

### Dimension on the sampling parameter axis

[Theorem 8.8, pp. 29–30](../manuscripts/edge-law/edge-law.pdf#page=29) · [Proof](../manuscripts/edge-law/dimension.tex) · [Exact checks](../manuscripts/edge-law/check_dimension.py) · [Transcript](edge-dimension-check.txt)

For every fixed real t, in every open positive parameter interval, the set of c admitting an irrational stationary x with κ = π²/12 and D − F = t has Hausdorff dimension one. At t = 0 this holds separately for strict peaks and stationary points that are neither maxima nor minima. Theorem 8.9 shows that even the union over finite t is Lebesgue null. It does not decide membership for a given c.

1. At a split, tails lie in separated intervals on the same side of the last convergent. In (8.15) the leading difference of normalized slopes is of order (log b)/b², uniformly in the parameter. This dominates both endpoint errors. Bounded parameter derivative then gives the separation (8.16) of the selected zeros.
2. For the minimum sign-changing order r, the midpoint comparison gives both 1 and 2 to the power 1 − r as limits of the same ratio. Thus the selected parameter zeros are simple. The resulting upper bound gives (8.17) even though the selected function is defined only at irrationals.
3. The countable exclusion words used for Theorem 8.6 are omitted. Free blocks form a finite separated family. Insertion after j⁸ free blocks costs sublinearly in the logarithm of the derivative product. The probability estimate uses prefixes just before splits, so it requires no uniform lower bound on the size of a forced child relative to its parent.

Run `python -B manuscripts/edge-law/check_dimension.py`. A finite example uses 32 one-digit branches and an integer lower bound on the sum of the minimum derivatives raised to the power 2/3. The script also checks endpoint gaps, mesh prescriptions and derivative products with exact fractions. It does not perform the infinite construction.

[EdgeDimension.lean](../lean/EdgeDimension.lean) · [10 statements](edge-dimension-statements.txt) · [Axioms](edge-dimension-axioms.txt)

The Lean proof of `split_mass` works in an arbitrary extended metric space. Use a measure supported on E. At each x in E take sets Cₙ along its path, with C₀ covering E, and scales Lₙ tending to zero. Points of E in Cₙ within distance strictly less than Lₙ from x belong to Cₙ₊₁. Assume the mass of Cₙ is at most Lₙ raised to s. If a test set had mass greater than its diameter raised to s, its intersection with E would lie in every Cₙ along any path it meets. The limiting mass bound rules this out. This argument also covers sets of diameter zero.

For the paper take Lₙ = γ times the length of the prefix interval before split n. Use the corresponding compact parameter cylinders as Cₙ, and multiply the projected probability by γ to the power s divided by C₁. The theorems `split_dimension` and `full_dimension` give the Hausdorff dimension conclusions from these hypotheses. Six further lemmas check the determinant, distortion, separation and weight comparisons and the final multiplicity implication. Constructing the projected measures and verifying the hypotheses for the actual density, including the slope estimates and Taylor limits, remain outside the formal proof.

~~~sh
lake build EdgeDimension
lake env lean --trust=0 CheckEdgeDimension.lean
lake env lean --trust=0 PrintEdgeDimension.lean
~~~

### Typical parameters and the set of peak locations

[Theorems 8.9–8.11](../manuscripts/edge-law/edge-law.pdf#page=30) · [Proofs](../manuscripts/edge-law/metric.tex) · [Exact checks](../manuscripts/edge-law/check_metric.py) · [Transcript](edge-metric-check.txt)

Lebesgue measure here is on the c axis. For almost every positive c every interior local maximum attains the first threshold π²/12, has D equal to minus infinity and is strict. Theorem 8.9 gives a logarithmic counting law and a series test. In the latter the exceptional parameters may depend on the prescribed sequence. For almost every c the two global maxima are reflections and every selection of the left maximum has derivative zero there. Ties between distinct left maxima occur on a dense null set. The Section 8.4 countability argument requires the strong quadratic limit at both peaks. None of the almost-everywhere arguments decides the individual case c = π/√6.

In contrast, Theorem 8.11 measures a set on the spatial axis. For any compact positive interval of parameters of positive length, collect **all** left global peak positions, including ties. This set has zero length, dimension one and positive finite Hausdorff measure in the gauge s log(1/s).

The key cancellation is between the projection cost of a continued fraction cylinder and the probability of retaining its allowed digits. On good prefixes the cost per unit length is O(n) at depth n, while the product of retained conditional probabilities is of order 1/n. The upper gauge bound also sums over exceptional prefixes. The lower bound needs a modulus across cylinder boundaries. [Ghosh, Kirsebom and Roy](https://doi.org/10.1017/etds.2019.64) give background on extreme digits for ordinary continued fractions. Here the cutoff depends on the prefix and we renormalize at each step. This comparison is not a priority determination.

Run `python -B manuscripts/edge-law/check_metric.py` for finite rational checks of the digit probabilities, contraction estimates and separation of rays. The asymptotic arguments are in the paper.

[EdgeMetric.lean](../lean/EdgeMetric.lean) · [14 statements](edge-metric-statements.txt) · [Axiom report](edge-metric-axioms.txt)

From the lean directory run

```sh
lake build EdgeMetric
lake env lean --trust=0 CheckEdgeMetric.lean
lake env lean --trust=0 PrintEdgeMetric.lean
```

The formal proofs include the cylinder length ratio (digit j + 1), the allowed mass, the tail probability difference bound, finite renormalization and a survival bound given the accumulated loss. The null transfer lemma assumes countable interval covers of arbitrarily small total weight. The tie lemma deduces countability from local separation and displacement inequalities. The remaining algebra includes a reflected crossing estimate and sums of bounds for good runs. The probabilistic estimates, analytic multiplicity argument, construction of the covers and the full Hausdorff measure theorem remain paper proofs.

### Counting changes of the global peak

[Theorem 8.12, pp. 35–38](../manuscripts/edge-law/edge-law.pdf#page=35) · [Proofs](../manuscripts/edge-law/ties.tex) · [Interval certificate](../manuscripts/edge-law/check_ties.py) · [Transcript](edge-ties-check.txt)

Throughout $1.282\le c\le1.283$, including $\pi/\sqrt6$, every left global maximizer lies strictly between 0.410 and 0.422. The parameter derivative of the normalized spatial slope is below $-1/500$ throughout this spatial interval at irrational positions. Thus every selection of left maxima is strictly decreasing. The parameters with multiple left maxima are countable and dense in this window. This does not decide whether $\pi/\sqrt6$ itself is such a parameter. Section 8 concerns a limiting density.

On each compact interval $J$ satisfying the sign and confinement assumptions, the same integral $\mathcal M(J)$ in (8.26) gives the Hausdorff measure with gauge $s\log(1/s)$, the logarithmic neighbourhood limit and the leading coefficient of the jump count. Each tie counts once, by its full span even if it contains more than two left maxima. The number with span greater than $s$ is asymptotic to $\mathcal M(J)/(s\log^2(1/s))$. Almost every positive parameter has a regular neighbourhood. Countability on all of $(0,\infty)$ is open in this work.

Run `python -B manuscripts/edge-law/check_ties.py` with assertions enabled. The first pass encloses both the integrated slope and the mixed derivative by integer rounding and rational series bounds, using Möbius inversion for coprime counts. The second uses a finer grid, longer series and direct coprimality counts. Both share the formulas and the log and pi enclosures. The certificate is part of the proof of the specific parameter interval. The general counting theorem requires no numerical input.

For independent review, check the uniform remainder in (8.29) for endpoints at different parameters, the treatment of short components in (8.32), and the count of fractions in the ends of long gaps in (8.33). A general relation between one-dimensional neighbourhoods and gap sizes by itself does not justify differentiating a logarithmic asymptotic. The proof uses spacing and smoothing of reduced fractions at a larger scale. For context see [Eichinger and Winter](https://arxiv.org/abs/1703.09140).

The related [uniform-slice draft](../manuscripts/slices/slices.pdf) uses the intensity estimates in Sections 1–4 and the sign of the mean correction in Section 9. Its growing-count comparison is separate. The proof of Theorem 8.12 is internal to this manuscript and uses no conditional limit from that draft.

[EdgeTies.lean](../lean/EdgeTies.lean) · [12 statements](edge-ties-statements.txt) · [Axiom report](edge-ties-axioms.txt)

Lean derives the strict ordering from decreasing differences and exclusion of shared maximizers. It proves countability from disjoint ordered spans and checks conditional estimates for gap remainders, lower sums on cells, the mass of short pieces and the change of scale. The analytic hypotheses, the interval certificate, the distribution of reduced fractions and the full asymptotic conclusions of Theorem 8.12 are outside this formalization.

From the lean directory run

```sh
lake build EdgeTies
lake env lean --trust=0 CheckEdgeTies.lean
lake env lean --trust=0 PrintEdgeTies.lean
```

### Exceptional peaks and repeated visits

[Section 8.6, pp. 38–41](../manuscripts/edge-law/edge-law.pdf#page=38) · [Proof](../manuscripts/edge-law/sparse.tex) · [Binary example](../manuscripts/edge-law/check_sparse.py) · [Transcript](edge-sparse-check.txt)

Theorem 8.14 proves packing dimension zero for all positive parameters with equal-height local peaks at two distinct positions in the left half. It includes global ties. These are dense, so the upper box dimension of the whole set of global tie parameters in a bounded open interval is one. The Assouad dimension bound applies to individual pieces of a countable cover and to each fixed global fibre. No global countability or uniqueness at the extinction parameter follows. For the dimension conventions see [Fraser, Olson and Robinson, Section 2](https://arxiv.org/abs/1407.6689).

For a direct check follow four steps.

1. Stratify a tie by the first nonzero parameter derivative of its height difference at fixed positions. On each rectangle the parameter is a Lipschitz function of the pair of positions. This uses the longest ray for nonidentity and does not require strict local peaks.
2. Compare the two larger-displacement coordinates at the same parameter using (8.3). The parameter error costs only the displacement, forcing (8.34). For a multiple stationary zero the lower-order derivative used for the Lipschitz estimate has jumps of order at most the inverse cube of the denominator.
3. Lemma 8.13 covers a set cut by separated thresholds. In Proposition 8.16 assign each pair a witness once. Track the next use of the same coordinate along a path. The determinant bound then saves two powers of the logarithm. The sharp example satisfies the crossing asymptotic. It is a test of the geometric hypothesis alone and is not asserted to be a peak set.
4. In Corollary 8.15 the multiplicity counts distinct parameter visits to a position. A finite rectangle cover and Rolle's theorem give a uniform bound on a compact parameter interval. Sum the image measures on maximal regular dyadic cells, excluding shared endpoints and the uncovered exceptional fibres. Dividing by the visit count gives the exact gauge measure even if there are returns.

Run `python -B manuscripts/edge-law/check_sparse.py` with assertions enabled. Rational enclosures check the two children and all adjacent subtree gaps through depth ten. The product packing size follows by taking a Cartesian square. This does not test stationarity or prove the asymptotic rate.

[EdgeSparse.lean](../lean/EdgeSparse.lean) · [14 statements](edge-sparse-statements.txt) · [Axiom report](edge-sparse-axioms.txt)

The theorem `local_packing` takes a set in a finite real coordinate space. For each $L>0$ suppose there is a starting scale below which every positive coordinate difference $h$ of a pair admits a rational cut, in some coordinate, of denominator $b$ with $hLb^2\le1$. Then for every $\eta>0$ and all sufficiently small $D$, the number of points at pairwise maximum-norm distances greater than $r$ in any subset of diameter at most $D$ is bounded by $2^m(D/r)^\eta$ for $0<r\le D$. Here $m$ is the number of coordinates. A witness for the largest difference works for every smaller difference. The code proves the determinant inequality, constructs the finite covers by induction, proves the scale estimate and checks the inequality for reusing a coordinate. It assumes the crossing hypothesis. The analytic reduction for the peaks, the visit formula and sharp asymptotic covering rate are paper proofs.

```sh
lake build EdgeSparse
lake env lean --trust=0 CheckEdgeSparse.lean
lake env lean --trust=0 PrintEdgeSparse.lean
```

### A Poisson law for peak motion

[Section 8.7, pp. 41–45](../manuscripts/edge-law/edge-law.pdf#page=41) · [Proofs](../manuscripts/edge-law/response.tex) · [Exact finite checks](../manuscripts/edge-law/check_response.py) · [Transcript](edge-response-check.txt)

The randomness here comes from sampling a parameter, or from observing a typical fixed parameter at different scales. The limiting density is deterministic. Take a regular interval as in Theorem 8.12, use the coordinate $u=\Theta(c)$ of Section 8.7, and denote the least left peak by $Z(u)$. Each peak jump of size $h$ at $v$ gives a point with coordinates $\log\log(1/h)-t$ and $(v-u)/(h\log(1/h))$. As $t$ grows, counts in disjoint bounded rectangles approach independent Poisson counts with means equal to the areas. The empirical law over integer $t$ has the same limit at almost every fixed observation point.

Theorem 8.18 asks a separate question. Put $L=\log(1/\delta)$, sample $u$ uniformly from $[0,M-\delta]$ and set $Y_\delta=L|Z(u+\delta)-Z(u)|/\delta$. This tends to one in probability and for fixed $z>1$ its upper tail is asymptotic to $1/((z-1)L)$. At almost every fixed $u$, all values from one through positive infinity occur as subsequential limits on each side. Neither conclusion decides the behaviour at the single parameter $c_*$.

For reproduction run `python -B manuscripts/edge-law/check_response.py`. It uses rational enclosures to choose the cutoff from the prefix, checks the clipped zero mark and two parity weights, and sums 3,504 leaves of a tilted digit tree. It also checks the clipped length bound by direct counting for 37,171 interval configurations satisfying the successive-pair hypothesis. These calculations do not establish a limit law.

For independent review compare [Ghosh, Kirsebom and Roy](https://arxiv.org/abs/1904.07582) on ordinary continued fractions. Here the cutoff depends on the preceding digits. Verify the two parity averages separately and check that the conditional product argument allows a change of path density. In (8.42) the mass deficit is the gauge of the largest gap. Condition (8.43) excludes both a convergent assigned to a different, larger gap and a nearer parameter hidden behind a larger jump. The displacement tail uses (8.27) and the loss from overlapping observation intervals. It does not follow by taking a shrinking window in the Poisson limit.

[EdgeResponse.lean](../lean/EdgeResponse.lean) · [14 statements](edge-response-statements.txt) · [Axiom report](edge-response-axioms.txt)

**Using the conditional Laplace bound elsewhere.** Work on a finite probability space and reveal observations in order. For a nonnegative test function use the factor $B_i=\exp(-f_i)$, and let $p_i$ be its positive conditional mean given the current prefix, before observation $i$. A label for the prefix must determine the previous product of ratios. Write $U=\prod_i(B_i/p_i)$ and $s_i=1-p_i$. The Lean theorems `unit_mean` and `laplace` give $\mathbb E U=1$ and for $a\ge0$,

$
\left|\mathbb E\prod_i B_i-e^{-a}\right|
\le \mathbb E\left[U\left(\sum_i s_i^2+
\left|\sum_i s_i-a\right|\right)\right].
$

The theorem `laplace_limit` permits the underlying finite spaces and labels to vary between rows. It assumes convergence of this weighted error to zero. A sufficient check is a uniform bound on $U$ and unweighted convergence of the error in mean. In Section 8.7 the probability of each relevant mark is $O(1/n)$ in a block spanning a bounded ratio of indices. This bounds $U$ uniformly and the parity averages identify $a$. For labelled hypergraph isolates one can reveal the indicators in vertex order, taking $s_i$ equal to the conditional isolation probability times $1-e^{-f_i}$. Verifying the conditional error for a specific hypergraph is an additional requirement. Marginal rarity alone does not establish it.

The module also checks the separation implication for hidden jumps, a clipped length inequality and the displacement sandwich. The digit estimates, transfer to actual peak coordinates, point process convergence, empirical law and asymptotic tail still require mathematical review.

```sh
lake build EdgeResponse
lake env lean --trust=0 CheckEdgeResponse.lean
lake env lean --trust=0 PrintEdgeResponse.lean
```

### How much does fixing the sample size change?

[Theorem 9.1, p. 45](../manuscripts/edge-law/edge-law.pdf#page=45) · [Proofs](../manuscripts/edge-law/ensemble.tex) · [Finite checks](../manuscripts/edge-law/check_ensemble.py) · [Transcript](edge-ensemble-check.txt)

In the bounded extinction window let $L=\log n$ and $M=e^{-v}K(c_*)$. For the process of isolated sites, the total variation distance between independent retention at $c/n$ and sampling exactly $\lfloor cn\rfloor$ sites is asymptotic to

$$
\frac{L^2}{c_*n}\,\mathbb E |(Z-M)^2-M|,\qquad Z\sim\mathrm{Poisson}(M).
$$

The count by itself has the same leading distance. This statistic concerns the isolates, with neither process observing the sample size. Independent spreading in disjoint cells is reversible by identifying the cells, so this comparison between the two experiments is unchanged on the original lattice. Comparing either law with a continuous limit on a different spatial scale still requires spreading.

For the distance conditional on exactly $j\ge1$ isolates, keep j fixed. Put $M_n$ equal to the actual Bernoulli mean. The three cases below illustrate (9.8)–(9.10).

| Parameter choice | Order of the conditional distance |
|---|---|
| Fixed v and $M\ne j$ | $L/n$ |
| Fixed v and $M=j$ | $L/(nW)$ |
| Parameter adjusted to $M_n=j$ | $1/n$ |

1. The [earlier long draft, Lemma 10.3](../manuscripts/boundary/boundary.pdf#page=33) controls the error for one or two specified anchors. Lemma 9.2 here bounds arbitrary fixed differences of the full law. A coordinate must change the isolate set somewhere in the cube of additions for the signed measure to survive. This is a necessary condition only. Sum repeated base witnesses jointly and drop joining lines before the block comparison.
2. In (9.5) the factorial cutoff makes the error smaller than every inverse power of L. Use comparison at several sample sizes separated by a step of order $n/L^{b+6}$. The third-difference bound controls the interpolation error. A direct second difference of the error in (9.5) would be too large.
3. In (9.1) the first derivative comes from rounding and the second from binomial variance. The Poisson reference uses the finite Bernoulli intensities. Differentiation holds n and the spreading cells fixed. Compare the general analytic background in [Jacquet and Szpankowski](https://doi.org/10.1016/S0304-3975(97)00167-9). The argument in this paper uses real differences and a binomial mixture.
4. In (9.8) centering is within the count stratum. At a bounded value of the residual coefficient, a nonzero quadratic in one exponential depth guarantees positive distance at scale $1/n$. For the second row of the table the sign of the mean correction is essential. The derivative estimate in (9.10) and a bound for Euler's constant give it analytically.

Run `python -B manuscripts/edge-law/check_ensemble.py`. The script enumerates additions of orders one to four on the 3 by 3 grid, verifies the signed configuration differences and checks binomial averaging. A separate calculation on three Poisson cells expands the atom probabilities up to degree two, then conditions on each of five counts. It checks the score using exact fractions, including nonzero rounding. These are finite consistency checks.

[EdgeEnsemble.lean](../lean/EdgeEnsemble.lean) · [14 statements](edge-ensemble-statements.txt) · [Axiom report](edge-ensemble-axioms.txt)

For a real-valued test of the process, `cube_cancel` proves cancellation when an addition has no effect at any corner. With step k, `double_sum` expresses the coarse second difference as a sum of k² fine differences. If both sequences have third differences bounded by b in the interval and differ by at most e at the three coarse mesh points, `recover_second` bounds the fine second difference of their discrepancy, multiplied by k², by 4e + 4k³b. Other lemmas verify finite averaging, normalization and score algebra, and the final scalar implications of the sign argument. The geometry of the witnesses, the probability bounds, Poisson differentiation and the limits are paper proofs.

~~~sh
lake build EdgeEnsemble
lake env lean --trust=0 CheckEdgeEnsemble.lean
lake env lean --trust=0 PrintEdgeEnsemble.lean
~~~
