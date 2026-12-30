# Random grids and hypergraph restrictions

Research drafts for independent review. The collection studies random samples of lattice points and finite hypergraphs. The deterministic no-three-in-line problem on the full square grid remains open in this work.

**Can many Boolean outputs detect a fixed sample size?** [Theorems 1.1–1.3](manuscripts/report-laws/laws.pdf) compare joint laws by the second Fourier moments of the individual bits. For bounded-rank hypergraphs the expected fraction of sampled vertices that are isolated suffices. A [random restriction bound](manuscripts/report-laws/laws.pdf#page=8) gives the optimal order $\min\{1,k\log^{2d-2}(eS/k)/N\}$ for $k$ adaptive observations in a fixed depth-$d$ network with $S$ gates, for $d\ge2$ and $1\le k\le S$. Fixed outputs suffice for the lower bound. [Assumptions, sharpness and review notes](reports/report-laws.md).

**When does the total count lose all testing power?** [Theorem 1.3](manuscripts/safe-moves/moves.pdf#page=2) identifies a unique critical grid parameter $0.74699<t_*<0.74700$ where the isolate count cannot distinguish fixed and independent sampling asymptotically, while a split into two regions can. [Sections 8–10](manuscripts/safe-moves/moves.pdf#page=10) give a quantitative Gaussian approximation and the testing limit for each fixed spatial partition. [Integer certificate](reports/safe-moves-zero.txt) · [Review guide](reports/safe-moves.md).

**When do isolate laws transfer in both directions?** [Theorems 1.1 and 1.2](manuscripts/safe-moves/moves.pdf) characterize mutual contiguity under scaled codegree bounds. In the critical grid window $m\asymp n/\sqrt{\log n}$ the optimal testing distance stays away from both zero and one. The [review guide](reports/safe-moves.md) lists the assumptions and the two obstructions to stronger comparisons.

**Can the grid reveal the sampling rule?** A [proof supplement](reports/grid-sampling.md) gives a coupling for weighted isolate counts in sparse triple systems. For $m\to\infty$ and $m\le n^2/2$, the distance between the labelled isolate laws on the square grid tends to zero exactly when $m\sqrt{\log n}/n\to\infty$. At fixed positive values of this parameter, a count near the center or near a corner suffices for a nonvanishing advantage. [Finite checks](manuscripts/report-laws/check_grid_sampling.py).

**What changes when vertices are shared?** [Four theorems on page 2](manuscripts/shared-hubs/hubs.pdf#page=2) give a detection criterion and classify a family of linear triple systems with private third vertices. [Two connected constructions](manuscripts/shared-hubs/hubs.pdf#page=8) agree on small sets of reports but give different optimal testing distances. [Assumptions and checks](reports/shared-hubs.md).

**Boundary concentration of large legal sets.** [Theorems 1.1 and 1.2](manuscripts/facet/facet.pdf) quantify how much is lost by capping cell occupancies in a random grid. [Theorem 3.1](manuscripts/facet/facet.pdf#page=4) rules out an $L^3$ density on every side band for a minimizer of the cubic projection energy. [Scope, dependence on the location theorem and checks](reports/facet.md).

**Which dependence patterns can triple systems realize?** The [classification on page 2](manuscripts/isolate-experiments/limits.pdf#page=2) separates linear systems, maximum pair degree two and unrestricted systems under explicit block assumptions. [A conditional likelihood theorem](manuscripts/isolate-experiments/limits.pdf#page=7) identifies the extra information from fixing the sample size. [Scope and finite checks](reports/isolate-experiments.md).

**How much does fixing the sample size change the isolate pattern?** [Theorem 7.1](manuscripts/boundary-pairs/pairs.pdf#page=16) gives a bound of order $H\log^2(m)/m$ for arbitrary bounded-rank hypergraphs under [moment conditions at one smaller size](reports/boundary-pairs.md#comparing-sampling-rules-on-any-bounded-rank-host). [Proposition 7.2](manuscripts/boundary-pairs/pairs.pdf#page=19) shows sharpness on graphs from bounded to polynomially growing means.

**Detecting dependence among isolated lattice points.** This [23-page focused version](manuscripts/boundary-pairs/pairs.pdf) gives the first nonzero term in the best independent approximation. At $m=n$, even the list of every pair sharing a row or column retains less than 43% of the leading distance against the specified product reference. Yet the axial count retains all first-order relative entropy. [Theorems 1.3 and 1.4](manuscripts/boundary-pairs/pairs.pdf#page=2) give the mutual information across cuts and the testing law for repeated samples. See the [scope, overlap and checks](reports/boundary-pairs.md).

**Reconstruction from degrees.** For uniform hypergraphs with bounded pair degrees, [Theorems 1.1 and 1.2](manuscripts/degree-marks/marks.pdf#page=2) give the cost of simulating the labelled isolates from their count and classify the limiting degree marks. Connected linear triple systems can have the same limiting mark variance and different costs. A [degree histogram calculator](reports/degree-marks.md) evaluates the leading terms under (1.1). [Section 7](manuscripts/degree-marks/marks.pdf#page=11) treats unbounded pair degrees on line systems using exact isolation probabilities. The grid corollary covers sampling $n$ sites of the $n$ by $n$ grid.

**Certified bounds for the square.** [Theorem 5.1](manuscripts/capacity/capacity.pdf#page=9) places the leading constant between 1.95477 and 1.95508 and the limiting mean squared radius between 0.8449 and 0.8691 on the centred square. [Five integer certificates](reports/capacity.md#checking-the-square-constants) bound the variational quantities independently of the random sampling results. Corollary 5.2 uses the companion displacement theorem.

**Weighted shapes in random grids.** [Theorem 3.1](manuscripts/capacity/capacity.pdf#page=6) extends uniqueness of the limiting shape to every strictly positive continuous weight under the [attainable-set theorem](manuscripts/grid/grid.pdf#page=45). The [general enlargement argument](reports/capacity.md) gives a sharp mass bound for homogeneous energies with increasing increments. An [exact price solver](manuscripts/capacity/capacity.py) uses minimum cuts for finite weighted hypergraphs.

**Hypertree corrections at every fixed order.** [Theorem 1.5](manuscripts/isolate-expansion/expansion.pdf#page=4) gives total absolute error $o(m^{-j})$ for each fixed $j$ under the bounded pair-degree and sampling assumptions. After $qj$ factorial cumulants in rank $q+1$, the correction uses only $j$-edge hypertrees with one weight per vertex. The [rooted recursion](reports/isolate-expansion.md#hypertree-corrections) computes their mass to the required precision from the edge lists and site intensities.

**Arbitrary vertex degrees.** For uniform hypergraphs with bounded pair degrees, [Theorem 1.4](manuscripts/isolate-expansion/expansion.pdf#page=3) gives a labelled approximation with error $O((\log N)^C/N)$ in the [bounded-mean regime](reports/isolate-expansion.md#arbitrary-vertex-degrees). Beyond the factorial cumulants through order one less than the edge size, the only term needed at this precision is a negative correction from whole edges. [Corollary 12.1](manuscripts/isolate-expansion/expansion.pdf#page=27) characterizes the largest omission error by the density of edges among low-degree vertices.

**Prescribing the last isolates.** For triples supported on long lines, [Theorem 7.1](manuscripts/isolate-expansion/expansion.pdf#page=12) gives a signed correction under a transverse intersection bound. On the square grid [Theorem 8.1](manuscripts/isolate-expansion/expansion.pdf#page=17) estimates individual patterns through size $n^{1/2-\epsilon}$. The [pair likelihood](reports/isolate-expansion.md#long-lines-and-prescribed-sites) is smallest on lines of asymptotic length $\sqrt{6}\,n/\pi$.

**Beyond the Poisson limit.** For uniform hypergraphs with bounded pair degrees, [Theorem 1.1](manuscripts/isolate-expansion/expansion.pdf#page=2) combines small groups of common links with a signed pair correction at precision $o(1/m)$. Under the [degree and window assumptions](reports/isolate-expansion.md), the count error at fixed size can be a logarithmic factor smaller than the error of the entire labelled law. [Corollary 1.3](manuscripts/isolate-expansion/expansion.pdf#page=3) gives a spectral test including the contribution of shared links.

**One void probability determines the marked process.** Under the [positive-rate condition](reports/spectrum.md#a-single-void-probability), convergence to the Poisson void probability at one time forces a Poisson process on every bounded window. [Theorems 6.1–6.2](manuscripts/spectrum/spectrum.pdf#page=10) explain how positive association prevents a random composition of rates at fixed total mass.

**Which extinction profiles occur?** The [classification and prediction paper](manuscripts/spectrum/spectrum.pdf) identifies all local isolate mean profiles in arbitrary bounded-rank hosts and realises them in connected uniform hypergraphs. A [single bounded observation](reports/spectrum.md) tests whether independent lifetimes predict the entire forward path on a bounded window.

**The intermediate grid curve.** [An allocation formula](reports/grid-curve.md) uses different costs for sites on active and vacant coordinate lines. [Theorem 1.1](manuscripts/grid-curve/grid-curve.pdf#page=2) derives the limiting error for both experiments. [Section 7](manuscripts/grid-curve/grid-curve.pdf#page=13) gives a dual formula and an explicit segment. This is a research draft for independent review.

**Shared randomness on the square grid.** [Prediction after seeing the covered points](reports/grid-labels.md) has a threshold of one half in units of the expected isolate count times the logarithm of the side length. [Theorem 1.1](manuscripts/grid-labels/grid-labels.pdf) covers both sampling models. The graph upper bound is sharp for growing disjoint cliques. The subsequent curve draft addresses the intermediate interval.

**Repeated hypergraphs.** [The full error curve](reports/motif-rates.md) for simulating sparse independent sets is determined by translated Poisson laws in both sampling schemes. [Theorems 1.1–1.3](manuscripts/motif-rates/motif-rates.pdf#page=2) give a moment criterion for equality with uniform hypergraph entropy, an explicit four-cycle gap and an unbounded gap on balanced complete bipartite graphs.

**Predicting random independent sets.** [A witness bound](reports/prediction.md) controls what a shared label can buy in approximating a product law conditioned to avoid a hypergraph. It applies at unbounded rank, also at fixed size. The [matching curve](manuscripts/prediction/prediction.pdf#page=2) gives the optimal error at every limiting logarithmic label rate. [The grid application](manuscripts/prediction/prediction.pdf#page=7) allows the predictor to see every sampled point belonging to a sampled triple.

**Finite differences on uniform slices.** [A general bound for hypergraphs](manuscripts/slices/slices.pdf) controls differences of the entire labelled isolation law by one earlier count moment. It yields a binomial inversion formula to each fixed order. In a connected 3-uniform example, the count loses part of the leading distance between sampling schemes. The [Lean proofs](reports/slices.md#lean-verification) cover the first two finite theorems and the [grid specialization](lean/SliceGrid.lean). See the [formal statements](reports/slice-law-statements.txt) and [application guide](reports/slices.md).

**Growing orders and site weights.** [Theorems 9.1 and 10.1](reports/slices.md#growing-orders-and-a-complex-window) give factorial bounds for differences and exponentially accurate inversion from the binomial mixture. In the square grid an [exponential moment](manuscripts/slices/slices.pdf#page=16) yields inversion error $\exp(-\Omega(n/\log^2 n))$. [Theorem 11.3](manuscripts/slices/slices.pdf#page=18) gives a zero-free polydisk for the isolate generating function with separate complex weights at all sites.

**Rare isolate counts.** [Theorem 12.1](reports/slices.md#relative-probabilities-at-growing-counts) compares exact probabilities at counts up to order $\sqrt n/\log n$ in the bounded extinction window. When $b\log n/\sqrt n\to t$, the probability of exactly $b$ isolates at fixed sample size divided by that at the same independent mean tends to $\exp(-2t^2/c_*)$. [Corollary 12.4](manuscripts/slices/slices.pdf#page=24) gives the joint law of the sample size and the locations after observing that count.

**Largest changes in the isolation law.** [Theorem 6.2](manuscripts/slices/slices.pdf#page=8) uses a local Poisson limit and one earlier moment to locate the largest differences over the entire remaining range of sample sizes. [Corollary 7.1](manuscripts/slices/slices.pdf#page=10) gives the sharp grid constants for every fixed order. [Theorem 8.1](manuscripts/slices/slices.pdf#page=11) singles out the first admissible sample size as the unique maximizer for all sufficiently large grids, including when the limiting slope is zero. Lean covers the [uniform upper bound](reports/slices.md#uniform-grid-estimate-in-lean), [chord comparison and thinning inequality](reports/slices.md#exact-maximum-and-lean-coverage). The exact location argument as a whole remains a paper proof. See the [assumptions and limits](reports/slices.md#sharp-differences-above-a-fixed-lower-endpoint).

**Vertex demands.** [Theorem 2.2](manuscripts/demands/demands.pdf#page=3) transfers ordinary colouring bounds to independent integer demands, with no growth restriction on the demand ceiling. For linear blocks it gives matching integral and fractional bounds with a weighted density. On the random square grid the mean and upper endpoint of i.i.d. marks govern two different terms. See the [proof guide and exact flow certificates](reports/demands.md).

**Critical random grid.** [Section 14 of the main draft](manuscripts/grid/grid.pdf#page=66) gives a single quadratic minimization for fractional moments and the best testing risk at every cost ratio. Under uniform planting it separates the recovery transition from the ordinary maximum and locates the small overlap at the spatial second moment times k²/P. The [proof guide and calculator](reports/grid-critical.md) give the assumptions. [Section 15](reports/grid-decision.md) shows that a typical observation selects one of the overlap ranges. All limiting weights can occur inside the stated centre. [Section 16](reports/grid-window.md) uses a symmetric deletion identity for any prior to give Gaussian quantile lower bounds on both recovery widths, including a square-root lower bound at fixed sample size.

**Common mixing law.** [Section 17](reports/grid-mixture.md) represents the two mean recovery curves by Gaussian mixtures with the same law of shifts. Attaining one width lower bound for a single pair of levels forces Gaussian profiles in both experiments. Whether this happens for the grid remains open. [Section 18](reports/grid-plantcentre.md) identifies the shift as a function of the hidden set alone and reduces equality to a two-observation test at half height.

**A test on single observations.** [Section 20](reports/grid-dirichlet.md) gives an equivalent Dirichlet inequality with a quantitative bound on the variance of conditional success. A [rational solver](manuscripts/grid/check_dirichlet.py) supplies upper and lower certificates for arbitrary finite reversible chains. [Lean proofs](reports/grid-dirichlet.md#lean-verification) cover finite duality, attainment of the maximum and the iteration error bound. The grid limit remains open.

**Sharp constants.** [Section 21](reports/grid-obstacle.md) solves the one-dimensional Gaussian obstacle problem. Two families of vertex-transitive hypergraphs attain the opposite extremal orders for the limiting defect, including both leading constants. [Lean](reports/grid-obstacle.md#lean-verification) checks the positive-threshold free boundary and the finite-interval energy comparison.

**Spatial correction.** [Section 19](reports/grid-collision.md) gives a polynomial bound on the second moment of the regularized spatial density, an expansion for the displacement of the random maximum and an exact limiting strip average on a flat side.

**Prescribed recovery profiles.** A [standalone hypergraph draft](manuscripts/recovery-profiles/profiles.pdf) realizes any limiting survival function at fixed size on a transitive vertex set, even with near-uniform inclusion probabilities for all small sets. [Construction and checks](reports/recovery-profiles.md) explain the consequences for two observations of the same plant.

**Random transversals.** At mean count one, the [transversal draft](manuscripts/transversals/transversals.pdf) gives a regime with an exponentially small probability of any solution and a Sibuya limit conditional on success. A single sparse row gives a Poisson estimate after conditioning. See the [projection test, window calculator and checks](reports/transversals.md).

**Moments above one.** [Section 22](reports/grid-strata.md) bounds the full random grid count at the critical ratio through order 1 + c/d. It uses a separate pair bound at each level of the exceptional family. [Section 23](reports/grid-priced.md) extends this to 1 + c/T with T = √d + log ‖g_D‖∞ = o(d). It also bounds the cost of changing the planted prior. [Section 24](reports/grid-change.md) now reaches 1 + c/(log d)^η for every fixed η > 0 by changing one group of prime factors at a time. The constants may depend on η. [Section 25](reports/grid-reveal.md) improves this to 1 + c/log(e + log log d) via a prediction inequality for independently revealed coordinates with an arbitrary joint data law. [Section 26](reports/grid-bands.md) shows that accurate prediction at small divergence forces the label information to spread across many degrees. It also gives the sharp logarithmic loss for the integral estimate.

**Weighted hypergraph counts.** One [fractional packing](manuscripts/witness-moments/witness-moments.pdf) estimates all fixed positive moments and the log likelihood of a planted edge. The [calculator and proof guide](reports/witness-moments.md) include certificates for approximate solutions. With separate optimization at each order, posterior intersection entropy controls the error. Theorem 7.1 gives a criterion for using a single packing across orders and testing costs. Section 8 gives [computable pair bounds](manuscripts/witness-moments/loads.py) and reaches order two for spectrally mixing linear block systems. Section 9 transfers a bound at order r > 1 to the common packing at order 2 − 1/r and covers the full grid through 1 + c/d at criticality. [Section 10](reports/witness-moments.md#the-sharp-range-and-the-role-of-sampling) proves this transfer endpoint sharp for an optimised input. A raw moment under independent retention transfers at the same order. Two laws can agree on every subset of every edge and still have exponentially different moments. [Section 11](reports/witness-moments.md#comparing-any-two-optimizing-orders) gives the exact comparison ranges for two optimizing orders. The calculator now certifies intervals at positive rational orders from a single log optimization, even with early stopping.

**Spatial rates.** The [new research draft](manuscripts/spatial-rates/spatial-rates.pdf) studies how often a prescribed spatial distribution occurs under nonuniform independent sampling. Its proposed hitting cost is the largest excess of the cubic projection energy over the sampling budget on a submeasure. See the [proof map and finite checks](reports/spatial-rates.md) for the relation to the earlier scalar results. The [Lean supplement](lean/SpatialRates.lean) proves the sharp one-sided line inequality and other finite steps. The spatial limit theorems are still under review.

**Verified result.** The [uniform Bernoulli isolation mean](reports/grid-mean.md) now has a Lean proof from the finite sample space, including the leading constant and a bound on the mass outside the boundary layer. See the [printed statements](reports/grid-mean-statement.txt) for the critical mean and extinction results as well.

**Growing isolate counts.** [Theorem 6.4](manuscripts/edge-law/edge-count.pdf#page=23) shows how the nearest integer counts affect testing and reconstruction as the board and the mean grow together. [Above the squared logarithm scale](reports/edge-count.md#when-the-number-of-isolates-grows) the gain in success probability at equal priors is asymptotic to the unrestricted deficiency in the subpower regime.

**Reconstructing isolate locations.** Given the count, how closely can a single simulator match the location laws under two different sampling rules? [Theorem 6.1](manuscripts/edge-law/edge-count.pdf#page=20) computes the Le Cam deficiency. [Preserving the input count](reports/edge-count.md#reconstructing-the-locations) increases the leading constant from a maximum to a sum at every fixed window coordinate.

**Shifted gcd correlations.** For two compactly supported, nonzero, nonnegative Lipschitz functions the [mean absolute error over shifts](manuscripts/edge-law/edge-count.pdf#page=26) in the normalized gcd correlation has order $\log\log n/\log n$. The endpoint contribution is detected by many prime factors in a determinant. See [proof and checks](reports/edge-law.md#sharp-mean-error-for-shifted-gcd-weights).

**What does the count miss?** The [36-page probability version](manuscripts/edge-law/edge-count.pdf) of the boundary paper identifies a [gain from observing locations](reports/edge-law.md#what-does-the-count-miss) concentrated at explicit window coordinates. Section 6 gives the limiting atomic measure and explains why tuning the actual mean matters. [Sections 7 and 8](reports/edge-law.md#visibility-of-two-isolates) give a shifted gcd estimate and the leading dependence of the ordered list given any fixed count of at least two. Even the labelled array of all segment counts loses a strictly positive part of this dependence in total variation.

**Independent versus fixed-size sampling.** In the bounded extinction window the isolation count captures the leading total variation distance between the entire isolate processes. It has order $(\log n)^2/n$. [Section 9](reports/edge-law.md#how-much-does-fixing-the-sample-size-change) gives its constant and shows how the remaining location signal changes when a fixed count is observed. Tuning the actual mean to that count leaves distance of order $1/n$.

**The shape of the boundary law.** The [focused draft](manuscripts/edge-law/edge-law.pdf) computes the jumps of the logarithmic slope at reduced fractions, gives an [exact second-order limit superior](reports/edge-law.md#local-test-for-the-peaks) and a π²/12 threshold for local maxima and expands the spatial intensity to arbitrary fixed order. Given exactly one isolate, [Theorem 1.5](manuscripts/edge-law/edge-law.tex) gives the optimal order and leading variational constant for any fixed number of product components. Taking the board limit first, the coefficients grow on the scale $k\,k!/4^k$. [Theorem 1.6](manuscripts/edge-law/edge-law.pdf#page=3) determines the exponential rate when k tends to infinity with k/W tending to zero. [Section 7](reports/edge-law.md#relative-error-with-a-growing-number-of-components) recovers the leading coefficient with vanishing relative error when k²/W tends to zero. A [finite linear programme](manuscripts/edge-law/mixture_lp.py) evaluates its discrete versions. The [guide](reports/edge-law.md) records the overlap with the longer paper and which parts of the jump calculation and peak inequality are checked in [Lean](lean/EdgeJump.lean). [Theorems 8.5 and 8.6](reports/edge-law.md#what-happens-at-equality) compute the next term at equality and construct both strict peaks and stationary points that are not extrema in every open range of positive sampling parameters. [Theorem 8.8](reports/edge-law.md#dimension-on-the-sampling-parameter-axis) gives Hausdorff dimension one for each parameter set and for every prescribed finite value of the normalized quadratic limit superior. A [separate calculation](reports/edge-fourier.md) transfers the local argument to an arithmetic cosine series.

**Dependence and concentration.** A [finite comparison for arbitrary hypergraphs](reports/hypergraph-comparison.md) leads to [joint isolation bounds and a uniform variance theorem](reports/regional-variance.md) for any deterministic region of the square grid.

**Critical Poisson law.** The [Lean proof](reports/poisson.md) gives total variation convergence for the Bernoulli isolate count throughout the critical window. It also gives a uniform approximation by a Poisson law with the actual regional mean whenever that mean stays bounded.

**Fixed sample size.** A [deletion argument for general hypergraphs](reports/fixed-critical.md) transfers count distributions to uniform samples. For the square grid this gives the critical mean, zero-count probability and Poisson convergence in total variation at the exact sample size $\lfloor d_n n\rfloor$. It also applies to moving regions with a convergent Bernoulli mean in that window.

**Last occurrence.** The [uniform-order proof](reports/last-isolate.md) derives the limiting distribution of the last sample size with an isolate. From any fixed position in the critical window onward, the isolate sets are nested decreasingly with probability tending to one.

**Full isolate pattern.** In the critical window the [spatial comparison](reports/spatial.md) approximates the law of the entire isolate set in both sampling schemes by the same independent site indicators. Lean verifies joint Poisson limits for disjoint boundary boxes and the exponential depth law given one isolate.

**Point process.** The [Janossy recursion](reports/process.md) proves convergence against every bounded continuous functional of the random counting measure in both models. Given any fixed number of isolates, their limiting locations have the same independent sampling law throughout the critical window. The Laplace functional is also verified.

**Bernoulli isolation and the optimum.** The [core comparison](reports/stein.md) decouples counts in disjoint regions from the entire nonisolated sample, even for unbounded means. It also gives a uniform local approximation for the optimum.

**Given the exact optimum.** A [second argument](reports/scores.md) proves convergence in mean conditional total variation under Bernoulli sampling. It allows arbitrary disjoint regions with no comparability assumption, including growing lists under the stated rate condition. The [Lean theorem](lean/ConditionalOptimum.lean) combines a [general insertion criterion](lean/RankLoss.lean) with a fixed cutoff on line lengths. The fixed-size version in the boundary draft is outside this verification.

**Conditioning on one value of the optimum.** [Theorem 16.1](manuscripts/boundary/boundary.pdf#page=70) gives the sharp Poisson criterion and the transition curve for the entire isolation pattern conditional on any value of the optimum having at least a fixed fraction of the largest point probability. For fixed $c$ the Poisson approximation holds at every mode exactly when $c\ge\pi/\sqrt{12}$. The [proof guide](reports/modal-rank.md) separates the two general comparison lemmas from the lattice estimates.

**Fixed-size conditioning.** [Theorem 1.5 and Section 9](manuscripts/boundary/boundary.pdf) allow a fixed number of arbitrary disjoint regions in both sampling models. The finite bound in Theorem 9.2 also yields a [block-system application](manuscripts/boundary/joint.tex). A separate [discrete proof](reports/uniform-optimum.md) now gives [Lean-verified convergence](lean/UniformOptimum.lean) conditional on the original optimum, uniformly over densities and regions at the exact sample size. Lean also gives an unspecified diverging list length. The [residual label and Lipschitz corrections](reports/grid-residual.md) now have Lean proofs. The [explicit logarithmic rate](reports/fixed-optimum.md) remains on paper.

**Single conflicts.** The [two-score comparison](reports/triple-optimum.md) bounds a conditional product-Poisson error for general finite hypergraphs. For triples, permitting one new edge makes the smaller free score available in the witness second moment. The [supplement](manuscripts/single-conflict/single-conflict.pdf) applies the resulting criterion to dense triple systems with bounded pair degrees, including three-term arithmetic progressions in an interval and systems with identical links.

**Mixed edges and residues.** A [finite Lean comparison](reports/load-optimum.md) charges each single conflict to the old vertices in its edge. It also bounds the joint error for counts and the optimum modulo an integer. The [supplement](manuscripts/mixed-edges/mixed-edges.pdf) derives a conditional boundary law for random $B_h$ sets, including Sidon sets, under fixed-size sampling.

**Growing lists of regions.** The [new comparison](reports/critical-lists.md) bounds the rank error independently of the number of regions when the expected total count is bounded. Lean proves [uniform convergence from moment assumptions](lean/CriticalLists.lean). Under the host assumptions of Theorem 1.1 the [revised paper](manuscripts/mixed-edges/mixed-edges.pdf) allows $s=o(T/\log^2 N)$ disjoint regions in that regime, with $T$ the expected sample size. The conversion from host structure to moment bounds is on paper.

**Optimum on the nonisolated core.** The [grid proof](lean/GridResidual.lean) gives the conditional Poisson law after removing all isolated points from the optimization problem. The [general comparison](reports/grid-residual.md) also allows nonlinear corrections depending on the counts. Observing both the original and the core optimum can reveal the total count.

**Predicting future isolation.** Given a uniform square-grid prefix of length $m$ with $m/n$ in a compact positive interval, [Theorem 14.1](manuscripts/clocks/losses.tex) gives a criterion for predicting all future labelled isolate sets by a product over sites. The mean conditional error can vanish exactly when $\mu^2\log n/n\to0$, where $\mu$ is the initial Bernoulli mean. Every product has error tending to one when the ratio diverges. The [regular linear hypergraph version](manuscripts/clocks/profiles.tex) uses a [computable cut discrepancy](manuscripts/clocks/cut_profile.py). See the [paper](manuscripts/clocks/clocks.pdf) and [guide](reports/clocks.md) for the hypotheses, examples, [independent intervals](manuscripts/clocks/site_intervals.py) and the scope of the [Lean upper](lean/ProductReveal.lean) and [lower](lean/SimultaneousLoss.lean) comparisons.

**Regular linear hypergraphs.** [Theorem 1.1](manuscripts/linear-paths/linear-paths.pdf) gives a necessary and sufficient condition in the logarithmic range, including hosts where the earlier cut discrepancy tends to zero. For Steiner triple systems the threshold parameter is $\mu^2/m$. For fixed uniformity at least four it is $\mu^2\log N/m$. In the Steiner critical window Theorem 6.1 gives the optimal errors in terms of the Pasch count and a separate contribution from births. Corollary 9.1 allows finite horizons. See the [profile calculator](manuscripts/linear-paths/steiner_profile.py). The [guide](reports/linear-paths.md) explains the difference, with an [exact calculator](manuscripts/linear-paths/pair_score.py) and [Lean proofs of finite comparisons](lean/PairScore.lean).

[Theorems 8.9–8.11](reports/edge-law.md#typical-parameters-and-the-set-of-peak-locations) describe how the peaks change with the parameter. Almost every positive parameter gives exactly two reflected global peaks, yet parameters giving more are dense. Over any nondegenerate compact positive parameter interval the left peaks sweep out a set of length zero with positive finite Hausdorff measure for the gauge $s\log(1/s)$. [Theorem 8.12](reports/edge-law.md#counting-changes-of-the-global-peak) confines the left peak to $(0.410,0.422)$ for $1.282\le c\le1.283$. There it decreases by jumps at a countable dense set of parameters. The theorem counts the jumps above each small size asymptotically and computes the exact range measure. [Section 8.6](reports/edge-law.md#exceptional-peaks-and-repeated-visits) proves packing dimension zero for tie parameters on the entire positive axis, computes range measure with repeated visits and gives a sharp covering estimate under a rational separation condition. Whether the extinction parameter itself is a jump is open.

**Fluctuations in peak position.** [Theorems 8.17 and 8.18](reports/edge-law.md#a-poisson-law-for-peak-motion) give a Poisson limit for the nearby jumps on regular intervals. After a change of parameter, the normalised displacement converges to one in probability, with an explicit tail. At almost every fixed observation point its subsequential limits fill $[1,\infty]$ on either side.

## Main drafts

| Working manuscript | Pages | Files |
|---|---:|---|
| [Approximating random independent sets by mixtures of products](manuscripts/prediction/prediction.pdf) | 10 | [Source](manuscripts/prediction/) |
| [Conditioning a random subset on its number of isolated points](manuscripts/conditioning-v2/conditioning-v2.pdf) | 12 | [Source](manuscripts/conditioning-v2/) |
| [Boundary concentration in large sets with no three collinear points](manuscripts/facet/facet.pdf) | 12 | [Source](manuscripts/facet/) |
| [Shared vertices and the detection of dependence among isolates](manuscripts/shared-hubs/hubs.pdf) | 9 | [Source](manuscripts/shared-hubs/) |
| [What pair degrees allow us to detect from isolated vertices](manuscripts/isolate-experiments/limits.pdf) | 12 | [Source](manuscripts/isolate-experiments/) |
| [Detecting dependence among isolated lattice points](manuscripts/boundary-pairs/pairs.pdf) | 23 | [Source](manuscripts/boundary-pairs/) |
| [Boundary isolation and anti-concentration in the random no-three-in-line problem](manuscripts/boundary/boundary.pdf) | 79 | [Source](manuscripts/boundary/) |
| [Boundary layers and the last isolated point in convex lattice domains](manuscripts/convex/convex.pdf) | 27 | [Source](manuscripts/convex/) |
| [Extremal size and limiting shapes in the random no-three-in-line problem](manuscripts/grid/grid.pdf) | 119 | [Source](manuscripts/grid/) |
| [One fractional packing for weighted hypergraph counts](manuscripts/witness-moments/witness-moments.pdf) | 27 | [Source](manuscripts/witness-moments/) |
| [Random transversals and the Sibuya law at the first moment threshold](manuscripts/transversals/transversals.pdf) | 10 | [Source](manuscripts/transversals/) |
| [Spatial rates in the random no-three-in-line problem](manuscripts/spatial-rates/spatial-rates.pdf) | 14 | [Source](manuscripts/spatial-rates/) |
| [Multicolouring random restrictions with vertex demands](manuscripts/demands/demands.pdf) | 8 | [Source](manuscripts/demands/) |
| [Extremal sets in random restrictions of block systems](manuscripts/blocks/blocks.pdf) | 119 | [Source](manuscripts/blocks/) |
| [Colouring random restrictions of triple systems with small codegrees](manuscripts/triples/triples.pdf) | 21 | [Source](manuscripts/triples/) |

## Related notes and focused editions

These files share results and proofs with the main drafts and with one another. The colouring and completion notes extract parts of the block systems manuscript. The detection note overlaps the transfer draft.

| Working manuscript | Pages | Files |
|---|---:|---|
| [How degree variation governs reconstruction of isolates](manuscripts/degree-marks/marks.pdf) | 17 | [Source](manuscripts/degree-marks/) |
| [When can independent lifetimes predict isolation in a linear hypergraph?](manuscripts/linear-paths/linear-paths.pdf) | 19 | [Source](manuscripts/linear-paths/) |
| [Derivative jumps in the boundary law for isolated lattice points](manuscripts/edge-law/edge-law.pdf) | 50 | [Source](manuscripts/edge-law/) |
| [Predicting the disappearance of isolated points in a random grid](manuscripts/clocks/clocks.pdf) | 31 | [Source](manuscripts/clocks/) |
| [Conditional isolation in mixed hypergraphs and random B_h sets](manuscripts/mixed-edges/mixed-edges.pdf) | 11 | [Source](manuscripts/mixed-edges/) |
| [Single conflicts and conditional Poisson laws in random restrictions of triple systems](manuscripts/single-conflict/single-conflict.pdf) | 6 | [Source](manuscripts/single-conflict/) |
| [Detecting planted hyperedges and recovering vertex laws](manuscripts/transfer/transfer.pdf) | 23 | [Source](manuscripts/transfer/) |
| [Detecting planted hyperedges at fixed sample size](manuscripts/detection/detection.pdf) | 18 | [Source](manuscripts/detection/) |
| [Colouring and sunflower packings in random restrictions of block systems](manuscripts/colouring/colouring.pdf) | 21 | [Source](manuscripts/colouring/) |
| [Completing partial hypergraph colourings on random vertex sets](manuscripts/completion-note/completion-note.pdf) | 7 | [Source](manuscripts/completion-note/) |
| [Chromatic transitions in random grids and linear block systems](manuscripts/extremes/extremes.pdf) | 36 | [Source](manuscripts/extremes/) |

Each folder contains the PDF and its LaTeX sources. Run pdfLaTeX in that folder on the file with the same stem as the PDF, repeating to resolve references. The accompanying Python checks concern finite examples. They do not certify asymptotic proofs. For conditioning, the current version is revision 2. Run the following from the repository root.

```sh
cd manuscripts/conditioning-v2
python -B check_revision.py
python -B check_conditioning.py
python -B grid_smoke.py
```

AI assistance included mathematical exploration, proof drafting, writing and code. The collection has not undergone independent peer review. The Lean record below concerns the original counting and overlap manuscript. It does not certify the full set of later manuscripts.

---

## Lean supplement for conditioning, revision 2

[Formal statements and proofs](lean/Conditioning.lean) · [Tests and axiom queries](lean/CheckConditioning.lean) · [Axiom report](reports/conditioning-axioms.txt)

| Location | Lean declarations | Scope |
|---|---|---|
| Section 2.1, equation (4) | `split`, `join`, `fibre_sum`, `level_mass` | Exact correspondence and sum at a prescribed count, with arbitrary weights by sample size. |
| Corollary 8 | `best_iff`, `recover`, `best_size` | Adding all isolates gives a bijection of maximizer families and an exact size shift. |
| Theorem 9 | `path_step` | Assuming nested covered sets, loss of at most one covered site and one additional isolate, the optimum increases by zero or one. |

The probability limits, existence of the coupling and grid concentration estimates remain outside the supplement. Lean 4.19.0 checked 14 theorems and three examples against cached Mathlib. To reproduce with the pinned dependencies, run from the repository root

```sh
cd lean
lake build Conditioning
lake env lean CheckConditioning.lean
```

### Finite probability comparison for Theorem 2

[Five further proofs](lean/ConditioningMass.lean) · [Axiom queries](lean/CheckConditioningMass.lean) · [Audit](reports/conditioning-mass-axioms.txt)

`bernoulli_level` factors the joint mass at a covered set D and isolate count k into the Bernoulli weight of D, the number of compatible k-sets and the kth power of the odds. It also handles impossible levels.

For the comparison step take P to be the joint mass at count i and R the zero-count mass multiplied by the proposed ratio. Write r for the positive total of R. If the pointwise error on good atoms is at most δR and the exceptional atoms carry at most εr in combined mass, `rare_comparison` proves that P has positive total and the normalized laws have L1 distance at most 2(δ + ε), provided δ + ε < 1. This estimate is uniform in r. Applying it still requires the manuscript's concentration, exceptional mass and void probability estimates.

```sh
# From lean/
lake build Conditioning ConditioningMass
lake env lean CheckConditioningMass.lean
```

### Quantitative void normalization

[Statement and application guide](reports/void-window.md) · [Lean proofs](lean/VoidWindow.lean) · [Axiom report](reports/void-window-axioms.txt)

Six results cover finite truncation, both directions of the moving-size comparison, the limit for the rescaled void mass and a transfer to level probabilities and conditional distributions. The input estimates for a specific hypergraph remain assumptions.

```sh
# From lean/
lake build Conditioning ConditioningMass VoidWindow
lake env lean CheckVoidWindow.lean
```

### Persistence from mean availability

[Finite statement and proof guide](reports/persistence.md) · [Lean proofs](lean/Persistence.lean) · [Axiom report](reports/persistence-axioms.txt)

For any finite hypergraph, a count of extensions safe in every order yields a lower bound on the next void probability from an average over starting sets. The scaled version supplies the two persistence inequalities used in the void window once the mean and exceptional mass bounds are known.

```sh
# From lean/
lake build Conditioning ConditioningMass Persistence
lake env lean CheckPersistence.lean
```

### Fixed-size normalization from count comparisons

[Criterion and proof](reports/one-isolate.md) · [Lean proofs](lean/OneIsolate.lean) · [Axiom report](reports/one-isolate-axioms.txt)

The first nonzero count controls the loss of void probability across an entire window. The finite theorem `void_from_levels` derives both persistence inputs from the upper count comparison and a numerical window condition. It requires no separate availability estimate.

```sh
# From lean/
lake build Conditioning ConditioningMass Persistence VoidWindow OneIsolate
lake env lean CheckOneIsolate.lean
```

### Fixed-size conditioning from extension counts

[Criterion and proof guide](reports/fixed-level.md) · [Lean proofs](lean/FixedLevel.lean) · [Axiom report](reports/fixed-level-axioms.txt)

An exact sum identity for arbitrary core statistics converts compatible extension counts into joint masses. Aggregate error estimates on two diagonals and level one suffice for void normalization under the stated tail and window assumptions. At the target level this yields relative probability and conditional core bounds.

```sh
# From lean/
lake build Conditioning ConditioningMass Persistence VoidWindow OneIsolate FixedLevel
lake env lean CheckFixedLevel.lean
```

### Replacing extension counts by local conflicts

[Finite criterion and asymptotic interpretation](reports/conflicts.md) · [Lean proofs](lean/Conflicts.lean) · [Four examples and audit queries](lean/CheckConflicts.lean) · [Axiom report](reports/conflicts-axioms.txt)

The criterion uses availability and counts of distinct residuals by size. It is exact through level two and gives an interval above that level. The application to a particular grid still requires aggregate estimates.

```sh
# From lean/
lake build Conditioning ConditioningMass Persistence VoidWindow OneIsolate FixedLevel Conflicts
lake env lean CheckConflicts.lean
```

### Exceptional cores and ordinary sample tails

[Finite estimates and application guide](reports/exceptional.md) · [Lean proofs](lean/Exceptional.lean) · [Examples and queries](lean/CheckExceptional.lean) · [Axiom report](reports/exceptional-axioms.txt)

The finite argument transfers ordinary sample tails to exceptional cores, sums weighted deviation bands, and supplies the fixed-size extension budget under explicit moment and density bounds.

```sh
# From lean/
lake build Conditioning ConditioningMass Persistence VoidWindow OneIsolate FixedLevel Conflicts Exceptional
lake env lean CheckExceptional.lean
```

### Site loss under conditioning

[Deletion argument and moment bounds](reports/site-loss.md) · [Lean proofs](lean/SiteLoss.lean) · [Examples and queries](lean/CheckSiteLoss.lean) · [Axiom report](reports/site-loss-axioms.txt)

Deletion within a core fibre bounds conditional inclusion probabilities. For distinct residual conflicts this yields the two first-moment bounds used in the exceptional-core estimate, subject to a local smallness condition.

```sh
# From lean/
lake build Conditioning ConditioningMass Persistence VoidWindow OneIsolate FixedLevel Conflicts Exceptional SiteLoss
lake env lean CheckSiteLoss.lean
```

### Partition function and fixed-size density bounds

[Estimates and proof guide](reports/partition.md) · [Lean proofs](lean/Partition.lean) · [Examples and queries](lean/CheckPartition.lean) · [Axiom report](reports/partition-axioms.txt)

Sequential insertion gives a sum of local errors for the log partition function. The density comparison retains explicit binomial masses and the Poisson level factor.

```sh
# From lean/
lake build Conditioning ConditioningMass Persistence VoidWindow OneIsolate FixedLevel Conflicts Exceptional SiteLoss Partition
lake env lean CheckPartition.lean
```

### Central binomial window

[Bounds and proof](reports/binomial-window.md) · [Lean proofs](lean/BinomialWindow.lean) · [Examples and queries](lean/CheckBinomialWindow.lean) · [Axiom report](reports/binomial-window-axioms.txt)

At a positive integer mean the recurrence gives explicit two-sided bounds, uniform ratio convergence and fixed-size density estimates with explicit constants.

```sh
# From lean/
lake build Conditioning ConditioningMass Persistence VoidWindow OneIsolate FixedLevel Conflicts Exceptional SiteLoss Partition BinomialWindow
lake env lean CheckBinomialWindow.lean
```

### Finite conditioning theorem for bounded-rank hypergraphs

[Statement, assumptions and proof guide](reports/good-core.md) · [Lean proofs](lean/GoodCore.lean) · [Tests and queries](lean/CheckGoodCore.lean) · [Axiom report](reports/good-core-axioms.txt)

The final declarations `OrdinaryWindow.base` and `OrdinaryWindow.conditional` combine the good-core estimates, exceptional masses, binomial window and normalization. Ordinary sample tails, count truncation and numerical smallness conditions remain explicit inputs. A grid application requires separate estimates for them.

```sh
# From lean/
lake build Conditioning ConditioningMass Persistence VoidWindow OneIsolate FixedLevel Conflicts Exceptional SiteLoss Partition BinomialWindow GoodCore
lake env lean CheckGoodCore.lean
```

### Deriving count truncation from the first level

[Criterion and proof](reports/truncation.md) · [Lean proofs](lean/Truncation.lean) · [Tests and queries](lean/CheckTruncation.lean) · [Axiom report](reports/truncation-axioms.txt)

The alternative `WindowInputs.conclusions` derives both count truncation bounds from a numerical cutoff and the existing ordinary tail estimates. The conditional limit theorem `uniform_fixed_size` treats a common final size and a varying count. Applying it still requires verifying the finite inputs for every requested accuracy.

```sh
# From lean/
lake build Conditioning ConditioningMass Persistence VoidWindow OneIsolate FixedLevel Conflicts Exceptional SiteLoss Partition BinomialWindow GoodCore Truncation
lake env lean CheckTruncation.lean
```

### Uniform limit under an ordinary exponential tail

[Theorem and parameter choices](reports/exponential-tail.md) · [Lean proofs](lean/ExponentialTail.lean) · [Test and queries](lean/CheckExponentialTail.lean) · [Axiom report](reports/exponential-tail-axioms.txt)

`centered_limit` derives uniform relative Poisson probabilities and convergence of the conditional core law at the integer mean. Its inputs include ordinary Bernoulli deviation tails and scalar growth conditions. The note checks the manuscript's logarithmic scales on paper and distinguishes the remaining grid and sampling questions.

```sh
# From lean/
lake build Conditioning ConditioningMass Persistence VoidWindow OneIsolate FixedLevel Conflicts Exceptional SiteLoss Partition BinomialWindow GoodCore Truncation ExponentialTail
lake env lean CheckExponentialTail.lean
```

### Logarithmic thresholds and the square grid

[Results and remaining hypotheses](reports/log-window.md) · [Scalar and multiplicity proofs](lean/LogWindow.lean) · [Grid specialization](lean/GridConditioning.lean) · [Checks](lean/CheckLogWindow.lean) · [Axiom report](reports/log-window-axioms.txt)

The original logarithmic substitution is formalized. The fixed-size count and core limit allows weaker growth assumptions on the same tail interval. The grid specialization connects collinear triples to the existing determinant model and retains the grid deviation estimate as a hypothesis.

```sh
cd lean
lake build LogWindow GridConditioning
lake env lean CheckLogWindow.lean
```

### Exact Bernoulli isolate mean on the square grid

[Derivation and scope](reports/grid-isolation.md) · [Proofs](lean/GridIsolation.lean) · [Checks](lean/CheckGridIsolation.lean) · [Axiom report](reports/grid-isolation-axioms.txt)

The determinant model gives a partition into punctured lines at each site. This yields an exact product formula for the isolation probability and identifies when an insertion removes another site's eligibility.

```sh
cd lean
lake build GridIsolation
lake env lean CheckGridIsolation.lean
```

### Explicit errors for independent block tests

[Proof and hypotheses](reports/isolation-bounds.md) · [Lean](lean/IsolationBounds.lean) · [Axiom audit](reports/isolation-bounds-axioms.txt)

The lower bound for the Bernoulli grid mean at fixed c and p = c/n loses a factor tending to one. GridMoment proves the third moment estimate needed for the upper bound.

```sh
cd lean
lake build IsolationBounds
lake env lean CheckIsolationBounds.lean
```

### Uniform grid moments and the direction cutoff

[Estimates and proof map](reports/grid-moment.md) · [Lean](lean/GridMoment.lean) · [Axiom audit](reports/grid-moment-axioms.txt)

The direction count from RandomGrid gives uniform second and third moment estimates for the punctured lines in GridIsolation. The high-direction logarithmic error decays inversely with the cutoff.

```sh
cd lean
lake build GridMoment
lake env lean CheckGridMoment.lean
```

### Same-ray degree and isolation at the left edge

[Proof map and remaining estimates](reports/ray-degree.md) · [Lean](lean/RayDegree.lean) · [Axiom audit](reports/ray-degree-axioms.txt)

The same-ray contribution is expressed exactly by a totient sum over coordinatewise residue classes. The finite error is at most twice the board area. On the left edge the opposite-ray contribution comes entirely from the vertical line.

```sh
cd lean
lake build RayDegree
lake env lean CheckRayDegree.lean
```

### Totient estimates and the isolation exponent on the left edge

[Proof map and scope](reports/totient.md) · [Leading coefficient](lean/TotientScale.lean) · [Additive constant and summatory estimate](lean/TotientConstant.lean)

The two analytic totient estimates in the boundary paper are formalized. The conditional isolation probability has logarithmic exponent −6c²/π² along every sequence of left-edge sites for fixed positive c.

```sh
cd lean
lake build TotientScale TotientConstant
lake env lean CheckTotientScale.lean
lake env lean CheckTotientConstant.lean
```

### A uniform spatial profile for same-ray pairs

[Theorem and proof](reports/edge-residues.md) · [Weighted arrays](lean/TotientMesh.lean) · [Grid application](lean/EdgeResidues.lean)

The normalized same-ray count, after subtracting the logarithmic main term, converges uniformly on the whole board to a continuous function of the two scaled coordinates. On the left edge this gives the integral D(y) in the boundary paper. The proof includes a general totient-weighted limit theorem for arrays with moving discontinuities.

```sh
cd lean
lake build TotientMesh EdgeResidues
lake env lean CheckTotientMesh.lean
lake env lean CheckEdgeResidues.lean
```

### Opposite rays and the full degree in the boundary layer

[Theorem and proof](reports/opposite-rays.md) · [Slope sums](lean/SlopeSum.lean) · [Scaling limits](lean/SlopeLimit.lean) · [Grid correspondence](lean/SlopePairs.lean)

Complete periods of coprime heights give an explicit error bound for each sign of the slope. The two contributions combine with the axes and the same-ray profile to determine the centered degree at positive scaled distance from the edge.

```sh
cd lean
lake build SlopeSum SlopeLimit SlopePairs
lake env lean CheckSlopeSum.lean
lake env lean CheckSlopeLimit.lean
lake env lean CheckSlopePairs.lean
```

### Isolation probabilities in the boundary layer

[Local limit and proof](reports/edge-probability.md) · [Probability theorems](lean/EdgeProbability.lean) · [Integral constant](lean/EdgeConstant.lean)

For Bernoulli sampling at $p=c_n/n$, Lean verifies the first assertion of Proposition `prop:profile` in the [boundary draft](manuscripts/boundary/boundary.tex). It also proves that the integral defining $K(c)$ is positive and continuous for $c>0$. The next two sections cover spatial summation.

```sh
cd lean
lake build FixedRays RayCorrection EdgeProbability EdgeConstant
lake env lean CheckFixedRays.lean
lake env lean CheckRayCorrection.lean
lake env lean CheckEdgeProbability.lean
lake env lean CheckEdgeConstant.lean
```

### Expected isolation counts in boundary rectangles and bands

[Proof and remaining estimate](reports/boundary-band.md) · [Four-side allocation](lean/BoundaryBand.lean) · [Uniform limits](lean/BandUniform.lean)

For fixed scaled depth $T$, the union of all four boundary strips contributes a fraction $1-\exp(-6c^2T/\pi^2)$ of the predicted mean in the limit. Lean verifies this uniformly over compact positive parameter ranges, together with the sharp lower bound for the whole grid.

```sh
cd lean
lake build StripMesh StripMass BoundaryBand BandUniform
lake env lean CheckStripMesh.lean
lake env lean CheckStripMass.lean
lake env lean CheckBoundaryBand.lean
lake env lean CheckBandUniform.lean
```

### Uniform Bernoulli mean and extinction

[Proof and scope](reports/grid-mean.md) · [Full-grid theorem](lean/GridMean.lean) · [Critical window](lean/IsolateWindow.lean) · [Printed definitions and theorems](reports/grid-mean-statement.txt)

Under independent retention at $c/n$, the expected number of isolated sites is asymptotic to $K(c)n^{1-6c^2/\pi^2}/(\log n\log\log n)$ uniformly on compact positive parameter intervals. The proof controls corner contributions row by row. It also gives the critical-window expectation and extinction when the mean scale vanishes. The [Poisson argument](reports/poisson.md) uses this mean estimate. The [fixed-size proof](reports/fixed-critical.md) covers the critical window.

```sh
cd lean
lake build SlopeLower DepthDecay TailRows GridMean IsolateWindow
lake env lean CheckSlopeLower.lean
lake env lean CheckDepthDecay.lean
lake env lean CheckTailRows.lean
lake env lean CheckGridMean.lean
lake env lean CheckIsolateWindow.lean
lake env lean --trust=0 PrintGridMean.lean
```

### Joint isolation and regional variance

[Hypergraph theorem](lean/HypergraphComparison.lean) · [Pencil comparison](lean/PencilOverlap.lean) · [Variance](lean/RegionalVariance.lean) · [Concentration](lean/IsolateConcentration.lean) · [Printed statements](reports/dependence-statements.txt)

The general comparison bounds the probability of simultaneously avoiding several hypergraphs using only overlaps between distinct families in the exponent. In the grid application, the variance of the number of isolates in any deterministic region differs from its mean by a uniformly vanishing fraction of the mean. A diverging regional mean implies concentration. See the [proof and scope](reports/regional-variance.md).

```sh
cd lean
lake build BernCoupling WitnessMass ProductComparison WitnessProducts HypergraphComparison ForcedComparison
lake build PencilJoint PencilOverlap PencilRows PencilCovariance RegionalVariance IsolateConcentration
lake env lean CheckBernCoupling.lean
lake env lean CheckWitnessMass.lean
lake env lean CheckProductComparison.lean
lake env lean CheckWitnessProducts.lean
lake env lean CheckHypergraphComparison.lean
lake env lean CheckForcedComparison.lean
lake env lean CheckPencilJoint.lean
lake env lean CheckPencilOverlap.lean
lake env lean CheckPencilRows.lean
lake env lean CheckPencilCovariance.lean
lake env lean CheckRegionalVariance.lean
lake env lean CheckIsolateConcentration.lean
lake env lean --trust=0 PrintDependence.lean
```

### Regional and critical Poisson laws

[Proof and scope](reports/poisson.md) · [Finite moment bound](lean/RegionalMoments.lean) · [Critical law](lean/CriticalPoisson.lean) · [Uniform approximation](lean/UniformPoisson.lean) · [Printed definitions and statements](reports/poisson-statements.txt)

The general modules compare distinct weighted tuples with sampling with replacement, invert factorial moments by a finite sieve, and pass from count probabilities to total variation. The grid argument accounts for collinear triples separately from the logarithmic comparison on legal sets.

```sh
cd lean
lake build DistinctWeights PoissonSieve CountVariation
lake build JointDefect RegionalMoments CriticalPoisson UniformPoisson
lake env lean CheckDistinctWeights.lean
lake env lean CheckPoissonSieve.lean
lake env lean CheckCountVariation.lean
lake env lean CheckJointDefect.lean
lake env lean CheckRegionalMoments.lean
lake env lean CheckCriticalPoisson.lean
lake env lean CheckUniformPoisson.lean
lake env lean --trust=0 PrintPoisson.lean
```

### Deletion inequalities and fixed-size sampling

[Proof and scope](reports/fixed-critical.md) · [General transfer](lean/SliceLimit.lean) · [Critical law](lean/FixedCritical.lean) · [Moving regions](lean/FixedRegions.lean) · [Printed statements](reports/fixed-critical-statements.txt)

The deletion inequality controls a statistic after averaging over one uniformly deleted vertex. Applying it at each truncation of a count transfers arbitrary discrete limiting laws from two nearby Bernoulli models. The grid application checks both perturbations of the critical parameter and the rounding of the target sample size.

```sh
cd lean
lake build DeletionSlices SizeFourth SliceBracket SliceLimit
lake build GridBracket FixedCritical FixedRegions
lake env lean CheckDeletionSlices.lean
lake env lean CheckSizeFourth.lean
lake env lean CheckSliceBracket.lean
lake env lean CheckSliceLimit.lean
lake env lean CheckGridBracket.lean
lake env lean CheckFixedCritical.lean
lake env lean CheckFixedRegions.lean
lake env lean --trust=0 PrintFixedCritical.lean
```

### Last occurrence in a random ordering

[Proof and scope](reports/last-isolate.md) · [General path bound](lean/LastVisit.lean) · [Nesting](lean/NestedIsolates.lean) · [Grid CDF](lean/LastIsolate.lean) · [Printed definitions and theorems](reports/last-isolate-statements.txt)

A rank permutation determines the full path of samples. The exact probability of an isolated arrival is the expected isolate count divided by the current sample size. Summing these probabilities controls the difference between a zero count at a given time and the absence of isolates at all later times.

```sh
cd lean
lake build UniformOrder BirthRate LastVisit LateBirth NestedIsolates
lake build WindowTime LastTail FutureIsolates LastIsolate
lake env lean CheckUniformOrder.lean
lake env lean CheckBirthRate.lean
lake env lean CheckLastVisit.lean
lake env lean CheckLateBirth.lean
lake env lean CheckNestedIsolates.lean
lake env lean CheckWindowTime.lean
lake env lean CheckLastTail.lean
lake env lean CheckFutureIsolates.lean
lake env lean CheckLastIsolate.lean
lake env lean --trust=0 PrintLastIsolate.lean
```

### Spatial counts and pattern comparison

[Proof and verification scope](reports/spatial.md) · [Finite random sets](lean/PatternComparison.lean) · [Hypergraph transfer](lean/PatternTransfer.lean) · [Grid comparison](lean/FixedPattern.lean) · [Joint box laws](lean/SpatialCounts.lean) · [Conditional location](lean/SingleLocation.lean) · [Printed statements](reports/spatial-statements.txt)

The report links all 82 axiom checks. The comparison uses a bound on absolute differences of inclusion probabilities summed over each level of the power set. A second estimate controls changes of the isolate set as vertices arrive in a random ordering.

```sh
cd lean
lake build PatternSieve PatternComparison IndependentField PatternLimit FieldIndependence PathVariation PatternTransfer
lake build GridPattern FixedPattern JointRegions SideAssignment SpatialIntensity SpatialCounts SingleLocation
lake env lean CheckPatternSieve.lean
lake env lean CheckPatternComparison.lean
lake env lean CheckIndependentField.lean
lake env lean CheckPatternLimit.lean
lake env lean CheckFieldIndependence.lean
lake env lean CheckPathVariation.lean
lake env lean CheckPatternTransfer.lean
lake env lean CheckGridPattern.lean
lake env lean CheckFixedPattern.lean
lake env lean CheckJointRegions.lean
lake env lean CheckSideAssignment.lean
lake env lean CheckSpatialIntensity.lean
lake env lean CheckSpatialCounts.lean
lake env lean CheckSingleLocation.lean
lake env lean --trust=0 PrintSpatial.lean
```

### Point process and conditional locations

[Proof and scope](reports/process.md) · [Finite insertion estimate](lean/FieldInsertion.lean) · [General marked sums](lean/JanossyLimit.lean) · [Weak convergence](lean/PointProcess.lean) · [Conditioning](lean/ConditionalProcess.lean) · [Laplace functional](lean/ProcessLaplace.lean) · [Printed statements](reports/process-statements.txt)

The following commands check the 12 modules and their 54 theorem declarations.

```sh
cd lean
lake build FieldInsertion JanossySeries JanossyLimit MarkedStrip MovingIntensity GridJanossy
lake build CountingTopology MarkedLimit PointProcess PoissonMixture ConditionalProcess ProcessLaplace
lake env lean CheckFieldInsertion.lean
lake env lean CheckJanossySeries.lean
lake env lean CheckJanossyLimit.lean
lake env lean CheckMarkedStrip.lean
lake env lean CheckMovingIntensity.lean
lake env lean CheckGridJanossy.lean
lake env lean CheckCountingTopology.lean
lake env lean CheckMarkedLimit.lean
lake env lean CheckPointProcess.lean
lake env lean CheckPoissonMixture.lean
lake env lean CheckConditionalProcess.lean
lake env lean CheckProcessLaplace.lean
lake env lean --trust=0 PrintProcess.lean
```

### Poisson comparison with the core and optimum

See the [argument, scope and axiom checks](reports/stein.md) and [printed theorem statements](reports/stein-statements.txt).

```sh
cd lean
lake build PoissonFlux PoissonEquation PoissonAtom FreeInsertion CoreComparison PencilPotential
lake build PotentialVariance RegionalStein RegionalProduct OptimumSmoothing ResidualTransfer ResidualMoves OptimumJoint
lake env lean CheckPoissonFlux.lean
lake env lean CheckPoissonEquation.lean
lake env lean CheckPoissonAtom.lean
lake env lean CheckFreeInsertion.lean
lake env lean CheckCoreComparison.lean
lake env lean CheckPencilPotential.lean
lake env lean CheckPotentialVariance.lean
lake env lean CheckRegionalStein.lean
lake env lean CheckRegionalProduct.lean
lake env lean CheckOptimumSmoothing.lean
lake env lean CheckResidualTransfer.lean
lake env lean CheckResidualMoves.lean
lake env lean CheckOptimumJoint.lean
lake env lean --trust=0 PrintStein.lean
```

### Conditional isolation given the optimum

The [proof guide](reports/scores.md) gives the general criterion and grid proof. See the [printed declarations](reports/scores-statements.txt) for the definitions of the conditional probabilities and error. The grid application uses the first-moment bound from RandomGrid.ExplicitUpper.

```sh
cd lean
lake build ConditionalOptimum
lake env lean CheckSoftInsertion.lean
lake env lean CheckScoreMoment.lean
lake env lean CheckIsolateChange.lean
lake env lean CheckScoreShift.lean
lake env lean CheckScoreResidual.lean
lake env lean CheckScoreObservation.lean
lake env lean CheckScoreGrid.lean
lake env lean CheckLongLines.lean
lake env lean CheckLongVariance.lean
lake env lean CheckShortDegree.lean
lake env lean CheckShortSupply.lean
lake env lean CheckShortLift.lean
lake env lean CheckShortComparison.lean
lake env lean CheckWitnessScore.lean
lake env lean CheckWitnessMoment.lean
lake env lean CheckRankCertificate.lean
lake env lean CheckRankLoss.lean
lake env lean CheckShortWitness.lean
lake env lean CheckGridRankMean.lean
lake env lean CheckRareObservation.lean
lake env lean CheckReleaseError.lean
lake env lean CheckShortJoint.lean
lake env lean CheckJointLimit.lean
lake env lean CheckConditionalEvents.lean
lake env lean CheckEventComparison.lean
lake env lean CheckConditionalOptimum.lean
lake env lean --trust=0 PrintScores.lean
```

### Fixed-size conditioning

The [proof guide](reports/bridges.md) identifies the formalized steps and the remaining mathematical arguments. The [declaration log](reports/bridges-statements.txt) includes the three arrival hypotheses, the Poisson bound and the estimate for the sum of squared witness loads.

```sh
cd lean
lake build SlicePoisson SliceWitness
lake env lean CheckBoxShift.lean
lake env lean CheckBoxAverage.lean
lake env lean CheckBridgeAdvance.lean
lake env lean CheckBridgeLadder.lean
lake env lean CheckBoxCommutator.lean
lake env lean CheckBridgeEquation.lean
lake env lean CheckBridgeInputs.lean
lake env lean CheckSliceBand.lean
lake env lean CheckCentralSlices.lean
lake env lean CheckSliceChanges.lean
lake env lean CheckThreeMarks.lean
lake env lean CheckSliceWitness.lean
lake env lean PrintBridges.lean
lake env lean CheckSliceTools.lean
lake env lean CheckVacantMass.lean
lake env lean CheckTerminalMass.lean
lake env lean CheckObservedSlice.lean
lake env lean CheckSliceFlux.lean
lake env lean CheckSlicePoisson.lean
lake env lean PrintSlicePoisson.lean
```

The [sample-level declarations](reports/slice-poisson-statements.txt) give the precise hypotheses on the observation, the two sample sizes and the allowed displacements. From the repository root run `python -B manuscripts/boundary/check_finite.py` with Python 3.10 or later for [exact finite checks](reports/boundary-finite.txt). These include the weighted predecessor identity (9.3) on a square grid and an affine plane, with empty classes, singletons and every positive sample size. They do not test the limiting estimates.

### Fixed-size grid and hypergraph comparison

The [proof guide](reports/fixed-optimum.md) gives the row-sum criterion and a growing-list consequence. See the [printed statements](reports/fixed-optimum-statements.txt) for the finite comparison for hereditary constraints and its specialization to the square grid. The commands below build on the preceding finite estimates.

```sh
cd lean
lake build FixedOptimum
lake env lean CheckArrivalDamage.lean
lake env lean CheckLinkRows.lean
lake env lean CheckVacancyFlow.lean
lake env lean CheckIsolateView.lean
lake env lean CheckOrdinaryMove.lean
lake env lean CheckAuxiliaryLoss.lean
lake env lean CheckAuxiliaryMove.lean
lake env lean CheckHereditaryMoves.lean
lake env lean CheckGridDetection.lean
lake env lean CheckRegionView.lean
lake env lean CheckMovePrices.lean
lake env lean CheckRegionReplacement.lean
lake env lean CheckGridReplacement.lean
lake env lean CheckGridHead.lean
lake env lean CheckGridList.lean
lake env lean CheckSliceEvents.lean
lake env lean CheckSparseRegion.lean
lake env lean CheckFixedOptimum.lean
lake env lean PrintFixedOptimum.lean
```

## Uniform conditional limit at fixed sample size

The [proof guide](reports/uniform-optimum.md) derives the limit from the [finite comparison](reports/fixed-optimum.md). The [printed statements](reports/uniform-optimum-statements.txt) specify the conditional distance and quantifiers. The commands below assume the working directory is `lean/`.

```sh
lake build UniformOptimum
lake env lean CheckRegionOrder.lean
lake env lean CheckScaledPrice.lean
lake env lean CheckSuffixPrice.lean
lake env lean CheckOrderedOptimum.lean
lake env lean CheckSliceScale.lean
lake env lean CheckScaleAlgebra.lean
lake env lean CheckGridCutoff.lean
lake env lean CheckGlobalBudget.lean
lake env lean CheckGridPower.lean
lake env lean CheckChooseBudget.lean
lake env lean CheckEventualGrid.lean
lake env lean CheckUniformOptimum.lean
lake env lean PrintUniformOptimum.lean
```

## Two scores for conditional comparison

See the [verification guide](reports/triple-optimum.md) and [theorem statements](reports/triple-optimum-statements.txt) for the finite criterion. From the repository root run `python -B manuscripts/single-conflict/check_single.py` for [exact small cases](reports/single-conflict-check.txt). From `lean/` run

```sh
lake build TripleOptimum
lake env lean CheckWitnessReset.lean
lake env lean CheckSingleConflict.lean
lake env lean CheckResetMoves.lean
lake env lean CheckHypergraphOrder.lean
lake env lean CheckResetChannel.lean
lake env lean CheckResetProduct.lean
lake env lean CheckResetMoments.lean
lake env lean CheckTripleOptimum.lean
lake env lean PrintTripleOptimum.lean
```

## Mixed edges and residues

The [verification guide](reports/load-optimum.md) distinguishes the [Lean statements](reports/load-optimum-statements.txt) from the asymptotic estimates. Run `python -B manuscripts/mixed-edges/check_mixed.py` at the repository root to reproduce the [finite checks](reports/mixed-edges-check.txt). From `lean/` run

```sh
lake build RankResidues TripleOptimum
lake env lean CheckConflictLoad.lean
lake env lean CheckConflictMoves.lean
lake env lean CheckLoadOptimum.lean
lake env lean CheckRankTranslation.lean
lake env lean CheckRankResidues.lean
lake env lean CheckResetChannel.lean
lake env lean CheckResetProduct.lean
lake env lean CheckTripleOptimum.lean
lake env lean --trust=0 PrintLoadOptimum.lean
```

## Growing lists of regions

See the [proof guide](reports/critical-lists.md) and [theorem statements](reports/critical-lists-statements.txt). From `lean/` run

```sh
lake build CriticalLists UniformOptimum TripleOptimum
lake env lean CheckScaledPrice.lean
lake env lean CheckResetChannel.lean
lake env lean CheckResetProduct.lean
lake env lean CheckRegionalPrice.lean
lake env lean CheckNormalizedLoad.lean
lake env lean CheckPooledRate.lean
lake env lean CheckSparseLabel.lean
lake env lean CheckUniformIsolation.lean
lake env lean CheckConstantStein.lean
lake env lean CheckDirectTotal.lean
lake env lean CheckCriticalLists.lean
lake env lean --trust=0 PrintCriticalLists.lean
```

## Corrected grid labels

See the [proof guide](reports/grid-residual.md) and [printed statements](reports/grid-residual-statements.txt). From `lean/` run

```sh
lake build GridResidual UniformOffsets ResidueRelabel
lake env lean CheckSparseLabel.lean
lake env lean CheckPoissonEnvelope.lean
lake env lean CheckProductShift.lean
lake env lean CheckSliceExchange.lean
lake env lean CheckLabelShift.lean
lake env lean CheckCorrectedRank.lean
lake env lean CheckUniformOffsets.lean
lake env lean CheckGridLabel.lean
lake env lean CheckGridResidual.lean
lake env lean CheckResidueRelabel.lean
lake env lean --trust=0 PrintGridResidual.lean
```

## Predicting the future isolate sets

The [guide](reports/clocks.md) describes the finite comparisons in Lean and the paper proofs for the paths. From the repository root run

```sh
python -B manuscripts/clocks/check_clocks.py
python -B manuscripts/clocks/check_forecast.py
python -B manuscripts/clocks/check_intervals.py
python -B manuscripts/clocks/check_losses.py
cd lean
lake build ClockEntropy ClockExchange ClockKernel ProductReveal SimultaneousLoss
lake env lean --trust=0 CheckClockEntropy.lean
lake env lean --trust=0 PrintClockEntropy.lean
lake env lean --trust=0 CheckClockExchange.lean
lake env lean --trust=0 PrintClockExchange.lean
lake env lean --trust=0 CheckClockKernel.lean
lake env lean --trust=0 PrintClockKernel.lean
lake env lean --trust=0 CheckProductReveal.lean
lake env lean --trust=0 PrintProductReveal.lean
lake env lean --trust=0 CheckSimultaneousLoss.lean
lake env lean --trust=0 PrintSimultaneousLoss.lean
```

## Counting and overlap in the random no-three-in-line problem

[Read the paper (PDF)](paper/RandomGridOverlap.pdf) | [LaTeX source](paper/RandomGridOverlap.tex) | [Lean verification guide](lean/REVIEW.md)

**Research draft for independent review.** How large a subset of a random square grid can we keep if no three selected points may be collinear? The paper studies independent retention and uniform sampling of a fixed number of grid points in a sparse regime. It relates the maximum size to a cubic projection energy and describes how the overlap between solutions changes across the threshold.

## Where to start

- [Theorem 1](lean/RandomGrid/PaperMain.lean) covers the maximum, counts, upper tails and overlap. It includes the special case of sampling exactly $n$ points from an $n$ by $n$ grid.
- [Theorem 2](lean/RandomGrid/PaperRates.lean) gives the large deviation principle and moment estimates.
- [Printed theorem statements](reports/paper-signatures.txt) and the [proof guide](lean/REVIEW.md) help compare the formal statements with the draft. The critical overlap distribution under ordinary sampling conditioned on a hit and the deterministic full-grid problem remain open in this work.

## Reproduce the checks

From the repository root, with Lean 4.19.0 and Lake installed, run

```sh
cd lean
lake build
lake env lean CheckPaper.lean
lake env lean AllAxioms.lean
lake env lean Audit.lean
```

## Verification record

Lean 4.19.0 compiled the 273 proof modules and the root in a separate build tree using cached dependencies. The [aggregate check](reports/all-axioms.txt) covered 3,153 safe declarations, including generated ones. Only propext, Classical.choice and Quot.sound occurred. The [individual checks](reports/audit-full.txt) cover 564 selected declarations before PhaseSlope was added. CheckPaper prints the two additional axiom lists. The aggregate check and signatures cover the final source.

The local checks used a prebuilt Mathlib cache at the pinned revision. A fresh installation elsewhere has not been tested. [SHA256SUMS](SHA256SUMS) lists checksums of all other tracked files in this snapshot.
