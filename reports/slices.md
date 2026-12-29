# From one moment to differences of the labelled law

[Twenty-five-page research draft](../manuscripts/slices/slices.pdf) · [Source](../manuscripts/slices/slices.tex) · [Finite checks](../manuscripts/slices/check_slices.py) · [Expected output](slices-check.txt)

## Applying the results

1. Index the labels you want to see. Each needs at most $s$ prescribed vertices and avoidance of a family of witnesses of size at most $r$. The families may overlap arbitrarily. For isolation, take the vertex as root and the edges through it with that vertex removed as witnesses. For degree below $b$ use unions of $b$ distinct witnesses. Keep the observation rule fixed as the sample size varies.
2. Bound the $q$th moment of the active label count two window widths before the centre $m$. Alternatively, use independent sampling three widths earlier. In Theorem 3.1, the width $h$ satisfies $\sqrt m=o(h)$ and $h\le m/8$, with $m/N$ bounded away from one.
3. Theorem 1.2 gives the $q$th difference in total absolute mass. For a fixed-size expansion with error $O((\sqrt m/h)^q)$, evaluate (3.2) using derivatives in the **expected sample size**. These derivatives are those of the actual binomial mixture.
4. For the first correction, a qualitative local limit at fixed scaled shifts is enough under Corollary 4.1. In a Poisson model with several types, test whether the quadratic score changes sign on a count level. The sign controls loss of distance on projection. Constancy of its value controls the conditional law.
5. For the square grid, the earlier [Section 4](../manuscripts/edge-law/edge-law.pdf) supplies the moment bounds. With $h=\lfloor n/\log n\rfloor$ this gives a second proof of Lemma 9.2. The smaller conditional location scales still use the finer estimates in that paper.

## Sharp differences above a fixed lower endpoint

[Section 6](../manuscripts/slices/slices.pdf#page=7) and [the grid application](../manuscripts/slices/slices.pdf#page=10) use the same observation rule at all sample sizes. The theorem compares signed measures before taking norms.

- Proposition 6.1 shows that the first moment of the retained sample size below a cutoff controls the cost of transferring each fixed power of a deletion statistic.
- Theorem 6.2 needs a bounded moment of order $q+1$ one width earlier, and a qualitative marked Poisson limit at every fixed nonnegative displacement. For singleton roots the width only has to diverge and be small relative to both $m$ and $N-m$. Larger roots require the additional growth condition in Section 6.2. The empty-box and occupied-pair example shows what can fail near full occupancy.
- Equation (6.5) treats samples that escape every compact window. Equation (6.7) controls the loss when comparing unit differences with a larger step on a compact window. Independent thinning takes both signs of a nonzero zero-mass signed count measure to the empty outcome with positive mass. This gives strict contraction and localizes every asymptotic maximizer.
- Corollary 7.1 takes $m$ to be the first sample size with coordinate at least a fixed $v_0$. All sample sizes from $m$ to $n^2-q$ are included. The leading norm of every fixed-order difference is captured by the count. The location in this corollary has precision $o(n/\log n)$.
- The grid input through Section 7 uses [Sections 1 and 4 of the earlier boundary paper](../manuscripts/edge-law/edge-law.pdf), independently of its Section 9. The shared estimates and the separate conclusions should be disclosed together if the papers are submitted.

The additional Python checks compare 252 finite moment bounds, 400 score coefficients using a separate power-series calculation, 144 strict thinning contractions and 1,134 entries of the multiple-step identity. These checks concern finite examples.

## Exact location for sufficiently large grids

[Theorem 8.1](../manuscripts/slices/slices.pdf#page=11) and its [source](../manuscripts/slices/peak.tex) give the unique integer maximizer $m$ for fixed $v_0$ and fixed $q\ge1$, for the labelled isolate law and its count. The step can range over all integers from 1 to $\epsilon h$ for some fixed $\epsilon>0$, or be $th+O(1)$ for fixed $t>0$. The proof establishes strict decrease near $m$. Beyond that interval it compares each norm with the value at $m$. There is no explicit threshold in $n$.

- The comparison (8.1) works in any real normed space. At a flat endpoint it allows error much larger than a one-step drop. It uses the second difference of the **vector**, including at a kink of the norm.
- In (8.2) keep the positive independent intensity at $m$. All bounded shifts share its mark kernel to arbitrary inverse powers of $W$. The sign of the mean correction comes from the analytic calculation in the proof of Corollary 9.4 of the [boundary draft](../manuscripts/edge-law/edge-law.pdf). This additional dependence enters in Section 8. The earlier comparison of sampling schemes is not needed.
- The simplicity argument for the derivative case is classical. See [Durán](https://arxiv.org/abs/2409.11344) for generalized Bell polynomials. Lemma 8.2 also treats positive steps directly. For small steps the cube average keeps the same two signs.
- At integral limiting mean the first correction to the scaled maximum for $q=w=1$ is quadratic in $1/W$. The one-sided choice of Poisson mode matters.
- The script checks 3,267 discrete chords, 648 adjacent cancellations and rational brackets for 130 positive roots at retention $1/2$. The exponential change of variables reverses the order and turns doubling of a root into squaring.

## Growing orders and a complex window

[Sections 9–11](../manuscripts/slices/slices.pdf#page=13) · [Proofs](../manuscripts/slices/analytic.tex) · [Finite checks](../manuscripts/slices/check_analytic.py) · [Transcript](slice-analytic-check.txt)

Theorem 9.1 controls the order dependence for bounded roots and witnesses. At comparable sample sizes an exponential moment at one earlier size gives $q!(C/h)^q$ for a gap of order $h$. For singleton roots the bound extends through the remaining upper tail. A rank-two example with at most one isolate forces the factorial up to constants to the power $q$.

- A nonzero integer alternating table is detected by the joint presence of at most $q$ labels. This is the minimum-volume argument for trades with repeated blocks, see [Ghorbani, Kamali, Khosrovshahi and Krotov](https://arxiv.org/abs/1810.02296). The application needs the table before averaging over deletion sets. An arbitrary real signed table need not have this property.
- Test the conjunction by one decision tree. A path querying all $q$ varying bits can be replayed from their query times and answers. Its depth is at most $sq+r(q+1)$. Counting such records and transferring joint activation to the earlier sample avoids raising the size of a tree to the power $q$.
- Theorem 10.1 needs only the resulting local difference estimates. With $\sigma^2=m(1-m/N)$ and $8h\le\min(m,N-m)$, use $q$ of order $h^2/\sigma^2$ with a small constant when $\sigma=o(h)$. The remainder is exponentially small in that ratio. The input is the genuine binomial mixture and its derivatives. The proof bounds the complex mixture itself on a disk of radius proportional to $h$.

**Grid application.** Theorem 11.1 keeps only primitive directions of height at least $b$ when estimating the joint isolation of $b$ sites. The sum of cubes of retained line sizes at each anchor drops to $O(n^3/b)$. The summed one-site cost increases to $O(b)$, which the factorial denominator absorbs. Check the treatment of lines through multiple anchors, spacing of primitive directions, and the summation near corners.

Corollary 11.2 gives error $\exp(-\Omega(n/\log^2 n))$ for inversion in the bounded grid window. Theorem 11.3 separately gives a relative Poisson approximation to the generating polynomial with one complex weight per site in a common disk of radius strictly greater than one. The complex perturbation of the expected sample size has radius proportional to $n/\log n$. The zero-free conclusion uses all weights in the closed polydisk simultaneously. The approximation error here is smaller than every fixed inverse power of $W$, with the actual centre intensity retained. No explicit numerical radius is claimed.

Run `python -B manuscripts/slices/check_analytic.py` for exact multiset comparisons, replay on 3 by 3 grids, examples attaining the factorial order and complex polynomial identities. These tests do not establish the asymptotic results. Independent proof review and further literature comparison remain necessary.

For comparison, [Bencs and Buys](https://arxiv.org/abs/2306.00122) study zero-free regions for the independence polynomial in terms of maximum degree. Equation (11.5) sums over all samples, with the site variables applied only to selected vertices that lie in no selected edge. Setting all variables to zero tests for the absence of isolates. The two polynomials encode different events.

### Formal coverage of the growing-order argument

[SliceTrade.lean](../lean/SliceTrade.lean) · [12 statements](slice-trade-statements.txt) · [Axiom audit](slice-trade-axioms.txt)

The theorem `cube_detection` detects a nonzero atom in the alternating table by a nonempty conjunction of at most q labels. It takes the signs with unit absolute value and zero sum. The theorem `decision_bound` proves the path count for a deterministic query transcript. The record is the set of times when an affirmative answer was given. A probe at every time is recovered from this record. The assumptions require stability on toggling unqueried bits, distinct queries on changing coordinates, and affirmative answers only on deleted vertices. Short traces can use a dummy symbol outside every changing set. The proof derives both a covering path and the bound on how many changing sets a single test can detect.

Applying these hypotheses to the specific tree, averaging over pools for (9.1), and Sections 10–11 remain paper arguments. The earlier end-to-end Lean bounds in Section 1 have different constants.

~~~sh
cd lean
lake build SliceTrade
lake env lean --trust=0 CheckSliceTrade.lean
lake env lean --trust=0 PrintSliceTrade.lean
~~~

## Relative probabilities at growing counts

[Theorem 12.1](../manuscripts/slices/slices.pdf#page=19) · [Proofs](../manuscripts/slices/rare.tex) · [Finite tests](../manuscripts/slices/check_rare.py) · [Transcript](slice-rare-check.txt)

Let $L=\log n$ and let the mean sample size $m$ be integral and in the bounded extinction window. For $0\le b\le T\sqrt n/L$ put $t=bL/\sqrt n$. The ratio of the exact probability of $b$ isolates on the uniform slice to its counterpart in independent sampling is $\exp(-2t^2/c_*)+o(1)$. Given the count, in either model, the ordered list of isolate sites is within vanishing total variation of independent draws from the **finite** normalised Bernoulli isolate intensity. Counts tending to infinity in this range give the same comparison for upper tails. Keep the actual Bernoulli mean in the reference Poisson mass.

The common spatial function $g$ in Section 12 integrates the chord parameter length from a random boundary point through a given interior point. The independent correction uses its second moment under uniform area. Conditioning removes the square of its mean. [Corollary 12.4](../manuscripts/slices/slices.pdf#page=24) identifies the corresponding bias in the original sample size as a shift of $-2t/\sqrt{c_*}$ standard deviations when $t$ has a limit. Page 25 also gives a zero-free polydisk of site weights for fixed size in the real window.

**Transfer beyond the grid.** Lemma 12.2 applies to marked factorial measures with one distinct root per label and decreasing constraints after forcing the roots. It requires $b=o(\sigma)$ and a measure comparison under each fixed log-odds shift $s/\sigma$ near zero. Here $\sigma$ is the standard deviation of the independent sample size. A factor $\exp(-\lambda s)$ under tilting becomes $\exp(-\lambda^2/2)$ on the central slice, without assuming a local central limit theorem for the weighted measures.

**What to audit.** Check convergence in area mean square in Lemma 12.3, uniformity of the congruence sums, the near-critical exponent $1+1/L$ for the joining lines, and the conditional probabilities when copies of a site are merged. The lower bound must account for forbidden neighbour pairs and for constraints from other pencils. Finally check the two orders of limits in the exact-count extraction. The comparison uses the transverse determinant argument from the [earlier long manuscript](https://github.com/Dingmao-wx/random-no-three-in-line/blob/89c5d1eedfa971cc6efd7e033223406524d982c2/manuscripts/boundary/window.tex).

[Chen, Fang and Shao](https://arxiv.org/abs/1207.1605) and [Liu and Xia](https://arxiv.org/abs/1906.10016) treat relative Poisson tail estimates. The specific claims here concern two sampling schemes, the spatial correction and a conditional list of increasing length. Independent priority review remains necessary.

Run `python -B manuscripts/slices/check_rare.py` to reproduce the merge, monotonicity, tilt and exact-count checks. These are finite consistency tests.

### Lean coverage of Section 12

[SliceRare.lean](../lean/SliceRare.lean) · [10 statements](slice-rare-statements.txt) · [Axiom audit](slice-rare-axioms.txt)

The module proves the single-merge ratio (12.9), its upper bound given a joint-hit bound, and summation of lower estimates. It verifies the likelihood identity for shifted odds, the one-sided averaging inequalities for a monotone statistic, the variance correction algebra and the error when truncating inclusion-exclusion. The lower estimates on the graph, geometric and analytic limits, transfer of factorial measures and the full theorem still require mathematical review.

~~~sh
cd lean
lake build SliceRare
lake env lean --trust=0 CheckSliceRare.lean
lake env lean --trust=0 PrintSliceRare.lean
~~~

## Points for independent review

- Check that the tree for a given root is fixed before choosing the small deletion set. Include all edges of that tree. One successful path would not suffice.
- Given the large pool, pad each attainable label's prescriptions separately to $q$ deletions and $s$ retentions. Jensen requires only individual probabilities. Relevance of all coordinates is necessary and can fail to imply that the signed sum survives.
- Verify the factor $N^j/(N)_j$ in the projection, the centred polynomial at negative displacements and the residual estimate outside the local interval. The argument requires no logarithmic separation between $h$ and $\sqrt m$.
- In the example, check both the probability of any discrepancy and the effect of a rare discrepancy on moments. The auxiliary vertices implement the graph by triples. The last connecting triple can only remove isolates.
- The nonzero contribution from the count-three level gives a lower bound for the overall information lost by projection. The coefficient $9/8$ concerns the conditional distance at that level.

## Reproduction

~~~sh
python -B manuscripts/slices/check_slices.py
cd manuscripts/slices
pdflatex -no-shell-escape -halt-on-error slices.tex
pdflatex -no-shell-escape -halt-on-error slices.tex
~~~

The exact checks enumerate all families of witnesses of size at most two on four sites, test the pool argument for overlapping roots and witnesses, compare the projection with independent monomial differentiation, and test the triple construction before adding its connecting edge. They do not verify the limits or establish publication priority.

## Lean verification

**Theorems 1.1 and 1.2.** The [final statements](../lean/SliceTheorems.lean) use mathlib's iterated `fwdDiff`. Their left sides sum absolute differences over all labelled configurations, with no factor of one half. The only inputs beyond finite sets are size and rank inequalities. The proofs require neither a moment bound as a hypothesis nor a regularity or codegree estimate. See the [43 statements](slice-law-statements.txt), [axiom report](slice-law-axioms.txt) and [seven earlier tree results](slices-statements.txt).

| Step | Source and scope |
| --- | --- |
| Simultaneous search tree | [SliceTree](../lean/SliceTree.lean) covers every relevant coordinate across a pool, allowing an empty witness. The moment lemma works for arbitrary deletion probabilities. |
| Uniform sampling | [SliceAverage](../lean/SliceAverage.lean) counts upper intervals and proves the law of nested samples. [SliceCube](../lean/SliceCube.lean) averages the signed measure using an explicit binomial sum. |
| Activation | [SlicePadding](../lean/SlicePadding.lean) pads the individual prescriptions and proves the hypergeometric lower bound and Jensen estimate. [SliceRoots](../lean/SliceRoots.lean) handles absent roots, restricts witnesses and identifies the link model with isolation. |
| From a pool to the law | [SlicePool](../lean/SlicePool.lean) uses [pair cancellation](../lean/EdgeEnsemble.lean). [SliceLaw](../lean/SliceLaw.lean) integrates over the random pool and full sample and chooses the sign of each atom to recover the total absolute mass. |
| Explicit constants | [SliceConstant](../lean/SliceConstant.lean) proves the earlier-sample bound with the pool size in the paper. [SliceTheorems](../lean/SliceTheorems.lean) identifies the two expressions for the padding probability, the geometric sum and the standard difference operator. |
| Collinear triples | [SliceGrid](../lean/SliceGrid.lean) identifies the isolate map with the project's original [core complement](../lean/Conditioning.lean). It uses the existing [determinant-based grid model](../lean/GridConditioning.lean). For $k+q\le 2d$ and $0<h\le k+q-d$ the bound is $C_{q,2}(2/h)^q\mathbb E J_d^q$. |

~~~sh
cd lean
lake build SliceTheorems SliceGrid
lake env lean --trust=0 CheckSliceTheorems.lean
lake env lean --trust=0 PrintSliceTheorems.lean
~~~

For an independent check, inspect `avg`, `atom`, `observe` and `isolates`. The averages divide by the number of subsets of the specified size. In `theorem_one_two` the bounds $k+q-d+s\le l\le k+q$ imply $s\le d$. The theorem also allows order zero. In `theorem_one_one` the order and the earlier sample size are positive. The host may be a proper subset of the ambient finite vertex type.

The finite proof of grid_window retains the earlier moment. The signed limit and the location of the maximum in Sections 6 and 7 are paper proofs.

## Uniform grid estimate in Lean

[Final theorem](../lean/GridSliceTail.lean) · [29 new statements](slice-window-statements.txt) · [Axioms](slice-window-axioms.txt)

For every fixed positive integer $q$ and every real lower endpoint $v$, `SliceLaw.grid_tail` gives a single positive constant for the whole range. For all sufficiently large $n$, every positive solution of $W=\log(W\log n)$ and every integer $k$ with $k+q\le n^2$ and $v_n(k)\ge v$, the sum of absolute $q$th forward differences over all isolate patterns is at most $C(\log n/n)^q$.

1. [SliceThinning](../lean/SliceThinning.lean) proves the binomial version of Proposition 6.1. It averages the deletion comparison on each slice before applying Jensen to the random sample size. The retained-size statistic also satisfies the deletion inequality.
2. [SlicePowerTransfer](../lean/SlicePowerTransfer.lean) gives the power bound under the earlier bracket hypotheses. [GridSlicePowers](../lean/GridSlicePowers.lean) uses the independently established [critical mean](../lean/IsolateWindow.lean) and [factorial moments](../lean/RegionalMoments.lean), allowing a fixed order without a moment assumption on the uniform samples.
3. [GridSliceCentre](../lean/GridSliceCentre.lean) selects an earlier size and converts the implicit coordinate to the iterated-logarithm one. [GridSliceTail](../lean/GridSliceTail.lean) combines the moment and gap bounds with the original collinear triples.
4. [SliceCoarse](../lean/SliceCoarse.lean) proves the finite scalar inequality (6.7) for arbitrary order. The sharp constants, the limiting signed measures in Theorem 6.2 and Corollary 7.1, the projection error and the connected example remain outside the formalization.

~~~sh
cd lean
lake build GridSliceTail SliceCoarse
lake env lean --trust=0 CheckGridSliceTail.lean
lake env lean --trust=0 PrintGridSliceTail.lean
~~~

Verification used Lean 4.19.0. The six new modules were compiled with `--trust=0`, using cached dependencies for the existing grid and slice results.
## Exact maximum and Lean coverage

[SlicePeak](../lean/SlicePeak.lean) proves the chord inequality (8.1) and the strict one-step comparison. The theorem `unique_peak` accepts the curvature bound, approximation error, chord drop and a separate gap on the rest of the interval. The finite overlap inequality tracks cancellation at a specified output.

[SliceOverlap](../lean/SliceOverlap.lean) proves the loss bound for a stochastic kernel on arbitrary index types and a summable real input. It verifies the row sums of the binomial kernel and the adjacent-pair inequality used on page 12, with the full infinite series. See the [nine statements](slice-peak-statements.txt) and [axiom audit](slice-peak-axioms.txt).

~~~sh
cd lean
lake build SliceOverlap
lake env lean --trust=0 CheckSlicePeak.lean
lake env lean --trust=0 PrintSlicePeak.lean
~~~

Both modules were rebuilt with Lean 4.19.0 and `--trust=0` using the earlier dependencies. The frozen intensity, simplicity and separation of the roots, the asymptotic comparisons and the application to the grid in Theorem 8.1 still require mathematical review.
