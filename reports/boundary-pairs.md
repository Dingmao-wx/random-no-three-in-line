# Detecting dependence among isolated lattice points

[23-page manuscript](../manuscripts/boundary-pairs/pairs.pdf) · [Source](../manuscripts/boundary-pairs/pairs.tex) · [Finite checks](../manuscripts/boundary-pairs/check_pairs.py) · [Transcript](boundary-pairs-check.txt)

### What the comparison measures

Choose a uniform sample of size $m$ on the $n$ by $n$ grid, or retain sites independently with the same expected size. A sampled site is reported if it belongs to no sampled collinear triple. The null law draws independent bits using the one-site isolation probabilities from independent sampling. In the alternative the entire pattern of isolates comes from a common sample. The paper also minimizes distance over all independent bit laws, including spatially inhomogeneous choices.

For $m=n$ the discrepancy decays like $n^{1-12/\pi^2}/(\log n\log\log n)$. Its constant has contributions from both axial and oblique pairs. If one keeps the full list of pairs sharing a row or column, with their endpoints, the retained fraction of the leading distance against the specified null is below 43 percent. This is an asymptotic ratio of total variation distances. It is neither a finite-grid guarantee nor a count of the fraction of sites on coordinate lines. The height of an oblique pair is the maximum absolute component of its primitive displacement after division by the gcd.

### Comparing sampling rules on any bounded-rank host

[Theorem 7.1](../manuscripts/boundary-pairs/pairs.pdf#page=16) compares the entire labelled report for independent vertex sampling of mean $m$ and a uniform sample of size $m$. The hypotheses are $2m\le N\le m^C$, fixed rank, $1\le H\le m^{1-\gamma}$ and moment bounds at the single smaller size $m-\lfloor 2m/\log m\rfloor$. At that size the first moment is $O(H)$ and each higher fixed moment of order $s$ is at most $H^s m^{o(1)}$. These conditions must be checked for a new application. No bound on pair degrees or Poisson approximation is required. Directed lists of obstructions of bounded size also work.

The [joint output paper](report-laws.md) removes the smaller-sample moment requirements for the total variation conclusion. Keep the additional hypotheses for the relative bound used in Section 9.

The total variation error is $O(H\log^2(m)/m)$. A second conclusion bounds fixed-size probabilities from above by independent-sampling probabilities times $1+O_\epsilon(Hm^{-1+\epsilon})$, plus an error smaller than any fixed inverse power. The estimate is one-sided. On the grid the first error is $o(B)$ and the second bound controls large positive log likelihoods in the entropy comparison.

[Proposition 7.2](../manuscripts/boundary-pairs/pairs.pdf#page=19) gives the leading constant for disjoint cliques with mean isolate count of order $m^\beta$ for each fixed $0\le\beta<1$. Hence the order cannot be improved uniformly on that class. This does not determine the precise cost on the square grid.

[Additional checks](../manuscripts/boundary-pairs/check_transfer.py) · [Output](slice-curvature-check.txt). Run `python -B manuscripts/boundary-pairs/check_transfer.py`. The script checks all coefficients of (7.5) through $N=36$ and (7.4) for all events in 4096 directed singleton systems on four vertices, 1024 graphs and 1024 triple systems on five vertices. The last column compares the distance with the leading expression in Proposition 7.2 using the finite binomial expectation. Integer factorial moments and binomial inversion bound the ratio in an interval of width below $10^{-7}$ before display rounding. If inversion stops before order $r$, inclusion-exclusion bounds the absolute errors for counts below $r$ by $(2^r-1)$ times the binomial moment of order $r$ and the tail costs at most one more such moment. Finite checks do not establish a limit.

### Information and repetitions

Theorems 1.3 and 1.4 in this revision ask what survives when the comparison changes. At $m=n$, the number of reported axial pairs retains the entire first-order forward relative entropy. The gap in single-observation total variation is consistent with this. Squaring the small changes in the likelihood from high primitive directions eliminates their first-order contribution to entropy.

- For any two disjoint deterministic regions, the leading mutual information is a weighted sum over axial pairs crossing the cut. The uniform remainder is $o(B)$ on the full-grid scale. It need not be relatively small for a sparse cut.
- With $k$ independent repetitions the oblique part of the vanishing distance uses $\log(1/(kB))/\log n$. If $kB$ tends to a positive finite limit, just the total axial pair count permits randomized reconstruction with vanishing error under both states. This rule uses the specified product reference conditional on the count. It is a statistical existence result, without an efficient sampling claim.
- The product competitors in the distance infimum may use different parameters at each site in each repetition. The two-state simulation claim concerns the specified reference only.
- At $m=n$ and $k\sim 1/(aB)$ the limiting count has mean $1$ under the reference and $e/4$ under the true law. With equal priors, choose the true law exactly at count zero.

### What is shared with other drafts

This is a focused alternative manuscript. The [79-page boundary draft](https://github.com/Dingmao-wx/random-no-three-in-line/blob/11776e916ca210c8c642ab10048343da6aa76bf6/manuscripts/boundary/boundary.pdf) already gives the boundary profile and the transition for a prescribed Poisson reference, including results jointly with the optimum. Its Section 15 computes the unrestricted pair field. Section 5 here resolves that field by logarithmic height. Section 3 develops the reduced Palm comparison from [the degree-marks manuscript](https://github.com/Dingmao-wx/random-no-three-in-line/blob/11776e916ca210c8c642ab10048343da6aa76bf6/manuscripts/degree-marks/marks.pdf#page=11). The determinant bound is also used in the [edge paper](https://github.com/Dingmao-wx/random-no-three-in-line/blob/11776e916ca210c8c642ab10048343da6aa76bf6/manuscripts/edge-law/edge-count.pdf). All proofs needed for the present conclusions are included. The papers overlap and should be disclosed together during editorial review.

### Review priorities

1. Theorem 2.1 compares **distances**. It gives no independent coupling of all actual pair indicators with a vanishing mismatch probability. Check the projection of the signed Palm error, the smooth truncation of the sequential probabilities and the replacement of one dependent pair at a time. Corollary 2.3 realizes measures by arbitrary binary processes. This converse does not assert realizability on a lattice.
2. For (3.5) verify that after conditioning on a changed label the remaining random sites have at most two tested pencil centers. A point other than these centers belongs to at most two removed lines.
3. For Lemma 5.1 check the squeeze by totient sums with divisor cutoffs on either side of the desired height exponent. In particular the cutoff is on primitive height, not the raw displacement.
4. Section 6 uses an $L^1$ bound for the **log** likelihood. The lower bound on the rare event comes from integrating on its complement. Directly exponentiating a small log error need not give small error in the likelihood.
5. In Section 7.1 the two unchanged-edge averages use reciprocal weights at opposite endpoints. Check the normalization and the index shift in (7.5). The addition estimate in Section 7.2 counts ordered pairs at the upper sample. Section 7.3 needs a separate tail argument for outside sites before the relative bound can be used. Section 8 allows each competing marginal to change.
6. Proposition 2.2 bounds forward entropy using secants from a controlled interior parameter. It avoids requiring positive true conditional probabilities. For Proposition 7.2 check the complex radius, dependence on the growing mean, and both Fourier tails.
7. Section 9 uses only the upper comparison (7.2) for the positive part of the log. Total variation and Jensen handle the negative part. The matching lower bound uses the relative entropy chain rule with a tilt depending only on the count. Section 10 uses the cutoff argument again when the total variation vanishes. Pinsker alone would lose its leading order there.

Run Python 3.10 or later with `python -B manuscripts/boundary-pairs/check_pairs.py`. The finite checks compare two ways to group primitive directions, check the projected Palm inequality on a tiny square and inspect every two-deletion square for grids of sides three and four. Integer counts also check unchanged moves between adjacent sizes. Natural logarithms and a tolerance of 1e-10 are used for information identities and a two-repeat tilt at a test parameter of 2/3. The transcript shows preasymptotic behavior. It is not evidence for convergence of the ratio on page 2. Rebuild the PDF in the source directory with three runs of `pdflatex -no-shell-escape -halt-on-error pairs.tex`.

### Formal verification scope

[Lean source](../lean/BoundaryPairs.lean) · [Printed statements](boundary-pairs-statements.txt) · [Axiom trace](boundary-pairs-axioms.txt)

* `height_fraction` and `axial_share` use Mathlib bounds for $\pi$ and $e$. Given $G\ge1$ the scalar ratio on page 2 is strictly below $43/100$. Identifying $G$ with the integral of the squared density and proving that this ratio is the correct limit are paper steps.
* `list_test` bounds the absolute half-sum of differences for an empty outcome and a finite list of other outcomes. The upper bound uses an envelope for discrepancies of the wrong sign. `singleton_error` and `discarded_mass` give auxiliary bounds for the lists.
* `row_loss` sums weighted losses given a row bound. `complement_surplus` bounds probability surplus on a finite event from log likelihood control. `union_cost` handles the complementary product bound.
* `psi_bounds`, `log_mass_bound`, `change_of_law`, `entropy_atom` and `entropy_transfer` concern the earlier two-sided entropy argument. The current proof in Section 9 uses a one-sided estimate.
* `tilt_identity` gives the change in log density integrated against a probability law for an arbitrary integer statistic. Its application takes the normalizer to be the expectation in (9.2).
* `flow_step`, `flow_iteration` and `upper_exception` belong to the [previous version](https://github.com/Dingmao-wx/random-no-three-in-line/blob/9b4220c956ba05064ad7d6cb5bea486b33937fb7/manuscripts/boundary-pairs/pairs.pdf). They do not verify the revised Section 7.

These 17 theorems cover finite inequalities and identities. The joint approximation, lattice asymptotics, concentration on the slice, limiting entropy and optimality claims remain paper proofs. From the lean directory run

~~~sh
lake build BoundaryPairs
lake env lean --trust=0 CheckBoundaryPairs.lean
lake env lean --trust=0 PrintBoundaryPairs.lean
~~~

### Finite comparison in the current Section 7

[SliceCurvature](../lean/SliceCurvature.lean) · [16 statements](slice-curvature-statements.txt) · [Axiom trace](slice-curvature-axioms.txt)

* `reciprocal_square`, `cap_lipschitz` and `switch_endpoint` give the scalar identity and the weighted error on changing endpoints. `curvature` proves (7.4) given the two transported bounds. The unchanged-edge counting argument that supplies those hypotheses remains in the paper.
* `exchange` retains both boundary terms. `reconstruct` expands any test on a finite integer interval in positive parts of linear functions. `mixture` proves the identity of (7.5) for any finitely supported law with integer mean. Its last summand at the upper endpoint has zero kernel weight.
* `kernel_bounds` proves positivity and the bound by a centered tail. `upper_tail` evaluates the tail sum under the consecutive binomial mass identity. `variance_transfer` gives the uniform bound by half the variance times a curvature bound on the full interval. The paper retains the kernel weights for the central interval and treats the tails separately. `weighted_step` treats a single contribution to the relative bound.
* The counting of attainable labels, tail estimates, Fourier inversion and limiting arguments are outside the formal proof. The 16 new axiom lists contain only propext, Classical.choice and Quot.sound.

~~~sh
lake build SliceCurvature
lake env lean --trust=0 CheckSliceCurvature.lean
lake env lean --trust=0 PrintSliceCurvature.lean
~~~
