# Detecting dependence among isolated lattice points

[23-page manuscript](../manuscripts/boundary-pairs/pairs.pdf) · [Source](../manuscripts/boundary-pairs/pairs.tex) · [Finite checks](../manuscripts/boundary-pairs/check_pairs.py) · [Transcript](boundary-pairs-check.txt)

### What the comparison measures

Choose a uniform sample of size $m$ on the $n$ by $n$ grid, or retain sites independently with the same expected size. A sampled site is reported if it belongs to no sampled collinear triple. The null law draws independent bits using the one-site isolation probabilities from independent sampling. In the alternative the entire pattern of isolates comes from a common sample. The paper also minimizes distance over all independent bit laws, including spatially inhomogeneous choices.

For $m=n$ the discrepancy decays like $n^{1-12/\pi^2}/(\log n\log\log n)$. Its constant has contributions from both axial and oblique pairs. If one keeps the full list of pairs sharing a row or column, with their endpoints, the retained fraction of the leading distance against the specified null is below 43 percent. This is an asymptotic ratio of total variation distances. It is neither a finite-grid guarantee nor a count of the fraction of sites on coordinate lines. The height of an oblique pair is the maximum absolute component of its primitive displacement after division by the gcd.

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
5. Section 7 uses two different size transfers. With a polynomial gap from the square root, compare three binomial averages. Near the square root, use the second difference of a single label to control changes in the number of pattern-preserving moves. Section 8 allows the competitor to alter each marginal independently.
6. Proposition 2.2 bounds forward entropy using secants from a controlled interior parameter. It avoids requiring positive true conditional probabilities. Proposition 7.1 controls exceptional reports to every fixed inverse power. Its proof needs both the maximum and the sum of the local changes in (7.5).
7. Section 9 uses the relative entropy chain rule with a tilt depending only on the count. Section 10 uses the cutoff argument again when the total variation vanishes. Pinsker alone would lose its leading order there.

Run Python 3.10 or later with `python -B manuscripts/boundary-pairs/check_pairs.py`. The finite checks compare two ways to group primitive directions, check the projected Palm inequality on a tiny square and inspect every two-deletion square for grids of sides three and four. Integer counts also check unchanged moves between adjacent sizes. Natural logarithms and a tolerance of 1e-10 are used for information identities and a two-repeat tilt at a test parameter of 2/3. The transcript shows preasymptotic behavior. It is not evidence for convergence of the ratio on page 2. Rebuild the PDF in the source directory with three runs of `pdflatex -no-shell-escape -halt-on-error pairs.tex`.

### Formal verification scope

[Lean source](../lean/BoundaryPairs.lean) · [Printed statements](boundary-pairs-statements.txt) · [Axiom trace](boundary-pairs-axioms.txt)

* `height_fraction` and `axial_share` use Mathlib bounds for $\pi$ and $e$. Given $G\ge1$ the scalar ratio on page 2 is strictly below $43/100$. Identifying $G$ with the integral of the squared density and proving that this ratio is the correct limit are paper steps.
* `list_test` bounds the absolute half-sum of differences for an empty outcome and a finite list of other outcomes. The upper bound uses an envelope for discrepancies of the wrong sign. `singleton_error` and `discarded_mass` give auxiliary bounds for the lists.
* `row_loss` sums weighted losses given a row bound. `complement_surplus` bounds probability surplus on a finite event from log likelihood control. `union_cost` handles the complementary product bound.
* `psi_bounds`, `log_mass_bound`, `change_of_law`, `entropy_atom` and `entropy_transfer` prove a finite entropy comparison. Work on the support of the Bernoulli pattern law, with p the mass there, r the reference mass and u the ratio of the fixed-size mass to p. Bound the deviation of u from one by a uniform error plus an exceptional envelope b. The two terms involving b can be estimated using polynomial bounds and the negligible exceptional mass. Points outside this support have zero mass under both sampling rules.
* `tilt_identity` gives the change in log density integrated against a probability law for an arbitrary integer statistic. Its application takes the normalizer to be the expectation in (9.2).
* `flow_step`, `flow_iteration` and `upper_exception` give the one-step inequality, iteration and exceptional tail calculation for Section 7.3.

These 17 theorems cover finite inequalities and identities. The joint approximation, lattice asymptotics, concentration on the slice, limiting entropy and optimality claims remain paper proofs. From the lean directory run

~~~sh
lake build BoundaryPairs
lake env lean --trust=0 CheckBoundaryPairs.lean
lake env lean --trust=0 PrintBoundaryPairs.lean
~~~
