# Joint Boolean outputs on a slice and on the cube

[Paper](../manuscripts/report-laws/laws.pdf) · [Source](../manuscripts/report-laws/laws.tex) · [Checks](../manuscripts/report-laws/check_laws.py) · [Output](report-laws-check.txt) · [Circuit checks](../manuscripts/report-laws/check_gates.py) · [Circuit output](report-laws-gates.txt)

## Using the comparison

Start with a deterministic function of a subset of $N$ coordinates, written as a list of Boolean outputs. Compare independent inputs of common bias $p=m/N$ with uniform inputs having exactly $m$ ones. Any statistic or randomized postprocessing of that list inherits the total variation bound. The inputs may overlap arbitrarily across outputs.

1. **An arbitrary list.** Under the independent law compute the sum, over outputs, of the mean square of the conditional resampling sensitivity in (3.1). Divide by $\min(m,N-m)$ and apply the universal constant in Theorem 1.1. For a given input and output, sum the probabilities of a change on redrawing each coordinate before squaring. The constant is not optimized.
2. **Isolates.** For rank at most $r+1$ and $1\le m\le N/2$, use the conditional probabilities of isolation given presence, or just $h$, the independent mean number of isolates. For fixed rank, $h=o(m)$ suffices even if the individual reports have strong dependence. There is no restriction on the growth of $N$ relative to $m$. Formula (3.2) also covers lists of connected components of a specified order.
3. **Shallow circuits.** Use a single network on an even number $N$ of inputs, of fixed depth $d\ge2$ and total size at most $S$. The observer may make $1\le k\le S$ adaptive observations of input bits or gate values. Only previous answers and independent coins can inform the next choice. Section 5 bounds the entire transcript. Section 6 attains the same order with $k$ fixed outputs, using only their sum. The order is $\min\{1,k\log^{2d-2}(eS/k)/N\}$ with constants depending on depth.

## Independent review priorities

* In (2.3) the weight is the product of the two proportions of unchanged moves. Check which endpoint supplies the deletion proportion and which supplies the addition proportion. When one direction always changes, the weight vanishes. A nonzero mixed difference must occur in a single output on a square where a move status changes.
* In (2.4) retain the unweighted test away from the center. Check the two geometric sums, the four possible crossing indices, and (2.7). An additive binomial tail could swamp a tiny report probability.
* Lemma 3.1 uses the forced-coordinate idea of [Paturi, Pudlák and Zane](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/PaturiPudlakZane_1997_focs.pdf). It applies to the conjunction on the remaining inputs after separating required vertices. It does not require monotonicity. For fixed outputs the weaker bound with the full size logarithm follows from [Tal's spectral tail bound](https://doi.org/10.4230/LIPIcs.CCC.2017.15). Compare the hypotheses with [Filmus and Mossel](https://arxiv.org/abs/1507.02713) on harmonic polynomials. No assertion of priority follows from these comparisons.
* Lemma 4.1 needs unused inputs and a complex disk estimate. The small parameter $B$ must also multiply the tail. The rank example applies the lemma to the center alone. All other vertices collectively have exponentially small probability of an isolate.
* In Theorem 5.1 first condition only on the number of free coordinates and the number of fixed ones. The three completions must use a common random restriction. Discard restrictions with excessive depth only after representing the average over assignments of the fixed values. Check the signed second derivative sum for padded adaptive paths.
* In Lemma 5.2 compare the multi-switching arguments of [Håstad](https://doi.org/10.1137/120897432) and [Rossman](https://www.math.utoronto.ca/rossman/criticality-circuits.pdf). The number of gate lists is bounded using sorted indices, including repeated indices. The decoder restores witness values within each stage and actual values at its end. The adaptive variant records the question numbers and the answer history, which specifies the formula even when earlier questions use no new coordinates.
* Formula (6.1) is exact after averaging over independent leaf choices with replacement. Conditioning on a particular wiring need not give a binomial law. Choose the event for the averaged law before extracting one deterministic wiring. Formula (6.4) uses the reverse order of subtraction from Lemma 4.1. For bounded observation counts and diverging budget parameter, check the single two-sided output at the end of Section 6.

## What changed for circuits

The [earlier version](https://github.com/Dingmao-wx/random-no-three-in-line/blob/1b9f7efabc404ff457b077e0b5ef816c494f1245/manuscripts/report-laws/laws.pdf) used disjoint read-once formulas in the range $k\le N^{1-\delta}$. The new argument covers the gap to linear and larger output lists. When $S=N$ and $k=o(N)$ every strategy has vanishing advantage. When $S=N^2$, the order-one scale is $N/(\log N)^{2d-2}$. Divergence of the budget parameter is sufficient for distance tending to one. The theorem does not give exact constants at the transition or claim the converse for convergence to one.

## Relation to the grid paper

The [earlier report comparison](https://github.com/Dingmao-wx/random-no-three-in-line/blob/2a1c9cc823d2f02c091da6cac0aac59611f6b2e8/manuscripts/boundary-pairs/pairs.pdf#page=16) uses moment hypotheses at a smaller size and contains a related clique calculation. Its kernel and unchanged-edge argument are shared. The new total variation estimate needs no higher moments and works for all Boolean outputs. It does not replace the earlier one-sided comparison used for entropy. Check both papers for overlap before any submission. The general comparison and the circuit application do not use the grid asymptotics.

## Reproduction

Run `python -B manuscripts/report-laws/check_laws.py` with Python 3.10 or newer. The script checks the binomial coefficients and kernel bounds through $N=36$. It enumerates the 65,536 maps from three bits to two bits, tests (2.3) on every event via the positive mass of the signed excess, and checks the mixed difference cost against the squared resampling calculation at bias $1/3$. It also tests forced prefixes on all nonempty families of three-bit words in every order. This tests the witness step, not the entire exponential moment bound.

The table computes exact probabilities by counting assignments at each weight and uses rational arithmetic up to display. Its last column is the absolute mass of the residual in Lemma 4.1 divided by the absolute mass of the observed change. These are finite examples with additional unused inputs. The rank-four example tracks the center, and the clique and formula examples track the count. They check the sign and coefficient separately from the proof. They do not establish the stated asymptotics. Build the paper with three runs of `pdflatex -no-shell-escape -halt-on-error laws.tex` in manuscripts/report-laws.

Run `python -B manuscripts/report-laws/check_gates.py` for the new checks. They include 1,160 rational parameter choices for the transcript derivatives, encode/decode round trips for a fixed family of four width-two formulas on six inputs, and complete enumeration of 256 wirings for two AND gates on four inputs. For the event selected using the averaged law the mean signed advantage is 53/512 and the best is 1/8. The final table checks the sign of (6.4) for the template $F(x)=x^2$. The last column is the norm of the signed residual divided by the observed norm of the difference. All calculations before display are exact. The tests do not verify the general switching estimate.

## Lean scope

[Proofs](../lean/JointOutputs.lean) · [Hypotheses and statements](report-laws-statements.txt) · [Axioms](report-laws-axioms.txt)

* `from_reports` restricts a coupling to unchanged entries given its safe row and column masses. `move_comparison` transports the weight along those entries. `product_curvature` derives the analogue of (2.3) for two finite couplings satisfying these identities. `square_witness` supplies an integer mixed difference when an edge status changes.
* `spectral_sum` gives the factor four after the derivative expansion. `parseval` proves the finite weighted identity under orthonormality, and `local_formula` uses it under the diagonal generator identity. The construction of the full biased basis and its derivative action remain paper arguments.
* `forced_moment` gives the exponential moment under an average log gain and a probability budget per order. `coding_energy` derives the second moment estimate from that bound, a mass identity and the contribution from failing inputs. Its pointwise proof avoids tail integration. Constructing the forcing order and establishing reversibility for the resampling process remain paper steps.
* `curvature_sum` bounds the sum of absolute second derivatives given the score identity and zero signed sum. `decoding_bound` turns a left inverse on the bad set and a probability ratio into the finite counting inequality of Lemma 5.2. The decoder and advice count are still paper arguments. `fixed_wiring` extracts a fixed choice given a signed advantage for a single event. `centered_expansion` averages a scalar Taylor remainder given its pointwise bound and the first two centered moments. The wiring distribution, analytic bounds and limiting arguments are not formalized.
* These 27 results were checked using Lean 4.19.0, prebuilt pinned Mathlib and `--trust=0`. The complete slice comparison including its ends, the analytic extraction lemma and the circuit bounds have not been formalized. The related [earlier module](https://github.com/Dingmao-wx/random-no-three-in-line/blob/2a1c9cc823d2f02c091da6cac0aac59611f6b2e8/lean/SliceCurvature.lean) contains the finite mixture identity used in both papers.

With the dependencies installed run in the lean directory

~~~sh
lake build JointOutputs
lake env lean --trust=0 CheckJointOutputs.lean
lake env lean --trust=0 PrintJointOutputs.lean
~~~

## Finite product proof of the depth estimate

An alternative to differentiating the transcript law in Theorem 5.1 is implemented from `factor_loss` to `restriction_average`. Write $R=N\rho$, $a=r-R$, $b=B-(N-r)/2$ with $B$ the number of fixed ones, $s=|K-N/2|$ and $u$ the restricted depth. Use the slightly stronger good conditions $|a|\le R/2$, $|b|,s,u\le R/16$. For $x=N/2-B$ and a padded accepting path, every falling factor $x-h$ or $r-x-h$ in the numerator is at least $R/8$ since $h\le u$. For the two shifted counts the probability ratios to the central probability are

$$
X=\prod_i(1+z_i),\qquad Y=\prod_i(1-z_i),
\qquad |z_i|\le 16s/R\le1.
$$

Here $z_i$ is the shift divided by the central factor, with the sign determined by the answer. Thus $1-\sum_i z_i^2\le XY\le1$ and $(X+Y)/2\ge\sqrt{XY}\ge XY$. Multiplication by the central path probabilities and summation show that the central event probability exceeds the symmetric average by at most $256us^2/R^2$. Apply the same argument to the complementary event for the other sign.

On each bad restriction use the bound one. For the signed deficit $y$, the resulting pointwise estimate is

$$
R^2y\le 4a^2+256b^2+256s^2+16Ru+256us^2.
$$

The variance bounds are $\mathbb E a^2\le N$, $\mathbb E b^2,\mathbb E s^2\le N/4$. Independence gives $\mathbb E(us^2)=(N/4)\mathbb E u$. Consequently

$$
\mathrm{TV}(Q_{N/2},P)\le\frac{132+80\,\mathbb E u}{N\rho^2}.
$$

The Lean theorem `restriction_average` proves the weighted one-sided estimate with these moment bounds and the finite path representation `HasPaths` on the good set as hypotheses. To apply it, first condition on $r,B,s$ as in the paper. For infeasible triples take the original signed slice difference as $y$. Otherwise use the conditional event difference given the restriction. The exchangeability argument, construction of the path representation, moment identities for the random restriction and passage to total variation are supplied mathematically, not by Lean.
