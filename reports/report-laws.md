# Joint Boolean outputs on a slice and on the cube

[Paper](../manuscripts/report-laws/laws.pdf) · [Source](../manuscripts/report-laws/laws.tex) · [Checks](../manuscripts/report-laws/check_laws.py) · [Output](report-laws-check.txt)

## Using the comparison

Start with a deterministic function of a subset of $N$ coordinates, written as a list of Boolean outputs. Compare independent inputs of common bias $p=m/N$ with uniform inputs having exactly $m$ ones. Any statistic or randomized postprocessing of that list inherits the total variation bound. The inputs may overlap arbitrarily across outputs.

1. **An arbitrary list.** Under the independent law compute the sum, over outputs, of the mean square of the conditional resampling sensitivity in (3.1). Divide by $\min(m,N-m)$ and apply the universal constant in Theorem 1.1. For a given input and output, sum the probabilities of a change on redrawing each coordinate before squaring. The constant is not optimized.
2. **Isolates.** For rank at most $r+1$ and $1\le m\le N/2$, use the conditional probabilities of isolation given presence, or just $h$, the independent mean number of isolates. For fixed rank, $h=o(m)$ suffices even if the individual reports have strong dependence. There is no restriction on the growth of $N$ relative to $m$. Formula (3.2) also covers lists of connected components of a specified order.
3. **Shallow circuits.** For even $N$, fixed depth $d\ge2$, $k\le N^{1-\delta}$ for fixed $\delta>0$ and at most $N^a$ gates for fixed $a\ge1$, the optimal total variation distance at the middle slice has order $k(\log N)^{2d-2}/N$. The decision after seeing $k$ bits need not be a small circuit. Only the upper bound is asserted outside that range of output counts.

## Independent review priorities

* In (2.3) the weight is the product of the two proportions of unchanged moves. Check which endpoint supplies the deletion proportion and which supplies the addition proportion. When one direction always changes, the weight vanishes. A nonzero mixed difference must occur in a single output on a square where a move status changes.
* In (2.4) retain the unweighted test away from the center. Check the two geometric sums, the four possible crossing indices, and (2.7). An additive binomial tail could swamp a tiny report probability.
* Lemma 3.1 uses the forced-coordinate idea of [Paturi, Pudlák and Zane](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/PaturiPudlakZane_1997_focs.pdf). It applies to the conjunction on the remaining inputs after separating required vertices. It does not require monotonicity. At the middle slice the circuit upper bound uses [Tal's spectral tail bound](https://doi.org/10.4230/LIPIcs.CCC.2017.15). Compare the hypotheses with [Filmus and Mossel](https://arxiv.org/abs/1507.02713) on harmonic polynomials. No assertion of priority follows from these comparisons.
* Lemma 4.1 needs unused inputs and a complex disk estimate. The small parameter $B$ must also multiply the tail. The rank example applies the lemma to the center alone. All other vertices collectively have exponentially small probability of an isolate.
* In Section 5 verify that the number of leaves allows disjoint copies. The top exponent uses a factor $1/2$ for a nonzero second derivative. The case of bounded $k$ uses the expected fraction of positive outputs. Growing $k$ requires the second derivative of the entire binomial law.

## Relation to the grid paper

The [earlier report comparison](https://github.com/Dingmao-wx/random-no-three-in-line/blob/2a1c9cc823d2f02c091da6cac0aac59611f6b2e8/manuscripts/boundary-pairs/pairs.pdf#page=16) uses moment hypotheses at a smaller size and contains a related clique calculation. Its kernel and unchanged-edge argument are shared. The new total variation estimate needs no higher moments and works for all Boolean outputs. It does not replace the earlier one-sided comparison used for entropy. Check both papers for overlap before any submission. The general comparison and the circuit application do not use the grid asymptotics.

## Reproduction

Run `python -B manuscripts/report-laws/check_laws.py` with Python 3.10 or newer. The script checks the binomial coefficients and kernel bounds through $N=36$. It enumerates the 65,536 maps from three bits to two bits, tests (2.3) on every event via the positive mass of the signed excess, and checks the mixed difference cost against the squared resampling calculation at bias $1/3$. It also tests forced prefixes on all nonempty families of three-bit words in every order. This tests the witness step, not the entire exponential moment bound.

The table computes exact probabilities by counting assignments at each weight and uses rational arithmetic up to display. Its last column is the absolute mass of the residual in Lemma 4.1 divided by the absolute mass of the observed change. These are finite examples with additional unused inputs. The rank-four example tracks the center, and the clique and formula examples track the count. They check the sign and coefficient separately from the proof. They do not establish the stated asymptotics. Build the paper with three runs of `pdflatex -no-shell-escape -halt-on-error laws.tex` in manuscripts/report-laws.

## Lean scope

[Proofs](../lean/JointOutputs.lean) · [Hypotheses and statements](report-laws-statements.txt) · [Axioms](report-laws-axioms.txt)

* `from_reports` restricts a coupling to unchanged entries given its safe row and column masses. `move_comparison` transports the weight along those entries. `product_curvature` derives the analogue of (2.3) for two finite couplings satisfying these identities. `square_witness` supplies an integer mixed difference when an edge status changes.
* `spectral_sum` gives the factor four after the derivative expansion. `parseval` proves the finite weighted identity under orthonormality, and `local_formula` uses it under the diagonal generator identity. The construction of the full biased basis and its derivative action remain paper arguments.
* `forced_moment` gives the exponential moment under an average log gain and a probability budget per order. `coding_energy` derives the second moment estimate from that bound, a mass identity and the contribution from failing inputs. Its pointwise proof avoids tail integration. Constructing the forcing order and establishing reversibility for the resampling process remain paper steps.
* These 15 results were checked using Lean 4.19.0, prebuilt pinned Mathlib and `--trust=0`. The complete slice comparison including its ends, the analytic extraction lemma and the circuit bounds have not been formalized. The related [earlier module](https://github.com/Dingmao-wx/random-no-three-in-line/blob/2a1c9cc823d2f02c091da6cac0aac59611f6b2e8/lean/SliceCurvature.lean) contains the finite mixture identity used in both papers.

With the dependencies installed run in the lean directory

~~~sh
lake build JointOutputs
lake env lean --trust=0 CheckJointOutputs.lean
lake env lean --trust=0 PrintJointOutputs.lean
~~~
