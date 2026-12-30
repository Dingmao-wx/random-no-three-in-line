# Beyond the Poisson limit for isolates in induced hypergraphs

[29-page draft](../manuscripts/isolate-expansion/expansion.pdf) · [Source](../manuscripts/isolate-expansion/expansion.tex) · [Exact audit](../manuscripts/isolate-expansion/check_expansion.py) · [Output](isolate-expansion-check.txt)

## Arbitrary vertex degrees

[Theorem 1.4](../manuscripts/isolate-expansion/expansion.pdf#page=3) · [Proof in Sections 10–12](../manuscripts/isolate-expansion/concentration.tex) · [Exact checks](../manuscripts/isolate-expansion/check_cumulants.py) · [Output](isolate-expansion-cumulants-check.txt)

Allow degree zero, highly unequal intensities and bounded expected isolate count, including a mean tending to zero. Assume a simple uniform host of fixed rank $q+1\ge3$, bounded pair degrees and $Np^q\asymp\log N$. The following recipe works for either sampling rule.

1. Compute joint isolation probabilities through order $q$ by Section 2. Give repeated lists factorial moment zero. Keep them in the partition cumulants, including the negative diagonal at order two.
2. Form the signed convolution exponential $\mathcal A_q$ of those factorial cumulants. With the Poisson reference law $\Pi$ at the true intensities, subtract $\Pi\mathcal E$ as defined on page 3. Each edge has weight equal to the product of its one-site probabilities. The resulting total absolute error is at most $O((\log N)^C/N)$ for some fixed $C$.
3. To decide if the subtraction can be omitted at precision $o(1/m)$, use the degree sum in Theorem 1.4. Equivalently check this accuracy for the void probability of $\mathcal A_q$. Corollary 12.1 identifies the largest possible omission error. It has order $T/m$ exactly when some fixed $c$ leaves at least a constant times $p^{-2}$ edges among vertices with $p^q d_x\le c$.

This test concerns the specified truncation. The void probability alone does not certify arbitrary approximations. The expansion is less sparse than Theorem 1.1 and it need not be nonnegative.

### Where to check the proof

* Lemma 10.1 first cancels disconnected families, then sums over optional factors in a fixed exploration. Inspect the use of conditional endpoint weights for a partly exposed tree. Each new slot must be charged only once.
* In Section 11.2 check the Boolean indicator expansion after identifying repeated forbidden sets. The truncation of singleton extensions can fail on a list. Section 11.4 bounds the total weight of such lists.
* In Section 11.3 the power $t-\lfloor t/q\rfloor$ is subadditive. When $q$ new slots occur all at once, a soft interaction gains an extra power by choosing two new anchors before the original edge at the root. A hard exclusion can lack that gain.
* In Section 11.1 check the moment recursion (55) and the number of derivative factors at each power of $1/m$. In (60) check the saving from starting the exploration at a log interaction or at a shortest incidence cycle.

Run `python -B manuscripts/isolate-expansion/check_cumulants.py` from the repository root. It compares factorial generating functions with partition inversion including repeated labels. It also checks the sign from changing one full-edge moment, the cubic coefficient and a finite model of the greedy exploration. It does not test asymptotic rates.

## Hypertree corrections

[Theorem 1.5](../manuscripts/isolate-expansion/expansion.pdf#page=4) · [Rooted series](../manuscripts/isolate-expansion/expansion.pdf#page=27) · [Python implementation](../manuscripts/isolate-expansion/check_hypertrees.py) · [Output](isolate-expansion-hypertrees-check.txt)

Under (10), for a fixed positive integer $j$, retain $qj$ factorial cumulants. The missing term at precision $o(m^{-j})$ is $(-1)^j\Pi\mathcal T_j$. A tree is a family of $j$ distinct edges whose bipartite incidence graph is a tree. Weight each vertex once. In the coefficient at zero the sign becomes $(-1)^{(q+1)j+1}$. All these errors refer to fixed orders. No estimate uniform in growing $j$ is claimed.

Given the exact site weights and edge lists, the recursion (61) approximates $Z_j$ with additive error $O_j(p^{j(q-1)+1})$. For avoidance of a subset, zero out all weights outside it. Keep the original sampling law. For fixed rank and order this takes linearly many arithmetic operations in the input size per query, excluding computation of the site weights and lower cumulants. The output allows repeated labels and is an upper bound for the injective sum, even on small examples.

Run `python -B manuscripts/isolate-expansion/check_hypertrees.py` from the repository root. To reuse the implementation run the following from `manuscripts/isolate-expansion/`. The example computes only a coefficient with illustrative rational weights.

~~~python
from fractions import Fraction
from check_hypertrees import rooted_mass
weights = [Fraction(1, 20)] * 5
edges = [(0, 1, 2), (0, 3, 4)]
approx_Z2 = rooted_mass(weights, edges, 2)[2]
~~~

### Comparison with earlier methods

[Féray, Proposition 5.8](https://arxiv.org/pdf/1605.03836#page=22) relates quasi-factorisation to small cumulants for weighted graphs. [Jansen](https://arxiv.org/abs/1807.10725) treats cluster expansions for Gibbs point processes with nonnegative pair interactions. Here we permit hard exclusions and group positions with large common links, then bound the sum over labels through logarithmic order. The connected-family sum for exclusion factors is the usual chromatic inclusion-exclusion on a hypergraph, as in [Trinks](https://arxiv.org/abs/1209.5069). [Bedini, Caracciolo and Sportiello](https://arxiv.org/abs/0802.1506) study tree generating functions on complete hypergraphs. The specific claims to audit here are the isolate expansion with both sampling rules, the suppression of all other families at order $qj+1$, the repeated-label error in (62) and the common sharpness criterion. This comparison does not establish priority.

## Applying the sparse expansion

1. Use a simple fixed $(q+1)$-uniform host, $q\ge2$ fixed, on $N$ vertices. Its pair degrees must be uniformly bounded and its minimum vertex degree at least $bN$ for a fixed $b>0$. At expected sample size $m$ put $p=m/N$ and $T=Np^q$. Require $T$ of order $\log N$ and expected isolate count bounded above and away from zero. For a one-site test of the latter, sum $p\exp(-d_x p^q)$ over the vertices by Lemma 2.2.
2. For higher ranks check (2), the diffuseness inequality, which is automatic in the regular case. Form the graph (4) using the number of *identical sets* shared between two links. This differs from the common-neighbour matrix in (3).
3. Start with independent Poisson variables of the correct isolate means. For each connected set of two through $q$ vertices in that graph use its joint isolation probability in the exponential in (5). One can instead use the positive component process of Theorem 1.1. The additional pair term is signed and has different coefficients under independent and fixed-size sampling. Section 2 computes the required probabilities from finite expansions of log avoidance and a change of sampling rule.
4. Under regularity use Corollary 1.3 for the leading count error and the spectral test. A small nonconstant eigenvalue alone does not control the effect of identical links. Use the exact means in the reference law, even when computing the error coefficients from asymptotic means.

## What to audit

* **Lemma 2.2.** The coefficient functional has a negative centred second moment. Check the linear and quadratic terms after changing to Euler derivatives. They give the residual $-1/m$ in the fixed-size count coefficient.
* **Lemma 3.1.** A third constraint can fit inside the union of two intersecting links. Inspect the two counts for repeated and new anchor labels. Using only the number of intersecting pairs can miss a short mixed pattern.
* **Lemma 3.2 and Section 4.** For a partition of $s$ slots into $s-a$ blocks, the indicated short-set charge is paid only after multiplication by a factor of order $p^a$ up to polylogarithms. Check that the summation allows repeated labels between blocks in the exponential and removes those repetitions at the claimed cost.
* **Section 5.** Compare the full correction with its count projection. At the finer scale, condition on the count and remove the actual one-site marginals. These are different operations.
* **Section 6.** The necessity example rules out deleting the last term with the rest of this expansion fixed. It gives no impossibility result for other ways to describe a group of coincident links.

The [earlier work on prediction](../manuscripts/linear-paths/linear-paths.pdf) asks for conditional future lifetimes. The [boundary article](../manuscripts/edge-law/edge-count.pdf) treats a different unbounded-codegree geometry. The bounded pair-degree assumptions exclude the full collinear-triple host. Sections 7–9 treat it under separate hypotheses. The deterministic extremal problem remains open in this work.

Run `python -B manuscripts/isolate-expansion/check_expansion.py` from the repository root. The script compares 2,203 fixed-size joint probabilities with explicit subset enumeration. It also checks mixed coefficients, the three-class example and the lifted designs for $q=2,3,4$. These are exact finite identities. The asymptotic results remain research claims for independent review.

## Long lines and prescribed sites

[Section 7](../manuscripts/isolate-expansion/expansion.pdf#page=12) · [Grid application](../manuscripts/isolate-expansion/expansion.pdf#page=17) · [Direction formula](../manuscripts/isolate-expansion/expansion.pdf#page=20) · [Checks](../manuscripts/isolate-expansion/check_lines.py) · [Output](long-lines-check.txt)

For triples within lines meeting pairwise in at most one site use (20)–(22) **in place of** the hypotheses for bounded pair degrees. These conditions allow line lengths of order $1/p$. They control the largest site weight, row sums and transverse intersections. A pair on a long line contributes the full joining factor (23). Two transverse lines contribute the product of their responses at the shared site. The change to fixed sample size subtracts a rank-one term off the diagonal and also changes the reference intensity.

* Theorem 7.1 gives a signed expansion of the entire labelled law with error $O(m^{-1-\eta})$ for some $\eta>0$, including a count weight. Inspect the conditional probability of two occupied blocks in Lemma 7.2, especially the two terms from the opposing anchors. Corollary 7.3 gives a relative product of joining factors for specific ordered prefixes at counts up to a small constant times $\log m$.
* Theorem 8.1 in the square-grid extinction window gives a relative formula for the probability of **each** admissible isolate set of size up to $n^{1/2-\epsilon}$. The weights for the two experiments are different. At fixed size (38) first pays for selecting the anchors and clearing their joining lines, then uses the rate among the remaining free sites. The relative extension formula for a prescribed ordered prefix of size $k$ at count $j$ assumes $k^2j\le n^{1-\epsilon}$ as well.
* Corollary 9.1 identifies alignment probabilities for the pair. The limiting multiplier $e^t/(1+t)^2$ is smallest at $t=1$ and equals $e/4$ there. Here $t$ is the limiting expected occupancy of the **full line** apart from the two sites. The [boundary article](../manuscripts/edge-law/edge-count.pdf) instead studies the number of lattice sites on the **segment**. It supplies the one-site estimates used in Sections 8 and 9. Check the projection of the exceptional corner region separately for nonaxial slopes.

The proof uses the merging and small-slice differences from the [boundary paper](../manuscripts/edge-law/edge-count.pdf) and the [earlier rare-count estimates](../manuscripts/slices/slices.pdf) as methodological antecedents. The latter give a wider range for counts in a total variation description of the ordered list. A total variation estimate alone cannot give the pointwise likelihood bounds here.

Run `python -B manuscripts/isolate-expansion/check_lines.py` from the repository root. The finite verification compares two ways of computing isolate inclusion probabilities and the price of clearing joining lines in every sample size for one through three admissible anchors on the 3 by 3 and 4 by 4 grids. It verifies the lower product bound, the two-anchor joining factor, multiway merge inequalities and binomial score identities. The asymptotic estimates require independent review.

## Lean scope

[Module](../lean/IsolateExpansion.lean) · [Statements](isolate-expansion-statements.txt) · [Axiom report](isolate-expansion-axioms.txt)

The first two lemmas check the negative quadratic moment and the cross term in the fixed-size log shift. The two decompositions separate the same interaction from the two count coefficients. The finite weighted results give the Gram identity, the common-neighbour row mean and the fixed-size row mean for symmetric matrices with constant weighted row sums.

For Corollary 1.3 take U to be the centred codegree matrix divided by N. In the spectral lemmas the Gram matrix is U times its transpose, hence R/N in the manuscript notation. The lower bound uses an eigenvector with unit squared norm and the entry cap B²/N for this Gram matrix. The upper bound takes the squared operator inequality as input and uses Cauchy–Schwarz twice. The module proves the finite inequalities for these inputs. It assumes the spectral data and does not prove the asymptotic expansion, the coefficient extraction estimates or the component approximation.

Inside `lean/` with the pinned dependencies run

~~~sh
lake build IsolateExpansion
lake env lean --trust=0 CheckIsolateExpansion.lean
lake env lean --trust=0 PrintIsolateExpansion.lean
~~~

### Lean checks for long lines

[Module](../lean/LongLineIsolation.lean) · [Statements](long-lines-statements.txt) · [Axiom report](long-lines-isolation-axioms.txt)

The second module checks the joining ratio and the line contribution to the score. For a finite law on the number Z of occupied neighbour blocks, `merge_bounds` gives two bounds on the difference of success probabilities, before division by the denominator in (29). The proof covers simultaneous hits of three or more blocks. The theorem `joining_limit` proves convergence of the exact factor to exp(t)/(1+t)² along any sequence of integer lengths with rates below one tending to zero and expected occupancies tending to a nonnegative t. Finally `strict_minimum` and `multiplier_at_one` prove the unique minimum at one. They do not prove the probabilistic reduction to this factor, the uniform estimates over lists, or the projection limits.

~~~sh
lake build LongLineIsolation
lake env lean --trust=0 CheckLongLineIsolation.lean
lake env lean --trust=0 PrintLongLineIsolation.lean
~~~

### Lean checks for arbitrary vertex degrees

[Module](../lean/WholeEdge.lean) · [Statements](isolate-expansion-cumulants-statements.txt) · [Axiom report](isolate-expansion-cumulants-axioms.txt)

The third module proves ten statements. The cubic identity checks the improvement in Lemma 2.2. Three integer inequalities control the exponent paid over all exposure steps. The optional-factor identity sums an entire class after a fixed exploration. The sign lemma is the contribution at zero of a negative whole edge. The pair sum uses the cap on the number of edges assigned to each ordered pair and a bound on the remaining vertex factors. The perturbation bound applies a uniform relative error in log weights to a finite product.

The theorem `void_test` takes the two scaled error inequalities and a vanishing remainder as inputs. It proves that vanishing of the void error is equivalent to vanishing of the labelled error and the edge mass at that scale. The theorem `core_iff` deduces the positive lower-bound criterion in Corollary 12.1 from two estimates on the normalized weights, including a tail uniform in the degree threshold. The generation of the connected families, uniform coefficient estimates, exceptional-list bounds and the full asymptotic laws still need independent mathematical review.

~~~sh
lake build WholeEdge
lake env lean --trust=0 CheckWholeEdge.lean
lake env lean --trust=0 PrintWholeEdge.lean
~~~

### Lean checks for the hypertree correction

[Module](../lean/Hypertree.lean) · [Statements](isolate-expansion-hypertrees-statements.txt) · [Axiom report](isolate-expansion-hypertrees-axioms.txt)

The fourth module proves twelve results in three groups.

* **Section 10.** In `Rooted`, the distinguished slot is implicit. The other slots in its partition cell form a subset U. The functions m and a are moments without and with the distinguished slot. For m(∅) = 1, `rooted_unique` proves uniqueness of the solution k of the resulting subset recursion. Given factorization of both moments across a fixed cut, `restricted_root` and `cut_cancellation` show that k vanishes on lists reaching the other side. If this factorization holds for every enabled subfamily and the evaluations of k are subset sums of coefficients, `coefficient_zero` and `disconnected_support` give cancellation coefficient by coefficient. No division by a moment is needed.
* **Section 11.** For $f(i)=(m)_i/((N)_i p^i)$, where the parentheses denote falling factorials and $m=Np$, one has $(m-ip)f(i+1)=(m-i)f(i)$ for $i<N$. Starting from just this identity, `transport_diff` proves the recurrence for the forward differences at every shift $i$ with $i+h<N$. The special case at zero is `centered_recurrence`. By linearity, applying the h-th difference to the moments of $u/p$ at zero gives the moment of $(u/p-1)^h$. This identification and the Taylor estimates are in the paper.
* **Sections 11.3 and 11.5.** `cost_bound` and `strict_transfer` check the integer cost and the strict excess for positive transfer order, assuming at most $2a-1$ fresh slots have free first choices. For a finite collection of steps adding $qj$ slots, `whole_step` and `strict_exploration` turn one strict inequality into an extra integral power, given the per-step bounds. The identity `tree_sign` combines the signs from the edge factors and the empty coefficient.

These checks leave the expansion into interactions, verification of the cut and exposure hypotheses, classification of equality cases, rooted series enumeration and asymptotic error estimates to the mathematical proof.

~~~sh
lake build Hypertree
lake env lean --trust=0 CheckHypertree.lean
lake env lean --trust=0 PrintHypertree.lean
~~~
