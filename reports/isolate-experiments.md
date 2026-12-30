# What pair degrees allow us to detect from isolated vertices

[12-page manuscript](../manuscripts/isolate-experiments/limits.pdf) · [Source](../manuscripts/isolate-experiments/limits.tex) · [Checks](../manuscripts/isolate-experiments/check_limits.py) · [Transcript](isolate-experiments-check.txt)

### How to apply the results

An experiment compares two states in this order. State zero generates independent bits with the true reporting probabilities. State one samples the vertices and reports those in no sampled triple. The sampling rule is held fixed in each comparison. Equivalence concerns simulating both states with a single randomized map in each direction.

1. Partition the independent sampling bits into blocks. In each block choose active vertices such that all their incident edges lie in that block. Bound the **sum** of the inactive reporting probabilities by a quantity tending to zero. Check $pb=o(1)$ for maximum active block size $b$. All sites, including the inactive ones, are observed.
2. For each possible report within a block compare its true probability $P$ to the corresponding independent probability $R$. Assign mass $(\sqrt P-\sqrt R)^2$ to the ratio $P/R$ and sum over outcomes and blocks. If total mass diverges the experiment separates perfectly. Otherwise weak limits of the finite measures on the compactified ratio axis determine all limits along convergent subsequences.
3. Theorem 1.1 gives stronger exclusions under $pb^2=o(1)$ for bounded maximum pair degree, and $pb^2\log N=o(1)$ for linear hosts. Section 4 gives matching constructions on connected triple systems. These use many inactive vertices, comparable degrees and at most three active vertices per block. The classification is subject to locality throughout.
4. For fixed sample size $m=Np$ also check $\max_j |V_j|\log m=o(N)$, using the full block sizes. In addition to the Bernoulli experiment take an independent normal observation with variance one in state zero and variance $1-\gamma$ in state one, where $\gamma$ is the limiting expected proportion of isolates. The construction for prescribed positive $\gamma$ adds isolated vertices and permits disconnection.
5. Theorem 5.1 works separately for general block reports. Its parameter is the proportion of size variance explained by the reports, normalized by $m$. For isolates Section 6 identifies this parameter to vanishing error with the expected fraction of isolated sites in the sample.

### Review map

* The classical statistical background includes [Janssen, Milbrodt and Strasser](https://doi.org/10.1007/978-1-4615-7261-9) on infinitely divisible experiments and [Arratia and Tavaré](https://arxiv.org/abs/1308.3279) on conditioning independent components. Section 2 is included for a proof in the binary setting. Priority for the structural results has not been established by an exhaustive review.
* Verify the link identification in Section 3 and the distinction between a sampled third vertex and a reported third vertex in Section 4. In Proposition 4.1 the three pair outcomes can give a Gaussian shift even though the triple outcome is forbidden.
* For Theorem 5.1 check the two-replica inversion, the near-zero and away-from-zero frequency bounds and the endpoint $v=1$. In Section 6 the predictor approximation is proved under the original report law. The count limit is checked again under fractional likelihood weighting.
* The grid application in Corollary 7.2 uses the positive finite transition proof and sample-size comparison in [the boundary manuscript](../manuscripts/boundary-pairs/pairs.pdf). No other theorem depends on that manuscript. The five-affinity test rules out **two-way** simulation by the stated bounded pair degree class. It does not provide a negative result for all bounded pair degree hosts.

### Reproduction

Run `python -B manuscripts/isolate-experiments/check_limits.py` with Python 3.10 or later. This checks the finite block marginals and exact-subset lower bounds with rational arithmetic, constructs four small connected hosts and checks the two-copy identities on a sample space of 27 bits by convolution. The last four rows are a high-precision numerical illustration. They do not prove the limit. In the manuscript directory run `pdflatex -no-shell-escape -halt-on-error limits.tex` three times.

### Lean verification scope

[Source](../lean/IsolateExperiments.lean) · [Statements](isolate-experiments-statements.txt) · [Axiom trace](isolate-experiments-axioms.txt)

The Lean file focuses on the sign computation for Theorem 7.1. It defines the coefficients as a linear functional of five values at integer indices (for the affinities at $j/6$). It proves the scalar identities for the Gaussian shift and finite Poisson ratios, the sign for ratios at least one and the strictly negative value at the target. It also proves nonnegativity of the variance correction integral for every $u>0$ and $0<d\le1/4$, including integrability and the change of variables on the positive half-line. The two-scale inequality gives the bound with denominator 80, which implies the required bound with denominator 300.

The replica identity checks finite summation after conditioning probabilities are supplied. It does not establish the joint local limit. The conversion of fractional affinities to the integral, the probabilistic limit theorems, the hypergraph constructions at arbitrary size and the grid application remain paper proofs.

From the lean directory run

~~~sh
lake build IsolateExperiments
lake env lean --trust=0 CheckIsolateExperiments.lean
lake env lean --trust=0 PrintIsolateExperiments.lean
~~~
