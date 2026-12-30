# Which extinction profiles occur in induced hypergraphs?

[Manuscript](../manuscripts/spectrum/spectrum.pdf) · [Source](../manuscripts/spectrum/spectrum.tex) · [Exact checks](../manuscripts/spectrum/check_spectrum.py)

## Using the classification

Fix a sequence of finite host hypergraphs of rank at most $r+1$. Sample vertices with $p\to0$, $m=Np\to\infty$ and a mean isolate count tending to a finite positive number. Theorem 1.1 classifies subsequential mean profiles in windows of width $m/\log m$ for independent sampling and uniform sampling. The profile is a positive mixture of $e^{-bu}$ with rates in $[0,r]$. Theorem 1.2 couples a rate to a logarithmic cost $a$, with $a\le b\le ra$ and $0\le a\le1$. Section 5 constructs connected simple uniform hosts realising any such joint intensity.

* To identify the mixing measure from the host, count the absent vertices whose individual addition would destroy each current isolate. Multiply by $-\log(1-p)/\log m$ in independent sampling. Weight each isolate equally in the expected point measure. This is different from averaging the empirical distribution after dividing each sample by its realised count.
* For conditional prediction, assign one clock per absent vertex, shared among all isolates it destroys. Theorems 4.1 and 4.2 control the entire forward path in expected conditional total variation. In a fixed ordering use rate $1/(N-k)$ per rank and inspect only at integer steps.
* For independent predictions, Theorem 4.3 compares the probability of retaining no later isolates after fair thinning with the initial independent-clock formula. Asymptotic agreement at one fixed positive time is necessary and sufficient. A Poisson limit for the initial rates and one compatible Poisson count limit suffice by Corollary 4.4.
* The classification concerns means. The complete bipartite example on page 8 has a positive limiting mean but the count converges in probability to zero.

## A single void probability

[Section 6](../manuscripts/spectrum/entrance.tex) goes beyond the classification of the mean. Work along a sequence with a convergent intensity of the initial location and rate marks. Assume its rate marginal has no atom at zero. Equivalently, the limiting mean curve tends to zero as the window coordinate tends to positive infinity.

* Theorem 6.1 gives a lower bound of $e^{-\lambda}$ on the limiting probability of seeing no isolate, in the sense of a lower limit. Convergence to this value at one time forces the marked Poisson limit on every bounded window. The upper bound $\lambda^2+o(1)$ on the second factorial moment at that time also suffices.
* Theorem 6.2 allows random directing measures if the conditional independent prediction test holds. The proof uses rare thinning from an earlier time, related to [Kallenberg's thinning limits](https://doi.org/10.2307/3212440). Positive association of the random mixing measure is needed to rule out random compositions at fixed mass. It follows here by bounding the increases due to one newly sampled vertex. The proof does not assume that the isolate count is monotone.
* Proposition 6.3 bounds the variance of a clipped part of the early intensity at finite size. [Three examples](../manuscripts/spectrum/spectrum.pdf#page=15) show what fails with a zero rate, with shared deaths and with a random directing mass. The Poisson conclusion concerns weak convergence of marked records. The clock approximation concerns expected conditional total variation on the actual labelled path.

The [exact test](../manuscripts/spectrum/check_entrance.py) uses independent fair bits at the earlier time and a second fair inclusion round. It checks the old-isolate void bound and the birth correction, the squared covariance inequality and the variance bound on every simple graph on five vertices. Run `python -B manuscripts/spectrum/check_entrance.py` and compare the [transcript](spectrum-entrance-check.txt).

## Proof dependencies

Sections 1–6 contain the proofs of the classification and prediction results. The proof of Lemma 2.1 adapts the [PPZ coding argument](https://courses.cs.washington.edu/courses/cse599i/24sp/papers/PaturiPudlakZane_1997_focs.pdf) to biased bits. Its comparison with the [small-minterm threshold bound](https://arxiv.org/abs/1312.2432) is on page 3. The lower entropy bound is the monotone biased edge-isoperimetric inequality. The clock model uses classical multivariate exponential shocks. The manuscript cites these separately. No priority claim is made for the general results pending independent literature review.

Section 7.1 uses the signed inversion from [uniform slices](../manuscripts/slices/slices.pdf). Section 7.2 uses the static estimates of [the boundary paper](../manuscripts/edge-law/edge-count.pdf), without using its Section 6. The conclusion there applies in a bounded extinction window. It does not establish the longer prediction range studied in [the grid path paper](../manuscripts/clocks/clocks.pdf).

## Reproduction

From the repository root run `python -B manuscripts/spectrum/check_spectrum.py` with Python 3.10 or later. The [expected transcript](spectrum-check.txt) covers all 167 antichains of nonempty subsets of a four-element set, all 512 shared-clock incidence patterns on three isolates and three potential killers, and all 1,024 triple systems on five vertices. The last check uses every ordering, prefix size three and two subsequent steps. It checks missed first losses and births before replacing permutation positions by clocks. These finite checks do not prove the asymptotic theorems.

Run `pdflatex -no-shell-escape -halt-on-error spectrum.tex` three times from the manuscript directory. The paper uses no external figures.

## Finite formalisation of Theorem 4.3

[Lean source](../lean/IsolationSpectrum.lean) · [18 statements](spectrum-statements.txt) · [Axiom report](spectrum-axioms.txt)

In the finite model each list entry is independently silent with probability q. For the hypergraph interpretation take a list containing each absent vertex once. The finset passed to the recursive expectation records vertices whose clocks have rung. A set D corresponds to one isolate, which survives exactly when no vertex in D has rung.

The proof derives positive association by induction on the list. For any distinguished pair D, E and any finite set R indexing the remaining isolates, `bounded_test` lower bounds the gap between the joint fair-thinning probability and the product of its marginals by

$$2^{-|R|-2}\big(q^{|D\cup E|}-q^{|D|+|E|}\big).$$

Here D and E are subsets of the clock list and each clock occurs once. The Lean statement counts hits in a general list. The theorem `shared_strict` proves strictness when a shared clock is present and $0<q<1$. The continuous-time comparison, truncation and limiting equivalence of Theorem 4.3, the exposure bound, classification and construction still require the manuscript proofs.

Run in the Lean directory with the pinned dependencies available.

~~~sh
lake build IsolationSpectrum
lake env lean --trust=0 CheckIsolationSpectrum.lean
lake env lean --trust=0 PrintIsolationSpectrum.lean
~~~

## Finite formalisation of Section 6

[Lean source](../lean/IsolationEntrance.lean) · [15 statements](spectrum-entrance-statements.txt) · [Axiom report](spectrum-entrance-axioms.txt)

The functions in this module are real observables of independent Bernoulli bits, with an arbitrary finite list of parameters in $[0,1]$. The recursive energy is the sum over coordinates of $p_i(1-p_i)$ times the expected squared positive change upon setting that bit to one. The proof splits on the first bit, computes the covariance of the two conditional means and uses Jensen on their positive changes.

For every $t\ge0$, `balance_nonneg` proves

$$2t\,\operatorname{Cov}(F,G)+t^2(\operatorname{Var}(F)+\operatorname{Var}(G))+\mathcal E_+(F)+\mathcal E_+(G)\ge0.$$

This is the symmetric quadratic consequence of (6.7) needed for positive association in the limit. The formal proof derives it directly. The theorem `clipped_variance` gives the variance inequality of Proposition 6.3 for nonnegative parts $x,y$ clipped at a nonnegative level $a$, assuming a bound $Q$ on their combined energy. In the application $a$ is the mean of $x+y$.

The hypergraph verification of the energy hypothesis, the estimate of the mean absolute deviation by the void probability, and the process limits remain manuscript arguments.

~~~sh
lake build IsolationEntrance
lake env lean --trust=0 CheckIsolationEntrance.lean
lake env lean --trust=0 PrintIsolationEntrance.lean
~~~
