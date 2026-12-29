# The cost of simulating sparse independent sets on repeated hypergraphs

[Paper](../manuscripts/motif-rates/motif-rates.pdf) · [TeX](../manuscripts/motif-rates/motif-rates.tex) · [Script](../manuscripts/motif-rates/check_motif.py) · [Transcript](motif-rates-check.txt)

### How to use the threshold

Fix a finite $r$-uniform hypergraph $F$ on $d$ sites. Sample $m$ disjoint copies at probability $p$ with $mp^r$ tending to a finite positive limit. Write $k=dmp$. A label specifies all site probabilities. Each component is a product, or a product restricted to total size $k$ in the fixed-size experiment. The target avoids the edges, using the corresponding base law.

Theorem 1.1 gives the least limiting rate $R=\lim(\log K)/k$ for vanishing total variation error. For each vertex choose a nonnegative random intensity with mean one, jointly supported on independent sets. Require the expected product for every distinct subset of two to $r$ sites to be at most one. Minimise the average of $\mathbb E[X_i\log X_i]$. The resulting threshold equals uniform hypergraph entropy exactly when an optimal random independent set satisfies the subset probability bounds on page 2.

* Complete uniform hypergraphs attain the entropy lower bound. The four-cycle has an extra cost $J(1/\sqrt 2)$ in nats per expected selected vertex.
* For $K_{a,a}$ ordinary entropy stays at $\log 2$. Theorem 1.3 proves growth of the threshold with leading term $(1-1/\sqrt2)\log a$, a further $\log\log a$ term and a constant. The sampling limit is taken before $a$ grows.
* Proposition 6.1 bounds the threshold from below using just a bound on the size of an independent set and the number of ordered pairs which can coexist.

### What to review

Theorem 2.1 describes the entire limiting error by translated Poisson laws. Count vectors include allowed as well as forbidden local patterns. A small number of copies with large inclusion probabilities can contribute arbitrary integer shifts, including after restriction to a fixed total. In the other direction the smaller moments can be completed by placing small masses on high intensities. Sections 3 and 4 prove both directions. Check the order of cutoffs, the treatment of forced bits, the comparison inside count fibres and the posterior weighting of component laws at fixed size.

This builds on the [matching calculation](../manuscripts/prediction/prediction.pdf). The general formula assumes disjoint copies of a fixed finite hypergraph. Applications to overlapping motifs or to the square grid at positive rate remain open. [Newman and Wigderson](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/HNW96/entropy.pdf) give the classical hypergraph entropy definition. [Liu, Xu and Chen](https://arxiv.org/abs/1010.3613) and [Cuff](https://arxiv.org/abs/1208.4415) provide related common information and synthesis settings. This comparison does not establish priority.

### Reproduction

Run `python -B manuscripts/motif-rates/check_motif.py` without optimisation. The script checks rational moment constructions and exact size reweighting. It detects an error if the unconditioned label weights are used at size four in the four-cycle example. It does not optimise the infinite mixture problem. Build the paper by running `pdflatex -no-shell-escape -halt-on-error motif-rates.tex` three times inside its folder.

### Lean verification

[Source](../lean/MotifRates.lean) · [13 theorem statements](motif-rates-statements.txt) · [Axioms](motif-rates-axioms.txt)

The result `Conditioning.MotifRates.hypergraph` proves the finite profile inequality of Proposition 6.1 for arbitrary finite vertex and probability spaces. Its inputs are the vertex means, nonnegativity, the bound on independent set size, independence of every positive support and the mixed pair bounds. It counts the ordered distinct pairs allowed by the hypergraph internally. The proof uses a tangent at two scales, a second moment bound for the mass outside a largest coordinate and weighted Cauchy–Schwarz. `finite_bound` can also use a direct aggregate budget.

The formalisation does not establish the finite support reduction for arbitrary probability measures, the simulation theorem, the sharp multipartite expansion or the asymptotic passage from the threshold to label counts. These remain mathematical arguments in the paper. To reproduce the checks, run in `lean/` with the pinned dependencies.

```sh
lake build MotifRates
lake env lean --trust=0 CheckMotifRates.lean
lake env lean --trust=0 PrintMotifRates.lean
```
