# Independent lifetimes on regular linear hypergraphs

[Research draft](../manuscripts/linear-paths/linear-paths.pdf) · [Source](../manuscripts/linear-paths/linear-paths.tex) · [Finite Lean comparisons](../lean/PairScore.lean) · [Python calculator](../manuscripts/linear-paths/pair_score.py)

## What information does a prediction retain?

Reveal a uniform random order of the vertices of a fixed host up to rank $m$. Given that full prefix, predict the exact labelled sets of isolated vertices at **every** future rank. A predictor can choose a different distribution for each vertex's whole path. It must draw those paths independently, conditional on the prefix. Alternatively track only the lifetimes of the isolates already present. Theorem 1.1 gives the same criterion for vanishing mean conditional total variation error for both tasks.

The earlier [clock paper](../manuscripts/clocks/clocks.pdf) handles the square grid and supplies sufficient conditions and a cut-based obstruction on linear hosts. The present draft resolves the gap in those linear-host conditions within its parameter range. The square-grid hypergraph of all collinear triples has edges meeting in two vertices. The new linear-host criterion does not apply to it.

## How to use the criterion

1. Check that the host is $D$-regular, all edges have the same fixed size $r\ge3$, and no pair occurs in two edges. Write $q=r-1$, $p=m/N$, $d=qD$. Along the sequence require $Dp^q\asymp\log N$ and $p\log N\to0$.
2. Compute the neighbourhoods $B_x$ in the ordinary graph joining vertices in a common edge. Set $A_{xy}=N|B_x\cap B_y|/d^2$ and average $\phi(A_{xy})=(A_{xy}-1)^2/(1+A_{xy})$ over distinct pairs to get $\beta$.
3. Set $\mu=m(1-p^q)^D$, $h=dp^{q-1}/N$, $\kappa=Nh^2$. Examine the scale
$$
s=\mu^2h\left(\beta+\frac{1}{1+\kappa}\right).
$$

If $s\to0$, the product of the conditional single-site laws works. See the [interval sampler](../manuscripts/clocks/site_intervals.py) for drawing these paths. When $\liminf s>0$ even the best product has error bounded below with high probability. When $s\to\infty$ the optimal error tends to one. The numerical value of $s$ at one size is **not** a probability or an error bound.

| Host sequence | Scale up to constant factors |
|---|---|
| Steiner triple systems | $\mu^2/m$ |
| A Steiner system on $k$ classes expanded by Latin squares of order $t$, both diverging | $(\mu^2/m)(1+\log N/k^3)$ |
| Fixed $r\ge4$ | $\mu^2\log N/m$ |

In a Steiner triple system, $m^2/N=(\log N+\log\log N)/2+v+o(1)$ gives $s\to e^{-v}/\sqrt2$. The optimal distance at fixed $v$ remains open.

## Why observed pairs matter

Let $C$ count unseen vertices whose next arrival kills both members of an observed pair of isolates. Under the true law the probability of that joint loss at the next step is exactly $C/(N-m)$. Independent clocks of hazard $h$ would assign $h^2$. With $X=C/\kappa$ their ratio is $X/(1-p)$. The deterministic graph contributes a bias through $A_{xy}$, and the random prefix contributes fluctuations even when all codegrees are nearly equal. Both contribute to $\phi(X)$.

The upper bound compares the square roots of pair probabilities. The lower bound weights observed simultaneous losses by $g=(X-1)/(X+1)$. The identities $g(X-1)=g^2(1+X)=\phi(X)$ control the mean difference and variance on the same scale. A preliminary test detects large changes of single-site distributions. The remaining oversized forecast entries are removed from the statistic under both laws.

## Reproduce the finite checks

Run from the repository root with Python 3.10 or later, standard library only.

```sh
python -B manuscripts/linear-paths/check_pairs.py
```

[Source of checks](../manuscripts/linear-paths/check_pairs.py) · [Recorded output](pair-score-check.txt)

Each nonempty proper **set** of exposed vertices is checked once. The identities depend only on that set. For five small hosts the script recomputes the isolates from scratch after each possible next arrival. It compares those losses with the missing-link lists and, for triples, with the witness multigraph. It also checks the first three auxiliary moments at three sampling rates by enumerating independent bits per distinct witness pair. In the Fano plane there are 42 doubled witnesses across the 21 anchor pairs. In the affine plane of order three there are none. Giving one independent bit to each copy would give the wrong auxiliary variance in the Fano example.

To try another small host, run this from `manuscripts/linear-paths`. Labels range from 0 through $N-1$. The calculator uses exact rational arithmetic and stores all vertex pairs.

```python
from pair_score import Host

edges = [(x-1, y-1, (x ^ y)-1) for x in range(1, 8)
         for y in range(x+1, 8) if y < (x ^ y)]
host = Host(7, edges)
print(host.parameters(3))
print(dict(host.observed([0, 1, 3])))  # pair -> (C, X, g, phi)
```

With Lean 4.19.0 and the pinned mathlib dependency available, run from `lean/`.

```sh
lake build PairScore
lake env lean --trust=0 CheckPairScore.lean
lake env lean --trust=0 PrintPairScore.lean
```

[Statements](pair-score-statements.txt) · [Axiom report](pair-score-axioms.txt)

The recorded checks used direct `lean --trust=0` builds with precompiled dependencies in two separate output directories. The two reports agreed across the runs.

* `witness_degree` bounds the number of incident witnesses given injective partner maps. `common_count` splits the count into a shared triple and distinct triples given the isolation condition on the first link. The identification of the maps from a linear host is on paper.
* `score_bound`, `contrast`, `variance_charge` and `root_charge` give the pointwise comparisons.
* `host_upper` gives an explicit constant 4. `quadratic` and `recovered_energy` recover the lower bound from finite sums of quadratic and cubic expressions, including the zero-denominator case for the sum of cubic terms.
* `cap_error` and `masked_product` bound the change in product masses when large entries are set to zero.

The moment transfer, path approximation, testing argument and asymptotic theorem remain paper proofs awaiting independent review. The checks establish neither a publication claim nor priority.

## Related methods

The draft cites [Chung, Graham and Wilson](https://mathweb.ucsd.edu/~ronspubs/89_05_quasi_graphs.pdf) for common-neighbour criteria in quasirandom graphs. [Foster, Han, Qian and Rakhlin, Lemma F.2](https://papers.neurips.cc/paper_files/paper/2024/file/4b6908c6695009dd84846e273d6c2607-Paper-Conference.pdf#page=28) give a stronger sequential Hellinger comparison than the implication used here. [Tian](https://arxiv.org/abs/2007.12490) studies a different source of randomness, the successive addition of admissible edges in a partial Steiner system.
