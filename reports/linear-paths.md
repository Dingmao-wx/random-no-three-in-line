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

## Critical errors for Steiner triple systems

In a Steiner triple system, $m^2/N=(\log N+\log\log N)/2+v+o(1)$ gives $\mu^2/m\to\lambda=e^{-v}/\sqrt2$. Theorem 6.1 computes the limiting optimal errors at fixed $v$, extending the [earlier threshold draft](https://github.com/Dingmao-wx/random-no-three-in-line/blob/cddd09354983c71bb9702fdaa13b96930fab90cb/manuscripts/linear-paths/linear-paths.pdf). This resolves the critical question left open in that project version, subject to review of the paper proof.

Write $P$ for the number of four-triple Pasch configurations on six points. Use the [classical normalization](https://grannell.net/Papers/maxpasch.pdf) $\rho_N=24P/(N(N-1)(N-3))$, and suppose $\rho_N\to\rho$. Write $\sigma^2=\lambda(1+\rho)/4$. With $\Phi$ the standard normal distribution function, the limiting distance is

$$
F(\sigma,\alpha)=\Phi(\sigma/2+\alpha/\sigma)-e^{-\alpha}\Phi(-\sigma/2+\alpha/\sigma).
$$

Use $\alpha=0$ for old isolates alone and $\alpha=\lambda/2$ for all paths. A horizon of $s_N$ steps with $hs_N\to t$ replaces $\lambda$ in both parameters by $\lambda(1-e^{-2t})$ (Corollary 9.1). The zero-horizon limit is zero. Products of the true one-site conditional laws attain the limits.

| Sequence at $\lambda=1$ | $\rho$ | Old isolates | All paths |
|---|---:|---:|---:|
| Ternary affine spaces | 0 | 0.1974 | 0.4253 |
| Binary projective spaces | 1 | 0.2763 | 0.4685 |

These are limiting total variation distances. Both sequences have complete adjacency graphs. In the witness count, swapping the witnesses of two different arrivals produces a Pasch. Each Pasch contributes six doubled witnesses over unordered anchor pairs. This changes the variance in the Gaussian likelihood. Independently, a successful birth cannot coincide with an old death. The comparison product predicts such coincidences with an asymptotic Poisson count of mean $\lambda/2$.

### Checks for Sections 6–9

Run `python -B manuscripts/linear-paths/check_profile.py` from the repository root. The [test program](../manuscripts/linear-paths/check_profile.py) and [recorded output](steiner-profile-check.txt) cover four designs. The program counts all four-block subsets on six points and compares with the witness calculation. For 13 points the two methods give 13 Pasches and $\rho_N=1/5$. An independent three-step example enumerates the comparison kernels and verifies the exact schedule likelihood and conditional avoidance identity using rational arithmetic. It includes schedule collisions. A separate numerical integration checks the limiting formula at nine parameter pairs. These checks do not test asymptotic convergence or the accuracy of the schedule approximation on large designs.

To use the [profile calculator](../manuscripts/linear-paths/steiner_profile.py), run from `manuscripts/linear-paths`.

```python
from pair_score import Host
from steiner_profile import pasch_counts, critical_errors

G = Host(13, [[(x+a) % 13 for a in e] for x in range(13)
              for e in [(0, 1, 4), (0, 2, 7)]])
print(pasch_counts(G))                   # exact finite count and density
print(critical_errors(1, 0))             # limiting affine example
print(critical_errors(1, 1, t=0.5))      # half a hazard time, projective example
```

### Rechecking the true schedule in Theorem 6.1

Run `python -B manuscripts/linear-paths/check_true_order.py` to check the original vertex-order model. The [script](../manuscripts/linear-paths/check_true_order.py) takes all prefix sets and all ordered continuations for four small choices of system, prefix length and horizon. It recomputes threatened labels directly from their incident triples. The [output](true-order-check.txt) covers 36,240 continuations. This is distinct from the independent schedule calculation above.

* At the start of a step an available old point has exactly $i-1$ partners that would kill it. An absent candidate has $i$. If the latter is known to arrive at a given later rank, the ordinary hazard before arrival is $i/(N-i-1)$. The code checks the entire single-label interval distribution with rational probabilities, including null outcomes. It also groups histories by exposed schedule and current set and tests uniformity over the remaining eligible sites.
* A failed candidate can kill an old isolate even though a successful birth cannot. The finite models show 11,460 such failed arrivals, counted with multiplicity over continuations. In the proof the former are neglected only after an expectation estimate. For an old anchor and a scheduled arrival, the third point has to be fresh. The two fresh ranks give a cost $O(N^2p(H/N)^2w^2)=O(T^2/L)$ in the critical regime.
* The common killer lists in Section 7 must exclude the initially available vacant labels on ordinary steps. The enumeration includes nonzero corrections. At the initial rank there is no deletion for a pair containing an old label because an old killer already has a completed link. For later ranks the proof counts new witnesses. In (27) the prefactor is $O(TL)$, so the total contribution is $O(T^3/L+T L^{-3/4}+TLw^2)$ for $T=30\log L$. In particular an unweighted relative error tending to zero would be insufficient.
* On projecting the enlarged schedule law under the reference product, only successful births are observed. For a horizon $t$ the logarithmic factor from forbidden scheduled ranks is $\lambda(1-e^{-t})$. The hidden failures subtract $\lambda((1-e^{-t})-(1-e^{-2t})/2)$. The difference is precisely the visible Poisson contribution in Corollary 9.1. The finite conditional avoidance identity is checked separately by `check_profile.py`.

These are internal checks. The uniform error after conditioning, the transfer of moments and the limiting optimality argument still require independent review.

### What to inspect in the proof

* Section 6 detaches late births. The same label can contribute to both sides of this comparison, so the proof treats that diagonal separately.
* Section 7 reveals potential births, including candidates that fail. Conditional on their schedule, ordinary steps are sampled outside the initially available vacant set. Equations (26) and (27) bound the error caused by this exclusion.
* Section 8 distinguishes forcing no deaths at scheduled ranks from forcing no deaths at visible births. Integrating out failed schedules changes the exponential factor from $e^\lambda$ to $e^{\lambda/2}$.
* Section 9 considers arbitrary product laws, even when their single-site paths are not intervals. The lower bound uses one mark per site and discards cells where the proposed probability exceeds twice the reference mass.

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
* `multiplicity_square` gives the square-sum correction for counts up to two. `discarded_mass` controls the total suppressed reference mass by six times the squared Hellinger sum. `retained_difference` bounds the squared sum of absolute cell differences on the retained marks.

The moment transfer, path approximation, testing argument, limiting likelihood and asymptotic theorems remain paper proofs awaiting independent review. The checks establish neither a publication claim nor priority.

## Related methods

The draft cites [Chung, Graham and Wilson](https://mathweb.ucsd.edu/~ronspubs/89_05_quasi_graphs.pdf) for common-neighbour criteria in quasirandom graphs. [Foster, Han, Qian and Rakhlin, Lemma F.2](https://papers.neurips.cc/paper_files/paper/2024/file/4b6908c6695009dd84846e273d6c2607-Paper-Conference.pdf#page=28) give a stronger sequential Hellinger comparison than the implication used here. [Tian](https://arxiv.org/abs/2007.12490) studies a different source of randomness, the successive addition of admissible edges in a partial Steiner system.
