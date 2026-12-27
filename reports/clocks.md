# Predicting isolation given the complete prefix

[Research supplement](../manuscripts/clocks/clocks.pdf) · [Source](../manuscripts/clocks/clocks.tex) · [Lean statements](clock-entropy-statements.txt) · [Reproduction](../README.md#predicting-the-future-isolate-sets)

## When does independence suffice?

In a uniformly ordered $n$ by $n$ square, suppose the observer knows the complete prefix through $m=\lfloor cn\rfloor$ for fixed $c>0$. A predictor can assign any distribution on binary paths to each site using this information. Conditional on that prefix the sites are sampled independently. The target is the entire future sequence of labelled isolate sets.

[Sections 11–13](../manuscripts/clocks/intervals.tex) extend the [earlier version](https://github.com/Dingmao-wx/random-no-three-in-line/blob/9e6f98a5d1aa6da1da73b5834783946b892486c6/manuscripts/clocks/clocks.pdf) to allow new isolates. Corollary 13.2 gives a fixed-density dichotomy in mean conditional total variation.

- For $c\ge\pi/\sqrt{12}$ the product of the true one-site interval laws has error tending to zero.
- For $0<c<\pi/\sqrt{12}$ every such product has error tending to one. Theorem 13.1 allows arbitrary marginals. The key test uses the impossibility of two new isolates arriving at the same rank. Concentrating the forecasts on a few sites to avoid collisions makes the missing births elsewhere detectable.

### Moving densities and the boundary argument

[Theorem 14.1](../manuscripts/clocks/losses.tex) closes the gap in the [24-page version](https://github.com/Dingmao-wx/random-no-three-in-line/blob/5a8d6f79f93d4f717801b7b60c1d5fc5c5287a1f/manuscripts/clocks/clocks.pdf). For $m/n$ varying in a compact positive interval, let $\mu$ be the Bernoulli isolation mean at $p=m/n^2$ and $s=\mu^2\log n/n$.

| Regime | Consequence for complete paths and for the original sites alone |
| --- | --- |
| $s\to0$ | Exact conditional one-site marginals sampled independently give vanishing mean error. |
| $\liminf s>0$ | With high probability every product has conditional error above a fixed positive constant. |
| $s\to\infty$ | Even the best product has error tending to one in probability. |

For $\mu\ge n^{1/4}$ the mean optimal error has order $\min(1,s)$. The precise limiting error when $s$ tends to a finite positive value remains open. Equation (41) concerns the weaker simultaneous-birth test.

The [upper bound](../manuscripts/clocks/forecast.tex) uses the distance of a potential completing point from a boundary strip to sum squares in (25). For the lower bound, focus on a small segment of one side. Each of several disjoint boxes at different distances supplies many sites capable of killing two old isolates at once. A product predicting few losses per rank misses these simultaneous losses. A product predicting high intensities on many ranks can be detected by counting losses on those ranks. The proof needs only the initial sites and the next $\lfloor n/\log n\rfloor$ ranks.

### A test for regular linear hypergraphs

Use [Theorem 15.1](../manuscripts/clocks/profiles.tex) for $D$-regular linear $r$-uniform hosts with fixed $r\ge3$, $p=m/N$, $Dp^{r-1}\asymp\log N$ and $p\log N\to0$. Write $\mu_m=m(1-p^{r-1})^D$. For each host choose a vertex set $P$ of density bounded below. Count neighbours in $P$ in the ordinary adjacency graph, divide by the mean count, and average the squares to get $\Gamma$. If $\liminf\Gamma>1$, vanishing product error is possible exactly for $\mu_m^2\log N/m\to0$. Divergence gives distance tending to one.

In the [clocks directory](../manuscripts/clocks/) run the [cut computation](../manuscripts/clocks/cut_profile.py) as follows.

```python
from cut_profile import cut_profile
d = 3
edges = [(x, d+y, 2*d+(x+y)%d) for x in range(d) for y in range(d)]
print(cut_profile(range(3*d), edges, range(d)))
```

The function checks finite structural hypotheses and maximizes absolute normalized discrepancy over the second set with $P$ fixed. It returns the positive maximizing side. A single calculation cannot certify a limiting condition. For the cyclic triples above the three classes give neighbour counts $0,d,d$ for every $d$, hence $\Gamma=3/2$ and discrepancy $1/9$. At $m=\lfloor c\sqrt{N\log N}\rfloor$ the error vanishes for $c>\sqrt{3}/2$ and tends to one for every product at or below equality. For Steiner triple systems the complete adjacency graph makes the discrepancy tend to zero. The upper bound still applies, and this converse gives no conclusion.

### Scope of the new verification

[SimultaneousLoss.lean](../lean/SimultaneousLoss.lean) proves the two moment tests and their combination in (43) conditional on the event and moment hypotheses. The [six declarations](../lean/CheckSimultaneousLoss.lean) were compiled with Lean 4.19.0 in two build directories using the same Mathlib cache. The trust-zero checks produced identical [statements](simultaneous-loss-statements.txt) and [axiom lists](simultaneous-loss-axioms.txt). The applications to orderings, the geometric counts, the asymptotic comparisons and the cut criterion are paper proofs.

The [finite tests](../manuscripts/clocks/check_losses.py) enumerate 21,696 continuations across 304 prefixes admitting a designated pair, compute exact distances, check both branches of (43) and verify the cut optimizer against exhaustive search for 129 host and patch combinations. On tiny windows (43) can be vacuous. For disjoint triples with 100 old pairs, one million remaining sites and 65,536 future ranks, the bound is $13711/21384$. The [output](losses-check.txt) includes exact overlap calculations displayed as rounded distances.

For independent review, check the two spatial inputs in Sections 2–3 of the [boundary paper](../manuscripts/boundary/boundary.pdf) first. Section 9 here uses the strip tail, and Section 14 uses the edge profile and line populations. The boundary calculation does not assume a path theorem. Next check the four-anchor estimate (45), repeated endpoints and losses before the designated arrival. Section 15 uses the linear hypergraph argument of Section 12 independently of the square estimates. Its key checks are repeated required sites and uniformity over prefix-dependent selections of ranks.

### Reusing the comparison

1. Choose finite records observable by the final step, one per vertex. Measure the total variation change in each conditional record law after each observation. Theorem 11.1 bounds the expected conditional product error by the sum of expected products of changes for distinct ordered pairs at each step. This argument works for any finite filtration.
2. For a uniform ordering of a hypergraph of bounded edge size, verify the joint availability estimate (36), including the forced sites. Sum the weighted pairs of possible completing arrivals in (37). Theorem 11.2 converts this sum into a path bound. Check the terminal tail separately if truncating the order.
3. For $D$-regular linear $r$-uniform hosts with fixed $r\ge3$, $N$ vertices and $p=m/N$, Theorem 12.2 assumes $Dp^{r-1}\asymp\log N$ and $p\log N\to0$. It gives vanishing error for $\mu_m=m(1-p^{r-1})^D=o(\sqrt{m/\log N})$. This includes Steiner triple systems. Section 15 supplies a converse for the hosts satisfying the additional cut condition above.

### Sampling the intervals

Use Python 3.10 or later in the [clocks directory](../manuscripts/clocks/). The [implementation](../manuscripts/clocks/site_intervals.py) computes exact rational probabilities for equations (39)–(40).

```python
from site_intervals import square_intervals, draw
from random import Random
laws = square_intervals(3, [(0, 0), (1, 1)], steps=3)
print(laws[0, 1])
print(draw(laws, Random(24)))
```

Coordinates start at zero. Keys are inclusive pairs of rank increments from $m$ or `None` for an empty interval. A right endpoint equal to `steps` includes survival to that horizon. For edges meeting pairwise in at most one vertex use `linear_intervals(vertices, edges, prefix, steps)`. Set `lines=True` when each edge represents a line on which all triples are forbidden. The independent draw may assign births to several sites at one rank.

### Checks and remaining proof obligations

[ProductReveal.lean](../lean/ProductReveal.lean) proves the finite bounded-test comparison on a tree with coherent marginal laws. The proof cancels the first-order terms and bounds the remaining pair contributions. The Lean calculation uses full absolute sums and unordered pairs. Section 11 takes the sign test separately for each initial prefix and converts to total variation. See the [eight declarations](../lean/CheckProductReveal.lean), [statements](product-reveal-statements.txt) and [axioms](product-reveal-axioms.txt). The site coupling, geometry, tail bounds and collision argument are paper proofs awaiting independent review.

The [exact checks](../manuscripts/clocks/check_intervals.py) compare 5,380 site laws with enumeration across 618 prefixes and 37,674 ordered continuations. They also test the finite joint bound and collision inequalities. The [results](intervals-check.txt) include 51 cases with positive error and an upper bound below one. The bound is loose on many small instances. These checks cover finite examples only.

## What the observer sees

Expose the square grid in uniform random order and reveal all arrivals through rank $m$, where $m/n$ stays in a compact positive interval. An isolated point lies in no triple of the current sample. The target is the sequence of **exact sets at every later integer rank**. Total variation compares the conditional laws of whole trajectories. We average the error over the initial history.

Write $L=\log n$, $A=6/\pi^2$ and let $\mu$ be the Bernoulli isolation mean at $m/n^2$. The common clock independently removes each surviving point with probability $2AiL/n^2$ at step $i\to i+1$ up to the deterministic cutoff in the paper. It starts with the actual initial set. At an initially isolated point $x$, let $K_x$ count the vacant sites whose addition would kill its isolation. The adjusted clock multiplies this probability by $K_x/(2AmL)$ clipped to $[1/2,2]$.

| Target | Predictor | Limiting error in the paper |
| --- | --- | --- |
| All sets, including new isolates | Common | $1-\exp(-a/2)$ when $\mu/L\to a$ |
| Sets of survivors from rank $m$ | Common | $2\Phi(\sqrt{z\mathcal J}/2)-1$ when $\mu/L^2\to z$ |
| Sets of survivors from rank $m$ | Adjusted multiplier | Sharp scale $L^4$ (Theorem 1.3) |
| Sets of survivors from rank $m$ | Fixed order $j\ge2$ in (27) | Sharp scale $L^{2j+2}$ (Theorem 10.1) |
| Sets of survivors from rank $m$ | All initially empty lines in (22) | Vanishes exactly for $\mu^2 L/n\to0$ (Theorems 9.1 and 14.1) |

The first two formulas include zero and infinity. The positive constant $\mathcal J$ in equation (18) includes both the variation across locations and the random occupancy of a finite number of long lines followed by a summable tail. The scale for a common clock is specific to the predictor in equation (1). The sharp scales apply to the specified predictors. The lower bound for all products in Section 13 concerns complete paths including births. The loss test in Section 14 also covers products predicting only the original sites.

## How to apply the finite bounds in another host

1. Given the sample at step $i$, index the possible next vertices by a finite type $\beta$. Map each possible arrival to the subset $D$ of tracked points whose isolation it would destroy. Give each live point a proposed independent death probability $q_x$ in $(0,1/2]$.
2. **uniform_step** in [ClockEntropy](../lean/ClockEntropy.lean) bounds the relative entropy of the true next deletion set against that product. Its three terms use the squared sum of the proposed probabilities, the squared errors in the single-site hazards weighted by $1/q_x$, and the mean ordered pair count $|D|(|D|-1)$. No lower bound on a positive marginal needs to be supplied for a finite uniform choice. **relative_entropy** allows a general distribution with a specified lower bound.
3. The chain rule and convexity in Section 2 allow one to sum bounds evaluated on the true full histories, even when the prediction depends only on initial data and observed survivors. Pinsker's inequality then controls the mean conditional path error.
4. Theorem 7.1 gives a criterion for arbitrary simple triple systems with one observed initial count per tracked site. At each sample size it uses the overlap of pairs of witness sets, the number of possible arrivals with redundant witnesses, and the number of simultaneous kills. In a Steiner triple system the marginal death probability is exactly $(i-1)/(N-i)$. Corollary 7.2 covers $m=\lfloor c\sqrt{N\log N}\rfloor$ for each fixed $c>1/\sqrt2$, with no assertion of sharpness there.

## Using the predictor for lines

In Section 8 each forbidden triple lies on a line and each pair is on at most one line. At an initial isolate $x$, puncture each incident line at $x$. The occupied groups contribute $K_x$ blockers. Write $l_a$ for the sizes of the remaining empty groups, $M=N-m$ for the number of initially vacant sites and $k$ for the number of subsequent arrivals. The rational clock removes a surviving $x$ on the next step with the following probability, clipped to $[0,1]$.

$$
q^*_{m+k,x}=\frac{K_x+k\sum_a l_a(l_a-1)/(M+k l_a)}{M-k}.
$$

The [implementation](../manuscripts/clocks/line_clocks.py) needs only Python 3.10 or later. In the folder containing it run

```python
from random import Random
from line_clocks import square_clocks, clocks_from_lines, predict

clocks = square_clocks(12, [(0, 1), (3, 2), (8, 6), (7, 9)])
print({x: clock.risk(2) for x, clock in clocks.items()})
print(list(predict(clocks, steps=4, rng=Random(24))))

host = range(8)
lines = [{0, 1, 2, 3}, {2, 4, 5}, {3, 6, 7}]
print(clocks_from_lines(host, lines, [0, 3, 5, 7]))
```

The example uses small inputs to show the interface. Each risk is an exact rational number. The initial set is the first output of the path generator. For the paper's path use $b-m$ steps and clear survivors at the next step. Inputs to the general routine specify **lines**. Passing all triples from one longer line as separate lines violates the pair condition. The square routine groups by primitive direction in $O(n^2)$ site visits per sampled point. Neither routine adds new arrivals to the predicted sets.

## Why the scale changes

The [first version](https://github.com/Dingmao-wx/random-no-three-in-line/blob/15f33ce36c13f94229dbb73b790e844a83cc83ba/manuscripts/clocks/clocks.pdf) established the sufficient condition $\mu=o(L^3)$ for the multiplier. That proof paid for fluctuations given all arrival identities. The [revision](../manuscripts/clocks/forecast.tex) groups future histories that produce the same survivor sets. In (21), a reversible replacement changes the signed sum only when it changes the record. Theorem 8.2 identifies replacement weights that give the rational function above. Theorem 9.1 treats a randomly retained subset as well as the entire set of original isolates. Its proof needs the mixed-time estimate (24) because one site can already be dead when a replacement changes its recorded lifetime.

Theorem 10.1 compares two products of independent lifetime laws. With fixed $j$ and $\mu/L^{2j+2}\to z$, the conditional distance for the specified correction tends to $2\Phi(\sqrt{z\mathcal J_j(c_*)}/2)-1$. Equation (30) centers the multiplier error exactly before the limit. A finite geometric remainder gives the higher corrections. For the converse, independent retention reduces a larger mean to any fixed multiple of the transition scale while keeping the original prefix in the predictor. The expansion makes no uniform claim when $j$ grows with $n$.

## Additional verification

| Module | Checked declarations | Printed statements | Axiom report |
| --- | ---: | --- | --- |
| [ClockExchange](../lean/ClockExchange.lean) | [7](../lean/CheckClockExchange.lean) | [Exchange](clock-exchange-statements.txt) | [Log](clock-exchange-axioms.txt) |
| [ClockKernel](../lean/ClockKernel.lean) | [9](../lean/CheckClockKernel.lean) | [Deletion sets](clock-kernel-statements.txt) | [Log](clock-kernel-axioms.txt) |

**next_deletion** verifies the single-step inequality in Lemma 8.1, including probabilities zero and one. **visible_error** controls record fibres for abstract reversible moves. **block_record** assumes the identification of the move sum with the specified row formula and proves the resulting bound. The combinatorial construction of those rows is on paper. **clock_remainder** proves the finite geometric identity. These two modules passed a second compilation and trust-zero statement checks with Lean 4.19.0.

The [finite audit](../manuscripts/clocks/check_forecast.py) uses independent triple enumeration to check the prediction routines. It compares exact rational path probabilities, the drift, record bounds, centering and remainders on the two small squares and two other systems. The [output](forecast-check.txt) records 239 initial sets with at least one isolate and 1,984 risk comparisons. Of those initial sets, 59 gave a strictly positive exact distance with a proved numerical upper bound below one. The finite estimates can be loose for small systems. In addition to the earlier review items, equations (24)–(26) and the uniform remainder on the shortened horizon in (34) merit independent scrutiny.

## Earlier verification and related results

- **Lean 4.19.0** checked [12 declarations](../lean/CheckClockEntropy.lean) in the finite entropy argument, including product normalization and the uniform choice of arrival. The module was compiled in two build directories using cached Mathlib. The [axiom check](clock-entropy-axioms.txt) and [printed statements](clock-entropy-statements.txt) were run at trust level zero.
- **Finite checks** in [Python](../manuscripts/clocks/check_clocks.py) enumerate all 1,024 labelled simple triple systems on five vertices, the Fano plane and the three by three grid. They compare the witnesses with direct isolation, verify ordered collision counts, check the reverse-sample bias and variance inequalities by integer arithmetic, and evaluate the logarithmic bound numerically. Exact rational distances for 336 initial sets on the small square check the two-sided birth bound using an illustrative clock. [Output](clocks-check.txt).
- **Paper proofs** cover the trajectory comparison, spatial estimates, limits and applications in Sections 3–7. Independent review should check in particular the two-anchor occupancy estimate in Lemma 6.1 and the likelihood expansion including censoring. The finite tests do not verify limits.
- The [boundary draft](../manuscripts/boundary/boundary.pdf) supplies the geometry in Sections 2–3. The [convex-domain draft](../manuscripts/convex/convex.pdf) also studies lifetimes and records the completing edges at bounded starting means. The conditioning, recorded variables and growing means in this supplement differ. See also the [earlier Lean proof of the last occurrence](last-isolate.md). The common inputs and overlap should be disclosed in any publication plan. No priority claim is made.
