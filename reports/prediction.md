# Predicting a random independent set

[Ten-page draft](../manuscripts/prediction/prediction.pdf) · [Source](../manuscripts/prediction/prediction.tex) · [Finite checks](../manuscripts/prediction/check_prediction.py) · [Transcript](prediction-check.txt)

### Applying the witness bound

Draw independent bits of probabilities $p_i$ and let $A$ mean that no hyperedge occurs. Condition on $A$ to obtain the target. Predictors share a random label taking at most $K$ values and make independent site decisions given the label. The weights and probabilities may be optimised jointly.

1. On every failed sample choose one present edge, possibly at random. Write $l_i$ for the probability that it contains site $i$. Put $D=\sum_i l_i^2/p_i$. A simple upper bound substitutes the sum of probabilities of all incident edges for $l_i$. This can lose an arbitrarily large factor, as the reservoir example on page 2 shows.
2. If $P(A)$ stays positive and $D(1+\log K)\to0$, even the best mixture has limiting error equal to the failure probability up to $o(1)$. The base product itself attains that accuracy. Theorem 1.1 also gives a finite lower bound. Neither part assumes a rank bound.
3. For a uniform sample of size $k$, use the independent loads at probability $k/N$ and require $k\to\infty$, $k/N$ bounded away from one, and slice success probability bounded below. Each component is conditioned on total size. Calibrate the odds before comparing affinities. Uniformly small loads control the effect of changing the expected sample size by more than a standard deviation.

### The matching and the grid

[Theorem 1.2](../manuscripts/prediction/prediction.pdf#page=2) gives the exact asymptotic optimal error for a matching of $m$ pairs when $mp^2\to\lambda\in(0,\infty)$. Write $R=\lim \log K/(2mp)$. Choose $0\le t\le1$ with

$$
((1+t)\log(1+t)+(1-t)\log(1-t))/2=\min(R,\log 2).
$$

The limiting error is $1-\exp(-\lambda(1-t^2))$. The converse allows components with completely different site probabilities. Check the mass and imbalance optimisation in Lemma 3.1 and the tail truncation for the random list. The total-size law allows unequal numbers of left and right endpoints. Compare [Cuff on channel synthesis](https://arxiv.org/abs/1208.4415) and [Göös and Watson on sampling disjoint sets](https://cs.memphis.edu/~twwtson1/papers/sds.pdf). The component restriction here is stronger than conditional independence between two parties.

[Theorem 4.2](../manuscripts/prediction/prediction.pdf#page=7) gives a different experiment. Reveal every sampled site belonging to a sampled collinear triple. Predict the remaining sites, using probabilities and mixture weights chosen after this observation. In the first pair window $\mu^2\log n\log\log n/n\to b\in(0,\infty)$ with $c\to\pi/\sqrt{12}$, even $\log K=o(\mu)$ gives optimal error $1-e^{-b\Gamma}+o(1)$ in mean. The conditional error converges in probability to the same constant. The positive-rate curve for this grid remains open.

The [conditional factorisation](../manuscripts/conditioning-v2/conditioning-v2.pdf) and [weighted grid estimates](../manuscripts/boundary/boundary.pdf) come from earlier drafts. Check the first moment version of the weighted field, resampling after isolate deletion in Lemma 4.3, the shared occupied site in the second moment and the distinction between $c/n$ and the residual proposal probability. The general theorem and the matching calculation do not use the grid estimates.

### Reproduction

Run `python -B manuscripts/prediction/check_prediction.py` with assertions enabled. The script checks the first witness inequality with uniform choice among present edges in 20,655 comparisons, including forced bits. It averages every orientation of four pairs at four biases and computes all 512 samples of the 3 by 3 grid, checking 87 covered sets and 150 covered-set and size combinations. The convexity diagnostic uses floating point at 66,300 arguments. These are finite checks only. No mixture optimisation or numerical claim of priority is inferred from them.

### Scope of the formal proof

[Lean source](../lean/Prediction.lean) · [34 statements](prediction-statements.txt) · [Axiom report](prediction-axioms.txt)

The theorem `Conditioning.Prediction.optimal_error` proves both bounds in the **finite independent sampling** part of Theorem 1.1. The type of sites is any finite type. The hypergraph is a finite set of finite subsets. The input probabilities can equal one if avoidance has positive probability. Component probabilities can include both endpoints. Zero weights allow fewer than $K$ labels.

- `selector_exists` constructs a deterministic choice. `selector_certificate` handles any nonnegative weights on the present edges whose sum is one on failure and zero on success.
- `change` constructs the joint law and uses its marginals and the probability of losing one selected bit. `near_bound` and `affinity` control the two cases for each component.
- `mixture_bound` works for a general binary event with a fractional certificate. `tv_events` identifies one minus the overlap with the maximum absolute discrepancy over events for laws of mass one. `target_total` and `mix_total` check the two masses.
- `optimal_error` takes the infimum over all admissible mixtures and uses the original product for the upper bound. Its real parameter $t$ can in particular be chosen positive as in the paper.
- For $a\ge\delta>0$ and $s>0$, `small_gain` uses $t=\log K+2/s$. If $D(1+\log K)\le s^2/(1+2/s)$, the gain over the base law is at most $(2+1/\sqrt\delta)s$. This gives an explicit finite criterion.
- `optimal_limit` proves the asymptotic independent sampling conclusion for changing finite site sets and hypergraphs. It needs only an eventual positive lower bound on success, without assuming that the success probabilities converge.

The fixed-size comparison, matching rate curve and geometric estimates remain outside this module. To check it from the repository, run the following commands in `lean/` with the pinned toolchain and mathlib revision.

```sh
lake build Prediction
lake env lean --trust=0 CheckPrediction.lean
lake env lean --trust=0 PrintPrediction.lean
```
