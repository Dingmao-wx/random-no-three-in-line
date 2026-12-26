# Predicting isolation given the complete prefix

[Research supplement](../manuscripts/clocks/clocks.pdf) · [Source](../manuscripts/clocks/clocks.tex) · [Lean statements](clock-entropy-statements.txt) · [Reproduction](../README.md#predicting-the-future-isolate-sets)

## What the observer sees

Expose the square grid in uniform random order and reveal all arrivals through rank $m$, where $m/n$ stays in a compact positive interval. An isolated point lies in no triple of the current sample. The target is the sequence of **exact sets at every later integer rank**. Total variation compares the conditional laws of whole trajectories. We average the error over the initial history.

Write $L=\log n$, $A=6/\pi^2$ and let $\mu$ be the Bernoulli isolation mean at $m/n^2$. The common clock independently removes each surviving point with probability $2AiL/n^2$ at step $i\to i+1$ up to the deterministic cutoff in the paper. It starts with the actual initial set. At an initially isolated point $x$, let $K_x$ count the vacant sites whose addition would kill its isolation. The adjusted clock multiplies this probability by $K_x/(2AmL)$ clipped to $[1/2,2]$.

| Target | Predictor | Limiting error in the paper |
| --- | --- | --- |
| All sets, including new isolates | Common | $1-\exp(-a/2)$ when $\mu/L\to a$ |
| Sets of survivors from rank $m$ | Common | $2\Phi(\sqrt{z\mathcal J}/2)-1$ when $\mu/L^2\to z$ |
| Sets of survivors from rank $m$ | Adjusted | Vanishes for $\mu=o(L^3)$, with no converse claimed |

The first two formulas include zero and infinity. The positive constant $\mathcal J$ in equation (18) includes both the variation across locations and the random occupancy of a finite number of long lines followed by a summable tail. The scale for a common clock is specific to the predictor in equation (1).

## How to apply the finite bounds in another host

1. Given the sample at step $i$, index the possible next vertices by a finite type $\beta$. Map each possible arrival to the subset $D$ of tracked points whose isolation it would destroy. Give each live point a proposed independent death probability $q_x$ in $(0,1/2]$.
2. **uniform_step** in [ClockEntropy](../lean/ClockEntropy.lean) bounds the relative entropy of the true next deletion set against that product. Its three terms use the squared sum of the proposed probabilities, the squared errors in the single-site hazards weighted by $1/q_x$, and the mean ordered pair count $|D|(|D|-1)$. No lower bound on a positive marginal needs to be supplied for a finite uniform choice. **relative_entropy** allows a general distribution with a specified lower bound.
3. The chain rule and convexity in Section 2 allow one to sum bounds evaluated on the true full histories, even when the prediction depends only on initial data and observed survivors. Pinsker's inequality then controls the mean conditional path error.
4. Theorem 7.1 gives a criterion for arbitrary simple triple systems with one observed initial count per tracked site. At each sample size it uses the overlap of pairs of witness sets, the number of possible arrivals with redundant witnesses, and the number of simultaneous kills. In a Steiner triple system the marginal death probability is exactly $(i-1)/(N-i)$. Corollary 7.2 covers $m=\lfloor c\sqrt{N\log N}\rfloor$ for each fixed $c>1/\sqrt2$, with no assertion of sharpness there.

## Evidence and limits

- **Lean 4.19.0** checked [12 declarations](../lean/CheckClockEntropy.lean) in the finite entropy argument, including product normalization and the uniform choice of arrival. The module was compiled in two build directories using cached Mathlib. The [axiom check](clock-entropy-axioms.txt) and [printed statements](clock-entropy-statements.txt) were run at trust level zero.
- **Finite checks** in [Python](../manuscripts/clocks/check_clocks.py) enumerate all 1,024 labelled simple triple systems on five vertices, the Fano plane and the three by three grid. They compare the witnesses with direct isolation, verify ordered collision counts, check the reverse-sample bias and variance inequalities by integer arithmetic, and evaluate the logarithmic bound numerically. Exact rational distances for 336 initial sets on the small square check the two-sided birth bound using an illustrative clock. [Output](clocks-check.txt).
- **Paper proofs** cover the trajectory comparison, spatial estimates, limits and applications in Sections 3–7. Independent review should check in particular the two-anchor occupancy estimate in Lemma 6.1 and the likelihood expansion including censoring. The finite tests do not verify limits.
- The [boundary draft](../manuscripts/boundary/boundary.pdf) supplies the geometry in Sections 2–3. The [convex-domain draft](../manuscripts/convex/convex.pdf) also studies lifetimes and records the completing edges at bounded starting means. The conditioning, recorded variables and growing means in this supplement differ. See also the [earlier Lean proof of the last occurrence](last-isolate.md). The common inputs and overlap should be disclosed in any publication plan. No priority claim is made.
