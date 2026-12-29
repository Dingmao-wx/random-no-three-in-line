# Conditioning the full pattern at an exact optimum

[Paper, Section 16](../manuscripts/boundary/boundary.pdf#page=70) · [Source](../manuscripts/boundary/modal.tex) · [Finite checks](../manuscripts/boundary/check_finite.py) · [Output](boundary-finite.txt)

Let $M$ be the largest size of a subset containing no collinear triple in the sampled grid. Write $p_j=\Pr(M=j)$, $p_*=\max_j p_j$ and $B_n=\mu^2\log n\log\log n/n$, where $\mu$ is the expected isolate count under independent sampling. For either sampling scheme and each fixed $0<a\le1$, Theorem 16.1 gives the following distance to the independent Poisson site model conditional on any $M=j$ with $p_j\ge a p_*$.

| Limit of $B_n$ | Conditional total variation distance in the limit |
| --- | --- |
| Zero | Zero |
| $b\in(0,\infty)$ | The distance between Poisson counts of means $\eta_0 b/32$ and $b/32$ |
| Infinity | One |

Here $\eta_0=e^{c_0}/(1+c_0)^2$ and $c_0=\pi/\sqrt{12}$. The threshold includes equality on the side of vanishing error for fixed $c$. It covers in particular the uniform sample of exactly $n$ points at $c=1$. The result also gives the distance curve up to $o(1)$ for varying parameters in a compact positive range. At $b=32$, testing for the absence of pairs sharing a row or column realizes the limiting distance $e^{-\eta_0}-e^{-1}\simeq0.1382$.

The [earlier version](https://github.com/Dingmao-wx/random-no-three-in-line/tree/7173a2f6e71aa411ff07f5a6b0905a51c27b3a15) required a fixed power margin below $\sqrt n$ for $\mu$. Here joint errors are measured on the scale $p_*$, allowing division at every mode even if $p_*$ tends to zero. No assumption is made on the location of a mode. A central quantile condition alone would not bound the relative error at a much smaller atom.

## How to use the two comparisons

1. For an integer statistic $M$ find directed moves with absolute change at most one. Let $D,J$ denote outgoing and incoming weights under probability balance. The weight $H$ of moves not raising $M$ by one need only be controlled on each endpoint layer. Bound the variation of the flux by integrating $|J-D|$ over a strip of length $T$. Charge changes of label only when the source rank lies in the strip enlarged by one on each side. Lemma 16.2 gives flatness of each joint mass on this scale. The proof avoids paying $T$ times the failed move cost.
2. In the smaller-mean case couple separately to the conditional sample for each present label. A mismatch outside that label, or a displacement larger than $K$, is charged only if at least one rank lies in the test interval. Verify that this weighted cost is $o(Tp_*)$. For total label mean $\rho$, choose $T\gg K\sqrt{\rho}$ and a slowly diverging cutoff $u$ with $K\sqrt{\rho u}=o(T)$. The finite bound in Lemma 16.4 uses the square of the conditional average of the test under the reference law. Its increments bound the stopping probability on the interval under the actual law.
3. Average the flat joint masses and the rank marginal over the same interval. This step needs no Gaussian limit or identification of the location of a mode.

## Points for independent review

- [Relaxed moves](../manuscripts/boundary/boundary.tex) and [removal of isolated arrivals](../manuscripts/boundary/sites.tex) leave the incoming count $J-|\mathcal I\cap\mathcal X|$. The centre of the outgoing estimate must be reduced as well.
- In Lemma 16.3 the size bias calculation uses order $\lceil L\rceil$, whereas the load estimate uses $\lceil L^2\rceil$. Conditioning on the exact sample size costs a factor $O(\sqrt n)$. For line loads, the common-line estimate and the separated estimate count different tuples. The latter uses [transverse intersections](../manuscripts/boundary/window.tex).
- The [ordinary sample construction](../manuscripts/boundary/interpolation.tex) is used before any correction. Keep the witness but discard the successful completion condition when bounding probabilities. The stronger displacement tail in (16.6) only concerns sample size in symmetric difference. It does not assert a comparable tail for equality of labels.
- For $L^{-20}\le\mu$ the relaxed mean $\lambda$ exceeds $T^2$ by every fixed power of $L$. The local charge for changing a label divided by $\lambda$ is $O(Tp_*)\mu n^{-1+o(1)}+o(p_*)$. Check the choices of $T$ in the two regimes. The elementary lower bound $p_*\gg n^{-1/2}$ is used to absorb the residual errors.
- In the bounded window with $\mu\ge n^{0.49}$, use the [signed comparison on the axes](../manuscripts/boundary/transition.tex) with the interval indicator. For (16.9) the weaker probability in (11.4) would exceed the error budget. The proof uses the expected label mismatch estimate and a separate displacement bound.
- In the divergent regime only two conditional factorial moments of the [column count](../manuscripts/boundary/sites.tex) are needed. The comparison with the original rank law is made after conditioning on a feasible tuple of at most four anchors. A second moment bounds the probability of an exceptional column count on each interval. Flatness then applies to that **event**, without needing a flatness estimate for unbounded counts.

The finite script checks 1,344 strip comparisons on nonsymmetric directed moves and 1,480 endpoint implications. Restricting the charge makes it strictly smaller in 770 of the strip checks. It also checks all 256 Boolean events on three bits under dependent weights. Its cutoffs include small values to exercise the stopping rule. Only cutoffs above one are used for the final inequality. These checks do not establish the probabilistic estimates or priority.

## What Lean proves

[ModalRank.lean](../lean/ModalRank.lean) imports mathlib directly. It proves eight finite inequalities and identities. See the [formal statements](modal-rank-statements.txt) and [axiom report](modal-rank-axioms.txt).

- `crossing` and `flux_estimate` charge an incorrect crossing to a change of label or to a failed move at one of two adjacent ranks. The finite edge measure is the source mass times the move weight.
- `compare_cuts` and `atom_from_interval` transfer bounds from cuts to individual masses.
- `square_step`, `stopped_squares` and `local_energy` give the binary identity, the drift for the included observations and the error bound for the remaining observations. The input measure for the last inequality can be restricted to an interval. No independence of that input measure is required.
- `conditional_at_atom` gives a finite bound after dividing at the specified atom. Its assumptions include the strip comparison, the two flatness bounds and a lower bound relative to the largest atom.

The [localised move estimate](../lean/ModalStrip.lean) has [nine further statements](modal-strip-statements.txt) and an [axiom report](modal-strip-axioms.txt). In particular `strip_flatness` proves the finite inequality behind Lemma 16.2 for arbitrary nonnegative directed weights, allowing transitions that lower the statistic. It bounds the difference of two labelled atom masses by the sum of three quantities.

1. Charge the absolute incoming minus outgoing imbalance on the intervening ranks.
2. Compare total outgoing mass with the proposed multiple of the source probability on the two endpoint ranks.
3. On each edge charge the label difference only for sources in the enlarged interval, and failures only at the adjacent cuts.

The hypotheses allow zero-weight edges between arbitrary ranks. `band_boundary` bounds where a rank displacement can change the interval indicator, and `distance_at_atom` quantifies division of a joint error by an atom probability.

~~~sh
cd lean
lake build ModalStrip
lake env lean --trust=0 CheckModalStrip.lean
lake env lean --trust=0 PrintModalStrip.lean
lake env lean --trust=0 CheckModalRank.lean
lake env lean --trust=0 PrintModalRank.lean
~~~

The high-probability estimates, construction of the couplings, stopped path representation, signed interpolation and separation by columns remain paper proofs. No formal proof of Theorem 16.1 as a whole is claimed.
