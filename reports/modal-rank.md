# Conditioning the full pattern at an exact optimum

[Paper, Section 16](../manuscripts/boundary/boundary.pdf#page=70) · [Source](../manuscripts/boundary/modal.tex) · [Finite checks](../manuscripts/boundary/check_finite.py) · [Output](boundary-finite.txt)

The earlier joint total variation theorem gives a probability-weighted average of conditional errors. Even a mode can have vanishing weight in that average. Theorem 16.1 compares joint masses with absolute error $o(p_*)$, where $p_*=\max_j\Pr(M=j)$. Dividing at a value of probability at least $a p_*$ gives a uniform conditional error for each fixed $a>0$. The event can use every site label simultaneously.

The result assumes $\mu\le n^{1/2-\delta}$ with fixed $\delta>0$. For each fixed $c>\pi/\sqrt{12}$ the one-site asymptotic gives a suitable $\delta$. At $c=1$ the exponent of $n$ in $\mu$ is $1-6/\pi^2$ and the uniform sample has size $n$. At $c=\pi/\sqrt{12}$ the hypothesis fails. Theorem 11.1 on the unconditioned and jointly averaged errors has a wider range. Membership in a central quantile interval alone is not a point probability lower bound.

## How to use the two comparisons

1. For an integer statistic $M$ find directed moves with absolute change at most one. Let $D,J$ denote outgoing and incoming weights under probability balance. The weight $H$ of moves not raising $M$ by one need only be controlled on each endpoint layer. Bound the variation of the flux by integrating $|J-D|$ over a strip of length $T$. Include a charge for the total weight changing the label. Lemma 16.2 gives flatness of each joint mass on this scale. The proof avoids paying $T$ times the failed move cost.
2. Couple separately to the conditional sample for each present label. A mismatch outside that label, or a displacement larger than $K$, is charged only if at least one rank lies in the test interval. Verify that this weighted cost is $o(Tp_*)$. For total label mean $\rho$, choose $T\gg K\sqrt{\rho}$ and a slowly diverging cutoff $u$ with $K\sqrt{\rho u}=o(T)$. The finite bound in Lemma 16.4 uses the square of the conditional average of the test under the reference law. Its increments bound the stopping probability on the interval under the actual law.
3. Average the flat joint masses and the rank marginal over the same interval. This step needs no Gaussian limit or identification of the location of a mode.

## Points for independent review

- [Relaxed moves](../manuscripts/boundary/boundary.tex) and [removal of isolated arrivals](../manuscripts/boundary/sites.tex) leave the incoming count $J-|\mathcal I\cap\mathcal X|$. The centre of the outgoing estimate must be reduced as well.
- In Lemma 16.3 the size bias calculation uses order $\lceil L\rceil$, whereas the load estimate uses $\lceil L^2\rceil$. Conditioning on the exact sample size costs a factor $O(\sqrt n)$. For line loads, the common-line estimate and the separated estimate count different tuples. The latter uses [transverse intersections](../manuscripts/boundary/window.tex).
- The [ordinary sample construction](../manuscripts/boundary/interpolation.tex) is used before any correction. Keep the witness but discard the successful completion condition when bounding probabilities. The stronger displacement tail in (16.6) only concerns sample size in symmetric difference. It does not assert a comparable tail for equality of labels.
- For $L^{-20}\le\mu$ the relaxed mean $\lambda$ exceeds $T^2$ by every fixed power of $L$. The cost of changing a label divided by $\lambda$ is $o(n^{-1/2})$. The elementary lower bound $p_*\gg n^{-1/2}$ is needed here. Smaller means are handled separately by conditioning on a single isolate.

The finite script checks the crossing bound with arbitrary before and after indicators and tests all 256 Boolean events on three bits under dependent weights. Its cutoffs include small values to exercise the stopping rule. Only cutoffs above one are used for the final inequality. These checks do not establish the probabilistic estimates or priority.
## What Lean proves

[ModalRank.lean](../lean/ModalRank.lean) imports mathlib directly. It proves eight finite inequalities and identities. See the [formal statements](modal-rank-statements.txt) and [axiom report](modal-rank-axioms.txt).

- `crossing` and `flux_estimate` charge an incorrect crossing to a change of label or to a failed move at one of two adjacent ranks. The finite edge measure is the source mass times the move weight.
- `compare_cuts` and `atom_from_interval` transfer bounds from cuts to individual masses.
- `square_step`, `stopped_squares` and `local_energy` give the binary identity, the drift for the included observations and the error bound for the remaining observations. The input measure for the last inequality can be restricted to an interval. No independence of that input measure is required.
- `conditional_at_atom` gives a finite bound after dividing at the specified atom. Its assumptions include the strip comparison, the two flatness bounds and a lower bound relative to the largest atom.

~~~sh
cd lean
lake build ModalRank
lake env lean --trust=0 CheckModalRank.lean
lake env lean --trust=0 PrintModalRank.lean
~~~

The high-probability estimates, construction of the couplings, stopped path representation and verification of the hypotheses on the grid remain paper proofs. No formal proof of Theorem 16.1 as a whole is claimed.
