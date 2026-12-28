# A recovery centre determined by the hidden set

[Section 18, pp. 83–88](../manuscripts/grid/grid.pdf#page=83) · [Source](../manuscripts/grid/plantcentre.tex) · [Checks](../manuscripts/grid/check_plantcentre.py) · [Output](grid-plantcentre-checks.txt) · [Section 17](grid-mixture.md)

### What to test

Take the uniform grid plant X of Theorem 17.1. At the half-height crossing of the mean posterior overlap, draw two observations independently **given the same X**. Score each by H, the indicator that its conditional mean posterior overlap exceeds 1/2. Let r(X) be the conditional probability of H = 1.

The joint success probability equals E[r(X)²]. Subtracting the square of the success probability leaves Var(r(X)). At half height E[r(X)] tends to 1/2. Theorem 18.1 shows that joint success tending to 1/4 in either model is necessary and sufficient for every interior pair to attain the Gaussian width lower bound in both models. This remains a criterion. The limiting joint success probability has not been computed.

Two fresh plants give no such test. Two posterior draws within one observation answer a different question. The fixed-size crossing uses the first level below or equal to half, so the finite success probability need not equal 1/2. [A separate construction](recovery-profiles.md) shows that the same-plant criterion can fail under vertex transitivity and near-uniform small-set inclusion probabilities. The grid case remains open. [Section 20](grid-dirichlet.md) gives an alternative criterion using one observation law and a reversible generator.

### What changes from Section 17

The common shift can be taken to be a deterministic function C(X). At a deterministic level in the stated interval, y + WU ≤ C(X) predicts the branch with vanishing error. Here y is the expected total sample size, W is the Gaussian scale and U is the spatial noise score. Both U and C depend on X. Conditional recovery probabilities are approximated in **mean absolute error over the plant**, uniformly in the choice of deterministic level. This does not give a bound for the worst plant or every level on a single path.

### Proof dependencies

1. Proposition 18.2 applies to any prior on k-sets in the stated regime under the norm, binary overlap, endpoint and mean-square deletion hypotheses. Sweep independent noise backwards and use the conditional log mass lost per deletion. Its integrated drift bounds the increment between the two endpoint decisions.
2. Given X, tensorization of variance bounds the fluctuations of this increment. Using two conditionally independent trajectories, plants with a genuine chance of each decision in an inner interval must typically have opposite decisions at sufficiently distant endpoints. Subtracting the spatial score then removes the remaining noise fluctuation up to a vanishing error in the iterated limit.
3. Bounded and diverging gaps between levels require separate arguments to select one centre for every level. The selection uses a finite mesh of the unconditional mean and a diagonal limit.
4. Lemma 18.3 tightens the close-pair estimate to a one-sided difference at most B/d⁴. The comparison uses only the independent model and a null pair count divided by the first moment. Lemma 18.4 uses this rate on the high side and an L² projection on the low side. The last step transfers the same centre to fixed sample size by conditioning on a short interval of binomial counts.

### Finite tests

Run `python -B manuscripts/grid/check_plantcentre.py` with Python 3.11 or later. Score conversion and the two-observation identities use fractions. The logarithmic calculations and variance checks use 65-digit decimal arithmetic with absolute tolerance 1e−49. These tests cover finite inputs only. For background on the general variance inequality see [Tropp, Probability in High Dimensions](https://tropp.caltech.edu/notes/Tro21-Probability-High-LN-corr.pdf). No priority claim is made. The manuscript awaits independent review.

### Lean coverage

[Module](../lean/PlantCentre.lean) · [15 statements](plant-centre-statements.txt) · [Axiom audit](plant-centre-axioms.txt)

* `deletion_variance` proves the product variance bound for an arbitrary real function on a finite independent Bernoulli cube. Its right side is (1−p) times the expected sum of squared changes from deleting present bits. The recursive proof splits off one bit and uses nonnegativity of variance for the difference of the two slices. The plant is held fixed.
* `log_square` proves q log²(q) ≤ (1−q)² via a derivative bound, including zero with the Lean convention. `reverse_mean` and `reverse_second` establish the finite sums entering the reverse drift and its second moment before division by the rate.
* `pair_difference` computes the second moment of the difference between independent copies. `same_plant` and `half_height` relate joint success to the second moment of conditional success and to its mean squared deviation from half. `score_transfer` checks the scalar rearrangement for the two scores.

The reverse process limit, quantitative grid estimates, conditional normal approximation, selection of the plant-dependent centre and equivalence of the asymptotic criteria remain paper arguments. From `lean/` in a configured environment, run

```sh
lake build PlantCentre
lake env lean --trust=0 CheckPlantCentre.lean
lake env lean --trust=0 PrintPlantCentre.lean
```
