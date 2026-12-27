# Prescribing recovery profiles in vertex-transitive hypergraphs

[Paper](../manuscripts/recovery-profiles/profiles.pdf) · [Source](../manuscripts/recovery-profiles/profiles.tex) · [Figure 1](../manuscripts/recovery-profiles/profiles.pdf#page=7) · [Checks](../manuscripts/recovery-profiles/check_profiles.py) · [Output](recovery-profiles-checks.txt)

## The question

If all vertices are symmetric and inclusion probabilities of small sets match uniform sampling to high precision, must two independent noisy observations of the same plant give asymptotically independent decisions at half height?

Theorem 1.1 gives a negative answer in independent noise. On n² sites, one may prescribe any probability law ν for the limiting centres in normalized total sample units (y−n)/√n. The fixed-size mean posterior overlap tends to its survival function at continuity points. Independent sampling convolves it with a standard Gaussian. The hypergraph is simple, invariant under a cyclic group transitive on every vertex, and the plant is a uniform edge. Through order n^(1/32), all inclusion probabilities have relative error at most exp(−n^(1/32)) from the uniform k-set baseline. Here k is asymptotic to n^(4/5).

Figure 1 compares a single centre with two equally likely centres at ±2. In independent noise both experiments have limiting success 1/2 at displacement zero. The limiting probabilities of two successes given a shared random plant, averaged over that plant, are 0.25 and about 0.478.

## Scope for the grid

* The parameter θ = 1 gives transitivity on all sites. For θ = 1/2 the cyclic group acts transitively on the active half, and the other half consists of isolated vertices. In that case both models have a positive Gaussian variance component.
* Proposition 1.2 proves the independent-noise mean-square deletion estimate for these examples. Thus the [plant-dependent centre criterion](grid-plantcentre.md) can hold while its centre fluctuates. Its hypotheses do not by themselves imply a single Gaussian.
* The construction is vertex-transitive on its active population. Edge transitivity would force identical conditional success by symmetry. The examples impose no collinearity constraints. They do not decide the grid limit or show which fluctuations occur there.

## How to audit the construction

1. Check the list of balanced sign partitions with their shifts. Distinct partitions have small inner products. A plant is biased towards one partition. Averaging many such layers hides the bias from low-order inclusion tests.
2. Verify that the orbit selection probability is Mπ(X) **per orbit** with π(X) the mass of an individual edge. This preserves the expected count M, including for short orbits. Control competitors in the plant's own orbit separately from independent orbits.
3. In the factorial expansion, the terms of order k³/n² cannot be discarded individually. Subtract the balanced reference value at the correct total count before bounding errors. The planted layer gains the imbalance term and all others lose it.
4. In the narrow range of uncertain expected counts, the error from a qualitative central limit theorem is insufficient. Proposition 1.2 uses a binomial atom bound after exposing the active ordering.

## Reproduction

Run `python -B manuscripts/recovery-profiles/check_profiles.py` with Python 3.10+ and mpmath 1.3.0. Add `--plot` to regenerate the coordinates in `curves.tex`. Compile `profiles.tex` with pdflatex three times from its directory. Figure 1 plots analytic limits. The script exhausts small layer identities, checks a cyclic mixture and compares log falling factorials at 240 decimal digits. The large n values are evaluations of scalar expressions. No hypergraph of those sizes is generated.

Related work includes [Mossel et al.](https://proceedings.mlr.press/v195/mossel23a.html), [Lee et al.](https://arxiv.org/abs/2503.15723) and the [Bayesian proof of the spread lemma](https://doi.org/10.1002/rsa.70008). The existence proof awaits independent review. No priority claim is made.
