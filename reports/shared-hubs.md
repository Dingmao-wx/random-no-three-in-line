# Shared vertices and the detection of dependence among isolates

[Paper](../manuscripts/shared-hubs/hubs.pdf) · [TeX](../manuscripts/shared-hubs/hubs.tex) · [Finite checks](../manuscripts/shared-hubs/check_hubs.py) · [Output](shared-hubs-check.txt)

## What to review

- Theorems 1.1 and 1.2 give an experiment approximation, an operator norm criterion for vanishing testing distance, and a realization result with a uniform trace budget. The union over budgets comes **after** closure at fixed budget. Section 4 explains why ordinary covariance alone fails.
- Lemma 2.1 is independent of hypergraphs. It compares a null product with a single alternative mixture. It does not give a simultaneous Gaussian approximation for every latent parameter as a separate state.
- Section 3.2 transfers both observation laws to fixed size. The true reports are queried adaptively, while each null marginal is recomputed using disjoint pairs. Conditioning the true law alone would leave a gap.
- In Theorem 1.3 the column size scale is sharp for the possibility of leaving the infinitely divisible class. An individual large column need not be visible. Section 6 uses a sign obstruction for the null log likelihood. The parameter in that proof is sufficiently large and fixed. The explicit value 8 in Section 7 concerns a separate example.
- In Theorem 1.4, fix the order before constructing the two hosts. Site projections agree exactly, including at fixed size. Projections involving completion vertices have superpolynomially small error. The gap compares two optimal tests against their respective product references.

## Scope

The [earlier block paper](https://github.com/Dingmao-wx/random-no-three-in-line/blob/23fcd5a31618e968f92bdbac88ea4a90c121774c/manuscripts/isolate-experiments/limits.pdf) classifies a different regime. This draft does not assume disjoint blocks. It requires a different private vertex for each incidence, negligible off-site isolate mass and the bounds in (1.1). Linear triple systems in general need not satisfy these hypotheses. The square grid does not follow from this model. The block and shared-vertex papers should be considered together when deciding the scope of a submission.

The Gaussian likelihood and orthogonal array tools have established precedents, cited in the manuscript. No priority claim or external referee assessment is implied.

## Reproduce

Run `python -B manuscripts/shared-hubs/check_hubs.py` with Python 3.10 or newer. The 13-vertex example checks all sample sizes on a small incidence system before completion. Other checks use rational arithmetic. None of the finite tests proves an asymptotic statement. For the PDF run `pdflatex -no-shell-escape -halt-on-error hubs.tex` three times in the manuscript directory.

## Lean scope

[SharedHubs.lean](../lean/SharedHubs.lean) contains 15 theorems. See the [statements](shared-hubs-statements.txt) and [axiom inventory](shared-hubs-axioms.txt). Use the toolchain and Mathlib revision in the lean directory. Run `lake build SharedHubs`, then `lake env lean --trust=0 CheckSharedHubs.lean` and `lake env lean --trust=0 PrintSharedHubs.lean`.

- Section 4. The proofs bound the sum of squared eigenvalues under a uniform cutoff and compare two weighted quadratic forms given scalar coefficients.
- Section 6. Starting from six raw moments, the module computes the sign at the half-normal moment tuple. It proves the upper exponent estimate, derives the constraint from supplied centred root moment equations and proves eventual failure of the constraint along any sequence with the specified moment convergence. It does not prove the moment convergence, independence arguments or the equivalence of experiments.
- Section 7. The proofs verify the parity toggle on any finite set, preservation of restrictions, impossibility of exact cover by even columns on odd rows, and the real inequality giving the numerical lower bound. They do not formalize the lift to hypergraphs or the probability estimates.

The complete limit theorems remain pen-and-paper arguments.
