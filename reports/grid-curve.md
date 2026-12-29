# The error curve for simulating a partially observed random grid

[14-page research draft](../manuscripts/grid-curve/grid-curve.pdf) · [Source](../manuscripts/grid-curve/grid-curve.tex) · [Checks](../manuscripts/grid-curve/check_curve.py) · [Transcript](grid-curve-check.txt)

### Claim for review

See [Theorem 1.1](../manuscripts/grid-curve/grid-curve.pdf#page=2) under the first pair window (1.1). After observing all sampled sites in sampled collinear triples, approximate the remaining conditional law using a random label and independent site decisions. At fixed size each component separately conditions on the remaining count. The rate is $R=\lim\log K/(\mu\log n)$ with natural logs. The draft derives limiting total variation $1-\exp(-q((1-2R)_+))$ for either experiment.

The convex programme (1.2) retains mass $m$ under two density caps in each boundary chart. Sites are marked according to the presence of a covered site on the axis parallel to the side. Only the marked density incurs the normal cost. Both densities contribute to the tangential cost. Allocating more labels to the marked part strictly improves the earlier uniform bound when $0<R<1/2$. This is approximation of a distribution, not prediction of the realised points.

### Audit order

1. [Sections 1 and 2](../manuscripts/grid-curve/grid-curve.pdf#page=1) use the [boundary draft](../manuscripts/boundary/boundary.pdf), [covered-part estimates](../manuscripts/prediction/prediction.pdf#page=7) and [graph label bounds](../manuscripts/grid-labels/grid-labels.pdf). Check the axis mark after conditioning, including shared pivots in the second moment. The first two marks have different costs even at identical positions.
2. [Section 3](../manuscripts/grid-curve/grid-curve.pdf#page=4) transfers a one-sided cut comparison to arbitrary subcolours of the realised isolates. Inspect the loss from selecting two shorter lists and the growing-centre pencil argument. The positive side of the kernel has to be polylogarithmically bounded.
3. [Sections 4 and 5](../manuscripts/grid-curve/grid-curve.pdf#page=6) identify the same average over primitive residues and moving intervals in the two line ranges. Check the frequency coefficient (4.2), the factor of two in the triangular kernel, the conditional colour split, the diagonal subtraction and the order of cutoffs. The empirical sample is used only after restricting to a common target event.
4. [Section 6](../manuscripts/grid-curve/grid-curve.pdf#page=12) combines the two strict cutoffs. [Section 7](../manuscripts/grid-curve/grid-curve.pdf#page=13) gives dual certificates, scalar bounds (7.2) and the exact closed segment (7.3). Outside the closed segment, the variational formula determines the value without a claim of an elementary closed form.

### Reproduction

Run `python -B manuscripts/grid-curve/check_curve.py` with assertions enabled. It imports the boundary profile routines in the same repository, evaluated here at $c_0$. The first three lines are exact checks. The later table takes $b=1$ and estimates the profile by finite sums and midpoint integration. It illustrates the analytic brackets, with no certified rounding or truncation enclosure. Build the TeX with three passes of `pdflatex -no-shell-escape -halt-on-error grid-curve.tex` inside its folder.

The manuscript cites [Fekete and Kunszenti-Kovács](https://arxiv.org/abs/2203.07581) for related sampling lemmas and [Tropp](https://users.cms.caltech.edu/~jtropp/books/Tro14-Introduction-Matrix-FnTML-rev.pdf) for matrix Bernstein. The asymptotic proof and dependencies require independent verification. No priority claim is made.

### Formal verification

[Source](../lean/GridCurve.lean) · [14 statements](grid-curve-statements.txt) · [Axiom report](grid-curve-axioms.txt)

The theorem `Conditioning.GridCurve.two_cutoffs` is Lemma 6.1 for any finite set, arbitrary nonnegative masses and real levels in the closed unit interval. The short-line indicator is strict. The Lean proof of the positive kernel uses finite induction on the smallest remaining level in `minimum_energy`, allowing signed coefficients. It then applies the centred inequality `bridge` and the pointwise comparison `folded`. It needs neither a uniform mesh nor an integral identity.

The lemmas `linear_cell`, `square_dual` and `cap_optimal` check the finite inequalities behind the dual and the scalar bound. The limiting optimisation problem, random sampling comparison, line estimates and asymptotic theorem remain paper arguments. In the pinned environment, run from `lean/`.

```sh
lake build GridCurve
lake env lean --trust=0 CheckGridCurve.lean
lake env lean --trust=0 PrintGridCurve.lean
```
