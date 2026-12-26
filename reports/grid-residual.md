# Conditional isolation after correcting the optimum

[Paper, Section 8](../manuscripts/mixed-edges/mixed-edges.pdf) · [Printed statements](grid-residual-statements.txt) · [Build commands](../README.md#corrected-grid-labels) · [Boundary draft](../manuscripts/boundary/boundary.pdf)

## What can one observe in a random grid?

Choose exactly $\lfloor dn\rfloor$ points uniformly in the $n\times n$ square. A sampled point is isolated if it belongs to no collinear triple of the **whole sample**. Let $V$ count these points in a deterministic list of disjoint regions. Let $I$ count them in the whole grid and let $M$ be the largest size of a subset in general position.

Every isolated point belongs to every optimum, so the optimum on the nonisolated core is $M-I$. Take $R=M-I$, or more generally $R=u(M+\psi(V))$ with an integer correction changing by at most $J$ on a unit change to any single count. The readout $u$ may encode any countable output. Subtraction takes place in the integers before the readout. For example, one may subtract the largest regional count or the number of occupied regions. Both have sensitivity one.

For fixed $J$ and a fixed bound on the number of regions, **uniform_grid_labels** and **uniform_grid_residual** give

$$
\mathbb E_R\, d_{\rm TV}\big(\mathcal L(V\mid R), Q\big) \longrightarrow 0.
$$

Here $Q$ is the product of Poisson laws with the regional expectations for independent sampling at $p=d/n$. Convergence is uniform over $0<c\le d\le C<\infty$ for fixed $c,C$, the regions, and the indicated corrections and readouts. This average allows exceptional values of $R$. The statement uses one observation. Observing both $M$ and $M-I$ reveals $I$ and can spoil the approximation when the regions partition the grid.

For the core label, **grid_residual_growth** also supplies a nondecreasing, diverging region bound by diagonalization. Its speed is unspecified. The [previous uniform proof](uniform-optimum.md) treated $M$. The square has pairs with unboundedly many completions, so **grid_family** uses the grid estimates for short lines directly. The explicit rate for [mixed hosts](critical-lists.md) requires different hypotheses.

## A reusable sufficient condition

Theorem 8.1 on paper assumes two bounds for all tests of absolute value at most one. With $Z\sim Q$ independent of $(M,V)$, assume that replacing $(M,V)$ by $(M,Z)$ costs at most $E$ in test expectation. Also assume that translating $M$ by any integer $j$ costs at most $a|j|+b$. If the sum of the Poisson means is at most $\mu$, then the cost of replacing $(R,V)$ by $(R,Z)$ is at most

$$
2E+aJ\sqrt{2\mu}+b.
$$

The comparison retains the **actual marginal of the corrected observation**. First replace the counts both inside the correction and outside it. An independent second Poisson vector then separates the two uses of those counts. Translation controls this step since the expected absolute difference between the two corrections is at most $J\sqrt{2\mu}$. Finally restore the sampled counts inside the correction, paying the second $E$. The extra shift term has no separate factor for the length of the list.

The paper gives an abstract obstruction. Take $V$ Poisson of mean one, $U$ independent uniform on $\{0,\ldots,\ell-1\}$ and $M=V+U$. The two input errors for bounded tests vanish for fixed translations as $\ell$ grows. Yet $M+(\ell-1)V=\ell V+U$ reveals $V$. This example makes no sharpness claim for grids.

## How the formal statements fit together

* **adjusted_joint** proves the finite uniform-sample version. The parameter $m$ in the move hypothesis corresponds to size $m+1$. In the source, $K$ denotes sensitivity, the translation intercept is four times the move parameter $b$, and the readout maps integers to natural numbers. **OffsetLip** tests a coordinate between any prefix and suffix. A correction on a prescribed length can be extended by zero on other lengths.
* **line_center**, **product_envelope** and **product_pair** use a quadratic upper bound integrated against Poisson coordinates. This handles unbounded corrections while keeping the comparison tests bounded. **integer_translation** treats shifts of either sign. **corrected_bound** gives the simplified error $2E+2KA+4\delta^2$ under the channel bounds.
* **uniform_offsets** and **critical_offsets** use the respective growth and normalized load hypotheses in the [list comparison](critical-lists.md), with $K_n/\sqrt{D_n}\to0$. **uniform_remaining** and **critical_remaining** need room for one extra region. Prepend the complement, subtract the total, then discard the complement count. **sparse_joint** handles small means even for arbitrary labels.
* For a modular observation the reference factor is uniform. Under the joint uniform-residue bound, **residue_relabel** allows any permutation of the residues selected by the counts with no increase in the error. **residue_add** includes arbitrary count-dependent natural offsets. Only the residue is observed.

The fully abstract statement and its counterexample are paper arguments. Lean covers the finite hypergraph comparison, limits under the stated moment hypotheses, and the square-grid conclusions directly. The mixed host estimates, transference and arithmetic applications still require paper review. No claim of priority is made.

## Verification

Lean 4.19.0 compiled the ten modules below in a second build directory with cached dependencies. The 54 checked declarations include four earlier declarations in **SparseLabel**. The axiom logs contain only standard Lean axioms. The printed statement check ran at trust level zero.

| Module | Checked declarations | Axioms |
| --- | ---: | --- |
| [SparseLabel](../lean/SparseLabel.lean) | [5](../lean/CheckSparseLabel.lean) | [Log](sparse-label-axioms.txt) |
| [PoissonEnvelope](../lean/PoissonEnvelope.lean) | [6](../lean/CheckPoissonEnvelope.lean) | [Log](poisson-envelope-axioms.txt) |
| [ProductShift](../lean/ProductShift.lean) | [5](../lean/CheckProductShift.lean) | [Log](product-shift-axioms.txt) |
| [SliceExchange](../lean/SliceExchange.lean) | [4](../lean/CheckSliceExchange.lean) | [Log](slice-exchange-axioms.txt) |
| [LabelShift](../lean/LabelShift.lean) | [3](../lean/CheckLabelShift.lean) | [Log](label-shift-axioms.txt) |
| [CorrectedRank](../lean/CorrectedRank.lean) | [9](../lean/CheckCorrectedRank.lean) | [Log](corrected-rank-axioms.txt) |
| [UniformOffsets](../lean/UniformOffsets.lean) | [9](../lean/CheckUniformOffsets.lean) | [Log](uniform-offsets-axioms.txt) |
| [GridLabel](../lean/GridLabel.lean) | [3](../lean/CheckGridLabel.lean) | [Log](grid-label-axioms.txt) |
| [GridResidual](../lean/GridResidual.lean) | [7](../lean/CheckGridResidual.lean) | [Log](grid-residual-axioms.txt) |
| [ResidueRelabel](../lean/ResidueRelabel.lean) | [3](../lean/CheckResidueRelabel.lean) | [Log](residue-relabel-axioms.txt) |
