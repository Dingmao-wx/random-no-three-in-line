# From one moment to differences of the labelled law

[Seven-page research draft](../manuscripts/slices/slices.pdf) · [Source](../manuscripts/slices/slices.tex) · [Finite checks](../manuscripts/slices/check_slices.py) · [Expected output](slices-check.txt)

## Applying the results

1. Index the labels you want to see. Each needs at most $s$ prescribed vertices and avoidance of a family of witnesses of size at most $r$. The families may overlap arbitrarily. For isolation, take the vertex as root and the edges through it with that vertex removed as witnesses. For degree below $b$ use unions of $b$ distinct witnesses. Keep the observation rule fixed as the sample size varies.
2. Bound the $q$th moment of the active label count two window widths before the centre $m$. Alternatively, use independent sampling three widths earlier. In Theorem 3.1, the width $h$ satisfies $\sqrt m=o(h)$ and $h\le m/8$, with $m/N$ bounded away from one.
3. Theorem 1.2 gives the $q$th difference in total absolute mass. For a fixed-size expansion with error $O((\sqrt m/h)^q)$, evaluate (3.2) using derivatives in the **expected sample size**. These derivatives are those of the actual binomial mixture.
4. For the first correction, a qualitative local limit at fixed scaled shifts is enough under Corollary 4.1. In a Poisson model with several types, test whether the quadratic score changes sign on a count level. The sign controls loss of distance on projection. Constancy of its value controls the conditional law.
5. For the square grid, the earlier [Section 4](../manuscripts/edge-law/edge-law.pdf) supplies the moment bounds. With $h=\lfloor n/\log n\rfloor$ this gives a second proof of Lemma 9.2. The smaller conditional location scales still use the finer estimates in that paper.

## Points for independent review

- Check that the tree for a given root is fixed before choosing the small deletion set. Include all edges of that tree. One successful path would not suffice.
- Given the large pool, pad each attainable label's prescriptions separately to $q$ deletions and $s$ retentions. Jensen requires only individual probabilities. Relevance of all coordinates is necessary and can fail to imply that the signed sum survives.
- Verify the factor $N^j/(N)_j$ in the projection, the centred polynomial at negative displacements and the residual estimate outside the local interval. The argument requires no logarithmic separation between $h$ and $\sqrt m$.
- In the example, check both the probability of any discrepancy and the effect of a rare discrepancy on moments. The auxiliary vertices implement the graph by triples. The last connecting triple can only remove isolates.
- The nonzero contribution from the count-three level gives a lower bound for the overall information lost by projection. The coefficient $9/8$ concerns the conditional distance at that level.

## Reproduction

~~~sh
python -B manuscripts/slices/check_slices.py
cd manuscripts/slices
pdflatex -no-shell-escape -halt-on-error slices.tex
pdflatex -no-shell-escape -halt-on-error slices.tex
~~~

The exact checks enumerate all families of witnesses of size at most two on four sites, test the pool argument for overlapping roots and witnesses, compare the projection with independent monomial differentiation, and test the triple construction before adding its connecting edge. They do not verify the limits or establish publication priority.

## Lean verification

**Theorems 1.1 and 1.2.** The [final statements](../lean/SliceTheorems.lean) use mathlib's iterated `fwdDiff`. Their left sides sum absolute differences over all labelled configurations, with no factor of one half. The only inputs beyond finite sets are size and rank inequalities. The proofs require neither a moment bound as a hypothesis nor a regularity or codegree estimate. See the [43 statements](slice-law-statements.txt), [axiom report](slice-law-axioms.txt) and [seven earlier tree results](slices-statements.txt).

| Step | Source and scope |
| --- | --- |
| Simultaneous search tree | [SliceTree](../lean/SliceTree.lean) covers every relevant coordinate across a pool, allowing an empty witness. The moment lemma works for arbitrary deletion probabilities. |
| Uniform sampling | [SliceAverage](../lean/SliceAverage.lean) counts upper intervals and proves the law of nested samples. [SliceCube](../lean/SliceCube.lean) averages the signed measure using an explicit binomial sum. |
| Activation | [SlicePadding](../lean/SlicePadding.lean) pads the individual prescriptions and proves the hypergeometric lower bound and Jensen estimate. [SliceRoots](../lean/SliceRoots.lean) handles absent roots, restricts witnesses and identifies the link model with isolation. |
| From a pool to the law | [SlicePool](../lean/SlicePool.lean) uses [pair cancellation](../lean/EdgeEnsemble.lean). [SliceLaw](../lean/SliceLaw.lean) integrates over the random pool and full sample and chooses the sign of each atom to recover the total absolute mass. |
| Explicit constants | [SliceConstant](../lean/SliceConstant.lean) proves the earlier-sample bound with the pool size in the paper. [SliceTheorems](../lean/SliceTheorems.lean) identifies the two expressions for the padding probability, the geometric sum and the standard difference operator. |
| Collinear triples | [SliceGrid](../lean/SliceGrid.lean) identifies the isolate map with the project's original [core complement](../lean/Conditioning.lean). It uses the existing [determinant-based grid model](../lean/GridConditioning.lean). For $k+q\le 2d$ and $0<h\le k+q-d$ the bound is $C_{q,2}(2/h)^q\mathbb E J_d^q$. |

~~~sh
cd lean
lake build SliceTheorems SliceGrid
lake env lean --trust=0 CheckSliceTheorems.lean
lake env lean --trust=0 PrintSliceTheorems.lean
~~~

For an independent check, inspect `avg`, `atom`, `observe` and `isolates`. The averages divide by the number of subsets of the specified size. In `theorem_one_two` the bounds $k+q-d+s\le l\le k+q$ imply $s\le d$. The theorem also allows order zero. In `theorem_one_one` the order and the earlier sample size are positive. The host may be a proper subset of the ambient finite vertex type.

The finite results do not formalize the projection remainder, the example or the limiting statements. In particular `grid_window` retains the actual earlier moment. Section 6 needs an independent uniform bound on this moment to deduce the asymptotic estimate.
