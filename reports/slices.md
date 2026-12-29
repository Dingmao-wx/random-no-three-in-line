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

[Source](../lean/SliceTree.lean) · [Statements](slices-statements.txt) · [Axiom report](slices-axioms.txt)

Fix the full sample first. Discard labels whose roots are absent and discard witnesses missing a vertex. In the resulting system a deletion set activates a label if it avoids the root and hits every surviving witness.

- `cover` constructs one bounded set containing every indispensable deletion, uniformly over all solutions up to the size budget. It allows empty witness sets.
- `relevant` adds the root. `pool` takes the union over attainable labels. `pool_count` bounds the number of possible fully relevant cubes by a power of the total cover size.
- `moment` proves the weighted Jensen step given separate probability bounds for the labels. Use the uniform weights on the deletion sets, their activation indicators for the label functions and the active count as the total.
- The earlier [cube cancellation](../lean/EdgeEnsemble.lean) applies to a scalar test of the active set when a coordinate is irrelevant. The random pool averaging, padding probability, binomial projection, limiting laws and main theorems as a whole are outside this Lean check.

~~~sh
cd lean
lake build SliceTree
lake env lean --trust=0 CheckSliceTree.lean
lake env lean --trust=0 PrintSliceTree.lean
~~~
