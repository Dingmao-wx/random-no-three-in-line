# Exact isolate mean in Bernoulli sampling

Let $V=\{0,\ldots,n-1\}^2$. Retain each site independently with probability $p$. Let $I(S)$ count retained sites belonging to no collinear triple in $S$. Write $\mathcal L_x$ for the distinct grid lines through $x$ and another board point, with $x$ removed. Put $k_L=|L|$.

$$
\mathbb E I(S)=\sum_{x\in V} p\prod_{L\in\mathcal L_x}
\left((1-p)^{k_L}+k_L p(1-p)^{k_L-1}\right).
$$

The formula includes boundary sites and singleton lines. For $n=1$ the product is empty and the mean is $p$. The Lean statement is a polynomial identity for real $p$, interpreted probabilistically for $0\le p\le1$.

## Proof map

All names belong to `Conditioning.Square`.

1. **partition** follows from integer determinant identities. Opposite rays of a line belong to the same block. Every other point occurs exactly once.
2. **incident** and **iso_iff** connect the hypergraph of forbidden triples to the condition that every block contains at most one retained site, with the apex retained.
3. **split_mass** splits a finite Bernoulli sum over two disjoint sets using union and intersection as inverse maps. **one_mass** counts the empty set and the singletons. **cap_mass** iterates the split over any pairwise disjoint family of blocks on the board.
4. **site_mass** separates the retained apex. **isolate_mean** sums the resulting site probabilities. The proof uses no independence between different apex events.
5. **loss_iff** gives a deterministic insertion rule. If an absent site x is eligible to be inserted as an isolate and y is a different absent site, inserting y makes x ineligible exactly when the line through x and y already contains one retained point.

## Scope

The mean is for independent sampling. The product does not directly apply to a uniform sample of prescribed cardinality. Applying the conditional limit in GridConditioning still requires asymptotic bounds for the chosen mean and a deviation estimate over the stated range. The finite formula alone establishes neither estimate.

See [Lean source](../lean/GridIsolation.lean) and [axiom audit](grid-isolation-axioms.txt).
