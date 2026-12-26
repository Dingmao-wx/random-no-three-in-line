# Comparing avoidance probabilities for several hypergraphs

[Formal statement](../lean/HypergraphComparison.lean) · [General function theorem](../lean/WitnessProducts.lean) · [Grid application](regional-variance.md) · [Printed definitions and checks](dependence-statements.txt)

## A finite inequality

Let $X$ be obtained by retaining each vertex of a finite set $V$ independently with probability $0\le p<1$. For $i$ in a finite index set let $H_i$ be a family of subsets of $V$ and let $A_i$ be the event that $X$ contains no member of $H_i$. Define

$$
D(H_i,H_j)=\frac1{1-p}\sum_{e\in H_i}\sum_{b\in H_j}
 |e\cap b|\,p^{|e\cup b|}.
$$

Then **hypergraph_compare** proves

$$
\prod_i\Pr(A_i)\ \le\ \Pr\left(\bigcap_i A_i\right)
\ \le\ \exp\left(\sum_{i<j}D(H_i,H_j)\right)\prod_i\Pr(A_i).
$$

There is no rank or degree restriction. The edges within each family may intersect arbitrarily. The factor $\Pr(A_i)$ keeps all dependence internal to that family. Only cross-family pairs enter the error. The statement uses products and hence also applies when one probability vanishes. In the formal version the coefficient is $|V\cap e\cap b|$, allowing a larger ambient type.

**Example.** For two simple graphs $G,H$ on $V$, the exponent is exactly

$$
\frac{p^3\sum_x d_G(x)d_H(x)+2(p^2-p^3)|E(G)\cap E(H)|}{1-p}.
$$

A shared edge contributes twice to the degree product sum. Replacing its two $p^3$ contributions by $p^2$ gives the displayed correction. In particular a common vertex without a common edge costs order $p^3$ per incident pair.

## A version for functions

Let $f_i$ be nonnegative functions decreasing under inclusion. For each $x$ give a finite family $W_i(x)$ of sets such that any strict drop from $f_i(S)$ to $f_i(S\cup\{x\})$ requires $U\subseteq S$ for some $U\in W_i(x)$. A family satisfying this implication is called a witness family here. The theorem **compare_many** bounds $\mathbb E\prod_i f_i(X)$ between $\prod_i\mathbb E f_i(X)$ and this product times the exponential of the sum over unordered pairs of

$$
D_{ij}=\frac{p}{1-p}\sum_{x\in V}
\sum_{U\in W_i(x),\,Z\in W_j(x)}p^{|U\cup Z|}.
$$

For avoidance, use the link family $\{e\setminus\{x\}:x\in e\in H_i\}$. For fixed $x$ deleting $x$ on incident edges is injective. Each edge pair is then counted at every vertex of its intersection, which yields the first theorem. The example above follows by expanding this formula.

### Proof by partial resampling

For two functions $f,g$ draw independent samples $X,Y$ and put $X_D=(X\setminus D)\cup(Y\cap D)$. Define $J_V(D;f,g)=\mathbb E[f(X)g(X_D)]$. At $D=\varnothing$ this is the joint average and at $D=V$ it is the product of averages.

**One coordinate.** For $x\in V\setminus D$ put $\Delta_x f(S)=f(S)-f(S\cup\{x\})$. Expanding the Bernoulli choices at $x$ gives the [exact difference](../lean/BernCoupling.lean)

$$
J_V(D;f,g)-J_V(D\cup\{x\};f,g)
=p(1-p)J_{V\setminus\{x\}}(D;\Delta_x f,\Delta_x g).
$$

The right side is nonnegative for decreasing functions. This proves the lower bound.

**Two witnesses.** Under this same coupling, [witness_mass](../lean/WitnessMass.lean) proves

$$
\mathbb E[f(X)g(X_D)\mathbf1_{U\subseteq X}\mathbf1_{Z\subseteq X_D}]
\le p^{|U\cup Z|}J_V(D;f,g).
$$

First drop the requirements on the second sample at $U\cap Z$. Each remaining required coordinate costs at most $p$. Indeed, keeping the other required coordinates fixed, putting that coordinate in the sample can only decrease the weight. If it is shared, both factors decrease. If it is resampled, condition on the other copy first. Iteration over the disjoint lists $U$ and $Z\setminus U$ proves the inequality without dividing by a conditional probability.

**Relative error.** Bound the product of the two drops by summing over all pairs of witnesses. The contribution with both copies of $x$ absent shows that the average after resampling is at least $(1-p)^2 J_{V\setminus\{x\}}(D;f,g)$. The one-coordinate upper factor is consequently at most

$$
1+\frac p{1-p}\sum_{U,Z}p^{|U\cup Z|}.
$$

Multiply over coordinates and use $1+r\le e^r$. A drop of a product of nonnegative decreasing functions implies a drop in at least one factor. Taking the union of their witness families and bounding its sum by the sum over families proves the many-function result by induction. See [the two-function comparison](../lean/ProductComparison.lean) and [the induction](../lean/WitnessProducts.lean).

## Prescribed vertices

Let $F=\prod_i f_i$. Suppose $S,T\subseteq V$ and $F(X\cup S)=F(X)$ whenever $X\cap T=\varnothing$. Then [forced_many](../lean/ForcedComparison.lean) gives

$$
p^{|S|}(1-p)^{|T|}\prod_i\mathbb E f_i(X)
\le \mathbb E[\mathbf1_{S\subseteq X}F(X)]
\le p^{|S|}e^{\sum_{i<j}D_{ij}}\prod_i\mathbb E f_i(X).
$$

Forcing $S$ gives the exact average $p^{|S|}\mathbb E F(X\cup S)$. The lower estimate uses positive correlation of $F$ with avoidance of $T$. The upper estimate uses monotonicity. The [grid proof](regional-variance.md) takes $T$ to be the other points on joining lines.

## Verification scope

These are finite product-measure results. The argument does not supply a comparison for sampling a fixed number of vertices. The proof logs establish correctness of the formal statements. A literature assessment would be needed for a priority claim.

| Module | Checks | Axiom log |
|---|---|---|
| BernCoupling | [16](../lean/CheckBernCoupling.lean) | [Log](bern-coupling-axioms.txt) |
| WitnessMass | [10](../lean/CheckWitnessMass.lean) | [Log](witness-mass-axioms.txt) |
| ProductComparison | [5](../lean/CheckProductComparison.lean) | [Log](product-comparison-axioms.txt) |
| WitnessProducts | [8](../lean/CheckWitnessProducts.lean) | [Log](witness-products-axioms.txt) |
| HypergraphComparison | [9](../lean/CheckHypergraphComparison.lean) | [Log](hypergraph-comparison-axioms.txt) |
| ForcedComparison | [6](../lean/CheckForcedComparison.lean) | [Log](forced-comparison-axioms.txt) |
