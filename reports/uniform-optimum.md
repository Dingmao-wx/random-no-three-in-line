# What does the optimum reveal about regional isolate counts?

[Lean theorems](../lean/UniformOptimum.lean) · [Printed statements](uniform-optimum-statements.txt) · [Earlier finite estimates](fixed-optimum.md) · [Build commands](../README.md#uniform-conditional-limit-at-fixed-sample-size)

## Result

Choose a uniform subset of exactly $m=\lfloor dn\rfloor$ sites of the $n$ by $n$ square grid. Let $M$ be the maximum cardinality of a subset of this sample with no three collinear. For deterministic pairwise disjoint regions $U_i$, let $V_i$ count sampled sites in $U_i$ that lie in no collinear triple of the **whole sample**. Write $\mu_i$ for the corresponding expectation in the independent model with retention probability $p=d/n$. Put $Q=\bigotimes_i\operatorname{Pois}(\mu_i)$.

For every fixed $0<c\le C$ and integer $S$, **uniform_optimum** proves

$$
\sup_{d\in[c,C]}\ \sup_{|U|\le S}
\sum_{j:\Pr_m(M=j)>0} \Pr_m(M=j)
\,d_{\rm TV}\bigl(\mathcal L_m(V\mid M=j),Q\bigr)\longrightarrow 0 .
$$

The inner supremum is over disjoint lists. Region shapes and means may change with $n$ and $d$. Empty regions are allowed. The event in the total variation supremum can depend on $j$. Averaging over the attained values of $M$ is essential. The assertion gives no uniform estimate at an individual rare conditioning value. The formal statement uses the one-sided event supremum, equivalent to total variation for probability laws.

**slow_growth** proves the same assertion for some nondecreasing $S=s(n)\to\infty$ depending only on the density interval. It selects a length by diagonalization. Section 4 of the [finite comparison note](fixed-optimum.md) gives a separate paper argument with an explicit power of $\log n$, the residual label $M-I$, and the change to fixed-size means. The [subsequent formalization](grid-residual.md) covers the residual label and more general corrections. The explicit rate and the mean conversion remain on paper.

## How the regional errors disappear

1. Remove empty regions, keeping their positions for reinsertion. Order the others by increasing mean. The [transport lemma](../lean/RegionOrder.lean) acts on the test as well as the count vector. An adjacent swap of independent Poisson variables is justified by absolute summability against their product masses. This step costs zero.
2. For a remaining suffix starting at mean $\nu>0$, all means $x$ in the suffix satisfy $x\ge\nu$. If a regional cost is bounded by $D\sqrt{x}$, then its contribution after normalization is at most $D\sqrt{\nu/x}\le D$. The [suffix estimate](../lean/SuffixPrice.lean) uses this separately for the source and target costs. It never requires a uniform lower bound on positive means.
3. Set $t=\max(1,\lfloor\delta\sqrt{\nu}\rfloor)$ with $0<\delta\le 1$. If $\delta\sqrt{\nu}<2$, use the direct comparison. Otherwise $\delta\sqrt{\nu}/2\le t\le\delta\sqrt{\nu}$, which controls both the displacement divided by $t$ and the cost of smoothing. Write $F_0=0$, $F_{j+1}=3+6S F_j$. At depth $k$ the [loss per replacement](../lean/ScaledPrice.lean) is at most

$$
L=2(S+1)F_k\bigl((1+S+20000S)\delta+8\delta\bigr)
  +6(A+S\delta)+48\delta+6(S+1)\delta.
$$

The [global bound](../lean/GlobalBudget.lean) is the maximum of $SL$ and $4098\delta+S|\mathrm{steinRate}|$. The latter applies when the whole-grid mean is below $\delta$. This also handles samples so sparse in isolates that the auxiliary score need not have large mean.

## Choosing the parameters in order

* Put $r=(6/\pi^2)c^2/3$, choose $k$ with $rk\ge1$, and use $B=\lceil n^r\rceil$. Then $B^k\ge n$ and eventually $B\ge1+\log n$. The [peak-site bound](../lean/GridPower.lean) gives $\mu B^2/n=O_{c,C}(n^{-r})$ for the whole-grid mean $\mu$.
* Given $S$ and the error tolerance, choose $A=\delta$ small enough for both terms of the global bound at zero Stein error. The depth is already fixed. Choose the release cutoff $K$ to make the amplification lower bound $D_K$ satisfy $D_K\ge2$, $\delta D_K\ge1$ and $A\sqrt{D_K}\ge100000$. When $\mu\ge\delta$, the auxiliary mean $\lambda$ satisfies $\lambda\ge D_K\mu\ge1$ and the gap is at least $\lambda/2$.
* Choose $Y$ large, then $X>0$ small, as in [choose_budget](../lean/ChooseBudget.lean). The two cutoffs are $\lambda Y$ and $\lambda B Y$. The requisite rank and isolate estimates become $1024\mathbb E_p M\le nX$ and $2048\mu B^2\le nX$. The first follows from the uniform sublinear rank estimate. The second follows from the preceding power bound.
* With all these constants fixed, [eventual_global](../lean/EventualGrid.lean) handles the two variance estimates, rounding and both rank and isolate bounds uniformly. In particular the proof uses the release variance limit only for fixed $K$. The [rounding argument](../lean/SliceScale.lean) works at the source level $m-1$ with the exact ratio $m/(n^2-m+1)$.
* For each integer $i$ take a threshold $T_i$ giving error less than $1/(i+1)$ at length at most $i$. Select the largest $i\le n$ with $i=0$ or $T_i\le n$. The eligible sets are nested and every fixed $i$ eventually belongs, proving the last assertion.

## Verification

Lean 4.19.0 compiled the 12 modules below in a second build directory using cached dependencies. The 41 theorem checks report only standard Lean axioms. The [statement log](uniform-optimum-statements.txt) was printed with the trust level set to zero. Earlier dependencies and the manuscript's separate analytic argument have their own verification scopes.

| Module | Theorems and checks | Axiom output |
|---|---:|---|
| [RegionOrder](../lean/RegionOrder.lean) | [3](../lean/CheckRegionOrder.lean) | [Log](region-order-axioms.txt) |
| [ScaledPrice](../lean/ScaledPrice.lean) | [7](../lean/CheckScaledPrice.lean) | [Log](scaled-price-axioms.txt) |
| [SuffixPrice](../lean/SuffixPrice.lean) | [4](../lean/CheckSuffixPrice.lean) | [Log](suffix-price-axioms.txt) |
| [OrderedOptimum](../lean/OrderedOptimum.lean) | [2](../lean/CheckOrderedOptimum.lean) | [Log](ordered-optimum-axioms.txt) |
| [SliceScale](../lean/SliceScale.lean) | [4](../lean/CheckSliceScale.lean) | [Log](slice-scale-axioms.txt) |
| [ScaleAlgebra](../lean/ScaleAlgebra.lean) | [4](../lean/CheckScaleAlgebra.lean) | [Log](scale-algebra-axioms.txt) |
| [GridCutoff](../lean/GridCutoff.lean) | [3](../lean/CheckGridCutoff.lean) | [Log](grid-cutoff-axioms.txt) |
| [GlobalBudget](../lean/GlobalBudget.lean) | [3](../lean/CheckGlobalBudget.lean) | [Log](global-budget-axioms.txt) |
| [GridPower](../lean/GridPower.lean) | [6](../lean/CheckGridPower.lean) | [Log](grid-power-axioms.txt) |
| [ChooseBudget](../lean/ChooseBudget.lean) | [2](../lean/CheckChooseBudget.lean) | [Log](choose-budget-axioms.txt) |
| [EventualGrid](../lean/EventualGrid.lean) | [1](../lean/CheckEventualGrid.lean) | [Log](eventual-grid-axioms.txt) |
| [UniformOptimum](../lean/UniformOptimum.lean) | [2](../lean/CheckUniformOptimum.lean) | [Log](uniform-optimum-axioms.txt) |
