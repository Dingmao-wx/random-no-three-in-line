# Poisson laws for isolated grid points

[Printed definitions and statements](poisson-statements.txt) · [Boundary manuscript](../manuscripts/boundary/boundary.tex) · [Verification commands](../README.md#regional-and-critical-poisson-laws)

Retain each point of the square grid independently with probability $d/n$. A retained point is isolated if no collinear triple of retained points contains it. For a deterministic region $R$ let $X_R$ count the isolated points in $R$, with mean $\mu_R$. Isolation is tested against the entire sample, including points outside $R$.

## Uniform regional approximation

Fix $0<c\le C<\infty$ and a finite bound $B$. Given $\varepsilon>0$, for every sufficiently large $n$, every $d\in[c,C]$ and every $R$ with $\mu_R\le B$, [uniform_regional_poisson](../lean/UniformPoisson.lean) gives

$$
d_{\mathrm{TV}}(\mathcal L(X_R),\mathrm{Poisson}(\mu_R))<\varepsilon .
$$

Here total variation is half the sum of the absolute differences of the count probabilities. The threshold in $n$ is independent of the shapes of the regions and no convergence of their means is required. The proof by compactness gives no explicit threshold. If the means do converge to $\mu$, [regional_poisson_tv](../lean/CriticalPoisson.lean) gives the limit with parameter $\mu$, including $\mu=0$.

## The critical window

Write $A=6/\pi^2$, $c_* = 1/\sqrt A$ and take eventually nonnegative $d_n$ with

$$
A d_n^2\log n-\log n+\log\log n+\log\log\log n\longrightarrow v\in\mathbb R .
$$

The [mean theorem](grid-mean.md) gives the full-grid limit $\lambda=K(c_*)e^{-v}$, where $K$ is the boundary constant. The [critical law](../lean/CriticalPoisson.lean) gives total variation convergence to $\mathrm{Poisson}(\lambda)$ and, in particular, the probability of no isolated points tends to $\exp(-\lambda)$. This proves the distributional assertion of the manuscript's Isolation theorem in the independent sampling model.

## Proof outline

1. [Distinct weights](../lean/DistinctWeights.lean) counts a marked subset by removing its marked point. For site probabilities $q_x\le b$ and $\mu=\sum_{x\in R}q_x$, the weight of repeated entries in a tuple of length $k+1$ is at most $k^2 b\mu^k$. If the relative joint error on each subset $I$ is bounded by a sum of insertion costs $L(I\setminus\{x\},x)$, and $\sum_{x\in R\setminus U}q_x L(U,x)\le D$ for every $k$-subset $U$, the factorial moment error is at most $((k+1)D+k^2 b)\mu^k$.
2. [Joint defects](../lean/JointDefect.lean) charges a collinear triple to one point on a line through two others. At most $k^2 n$ sites lie in this union of joining lines. Such triples force zero joint probability. On legal sets the [pencil comparison](regional-variance.md) controls the logarithm of the probability ratio, and the pair error has a uniform row bound.
3. [Regional moments](../lean/RegionalMoments.lean) combines these estimates. For fixed $k\ge 0$ the falling factorial satisfies

$$
\left|\mathbb E (X_R)_{\underline{k+1}}-\mu_R^{k+1}\right|
\le D_{k,c,C}\frac{(1+\log n)^2}{n^{Ac^2}}\mu_R^k .
$$

The finite inequality assumes $n>0$ and $d/n\le 1/2$. The definition of `momentRate` gives the explicit coefficient. It depends on the order, so the proof takes limits at fixed order.

4. [Finite inversion](../lean/PoissonSieve.lean) bounds the error after truncating the alternating sum for $\Pr(X=k)$ at index $m$ by $\mathbb E(X)_{\underline{k+m+1}}/(k!(m+1)!)$. Taking the sample limit first and then increasing $m$ gives the count probabilities.
5. [Count variation](../lean/CountVariation.lean) sums the pointwise minimum of the two laws by dominated convergence. A subsequence argument in the compact interval of allowed means yields the uniform result.

## Scope and verification

The [fixed-size argument](fixed-critical.md) transfers the critical count laws to uniform samples. The [last-occurrence proof](last-isolate.md) relates the count law to an entire random ordering. The [spatial comparison](spatial.md) proves joint convergence on disjoint regions. The [point process proof](process.md) verifies the bounded continuous functional limit in Lean. The [conditional proof](scores.md) treats counts given the optimum under Bernoulli sampling. The deterministic no-three-in-line problem remains open in this work.

Lean 4.19.0 compiled the seven modules with cached dependencies. The [statement printer](../lean/PrintPoisson.lean) ran with `--trust=0`. The 45 theorem checks report only propext, Classical.choice and Quot.sound or subsets thereof. A fresh installation of dependencies was not tested.

| Module | Theorem checks | Axiom output |
| --- | --- | --- |
| [DistinctWeights](../lean/DistinctWeights.lean) | [9](../lean/CheckDistinctWeights.lean) | [Log](distinct-weights-axioms.txt) |
| [PoissonSieve](../lean/PoissonSieve.lean) | [8](../lean/CheckPoissonSieve.lean) | [Log](poisson-sieve-axioms.txt) |
| [CountVariation](../lean/CountVariation.lean) | [5](../lean/CheckCountVariation.lean) | [Log](count-variation-axioms.txt) |
| [JointDefect](../lean/JointDefect.lean) | [7](../lean/CheckJointDefect.lean) | [Log](joint-defect-axioms.txt) |
| [RegionalMoments](../lean/RegionalMoments.lean) | [5](../lean/CheckRegionalMoments.lean) | [Log](regional-moments-axioms.txt) |
| [CriticalPoisson](../lean/CriticalPoisson.lean) | [7](../lean/CheckCriticalPoisson.lean) | [Log](critical-poisson-axioms.txt) |
| [UniformPoisson](../lean/UniformPoisson.lean) | [4](../lean/CheckUniformPoisson.lean) | [Log](uniform-poisson-axioms.txt) |
