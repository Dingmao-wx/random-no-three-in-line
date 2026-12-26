# Conditioning on the optimum with a growing number of regions

[Revised supplement](../manuscripts/mixed-edges/mixed-edges.pdf) · [LaTeX](../manuscripts/mixed-edges/mixed-edges.tex) · [Printed Lean statements](critical-lists-statements.txt) · [Build instructions](../README.md#growing-lists-of-regions)

## What has improved

Fix a uniform sample of size $m=\lfloor T\rfloor$ where $T=Np$. Let $M$ be the largest legal subset size and $\mathbf V$ the vector of isolate counts in up to $s$ deterministic disjoint regions. All edges in the sample are used to decide isolation. The error is

$$
\mathbb E_m d_{\rm TV}\left(\mathcal L_m(\mathbf V\mid M),
         \bigotimes_i {\rm Pois}(\nu_i)\right),\qquad
\nu_i=\mathbb E_p V_i.
$$

The subscript $p$ means independent retention. The outer average allows atypical values of $M$ to have larger error. The regions may change with the host and can include empty sets.

The revision replaces the previous list-length condition by two estimates. In the bounded-mean regime the price from the rank appears only once, independent of the count of regions. In the general regime that price grows like $\sqrt{s}$. The [previous version](https://github.com/Dingmao-wx/random-no-three-in-line/blob/7fa4c79c93f7c9f50445177fd367c1d0abc0dd3b/manuscripts/mixed-edges/mixed-edges.pdf) used a factor $s$.

## Applying the formal results

Start from the [insertion-load definitions](load-optimum.md). Use a finite vertex type at each index, a rank function satisfying **RankOf**, legal singletons and a score extending the free score. For the score that permits at most one completed edge at the arriving vertex, **single_extends** supplies the last hypothesis. The Lean level is the predecessor of the terminal sample size. Write $\mu$ for the independent mean number of isolates, $\lambda$ for the auxiliary mean and $D$ for a lower bound on $\lambda/\mu$.

1. [NormalizedLoad](../lean/NormalizedLoad.lean) records the size, width, gain, dispersion, variance, damage and rounding conditions in Section 3. **normalized_test** proves the original finite test with $\delta=4096Ce$ and $A=100000/\sqrt D$ when $\delta\le1$ and $D\ge10^{10}$. All constants and quantifiers appear in the [statement log](critical-lists-statements.txt).
2. For arbitrary total mean, the [pooled estimate](../lean/PooledRate.lean) gives error at most

$$
204800000[9(s+1)]^k(s+1)Ce+600000\sqrt{s/D}.
$$

   The [uniform limit theorem](../lean/UniformIsolation.lean) permits varying depth $k\ge1$. It requires $D\to\infty$, $s/D\to0$ and $[9(s+1)]^k(s+1)Ce\to0$.

3. For $\mu\le L$ supply an additional regional tolerance $0<v\le1$ satisfying the rounding and free-score variance bounds of Proposition 3.1. [CriticalLoad](../lean/CriticalLists.lean) records exactly these hypotheses and the rank and score requirements. The bounded-test error in **critical_joint** and the conditional distance in **critical_conditional** are at most

$$
9A\sqrt L+36\delta^2 L+9v\sqrt{sL}.
$$

   **critical_lists** assumes $D\to\infty$, $Ce\to0$ and $v\sqrt{s}\to0$. There is no condition coupling $s$ to the rank error. The proof uses a [uniform bound for the Poisson solution](../lean/ConstantStein.lean) and [direct replacement](../lean/DirectTotal.lean). The identity $\sum_i\nu_i\le\mu$ accounts for the dimension-free rank terms.

4. Both conditional limit theorems allow the moment checks to be restricted to indices with $\mu\ge\eta$ for each fixed $\eta>0$. The [sparse estimate](../lean/SparseLabel.lean) works even for an arbitrary natural-number label. Its error is at most 4098 times the independent mean on the union of the regions.
5. **uniform_residues** and **critical_residues** give uniform bounded-test convergence for the counts jointly with $M\bmod q$ toward the product Poisson law times the uniform distribution on residues. Supply the moment assumptions eventually on the full sequence, $q\ge1$ and $q/\sqrt{D\mu}\to0$. This comparison averages over the actual rank.

## From the criterion to a host family

The following part is on paper. In Theorem 1.1 the host has edge sizes from 3 to fixed $r$, uniformly bounded completions within each layer, minimum top degree of order $N^{r-2}$ and $\rho=\mathbb E_p M/T=o(1)$. Write $\tau=T^{r-1}/N\asymp\log N$. When $\mu$ stays bounded above and away from zero the draft derives

$$
O\left(\tau^{-1/2}+\sqrt{\rho}+\tau\sqrt{s/T}\right)
$$

for the conditional distance with the actual independent means. In particular $s=o(T/\tau^2)$ suffices. The key variance estimate sums the uniform pair error over each region using its actual mean. Replacing every individual probability by the largest one can lose this rate.

The conversion from the host assumptions to the moment estimates, the argument for the separate label $M-I$, and Corollary 7.1 for random $B_h$ sets remain on paper. The last step uses a further approximation of the product means, so the displayed rate does not include the error in replacing them by limiting intensities. The deterministic square-grid conjecture is outside this result. These are research drafts for independent review.

## Verification

Lean 4.19.0 recompiled all 24 proof modules affected by the change in **ScaledPrice** in a second build directory using cached dependencies, including **UniformOptimum** and **TripleOptimum**. The eleven modules below contain 64 checked theorem declarations including the later [sparse joint bound](grid-residual.md). Only standard Lean axioms appeared. The statement log used trust level zero.

| Module | Theorems and checks | Axiom output |
|---|---:|---|
| [ScaledPrice](../lean/ScaledPrice.lean) | [7](../lean/CheckScaledPrice.lean) | [Log](scaled-price-axioms.txt) |
| [ResetChannel](../lean/ResetChannel.lean) | [4](../lean/CheckResetChannel.lean) | [Log](reset-channel-axioms.txt) |
| [ResetProduct](../lean/ResetProduct.lean) | [14](../lean/CheckResetProduct.lean) | [Log](reset-product-axioms.txt) |
| [RegionalPrice](../lean/RegionalPrice.lean) | [6](../lean/CheckRegionalPrice.lean) | [Log](regional-price-axioms.txt) |
| [NormalizedLoad](../lean/NormalizedLoad.lean) | [3](../lean/CheckNormalizedLoad.lean) | [Log](normalized-load-axioms.txt) |
| [PooledRate](../lean/PooledRate.lean) | [8](../lean/CheckPooledRate.lean) | [Log](pooled-rate-axioms.txt) |
| [SparseLabel](../lean/SparseLabel.lean) | [5](../lean/CheckSparseLabel.lean) | [Log](sparse-label-axioms.txt) |
| [UniformIsolation](../lean/UniformIsolation.lean) | [3](../lean/CheckUniformIsolation.lean) | [Log](uniform-isolation-axioms.txt) |
| [ConstantStein](../lean/ConstantStein.lean) | [3](../lean/CheckConstantStein.lean) | [Log](constant-stein-axioms.txt) |
| [DirectTotal](../lean/DirectTotal.lean) | [5](../lean/CheckDirectTotal.lean) | [Log](direct-total-axioms.txt) |
| [CriticalLists](../lean/CriticalLists.lean) | [6](../lean/CheckCriticalLists.lean) | [Log](critical-lists-axioms.txt) |
