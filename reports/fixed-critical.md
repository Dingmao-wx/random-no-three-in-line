# Transferring isolate counts to a fixed sample size

[Formal statements](fixed-critical-statements.txt) · [General theorem](../lean/SliceLimit.lean) · [Grid application](../lean/FixedCritical.lean) · [Boundary manuscript](../manuscripts/boundary/boundary.tex)

A uniform sample of $m$ vertices assigns equal mass to every $m$-subset. A Bernoulli sample keeps vertices independently with probability $p$. Adding a vertex can create an isolate or destroy several. The following comparison uses the average effect of deleting a uniformly chosen vertex.

## A general transfer theorem

Let $V$ have size $N$. For $f$ on subsets of $V$, assume $0\le f(S)\le |S|$ and

$$
\sum_{x\in S} f(S\setminus\{x\})\ \ge\ (|S|-1)f(S).
$$

Write $F_j$ for the uniform average of $f$ on $j$-subsets and $B(p)$ for its Bernoulli average. Double counting an incident pair of subsets of consecutive sizes gives $jF_{j+1}\le(j+1)F_j$. Thus $F_j/j$ decreases weakly for $j\ge1$. See [DeletionSlices](../lean/DeletionSlices.lean).

Take $1\le m\le N$, $0\le p_-\le p_+\le1$, and $\delta>0$ with $t_-=Np_-\le m-\delta$ and $t_+=Np_+\ge m+\delta$. Put

$$
E(m,\delta,t)=\frac{2m}{\delta^4}(3t^2+t).
$$

The [finite bounds](../lean/SliceBracket.lean) give

$$
B(p_+)-E(m,\delta,t_+)\ \le\ \frac{t_+}m F_m,
\qquad
\frac{t_-}m F_m\ \le\ B(p_-)+E(m,\delta,t_-).
$$

To see the second inequality, let $J$ be the sample size under $p_-$. For $j\le m$ one has $(j/m)F_m\le F_j$, including at $j=0$. For $j>m$ the excess is at most $j\le m+(j-t_-)\le 2m((j-t_-)/\delta)^4$. The last step uses $\delta\le m$ and $j-t_-\ge\delta$. For the first inequality the unfavorable case is $j<m$, where the excess is at most $m$. Averaging uses the [fourth central moment](../lean/SizeFourth.lean) bound $\mathbb E(J-t)^4\le 3t^2+t$.

Along a sequence, suppose $t_\pm/m\to1$ and both penalties vanish. If both Bernoulli averages converge to the same finite value then $F_m$ has that limit. The hypotheses hold, for example, when $m\to\infty$, $t_\pm=m\pm\delta$, $m^{3/4}=o(\delta)$ and $\delta=o(m)$, provided the two probabilities are feasible.

### From expectations to laws

Let $X$ be a nonnegative integer statistic such that $f_k=\min(X,k)$ satisfies the deletion inequality and bounds above for every $k$. Assume that each Bernoulli count probability at both endpoints converges to the same limit $g_i$, where $\sum_i g_i=1$. Then the uniform count law converges to $g$ in total variation.

Indeed, the capped mean equals $k-\sum_{i<k}(k-i)\Pr(X=i)$. Each capped mean therefore transfers, and successive inversion recovers every count probability. Summing the pointwise minimum with the limiting law upgrades this to total variation. Only finite sums enter the inversion, so no uniform moment bound is needed for this distributional statement.

For **every finite hypergraph**, take $X$ to be the number of sampled isolates in a specified region. Choose any $f_k(S)$ of these isolates. Every chosen vertex survives deletion of any other sampled vertex as an isolate. Summing over deletions proves the required inequality. The region may change at every index, and isolation is tested in the whole sample. The special case is formalized as `Bracket.isolate_tv`. No degree, uniformity or codegree condition occurs in this transfer step. Proving a common Bernoulli limit remains a separate requirement.

## Critical square grid

Let $A=6/\pi^2$, $c_*=\pi/\sqrt6$, and let $d_n$ be eventually nonnegative. Suppose

$$
A d_n^2\log n-\log n+\log\log n+\log\log\log n\longrightarrow v\in\mathbb R.
$$

In a uniform sample of exactly $\lfloor d_n n\rfloor$ sites from the $n$ by $n$ square, let $X$ count sites in no sampled collinear triple. With $\lambda=K(c_*)e^{-v}$, the formal results give

$$
\mathbb E X\to\lambda,\qquad
d_{\mathrm{TV}}(\mathcal L(X),\mathrm{Poisson}(\lambda))\to0,\qquad
\Pr(X=0)\to e^{-\lambda}.
$$

The [grid bracket](../lean/GridBracket.lean) uses $p_\pm=(d_n\pm2n^{-1/8})/n$ and $\delta=n^{7/8}$. The extra factor two absorbs the rounding error. Both endpoint means of the sample size are asymptotic to $c_* n$, and the penalties are $O(n^{-1/2})$. This rate bounds the bracketing penalties alone. The shift in the critical coordinate vanishes because $n^{-1/8}\log n\to0$. Thus the [Bernoulli theorem](poisson.md) applies at both endpoints. The expectation assertion uses the untruncated deletion inequality separately.

### Moving regions

Let $M_R(x)$ denote the regional Bernoulli mean at probability $x/n$. If $R_n$ is any deterministic sequence of regions and $M_{R_n}(d_n)\to\mu$, the [regional theorem](../lean/FixedRegions.lean) gives the same expectation limit under fixed-size sampling and total variation convergence to $\mathrm{Poisson}(\mu)$. The key estimate is

$$
|xM_R(y)-yM_R(x)|\le |xM_V(y)-yM_V(x)|.
$$

For positive feasible parameters each site's conditional isolation probability given its retention decreases weakly with the retention probability. Hence every site contributes with the same sign to the scaled difference. The full-grid critical mean then controls both perturbations for every region.

## Scope and checks

The proof concerns a count observed at a single sample size. A zero count at one time allows later isolates to appear. The [uniform-order argument](last-isolate.md) controls this possibility and proves the last-occurrence theorem. The [spatial comparison](spatial.md) treats the full isolate set and joint box counts in the window. The [conditional proof](scores.md) treats counts given the optimum in the Bernoulli model. Conditioning on the optimum at fixed size and full fixed-size asymptotics outside the critical window require separate verification.

Lean 4.19.0 compiled the seven modules with cached dependencies. The [statement printer](../lean/PrintFixedCritical.lean) ran with `--trust=0`. The 52 theorem checks use only propext, Classical.choice and Quot.sound or subsets thereof. A fresh dependency installation was not tested. See the [verification commands](../README.md#deletion-inequalities-and-fixed-size-sampling).

| Module | Theorem checks | Axiom output |
| --- | --- | --- |
| [DeletionSlices](../lean/DeletionSlices.lean) | [6](../lean/CheckDeletionSlices.lean) | [Log](deletion-slices-axioms.txt) |
| [SizeFourth](../lean/SizeFourth.lean) | [4](../lean/CheckSizeFourth.lean) | [Log](size-fourth-axioms.txt) |
| [SliceBracket](../lean/SliceBracket.lean) | [4](../lean/CheckSliceBracket.lean) | [Log](slice-bracket-axioms.txt) |
| [SliceLimit](../lean/SliceLimit.lean) | [13](../lean/CheckSliceLimit.lean) | [Log](slice-limit-axioms.txt) |
| [GridBracket](../lean/GridBracket.lean) | [11](../lean/CheckGridBracket.lean) | [Log](grid-bracket-axioms.txt) |
| [FixedCritical](../lean/FixedCritical.lean) | [8](../lean/CheckFixedCritical.lean) | [Log](fixed-critical-axioms.txt) |
| [FixedRegions](../lean/FixedRegions.lean) | [6](../lean/CheckFixedRegions.lean) | [Log](fixed-regions-axioms.txt) |
