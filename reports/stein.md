# Isolate counts, the nonisolated sample and the optimum

[Lean statements](stein-statements.txt) · [Build and audit commands](../README.md#poisson-comparison-with-the-core-and-optimum) · [Boundary draft](../manuscripts/boundary/boundary.tex)

## What can be observed together with the counts?

Take an independent Bernoulli sample $S$ from the $n$ by $n$ grid, with $p=d/n$, $0<c\le d\le C$, $n\ge1$ and $p\le 1/2$. Let $B$ be the set of retained sites belonging to some retained collinear triple. Write $I_U=|U\cap(S\setminus B)|$, $\mu_U=\mathbb E I_U$ for each deterministic region $U$. Isolation always uses the entire sample. Denote the whole-grid count and its mean by $I,\mu$. Write $M=M(S)$ for the largest size of a subset with no three collinear, and $R=M(B)$. Every isolate can be added to every admissible subset of $B$, so $M=R+I$.

For any list of pairwise disjoint regions $U_1,\ldots,U_s$ let $V=(I_{U_i})_{i=1}^s$ and take $Z$ with independent Poisson coordinates of means $\mu_{U_i}$, independent of $S$. Define

$$
v_n=D(C)\frac{(1+\log n)^2}{n^{6c^2/\pi^2}},\qquad
\eta_n=6\left(\sqrt{C/n+v_n}+2\sqrt{C^3/n}\right)
$$

with $D(C)$ from the [regional variance bound](regional-variance.md). Errors below use tests bounded in absolute value by one. On countable spaces the supremum of these errors is twice the usual total variation distance.

**Verified in Lean.** For every such test $h$,

$$
|\mathbb E h(B,V)-\mathbb E h(B,Z)|\le s\eta_n.
$$

The label $B$ exposes the entire set of nonisolated points. In particular the bound applies to $R$. Regions can be empty or fail to cover the grid. No assumptions on relative sizes or on boundedness of the means are needed. The fixed-$s$ limit is formalized in `uniform_core_vector`. The finite bound also gives convergence for growing $s$ whenever $s\eta_n\to0$, for example

$$
s=o\left(\min\left\{\sqrt n,\frac{n^{3c^2/\pi^2}}{1+\log n}\right\}\right).
$$

With a single whole-grid region let $Z_0\sim\operatorname{Pois}(\mu)$ be independent of $S$. The error for $M$ versus $R+Z_0$ is at most $\eta_n$ for every unit test. A stronger estimate holds for individual masses, with $\pi_j=e^{-\mu}\mu^j/j!$ for $j\ge0$ and zero for negative indices,

$$
\sqrt\mu\,\sup_k\left|\Pr(M=k)-\mathbb E\pi_{k-R}\right|\le\eta_n/6.
$$

Lean proves the bound for each natural $k$ with a common right side. Negative $k$ give zero. If $\mu\to\infty$, Stirling's formula then gives $\sup_k\Pr(M=k)\le(1+o(1))/\sqrt{2\pi\mu}$. This last application of Stirling is a paper deduction.

**Conditioning on the original optimum.** Observing $M$ is different because inserting an isolate raises $M$ by one. The verified flow criterion below specifies sufficient estimates to replace $B$ by $M$ in the comparison. The [short-line proof](scores.md) now verifies the Bernoulli grid conclusion in Lean using a different construction. The two comparisons are separate, since observing $R$ and $M$ together determines $I$.

## A finite hypergraph comparison

In a finite hypergraph call a sampled vertex isolated if it belongs to no edge fully contained in the sample. For a region $U$ let $N=I_U$ and $m=\mathbb E N$. Write $e_x(S)$ for the indicator that $x$ is isolated in $S\cup\{x\}$ and put $A=p\sum_{x\in U}e_x$. Occupied isolates count towards $A$. The label $L$ can be any function unchanged by eligible insertions in $U$. One example is the sample after removing just the isolates in $U$.

Forcing each site in turn gives the exact identity

$$
\mathbb E[N f(L,N)]=\mathbb E\left[A f(L,N+1)+pN\{f(L,N)-f(L,N+1)\}\right].
$$

Indeed an eligible vacant insertion increases the count by one and creates no edge. At an already occupied eligible site the count stays unchanged, giving the correction. Taking $f=1$ gives $\mathbb E A=m$.

For $m>0$ fix the label and solve $m f(i+1)-i f(i)=h(i)-\mathbb E h(Y)$ where $Y$ is Poisson with mean $m$. Take $f(0)=0$ and divide the centered partial sum through $i$, weighted by the Poisson masses $\pi_j(m)$, by $m\pi_i(m)$. The resulting error for replacing $N$ by an independent $Y$ while keeping $L$ is at most

$$
\|f\|_\infty\big(\sqrt{\operatorname{Var} A}+2pm\big),
$$

where the norm includes all labels. This follows by the identity and Cauchy–Schwarz. The zero-mean case is exact.

* For unit tests the solution is bounded by $6/\sqrt m$. The flux identity $\sum_{j\le i}(m-j)\pi_j(m)=m\pi_i(m)$ controls the distant part of the lower tail for $i\le m$. Use the complementary tail for $i>m$. Within distance $\sqrt m$ of the cutoff the masses on the chosen side are bounded by $\pi_i(m)$. When $m<1$ the cutoff $i=0$ is handled separately.
* For the indicator of a singleton the bound is $1/m$. For $j\le i$ the ratio of masses at distance $t$ gives $\pi_j(m)\pi_{i+t}(m)\le\pi_i(m)\pi_{j+t}(m)$. Shifting the appropriate tail by the distance to the singleton bounds the centered numerator by $\pi_i(m)$. For $M=k$ the singleton depends on $R$, with a zero test if $R>k$.

## Where grid geometry enters

Eligibility at $x$ asks for at most one selected point other than $x$ on each line through $x$. Put $q_x=p\mathbb E e_x$. The diagonal contribution to the variance of $A$ is bounded by $\sum_{x\in U}p q_x$. For distinct sites the [hypergraph comparison](hypergraph-comparison.md) is applied to the two families of line constraints without forcing either site into the sample. The resulting covariance bound is summed using the row estimate from the [regional calculation](regional-variance.md). In Lean, `potential_finite` allows any upper bound on $\max_x q_x$. Substituting the grid bound gives

$$
\operatorname{Var} A\le \mu_U(p+v_n).
$$

Now $\mu_U\le n^2p$ implies $p\sqrt{\mu_U}\le\sqrt{C^3/n}$. This yields the two rates above. To replace the vector one coordinate at a time, include the remaining counts and $B$ in the label. Disjointness ensures invariance. Integrating out a Poisson coordinate preserves the unit bound on the test, so the errors add.

## A scalar criterion for observing the original optimum

First let $V$ be any statistic, $R$ a nonnegative integer statistic, and $M=R+D(V)$ with $D$ nonnegative integer valued. Suppose $(R,V)$ is within error $e$ of the product of the law of $R$ and a reference law $Q$ in all unit tests. Suppose also that for any unit test $g$ and natural $i,j$,

$$
|\mathbb E g(R+i)-\mathbb E g(R+j)|\le a|i-j|+b.
$$

Then for any unit test $h$ and any fixed natural $j$,

$$
\left|\mathbb E h(M,V)-\mathbb E\int h(M,v)\,dQ(v)\right|
\le 5e+2\left(a\mathbb E|D(V)-j|+b\right).
$$

Indeed, replacing $R$ by an independent copy while retaining the actual marginal of $V$ costs at most $2e$ by comparison through $Q$. The translation estimate then permits replacing the offset by $j$. Use this procedure for both $h$ and its $Q$-average in the second variable. Between the two shifted tests only the marginal comparison of $V$ with $Q$ remains, at cost $e$.

Let $w$ be the sample probability mass function. For any nonnegative array $q(S,T)$, put

$$
\alpha=\sum_S\left(\left|\sum_T q(S,T)-w(S)\right|
+\left|\sum_T q(T,S)-w(S)\right|\right),\qquad
\beta=\sum_{S,T}q(S,T)|R(T)-R(S)-1|.
$$

The array includes sample probabilities and need not have total mass one. The translation estimate holds with $a=\alpha$, $b=2\beta$. To see why the displacement term does not grow with the shift, take $i=j+m$ and sum $g(r+j+l)$ over $0\le l<m$. This function has norm at most $m$ and its unit difference is $g(r+i)-g(r+j)$. Its Lipschitz constant is at most two. Comparing the two endpoints along $q$ costs at most $m\alpha+2\beta$.

**Verified grid criterion.** For a partition, $D(V)=\sum_i V_i=I$, $e=s\eta_n$ and $j=\lfloor\mu\rfloor$. Hence `joint_optimum_flow` gives

$$
|\mathbb E h(M,V)-\mathbb E h(M,Z)|
\le 5s\eta_n+2\alpha(\sqrt{\operatorname{Var}I}+1)+4\beta.
$$

For disjoint regions that do not cover the grid, append their complement and project out its count. This costs one more region. The translation part uses only the whole-grid count, regardless of the number or relative sizes of the regions.

## Application conditional on the manuscript's move estimates

The particular move estimates in this section remain at manuscript level. The [verified alternative](scores.md) reaches the Bernoulli conclusion without these estimates. It explains precisely which inputs from [the grid construction](../manuscripts/boundary/boundary.tex) and [the joint argument](../manuscripts/boundary/joint.tex) would extend the Bernoulli part of the draft's *Isolation given the optimum* theorem to disjoint regions with $s\eta_n\to0$.

If $\mu\to0$, both vectors vanish with probability tending to one, by their total means. On subsequences with $\inf\mu>0$, use the relaxed anchor insertions with $t=(\log n)^{1/4}$. This is eventually in the permitted range $1\le t\le\sqrt{\log n}/\log\log n$. In manuscript notation write $a(S,T)$ for the insertion weights, $D_*(S)=\sum_T a(S,T)$ for the outgoing weight and $J$ for the incoming statistic. Let $H$ count outgoing weight where $\Delta M\ne1$. The required inputs are balance and

$$
\lambda/\mu\to\infty,\qquad
\mathbb E(D_*-\lambda)^2=o(\lambda),\qquad
\mathbb E(J-\lambda)^2=O(\lambda),\qquad
\mathbb E H=o(\lambda).
$$

The scale separation uses the relaxed anchor mean estimate in the draft. Set $q(S,T)=w(S)a(S,T)/\lambda$. Balance gives the column sums $w(T)J(T)/\lambda$, so $\alpha=O(1/\sqrt\lambda)$. The [variance estimate](regional-variance.md) gives $\operatorname{Var}I\le(1+v_n)\mu$, making the imbalance contribution vanish.

For $\beta$ use $\Delta R-1=\Delta M-1-\Delta I$. Since $|\Delta M|\le1$, the first contribution is at most $2\mathbb E H/\lambda$. Only the arriving point can produce an isolate gain. Reversing the Bernoulli insertion with weight $p/(1-p)$ gives incoming weight at most one per isolated arrival relative to its target probability. Thus $\mathbb E\sum_T a(S,T)(\Delta I)_+\le\mu$. The signed change is

$$
\mathbb E\sum_T a(S,T)\Delta I
=\operatorname{Cov}(J-D_*,I)=O(\sqrt{\lambda\mu}).
$$

Here balance gives $\mathbb E(J-D_*)=0$. Using $|x|=2x_+-x$ bounds the remaining contribution by $(2\mu+O(\sqrt{\lambda\mu}))/\lambda=o(1)$. This gives $\beta=o(1)$ under the stated inputs. The subsequence argument covers arbitrary mean behavior. No regional move estimates enter this last step.

The resulting joint distance equals the conditional total variation distance averaged over the actual law of $M$. It gives no uniform guarantee for rare values of $M$. This report concerns independent sampling only. The exact-size model requires separate arguments.

## Reproduction

The 13 modules below were compiled with Lean 4.19 using previously built dependencies. The [statement driver](../lean/PrintStein.lean) was run with `--trust=0`. The 84 theorem checks below record axiom dependencies. They do not certify the manuscript estimates used in the last section.

| Proof module | Theorem checks | Output |
|---|---:|---|
| [PoissonFlux](../lean/PoissonFlux.lean) | [8](../lean/CheckPoissonFlux.lean) | [Log](poisson-flux-axioms.txt) |
| [PoissonEquation](../lean/PoissonEquation.lean) | [8](../lean/CheckPoissonEquation.lean) | [Log](poisson-equation-axioms.txt) |
| [PoissonAtom](../lean/PoissonAtom.lean) | [6](../lean/CheckPoissonAtom.lean) | [Log](poisson-atom-axioms.txt) |
| [FreeInsertion](../lean/FreeInsertion.lean) | [9](../lean/CheckFreeInsertion.lean) | [Log](free-insertion-axioms.txt) |
| [CoreComparison](../lean/CoreComparison.lean) | [6](../lean/CheckCoreComparison.lean) | [Log](core-comparison-axioms.txt) |
| [PencilPotential](../lean/PencilPotential.lean) | [6](../lean/CheckPencilPotential.lean) | [Log](pencil-potential-axioms.txt) |
| [PotentialVariance](../lean/PotentialVariance.lean) | [4](../lean/CheckPotentialVariance.lean) | [Log](potential-variance-axioms.txt) |
| [RegionalStein](../lean/RegionalStein.lean) | [6](../lean/CheckRegionalStein.lean) | [Log](regional-stein-axioms.txt) |
| [RegionalProduct](../lean/RegionalProduct.lean) | [4](../lean/CheckRegionalProduct.lean) | [Log](regional-product-axioms.txt) |
| [OptimumSmoothing](../lean/OptimumSmoothing.lean) | [9](../lean/CheckOptimumSmoothing.lean) | [Log](optimum-smoothing-axioms.txt) |
| [ResidualTransfer](../lean/ResidualTransfer.lean) | [6](../lean/CheckResidualTransfer.lean) | [Log](residual-transfer-axioms.txt) |
| [ResidualMoves](../lean/ResidualMoves.lean) | [5](../lean/CheckResidualMoves.lean) | [Log](residual-moves-axioms.txt) |
| [OptimumJoint](../lean/OptimumJoint.lean) | [7](../lean/CheckOptimumJoint.lean) | [Log](optimum-joint-axioms.txt) |
