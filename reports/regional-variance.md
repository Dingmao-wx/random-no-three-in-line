# Joint isolation and variance on arbitrary grid regions

[Boundary manuscript](../manuscripts/boundary/boundary.tex) · [General comparison theorem](hypergraph-comparison.md) · [Printed statements](dependence-statements.txt)

## Main results

Retain each site of $\{0,\ldots,n-1\}^2$ independently with probability $p=d/n$. A retained site is isolated when it belongs to no retained collinear triple. For any deterministic subset $R$ of the grid let $I_R$ count the isolated sites in $R$ and write $\mu_R=\mathbb E I_R$. Triples are tested against the full sample, including sites outside $R$.

**Uniform variance.** Write $A=6/\pi^2$. For $0<c\le d\le C$, $n\ge1$ and $d/n\le1/2$, [regional_bound](../lean/RegionalVariance.lean) proves

$$
|\operatorname{Var}(I_R)-\mu_R|
\le \mu_R\,D(C)\frac{(1+\log n)^2}{n^{Ac^2}}.
$$

The constant is explicit. Put $K_2(C)=4(1+C)\exp(4(1+C)(C+18C^3))$. Then $D(C)=C\exp(12C^3+3C^2)[1+K_2(C)(9C+81C^3)]$. The inequality includes the empty region and is uniform over all choices of $R$ at once. It gives relative convergence for every nonempty region, even when its mean tends to zero. The numerical constants are loose.

**Concentration.** For $R=R_n$ allowed to vary deterministically with $n$, if $\mu_{R_n}\to\infty$ and $d=d_n$ eventually belongs to $[c,C]$, then for each $\varepsilon>0$,

$$
\Pr\{|I_{R_n}-\mu_{R_n}|\ge\varepsilon\mu_{R_n}\}\longrightarrow0.
$$

For the entire grid the [mean theorem](grid-mean.md) makes $\Lambda_n(d_n)\to\infty$ sufficient. Both assertions are in [IsolateConcentration](../lean/IsolateConcentration.lean).

## Joint probabilities

Let $q_x=pw_x$ be the unconditional isolation probability. For $x\ne z$ let $m_x(z)$ count all grid points other than $x$ on the line through $x,z$, and set $m_x(x)=0$. Write

$$
e(x,y)=p m_x(y)+p^3\sum_z m_x(z)m_y(z).
$$

For a set $S$ of specified sites let $P(S)$ be the probability that every member is retained and isolated. A collinear triple in $S$ gives $P(S)=0$. Otherwise, for $0<p\le1/2$ and $pn\le C$, [pencil_log_compare](../lean/PencilOverlap.lean) gives $P(S)>0$ and

$$
\left|\log\frac{P(S)}{\prod_{x\in S}q_x}\right|
\le 4(1+C)\sum_{\{x,y\}\subseteq S} e(x,y).
$$

The sum ranges over unordered distinct pairs. The constant is independent of $|S|$, although the number of terms grows quadratically. Dividing numerator and denominator by $p^{|S|}$ gives the conditional form of the manuscript's pencil comparison.

For a fixed apex $x$, the decreasing event tested by [PencilJoint](../lean/PencilJoint.lean) requires at most one sampled site on every punctured line through $x$. A new site $z$ can violate it only in the presence of another site $u$ on the same punctured line. Use the singleton witnesses $\{u\}$. Forcing the prescribed sites leaves all tests unchanged on successful samples that avoid the other points of every joining line. The cost of clearing those points is bounded using $\log(1-p)\ge-2p$.

For the upper bound, two different singleton witnesses at $z$ cost $p^2$ in the local sum. A shared witness costs $p$. In the latter case $z,u$ determine a line containing both distinct apices $x,y$, so both lie on the joining line. Summed over $z$, the number of common witnesses is at most $m_x(y)^2$. The [general inequality](hypergraph-comparison.md) thus gives a pair exponent at most

$$
\frac{p}{1-p}\left(p^2\sum_z m_x(z)m_y(z)+p m_x(y)^2\right)
\le 2(1+C)e(x,y).
$$

## Why a row estimate suffices

Let $M_{xz}=m_x(z)$ and $B=9(1+\log n)n^2$. The matrix $M$ is symmetric. Its row sums are bounded by $B$ and the squared norm of each row by $18n^3$, by the line moment bounds. The matrix of errors is $pM+p^3MM^{\mathsf T}$. Thus [PencilRows](../lean/PencilRows.lean) gives

$$
e(x,y)\le C+18C^3,\qquad
\sum_y e(x,y)\le pB+p^3B^2=:E_n.
$$

In particular any probability weights $\pi$ satisfy $\sum_{x,y}\pi_x\pi_y e(x,y)\le\|\pi\|_\infty E_n$. The maximum weight is used only once. For $\pi_x=q_x/\sum_y q_y$, the [mean estimate](grid-mean.md) and uniform single-site bound give $\|\pi\|_\infty=O_{c,C}(\log n\log\log n/n^2)$. Substitution gives $O_{c,C}((\log n)^3\log\log n/n)$ for the weighted pair error. This last asymptotic substitution is an analytic consequence of the displayed bounds. The Lean theorem **weighted_error** states the finite inequality.

For distinct sites, exponentiating the two-site comparison yields $|P(\{x,y\})-q_xq_y|\le K_2(C)q_xq_y e(x,y)$. The diagonal contributes $-q_x^2$ to the variance minus the mean. Summing the absolute errors over $R$ in [PencilCovariance](../lean/PencilCovariance.lean) gives

$$
|\operatorname{Var}(I_R)-\mu_R|
\le \mu_R\,\max_x q_x\,(1+K_2(C)E_n).
$$

Finally $\max_x q_x\le(C/n)e^{12C^3+3C^2}n^{-Ac^2}$, and $E_n\le n(9C+81C^3)(1+\log n)^2$. This proves the uniform bound. Chebyshev's inequality gives concentration.

## Scope and checks

The proof supplies the Bernoulli concentration assertion of the isolation theorem. The [subsequent factorial moment argument](poisson.md) uses the joint bounds to prove the critical Poisson law. The [deletion argument](fixed-critical.md) transfers this law to a fixed sample size. The variance estimate alone cannot establish a Poisson limit.

The [verification commands](../README.md#joint-isolation-and-regional-variance) cover these modules and the [six general modules](hypergraph-comparison.md). Lean 4.19.0 compiled all twelve with cached dependencies. The [statement printer](../lean/PrintDependence.lean) ran with **--trust=0**. The 110 theorem checks use only propext, Classical.choice and Quot.sound or subsets thereof. A fresh install of the dependencies was not tested.

| Module | Checks | Axiom log |
|---|---|---|
| PencilJoint | [8](../lean/CheckPencilJoint.lean) | [Log](pencil-joint-axioms.txt) |
| PencilOverlap | [15](../lean/CheckPencilOverlap.lean) | [Log](pencil-overlap-axioms.txt) |
| PencilRows | [10](../lean/CheckPencilRows.lean) | [Log](pencil-rows-axioms.txt) |
| PencilCovariance | [13](../lean/CheckPencilCovariance.lean) | [Log](pencil-covariance-axioms.txt) |
| RegionalVariance | [6](../lean/CheckRegionalVariance.lean) | [Log](regional-variance-axioms.txt) |
| IsolateConcentration | [4](../lean/CheckIsolateConcentration.lean) | [Log](isolate-concentration-axioms.txt) |
