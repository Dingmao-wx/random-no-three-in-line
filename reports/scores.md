# Isolation given the exact optimum by releasing short lines

For the uniform fixed-size model see the separate [proof draft and finite Lean estimates](bridges.md).

[Main Lean theorem](../lean/ConditionalOptimum.lean) · [General criterion](../lean/RankLoss.lean) · [Statements](scores-statements.txt) · [Reproduction](../README.md#conditional-isolation-given-the-optimum)

## The result

Retain each site of the square grid of side $n$ independently with probability $p=d/n$, where $0<c\le d\le C$ with $c,C$ fixed. Write $S$ for the sample and $M$ for the largest size of a subset of $S$ containing no collinear triple. A site is isolated if it is selected and belongs to no collinear triple of $S$.

For deterministic pairwise disjoint regions $U_1,\ldots,U_s$, let $V_i$ count the isolates in $U_i$. Put $V=(V_i)$ and $Q=\bigotimes_i\operatorname{Pois}(\mathbb E V_i)$. All means in this note are the exact Bernoulli means. In the notation of the [core comparison](stein.md), set

$$
\eta_n=6\left(\sqrt{C/n+D(C)(1+\log n)^2 n^{-6c^2/\pi^2}}+2\sqrt{C^3/n}\right).
$$

**Theorem.** If $s\le s_n$ and $s_n\eta_n\to0$, then

$$
\sum_{k:\Pr(M=k)>0}\Pr(M=k)\,
d_{\rm TV}\big(\mathcal L(V\mid M=k),Q\big)\longrightarrow0
$$

uniformly over $d$ and the regions. There is no requirement that the regions cover the grid, have comparable means or have limits. For example, one may simultaneously count isolates on the left edge, in a moving strip disjoint from that edge, and in the remainder. The conclusion allows some means to diverge and others to vanish.

The [boundary draft](../manuscripts/boundary/boundary.tex) treats fixed partitions with arbitrary means in two sampling models. The argument here allows growing lists under Bernoulli sampling and uses a different construction. The fixed-size model is outside this theorem. The averaging in the display matters. It does not imply a bound uniform in rare values of $M$. Conditioning on both $M$ and the residual optimum would reveal the total number of isolates.

## A criterion for other finite hypergraphs

Let $S$ be a Bernoulli sample of an $N$-vertex hypergraph with isolation defined using its fully sampled edges. Let $I$ count all isolates, $\mu=\mathbb E I$, $\sigma^2=\operatorname{Var} I$. Delete all isolates to obtain $B$. Suppose an integer statistic $M$ satisfies $M(S)=M(B)+I(S)$ and write $R=M(B)$. Independence number has this property for hypergraphs with no empty edge.

Suppose $I$ is a fixed function of a statistic $V$ and, for every real test $|h|\le1$,

$$
|\mathbb E h(R,V)-\mathbb E Q[h(R,\cdot)]|\le e.
$$

Here $Q$ is a reference probability law for $V$. In the scalar case $V=I$ and $\mu>0$ the [free insertion argument](stein.md) supplies this input with $Q=\operatorname{Pois}(\mu)$ and

$$
e=\frac{6}{\sqrt\mu}\big(\sqrt{\operatorname{Var} A_0}+2p\mu\big),\qquad
A_0=p\sum_x {\bf1}_{\{x\text{ isolated in }S\cup\{x\}\}}.
$$

### A second score

Choose any scores $w_x(S)\in[0,1]$ decreasing under inclusion of $S$. Write $S+x=S\cup\{x\}$ and define

$$
a_x(S)=p w_x(S+x),\quad A=\sum_x a_x(S),\quad
J=\sum_{x\in S}w_x(S),\quad
\lambda=\mathbb E A>0,\quad v=\operatorname{Var} A,\quad
L=\sqrt{v+\lambda}+\sqrt v.
$$

The weights include occupied arrivals. Put $\Delta_x f=f(S+x)-f(S)$ and $F=\mathbb E\sum_x a_x|\Delta_xM-1|$.

**Finite transfer bound.** For every $|h|\le1$,

$$
|\mathbb E h(M,V)-\mathbb E Q[h(M,\cdot)]|
\le 5e+\frac{2L(3\sigma+1)+4F+8\mu}{\lambda}.
\tag{1}
$$

The score can be useful even when most of its successful arrivals are nonisolated. It provides translations of the residual statistic on a scale larger than the fluctuation of $I$.

**Proof.** Forcing a single bit gives $\mathbb E\sum_x a_x f(S+x)=\mathbb E[J f(S)]$. In particular $\mathbb E J=\lambda$. Since $J(S+x)\le J(S)+1$ and $A(S+x)\le A(S)$,

$$
\mathbb E J^2\le\mathbb E AJ+\lambda\le\mathbb E A^2+\lambda.
$$

Thus $\operatorname{Var}J\le v+\lambda$. For any two functions $u,z$ with root mean squares at most $b$, Cauchy–Schwarz at the two endpoints gives

$$
\left|\mathbb E\sum_x a_x\{u(S+x)-z(S)\}
-\lambda\mathbb E(u-z)\right|\le Lb.
\tag{2}
$$

Taking both functions equal to $I-\mu$ bounds the signed isolate drift by $L\sigma$. Only the arriving point can be a new isolate, so the weighted positive drift is at most $\mathbb E A_0=\mu$. The identity $|x|=2x_+-x$ gives

$$
\mathbb E\sum_x a_x|\Delta_xR-1|\le F+2\mu+L\sigma.
$$

For $i\ge j$ and $|g|\le1$, put $f(r)=\sum_{\ell=j}^{i-1} g(r+\ell)$. This has norm at most $i-j$ and Lipschitz constant at most two, since $f(r+1)-f(r)=g(r+i)-g(r+j)$. Apply (2) with $u=f(R)$ and $z=f(R+1)$. The preceding displacement bound gives

$$
|\mathbb E g(R+i)-\mathbb E g(R+j)|
\le \frac{L|i-j|+2(F+2\mu+L\sigma)}{\lambda}.
$$

The [scalar transfer lemma](../lean/ResidualTransfer.lean) now gives (1) by taking $j=\lfloor\mu\rfloor$ and using $\mathbb E|I-j|\le\sigma+1$. In particular the displacement cost is paid once, independently of the shift length.

### Controlling failed arrivals by bounded witness sets

Suppose adding one vertex always changes $M$ by zero or one. Fix an integer $K\ge1$ and sets $G_y(z)$ of at most $K$ vertices such that $G_y(y)=\varnothing$ and $x\in G_y(z)$ iff $z\in G_y(x)$. Require the following certificate. Each $S$ admits $T\subseteq S$ of size $M(S)$ such that each vacant positive-score arrival $x$ failing to increase $M$ admits $y\in T$ and $z\in S\cap G_y(x)$.

For every $b>0$ the [rank loss theorem](../lean/RankLoss.lean) gives

$$
F\le p\left[\lambda+K\left(b\mathbb E M+
\frac{Np(\lambda^2+v+\lambda)}{b}\right)\right].
\tag{3}
$$

**Proof.** For each $y$ use the second score
$u^y_z(S)=K^{-1}\sum_{x\in G_y(z)}w_x(S+x)$.
It takes values in $[0,1]$ and decreases under inclusion. Its outgoing weight is at most $A$ by symmetry and the size bound. Hence its incoming weight $J_y=\sum_{z\in S}u^y_z(S)$ satisfies $\mathbb E J_y^2\le\lambda^2+v+\lambda$ by the same second-moment inequality. Since $G_y(y)$ is empty, $J_y(S+y)\le J_y(S)$. Forcing $y$ gives

$$
\mathbb E\sum_{y\in S}J_y^2\le Np(\lambda^2+v+\lambda).
$$

By symmetry $KJ_y=\sum_x |S\cap G_y(x)|w_x(S+x)$. The certificate therefore bounds failed weight by $p(J+K\sum_{y\in T}J_y)$. Use $J_y\le b+J_y^2/b$ and $T\subseteq S$. This proves (3) even when the maximizing set is chosen after seeing the sample.

**How to apply the criterion.** For example, along a sequence with $\lambda\to\infty$, $v=O(\lambda)$, $1+\mu+\sigma^2=o(\lambda)$ and $p\to0$, (1) gives convergence if $e\to0$ and $F=o(\lambda)$. With fixed $K$, $Np^2=O(1)$ and $p\mathbb E M\to0$, (3) supplies the last condition by setting $b=t\lambda$, first taking the size to infinity and then $t\to\infty$. The grid argument uses a family of fixed cutoffs so that large amplification need only be attained one fixed factor at a time.

## Application to the square grid

Count line sizes through $x$ **excluding $x$**. Release every line of size at most $K$. Take $w_x=1$ exactly when each remaining line through $x$ contains at most one other selected site. The scores are decreasing. The isolated count and optimum continue to use **all** lines. Only the insertion score uses the cutoff.

### Supply of released pairs

Let $P_K(x)$ be the sum of $\binom{|L|}{2}$ over the released punctured lines through $x$. For $1\le m\le n$ the [uniform supply estimate](../lean/ShortSupply.lean) is

$$
n^2\left(\frac6{\pi^2}\log m-12\right)
\le P_{m^2}(x),\qquad P_K(x)\le K n^2.
$$

For $z\ne x$, let $g$ be the gcd of the coordinate differences. The $g-1$ points strictly between the two sites supply same-ray pairs with far endpoint $z$. Retain the lower bound $\sum_{2\le d\le m,\, d\mid g}\varphi(d)$, which is also at most $m^2$. Summing first over $z$ counts the other sites in the residue class of $x$ modulo $d$ in both coordinates. The [rectangle estimate](../lean/RayDegree.lean) gives a total within $2n^2$ of $n^2\sum_{d=2}^m\varphi(d)/d^2$. The [totient estimate](../lean/TotientScale.lean) puts the sum within one of $(6/\pi^2)\log m$.

A line with more than $K$ other sites has primitive height at most $n/K$. There are at most $9h$ directions of height $h$, each with at most $n/h$ other sites. Thus at most $9n^2/K$ sites lie on these long lines. For $K=m^2$, discarding them loses at most $9n^2$ in the truncated count. This accounts for the constant $12=2+1+9$. No distance to the boundary enters the proof.

### Amplification and variance

Let $q_x$ be the probability that $x$ is an isolate and $\tilde q_x=\mathbb E a_x$. The punctured lines partition the other sites. For a line of size $j$ the success probability is $f_p(j)=\Pr(\operatorname{Bin}(j,p)\le1)$. Thus $\tilde q_x/q_x$ is the reciprocal product of $f_p(j)$ over released lines. The [logarithmic estimate](../lean/ShortLift.lean) gives

$$
\left|\log(\tilde q_x/q_x)-p^2P_K(x)\right|\le12d^3.
$$

It follows for $K=m^2$ that

$$
D_m\mu\le\lambda,\qquad
D_m=\exp\left(\frac{6c^2}{\pi^2}\log m-12C^2-12C^3\right)\to\infty.
$$

For each fixed $K$, $\tilde q_x\le e^{C^2K+12C^3}q_x$. A loss of the relaxed test at $x$ on inserting $y$ still requires another selected site on the line $xy$. Hence the same witness sets used for the full line constraints suffice. Applying the [finite comparison](hypergraph-comparison.md) and the row bound yields the [verified estimate](../lean/ShortComparison.lean)

$$
v\le\lambda\left[C/n+e^{C^2K+12C^3}D(C)(1+\log n)^2 n^{-6c^2/\pi^2}\right].
$$

The order of choices matters. Fix the requested accuracy, then $m$, then let $n$ grow. No uniformity of this variance estimate in an unbounded cutoff is needed.

### Obstructions and the mean rank

For distinct $y,z$ let $G_y(z)$ be the other sites on their common line if the line contains at most $K+1$ sites in all, and the empty set otherwise. Take $G_y(y)=\varnothing$. For a maximum admissible $T$, a failed vacant arrival creates a collinear triple with two sites of $T$. A positive score forces this line to be released. This proves the [certificate](../lean/ShortWitness.lean) for (3).

It suffices that $\mathbb E M/n\to0$ uniformly. The [rank proof](../lean/GridRankMean.lean) imports the [first-moment estimate](../lean/RandomGrid/ExplicitUpper.lean) at an auxiliary density $q_n=\sqrt{\log n}/n$ for large $n$. With the notation of [Scales](../lean/RandomGrid/Scales.lean), take $k_n=\lceil\pi\,\mathrm{scale}(q,n)\rceil=o(n)$. The upper exponential rate at that layer is $\pi-2\pi^3/\pi^2=-\pi$. The speed divided by $\log n$ diverges. Hence the expected number of legal sets of size $k_n$ is eventually at most $n^{-2}$ at $q_n$, and also at every $0\le p\le C/n$ by the exact first-moment formula. Thus $\mathbb E M\le k_n+1$.

### Combining the estimates

For a partition, the core comparison supplies $e=s\eta_n$. Fix $0<\delta\le1$. If $\mu\le\delta$, replacing the residual optimum by $M$ in each of the two expectations costs at most $2\mu$ each. Otherwise choose $m$ with $D_m\ge(1+1/\delta)/\delta^2$. Then $\mu+1\le\delta^2\lambda$ and $\lambda\ge1$. Fix $K=m^2$ and choose $t>0$ with $3KC^2\le t\delta$.

For large $n$, uniformly in $d$, we have $v\le\lambda$, $\sigma^2\le2\mu$ by the [regional variance theorem](regional-variance.md), $p\le\delta$ and $pK t\,\mathbb E M\le\delta$. Substituting $b=t\lambda$, $N=n^2$ in (3) gives $F\le3\delta\lambda$. Now $L\le3\sqrt\lambda$ and $3\sigma+1\le7\delta\sqrt\lambda$. Formula (1) bounds the unit-test error by $5s\eta_n+62\delta$. Append the complement for non-covering regions and ignore its count. For every $\varepsilon>0$, eventually the bound is

$$
5(s+1)\eta_n+\varepsilon
$$

simultaneously for all lists of disjoint regions and all unit tests. This is [uniform_joint_error](../lean/JointLimit.lean).

Finally on each attained value $k$ use the convention $d_{\rm TV}(P,Q)=\sup_D(P(D)-Q(D))$. Complementation makes this equal to the absolute-difference convention for probability measures. The [finite supremum argument](../lean/ConditionalEvents.lean) permits a different event $D_k$ at each value. Summing the weighted differences gives the joint test for membership in $D_M$. The [conditional bound](../lean/EventComparison.lean) uses positivity of every attained mass for $0<p<1$ before dividing. It proves the stated limit directly with the supremum inside the average. The proof only needs an upper bound, so it does not divide the final unit-test bound by two.

## Verification record

The 26 proof modules below were recompiled with Lean 4.19 using existing dependency objects. The [statement driver](../lean/PrintScores.lean) ran with `--trust=0`. The 95 theorem queries below check axiom dependencies. The general finite criterion, the grid estimates and the final mean conditional total variation theorem are formalized. The explanatory asymptotic example following (3) is a paper consequence of the finite bounds.

| Proof module | Theorem checks | Output |
|---|---:|---|
| [SoftInsertion](../lean/SoftInsertion.lean) | [8](../lean/CheckSoftInsertion.lean) | [Log](soft-insertion-axioms.txt) |
| [ScoreMoment](../lean/ScoreMoment.lean) | [6](../lean/CheckScoreMoment.lean) | [Log](score-moment-axioms.txt) |
| [IsolateChange](../lean/IsolateChange.lean) | [3](../lean/CheckIsolateChange.lean) | [Log](isolate-change-axioms.txt) |
| [ScoreShift](../lean/ScoreShift.lean) | [5](../lean/CheckScoreShift.lean) | [Log](score-shift-axioms.txt) |
| [ScoreResidual](../lean/ScoreResidual.lean) | [4](../lean/CheckScoreResidual.lean) | [Log](score-residual-axioms.txt) |
| [ScoreObservation](../lean/ScoreObservation.lean) | [3](../lean/CheckScoreObservation.lean) | [Log](score-observation-axioms.txt) |
| [ScoreGrid](../lean/ScoreGrid.lean) | [3](../lean/CheckScoreGrid.lean) | [Log](score-grid-axioms.txt) |
| [LongLines](../lean/LongLines.lean) | [4](../lean/CheckLongLines.lean) | [Log](long-lines-axioms.txt) |
| [LongVariance](../lean/LongVariance.lean) | [7](../lean/CheckLongVariance.lean) | [Log](long-variance-axioms.txt) |
| [ShortDegree](../lean/ShortDegree.lean) | [4](../lean/CheckShortDegree.lean) | [Log](short-degree-axioms.txt) |
| [ShortSupply](../lean/ShortSupply.lean) | [4](../lean/CheckShortSupply.lean) | [Log](short-supply-axioms.txt) |
| [ShortLift](../lean/ShortLift.lean) | [4](../lean/CheckShortLift.lean) | [Log](short-lift-axioms.txt) |
| [ShortComparison](../lean/ShortComparison.lean) | [4](../lean/CheckShortComparison.lean) | [Log](short-comparison-axioms.txt) |
| [WitnessScore](../lean/WitnessScore.lean) | [3](../lean/CheckWitnessScore.lean) | [Log](witness-score-axioms.txt) |
| [WitnessMoment](../lean/WitnessMoment.lean) | [4](../lean/CheckWitnessMoment.lean) | [Log](witness-moment-axioms.txt) |
| [RankCertificate](../lean/RankCertificate.lean) | [2](../lean/CheckRankCertificate.lean) | [Log](rank-certificate-axioms.txt) |
| [RankLoss](../lean/RankLoss.lean) | [2](../lean/CheckRankLoss.lean) | [Log](rank-loss-axioms.txt) |
| [ShortWitness](../lean/ShortWitness.lean) | [4](../lean/CheckShortWitness.lean) | [Log](short-witness-axioms.txt) |
| [GridRankMean](../lean/GridRankMean.lean) | [3](../lean/CheckGridRankMean.lean) | [Log](grid-rank-mean-axioms.txt) |
| [RareObservation](../lean/RareObservation.lean) | [4](../lean/CheckRareObservation.lean) | [Log](rare-observation-axioms.txt) |
| [ReleaseError](../lean/ReleaseError.lean) | [3](../lean/CheckReleaseError.lean) | [Log](release-error-axioms.txt) |
| [ShortJoint](../lean/ShortJoint.lean) | [2](../lean/CheckShortJoint.lean) | [Log](short-joint-axioms.txt) |
| [JointLimit](../lean/JointLimit.lean) | [3](../lean/CheckJointLimit.lean) | [Log](joint-limit-axioms.txt) |
| [ConditionalEvents](../lean/ConditionalEvents.lean) | [2](../lean/CheckConditionalEvents.lean) | [Log](conditional-events-axioms.txt) |
| [EventComparison](../lean/EventComparison.lean) | [2](../lean/CheckEventComparison.lean) | [Log](event-comparison-axioms.txt) |
| [ConditionalOptimum](../lean/ConditionalOptimum.lean) | [2](../lean/CheckConditionalOptimum.lean) | [Log](conditional-optimum-axioms.txt) |
