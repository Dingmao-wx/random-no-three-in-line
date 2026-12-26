# A functional limit for the isolated sites

In the critical window, the isolated sites converge to a finite Poisson point process on the four sides of the square. Conditional on exactly $k$ isolates, for **each fixed** $k\ge0$, the limiting counting measure is the sum of $k$ independent unit atoms. Their common location law is independent of the window coordinate. The conclusions hold for independent sampling and for the exact sample size.

[Printed statements](process-statements.txt) · [Boundary manuscript](../manuscripts/boundary/boundary.tex) · [Earlier box estimates and an alternative proof](spatial.md)

## Result and normalization

Let $A=6/\pi^2$, $c_*=\pi/\sqrt6$, $L=\log n$, $\ell=\log L$. Take $d_n$ eventually nonnegative with

$$
A d_n^2L-L+\log L+\log\ell\ \longrightarrow\ v\in\mathbb R.
$$

Sample from the $n$ by $n$ grid at rate $d_n/n$ or uniformly at size $\lfloor d_n n\rfloor$. An isolated site belongs to the sample and to no collinear triple of the sample. Assign each isolate to a nearest side using a fixed choice for ties. Rotate the board so that its zero-based coordinates in this frame are $(a,b)$, where $a$ is the distance to that side. Record $(i,t,y)$ with side $i$, depth $t=aL\ell/n$ and tangential position $y=b/n$. Write $\xi_n$ for the sum of the resulting unit atoms.

The state space $E$ consists of four disjoint copies of $[0,\infty)\times[0,1]$. On each copy put

$$
d\nu_v=c_*e^{-v}H_{c_*}(y)e^{-t}\,dt\,dy,\qquad
\lambda_v=\nu_v(E)=K(c_*)e^{-v},\qquad
\rho=\nu_0/\lambda_0=\nu_v/\lambda_v .
$$

The profile $H$ and the positive constant $K$ are defined in [EdgeConstant](../lean/EdgeConstant.lean). Thus a location has a uniform side, standard exponential depth and tangential density proportional to $H_{c_*}$, independently. This description uses the rotated frame on the assigned side.

For any bounded continuous real functional $F$ on finite measures with their weak topology, put

$$
D_0(F,a)=F(a),\qquad
D_{k+1}(F,a)=\int_E D_k(F,a+\delta_z)\,d\rho(z).
$$

Here $a$ is a finite measure. In particular $D_k(F,0)$ is the expectation of $F$ on the counting measure of $k$ independent locations. Lean verifies both limits

$$
\begin{aligned}
\mathbb E F(\xi_n)&\longrightarrow
 \sum_{k\ge0}e^{-\lambda_v}\frac{\lambda_v^k}{k!} D_k(F,0),\\
\mathbb E[ F(\xi_n)\mid \xi_n(E)=k]&\longrightarrow D_k(F,0).
\end{aligned}
$$

The first line is the bounded continuous test formulation of convergence in distribution. The second applies to each **fixed** count. The denominator tends to $e^{-\lambda_v}\lambda_v^k/k!>0$. Neither uniformity for growing counts nor conditioning on the maximum no-three-in-line subset size follows from these statements.

## The finite insertion estimate

Let $S$ be a set of independent indicators on a finite set, with inclusion probabilities $q_x$. For marks $m_x$ in any commutative additive monoid with zero, write $U(S)=\sum_{x\in S}m_x$ and

$$
J_k(f)=\mathbb E[\mathbf 1_{\{|S|=k\}} f(U(S))].
$$

For any function $g$ of the set, conditioning on one indicator gives

$$
\mathbb E[|S|g(S)]=\sum_x q_x\mathbb E[g(S\cup\{x\})].
$$

Use $g(S)=\mathbf 1_{\{|S|=k+1\}}f(U(S))$ with $|f|\le1$. If $x$ is absent, the inserted test equals $\mathbf 1_{\{|S|=k\}} f(m_x+U(S))$. If $x$ is already present, the two tests differ by at most two. The extra weight $q_x$ outside the expectation then gives **janossy_step**.

$$
\left|(k+1)J_{k+1}(f)-\sum_x q_x J_k(f(m_x+\,\cdot\,))\right|
\le 2\sum_x q_x^2 .
$$

This estimate retains the marks even when two sites have identical marks. The independent layer also satisfies $|J_k(f)|\le(\sum_x q_x)^k/k!$, by dropping the factors for unselected sites and then allowing repeated indices in the ordered sum. This bound permits summation of the limiting layers.

## How to reuse the theorem

[JanossyLimit](../lean/JanossyLimit.lean) treats changing finite index sets. Its **marked_sum_limit** takes a topological mark space $Z$, a continuous map $\psi$ to a topological commutative additive monoid $M$ with continuous addition, and a continuous unit-bounded real test on $M$. The site marks are $\psi(z_{nx})$. Check the following inputs.

1. The probabilities eventually lie in $[0,1]$, their sum tends to a finite $\lambda$, and $\sum_x q_{nx}^2\to0$.
2. The empty-set probability tends to $e^{-\lambda}$. This is an explicit input. The grid proof uses the previously verified zero-count limit for the comparison field.
3. For each eventually unit-bounded family $u_n$ such that $u_n(z_n)\to g(z)$ whenever $z_n\to z$, one has $\sum_x q_{nx}u_n(z_{nx})\to I(g)$. This is **TestsConverge**. It is required for moving tests because the inner expectation in the insertion formula changes with $n$.

Under these assumptions, induction gives the layer limit even with a moving initial offset $a_n\to a$. Its value is

$$
P_0(a)=e^{-\lambda}f(a),\qquad
P_{k+1}(a)=\frac{I(z\mapsto P_k(a+\psi(z)))}{k+1}.
$$

The induction applies to the shifted offsets $a_n+\psi(z_n)$. The insertion error goes to zero and the factorial bound permits summation. To apply this to a dependent set, first establish a comparison valid for all bounded tests of the entire set. The [finite pattern comparison](spatial.md) supplies this step for both grid models.

## Grid verification

- **moving_intensity** proves the moving-test input. On each fixed depth interval the [strip mesh](../lean/MarkedStrip.lean) handles the varying tests by dominated convergence. The absolute error of summing over the four raw strips is bounded by the expected number outside the band plus the excess multiplicity inside. At cutoff $T$ the latter vanishes and the former tends to $\lambda_v e^{-T}$. The two-limit argument proves existence of the resulting improper integral.
- **grid_collision** bounds $\sum_x q_x^2$ by the largest site probability times the bounded total mean. Here $q_x$ always denotes the Bernoulli probability that $x$ is sampled and isolated. The fixed-size model enters through the previously proved comparison for the entire isolate set.
- **weak_add** and **unitAtom_continuous** use mathlib's weak topology on finite measures. The map to $E$ clamps the normal and tangential coordinates so that it is defined for every input. **edgeMark_exact** and **mark_valid** show that the clamp leaves every actual mark unchanged for all sufficiently large grids.
- **marked_limit** removes the unit bound by scaling. **process_weak** and **process_integrals** use the map $z\mapsto\delta_z$, verify convergence for every bounded continuous functional and establish summability and the cutoff limits. **iid_identification** proves $P_k(a)=e^{-\lambda_v}\lambda_v^kD_k(F,a)/k!$, including existence of the normalized integrals. **process_mixture** sums these identities. **conditional_process** divides the convergent layer expectations by the count probabilities and verifies their eventual positivity.
- **process_laplace** specializes the result to $F(a)=\exp(-\int u\,da)$ for any bounded continuous $u\ge0$. In both sampling schemes the verified limit is

$$
\exp\left(\int_E e^{-u(z)}\,d\nu_v(z)-\lambda_v\right).
$$

The mechanized result uses an explicit convergent series of iterated integrals for the limiting expectation. This is the Poisson mixture obtained by first drawing the count and then placing independent points. A separate probability space carrying a random measure with this law has not been constructed in Lean. No theorem identifying a law solely from its Laplace functional is needed. Total variation was used only between laws on the same discrete grid.

## Reproduction

The [commands](../README.md#point-process-and-conditional-locations) cover all 12 modules. The logs below give the axiom dependencies of the 54 theorem declarations. The local checks used Lean 4.19.0 with cached dependencies and included a run of the statement printer with trust level zero.

| Lean module | Theorems checked | Axiom output |
|---|---:|---|
| [FieldInsertion](../lean/FieldInsertion.lean) | [6](../lean/CheckFieldInsertion.lean) | [Log](field-insertion-axioms.txt) |
| [JanossySeries](../lean/JanossySeries.lean) | [4](../lean/CheckJanossySeries.lean) | [Log](janossy-series-axioms.txt) |
| [JanossyLimit](../lean/JanossyLimit.lean) | [2](../lean/CheckJanossyLimit.lean) | [Log](janossy-limit-axioms.txt) |
| [MarkedStrip](../lean/MarkedStrip.lean) | [3](../lean/CheckMarkedStrip.lean) | [Log](marked-strip-axioms.txt) |
| [MovingIntensity](../lean/MovingIntensity.lean) | [3](../lean/CheckMovingIntensity.lean) | [Log](moving-intensity-axioms.txt) |
| [GridJanossy](../lean/GridJanossy.lean) | [8](../lean/CheckGridJanossy.lean) | [Log](grid-janossy-axioms.txt) |
| [CountingTopology](../lean/CountingTopology.lean) | [2](../lean/CheckCountingTopology.lean) | [Log](counting-topology-axioms.txt) |
| [MarkedLimit](../lean/MarkedLimit.lean) | [5](../lean/CheckMarkedLimit.lean) | [Log](marked-limit-axioms.txt) |
| [PointProcess](../lean/PointProcess.lean) | [6](../lean/CheckPointProcess.lean) | [Log](point-process-axioms.txt) |
| [PoissonMixture](../lean/PoissonMixture.lean) | [5](../lean/CheckPoissonMixture.lean) | [Log](poisson-mixture-axioms.txt) |
| [ConditionalProcess](../lean/ConditionalProcess.lean) | [4](../lean/CheckConditionalProcess.lean) | [Log](conditional-process-axioms.txt) |
| [ProcessLaplace](../lean/ProcessLaplace.lean) | [6](../lean/CheckProcessLaplace.lean) | [Log](process-laplace-axioms.txt) |
