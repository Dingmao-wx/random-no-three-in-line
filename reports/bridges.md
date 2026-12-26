# Conditional isolation at a fixed sample size

[Finite Lean statements](bridges-statements.txt) · [Reproduction](../README.md#fixed-size-conditioning) · [Bernoulli inputs](scores.md) · [Boundary draft](../manuscripts/boundary/boundary.tex)

**Status.** This is a proof draft. The [follow-up](fixed-optimum.md) now includes a Lean proof of the finite conditional error bound on the grid and a paper argument for growing lists. Its first-moment estimate for ordinary insertions improves the second-moment bound used here.

**Two approaches.** [Section 9 of the manuscript](../manuscripts/boundary/joint.tex) uses $R=M-I$ as the initial label, an analytic smoothing lemma and an unweighted deletion coupling. Its finite bound (9.6) also applies to block systems. The argument here starts with $M$ and uses discrete box averages. The Lean declaration [slice_poisson](slice-poisson-statements.txt) proves the finite one-coordinate comparison for this second approach. It does not formalize the analytic lemma.

## The claim

Let $N=n^2$, $0<c\le d\le C$ with $c,C$ fixed, $p=d/n$, $t=Np$ and $m=\lfloor t\rfloor$. Sample a uniform $m$-subset $S$ of the square grid. Write $M$ for the largest size of a subset of $S$ without three collinear points. A selected point is isolated if no collinear triple in the **whole sample** contains it. Write $I$ for the number of isolates and $V_i$ for their counts in pairwise disjoint deterministic regions $U_i$. Set $V=(V_1,\ldots,V_s)$. The reference means are **Bernoulli** means at $p$, namely $\mu_i=\mathbb E_p V_i$, $\mu=\mathbb E_p I$. Put $Q=\bigotimes_{i=1}^s\operatorname{Pois}(\mu_i)$.

**Theorem (proof draft).** For every fixed $s$, uniformly over the regions and $d$,

$$
\sum_{k:\Pr_m(M=k)>0}\Pr_m(M=k)\,
 d_{\rm TV}\big(\mathcal L_m(V\mid M=k),Q\big)\ \longrightarrow\ 0.
\tag{1}
$$

The same conclusion holds with $M-I$ in place of $M$. The regions need not cover the grid. They can change with $n$, with means on different scales. The average in (1) allows exceptional rare values of the conditioning statistic. Observing both statistics together would determine $I$. Observing the full nonisolated set at fixed size also determines $I$.

The challenge is that inserting a point changes the sample size. We compare three arrivals from the preceding level. An ordinary arrival barely changes the observables. An auxiliary arrival usually raises the optimum alone. A free arrival raises both the optimum and one count. The errors for the optimum and for counts decay at different rates. Keeping them separate makes a bounded number of smoothing steps sufficient.

## 1. A finite criterion for other models

Let $P,R$ be expectations for two finitely supported laws on $(z,x_1,\ldots,x_s)$ with $z$ integer and $x_i$ nonnegative integers. Write $\tau_j$ for the forward unit shift on tests, with $j=0$ the label $z$. For a test $f$ let $H$ bound its absolute value, $V_0$ bound $|\tau_0 f-f|$, and $W$ bound all $|\tau_i f-f|$, $1\le i\le s$. Use nonnegative error parameters throughout. Suppose

$$
\begin{aligned}
|Pf-Rf|&\le b V_0+h W,\\
|Pf-R\tau_0 f|&\le a_0 H+b V_0+h W,\\
|\nu_i R\tau_0\tau_i f-P(x_i f)|&\le \nu_i d_i H,\\
|P(x_i f)-\nu_i Pf|&\le \nu_i e_i H
\end{aligned}
\tag{2}
$$

for each retained coordinate, with $\nu_i>0$. The first two rows may use common upper bounds for the two displacement errors. The [input lemma](../lean/BridgeInputs.lean) gives

$$
|P\tau_j f-Pf|\le aH+2bV_0+2hW,\qquad
a=a_0+\max_i d_i+\max_i e_i
\tag{3}
$$

for every direction. For $j=0$ apply the first row to $\tau_0 f$ and subtract the second. For $j=i$ apply the second row to $\tau_i f$ and use both count estimates. Before using the last row we also obtain

$$
|\nu_i P\tau_i f-P(x_i f)|\le \alpha H+\beta \max(V_0,W),
\qquad \alpha=\nu_i(a_0+d_i),\quad \beta=\nu_i(b+h).
\tag{4}
$$

### Smoothing with two different error scales

For clarity write $b'=2b$, $h'=2h$. For an integer $T\ge1$ let $U_T$ average over the $T^{s+1}$ forward translates with each distance in $\{0,\ldots,T-1\}$. For integers $B\ge1$, $k\ge0$ and $T\le B^k$, put

$$
u=aT+2b'+2h'B,\qquad C_{s,0}=0,\qquad C_{s,k+1}=3+6sC_{s,k}.
$$

For every $|f|\le1$ the [finite iteration](../lean/BridgeLadder.lean) gives

$$
|P U_T f-Pf|\le(s+1) C_{s,k}u.
\tag{5}
$$

Here are the details. Suppose translations by $j<r$ along any one count cost at most $E$ in expectation against every unit test. Start at $r=1,E=0$. Advance to $r\le l\le \min(Br,T)$. Average in the count coordinates at width $r$ at cost at most $sE$ by telescoping. To estimate a label shift by $j<l$, sum the first $j$ label translates of this averaged test. Its norm is at most $j$, its label difference is at most two by cancellation, and its count differences are at most $2j/r$. Its first label difference is exactly the desired translated difference. By (3), undoing the averaging at both ends gives cost at most $u+2sE$.

For a count shift, average also in the label at width $l$. Summing $j<l$ translates in that count now gives label difference at most $2j/l$ and count differences at most $2j/r$. The total cost including both ends is at most $u+2sE+2(u+2sE)=3u+6sE$. Iterate at widths $\min(T,B^j)$ and telescope the final averages. In particular the slowly vanishing label error has no factor $B$.

### Replacing one coordinate

Let $Q_i f$ integrate coordinate $i$ against an independent Poisson variable with mean $\nu=\nu_i$. The [one-coordinate bound](../lean/BridgeEquation.lean) is

$$
|Pf-P Q_i f|\le 2(s+1)C_{s,k}u+
\frac{6\alpha}{\sqrt\nu}+\frac{12\beta}{T\sqrt\nu}
+\frac{6(s+1)T}{\sqrt\nu}.
\tag{6}
$$

The [Poisson equation](../lean/PoissonEquation.lean) gives $f-Q_i f=\nu\tau_i g-x_i g$ with $\|g\|_\infty\le6/\sqrt\nu$. Apply (5) to both tests, then apply (4) to $U_T g$. Every difference of this average is at most $2\|g\|_\infty/T$. The shifts commute. Moving multiplication by $x_i$ past the average costs at most $(s+1)T\|g\|_\infty$, since each unit move changes the multiplier by at most one. Without averaging the direct bound is $6(\alpha+2\beta)/\sqrt\nu$. This criterion uses no grid geometry.

## 2. Estimates on the two central levels

Write $\mathbb E_l$ for expectation on the uniform $l$-subset of an $N$-element population. Let $Y$ be a uniform $(m-1)$-subset and abbreviate $\mathbb E_{m-1}$ to $\mathbb E_-$. Initially assume $t=Np\ge16384$, $p\le1/2$ and $t-2\le l\le t$.

### A two-sided bound

For a Bernoulli sample $S_p$ put $X=\pm(|S_p|-t)/\sqrt t$, either sign. Then $\mathbb E X=0$, $\mathbb E X^2=1-p\ge1/2$ and $\mathbb E X^4\le3+1/t\le4$. The polynomial

$$
\phi(x)=x^2-x^4/16+4x-1/8
\le128\,{\bf1}_{[1/64,8]}(x)
$$

has expectation at least $1/8$. Thus each signed band has mass at least $1/1024$ by [SliceBand](../lean/SliceBand.lean). The lower band has sizes in $[t/2,t-2]$, and the upper band sizes at least $t$. Comparing nested uniform samples gives $\mathbb E_l f\le1024\mathbb E_p f$ for any nonnegative monotone $f$, in either direction. For decreasing $f$, split the deviation into its positive and negative parts to obtain

$$
\mathbb E_l |f-a|\le1024\mathbb E_p |f-a|.
\tag{7}
$$

Let $f\ge0$ satisfy $\sum_{x\in S}f(S\setminus\{x\})\ge (|S|-r)f(S)$. Deleting uniformly to size $j$ gives $\mathbb E_j f\ge (j)_r\mathbb E_l f/(l)_r$ when $r\le j\le l$, using falling factorials. On the lower band the ratio is at least $1/2$ for $r=1$ and $1/27$ for $r=3$. Thus $\mathbb E_l f$ is at most $2048$ or $27648$ times $\mathbb E_p f$, respectively. Sums of terms $\mathbf1_{D\subseteq S}f_D(S)$ with $|D|\le3$ and $f_D$ decreasing and nonnegative satisfy the latter deletion inequality. Deletions outside $D$ preserve the term or increase it. Repeated indices cause no problem. See [ThreeMarks](../lean/ThreeMarks.lean) and [SliceWitness](../lean/SliceWitness.lean).

### Centering both ends of an insertion

Let $w_x$ be a decreasing score in $[0,1]$. Put $S+x=S\cup\{x\}$ and

$$
A(S)=p\sum_x w_x(S+x),\quad J(S)=\sum_{x\in S} w_x(S),\quad
\lambda=\mathbb E_p A=\mathbb E_p J,\quad v=\operatorname{Var}_p A .
$$

The [Bernoulli moment bound](scores.md) gives $\operatorname{Var}_p J\le v+\lambda$. Set $q=m/(N-m+1)$ and $A_*(Y)=q\sum_{x\notin Y}w_x(Y+x)$. The [exact identity](../lean/SliceChanges.lean) is

$$
\mathbb E_m[J(S)g(S)]=
\mathbb E_-\sum_{x\notin Y}q w_x(Y+x)g(Y+x).
\tag{8}
$$

Each marked $m$-set corresponds to a unique $(Y,x)$. For $a\ge0$ the surplus $(J(S)-a|S|)_+$ satisfies the $r=1$ deletion inequality. When the surplus is positive, sum the lower bounds $J(S)-w_x(S)-a(|S|-1)$ for the new surpluses. Otherwise nonnegativity suffices. Hence $\mathbb E_l J\le2048\lambda$.

Return to $N=n^2$, $t=dn$ and $m=\lfloor t\rfloor$. We have $q=O(1/n)$, $q/p=1+O(1/n)$ and $A_*=(q/p)A-qJ$. By (7),

$$
|\mathbb E_m J-\lambda|\le\mathbb E_-|A_*-\lambda|
\le1024(q/p)\sqrt v+O(\lambda/n).
\tag{9}
$$

Because $m\le t$, taking $a=\lambda/t$ gives

$$
\mathbb E_m(J-\lambda)_+
\le2048\mathbb E_p (J-\lambda|S_p|/t)_+
\le2048\left(\sqrt{v+\lambda}+\lambda/\sqrt t\right).
$$

Together with (9) and $|x|=2x_+-x$ this implies, for $v=o(\lambda)$ and $0<\lambda\le t$,

$$
\mathbb E_-|A_*-\lambda|=o(\sqrt\lambda),\qquad
\mathbb E_m|J-\lambda|=O(\sqrt\lambda).
\tag{10}
$$

The second constant is independent of the score once $v\le\lambda$ and $n$ is large enough. This distinction matters when choosing a cutoff.

## 3. Constructing the three arrivals

Work along a sequence with $\mu$ bounded away from zero. If $\mu\to0$, then $\mathbb E_m I\le2048\mu$ already proves (1) by comparison with the zero vector. The free score at $x$ for a region is the indicator that $x$ is in the region and isolated in $S+x$. Its incoming count is the regional count. The [free insertion variance bound](stein.md) gives $v=o(\lambda)$ uniformly for these scores, with $\lambda=\mu_i$ or $\mu$ for the whole grid. The [site estimate](../lean/RegionalVariance.lean) gives $\mu/n=O(n^{-6c^2/\pi^2})$. The [rank estimate](../lean/GridRankMean.lean) and upper-band monotonicity give $\mathbb E_m M,\mathbb E_- M=o(n)$.

For any fixed $D\ge2$ use [short-line amplification](scores.md) to choose a fixed square cutoff $K$ so the following score has $D\mu\le\lambda\le C_K\mu$ and $v=o_K(\lambda)$. Set $w_x=1$ if every line through $x$ containing **more than $K$ other grid points** has at most one other selected point, and zero otherwise. Subtract the whole-grid free score to obtain $w'_x\ge0$. Write $L=\lambda-\mu\ge(D-1)\mu$. The difference need not be decreasing. Apply (10) before subtracting, obtaining

$$
\mathbb E_-|A_*'-L|=o_K(\sqrt L),\qquad
\mathbb E_m|J'-L|\le C_0\sqrt L.
\tag{11}
$$

Here $C_0$ is independent of the fixed cutoff for all sufficiently large $n$ depending on it, since $\lambda\le2L$ and $\mu\le L$.

### Auxiliary arrival

Use the finite measure with weights $q w'_x(Y+x)/L$ on vacant arrivals, averaged over $Y$. Its total mass need not be exactly one. For distinct $y,z$ let $G_y(z)$ consist of all other sites on their common line when it has at most $K+1$ sites in total, and be empty otherwise. Set $G_y(y)=\varnothing$. Define

$$
u_z^y(S)=K^{-1}\sum_{x\in G_y(z)}w_x(S+x),\qquad J_y(S)=\sum_{z\in S}u_z^y(S).
$$

Each $u_z^y$ is decreasing. The [Bernoulli witness estimate](../lean/WitnessMoment.lean) and the three-mark transfer yield

$$
\mathbb E_-\sum_{y\in Y}J_y(Y)^2\le27648\,t(\lambda^2+v+\lambda)=O(t\lambda^2).
\tag{12}
$$

The final constant can depend on the lower bound for $\mu$. For an optimizer $T_Y$ in $Y$, a failure to raise $M$ forces a triple with two members of $T_Y$. A positive score implies that the line is short. Summing over such pairs and using the symmetry $x\in G_y(z)\iff z\in G_y(x)$ bounds the mean absolute error in the intended label increment by

$$
\frac{qK}{L}\mathbb E_-\sum_{y\in T_Y}J_y(Y)
\le \frac{qK}{L}\sqrt{\mathbb E_- M\cdot O(t\lambda^2)}=o_K(1).
$$

An auxiliary arrival cannot be isolated. Every isolate $y$ it destroys has a witness $z\in Y$ on such a short line. The same bound with $T_Y$ replaced by the isolate set gives expected total losses $O_K(\sqrt{\mu/n})$, since $\mathbb E_- I\le2048\mu$. Disjointness bounds the sum of absolute count changes by these losses.

### Ordinary arrival

Choose a uniformly random vacancy of $Y$. The result is uniform at level $m$, with the new point uniform in the result. Deleting a point outside a chosen optimizer preserves the optimum. Thus the expected rank increment is at most $\mathbb E_m M/m=o(1)$. The chance of gaining an isolate is $\mathbb E_m I/m=O(\mu/n)$.

Write $\ell(y,z)$ for the number of grid sites other than $y$ on the line through $y,z$, zero on the diagonal. Put $H_y=\sum_{z\in Y}\ell(y,z)$. Given $Y$, expected losses are at most $\sum_{y\text{ isolated in }Y} H_y/(N-m+1)$. The probability that $j$ distinct prescribed points lie in $Y$ is at most $p^j$. Separating equal and unequal indices and using the [row and square estimates](../lean/PencilRows.lean) gives

$$
\mathbb E_-\sum_{y\in Y} H_y^2
\le\sum_y\left[p^2\sum_z\ell(y,z)^2+p^3\left(\sum_z\ell(y,z)\right)^2\right]
=O(n^3(1+\log n)^2).
$$

Cauchy–Schwarz gives losses $O(\sqrt{\mu/n}(1+\log n))$. For both arrival types we can therefore take $b=o_K(1)$ and $h=O_K(n^{-\gamma})$ in (2), for example with $\gamma=\min(1/4,3c^2/(2\pi^2))$.

### Free arrival and the input inequalities

Take $P,R$ to be the laws of the label $M$ and any retained list of counts at levels $m,m-1$ respectively. The ordinary coupling gives row one of (2) by telescoping one unit at a time. For row two, insert the auxiliary measure. Its terminal and source densities relative to the two levels are $J'/L$ and $A_*'/L$ by (8). Pay for these densities by (11) and for the displacements by the preceding bounds. This gives $a_0\le C_1/\sqrt L$ with $C_1$ independent of $K$ eventually.

A free arrival in $U_i$ raises $M$ and $V_i$ by one, preserving every other count. In particular, it creates no triple that could destroy a previous isolate. Use (8) with the regional score and apply (10) to the source. This gives row three for $\nu_i=\mu_i>0$, with $d_i=o(1/\sqrt{\nu_i})$. The second inequality of (10) gives row four with $e_i=O(1/\sqrt{\nu_i})$.

## 4. The limit and two consequences

Pass to a subsequence along which the means in increasing order each converge in $[0,\infty]$. Those tending to zero can be set to zero on both sides with vanishing error by $\mathbb E_m V_i\le2048\mu_i$. For each remaining suffix let $\nu$ be its smallest mean. Then $a=O(1/\sqrt\nu)$ in (3) with a constant independent of $K$ eventually. Also

$$
\alpha/\sqrt\nu=o(1)+O(\sqrt{\nu/L}),\qquad
\beta=\nu(b+h),\qquad \nu/L\le 1/(D-1).
$$

If $\nu$ tends to a finite positive limit, use the direct bound following (6). The limiting upper bound is $O(1/\sqrt{D-1})$. If $\nu\to\infty$, fix $0<\rho<1$, take $T=\lfloor\rho\sqrt\nu\rfloor$, $B=\lfloor n^{\gamma/2}\rfloor$ and fix $k$ with $k\gamma/2>1$. Eventually $1\le T\le B^k$ since $\nu\le Cn$. In (6), $aT=O(\rho)$, $hB=o_K(1)$ and $\beta/(T\sqrt\nu)=O((b+h)/\rho)$. Thus the cost is at most

$$
O_{s,k}(\rho)+O(1/\sqrt{D-1})+o_{K,\rho}(1)
$$

with the first two constants independent of $K$ (the density interval is fixed). Integrate out the smallest coordinate after replacing it. The resulting test on the next suffix is again bounded by one. The number of costs is fixed. First take the limit superior in $n$ at fixed cutoff, then let $\rho$ decrease to zero and $D$ increase without bound, choosing a fixed cutoff for each $D$. This proves the unit-test comparison of the joint law with $\mathcal L_m(M)\otimes Q$. A sequence violating uniformity would have a subsequence of the type just treated. Finally, for each attained $k$ take a maximizing count event for the positive probability difference given $M=k$. Their union over the corresponding label slices is a joint event. This proves (1).

**Actual fixed-size means.** By (9) the actual means $\widehat\mu_i$ satisfy $|\widehat\mu_i-\mu_i|=o(\sqrt{\mu_i})$ for positive $\mu_i$. For zero means the counts vanish. Thus $|\sqrt{\widehat\mu_i}-\sqrt{\mu_i}|=o(1)$. The sum of square roots of products of the two Poisson masses equals $\exp(-(\sqrt{\widehat\mu_i}-\sqrt{\mu_i})^2/2)$ by the exponential series. Cauchy–Schwarz applied to the difference of squares implies vanishing total variation. Tensorizing over fixed $s$ allows either convention for the Poisson parameters.

**Residual optimum.** Append the complement so that $\sum_i V_i=I$. Applying the first two rows of (2) just to the label gives $|P\tau_0 f-Pf|\le a_0 H+2bV_0$. Summing the first $j$ translates of an arbitrary unit test of the integer label and telescoping gives a cost at most $a_0 j+4b$ for translation by $j\ge0$. Negative translations have the same bound by shifting the test. Let $Z$ have law $Q$ independent of $M$ and $r=\lfloor\mu\rfloor$. Under the independent law we can replace $M-\sum_i Z_i$ by $M-r$ jointly with $Z$ at unit-test cost at most

$$
a_0\,\mathbb E|\textstyle\sum_i Z_i-r|+4b
\le C_1(\sqrt\mu+1)/\sqrt L+4b.
$$

Along the subsequence where $\mu$ is bounded away from zero this tends to zero in the same iterated limit. Push the joint comparison for $M$ through subtraction of the total count, use this translation estimate, then project onto the first marginal. By the triangle inequality the joint law of $(M-I,V)$ approaches $\mathcal L_m(M-I)\otimes Q$. Drop the appended region. When $\mu\to0$ the original zero-vector argument applies directly.

## 5. Using the finite Lean theorem

In [SlicePoisson](../lean/SlicePoisson.lean), the natural number argument is the **source** size $m-1$ in this note. The theorem evaluates tests on the next level. Both sizes must satisfy the central conditions of Section 2. Given an observation map on subsets, specify commuting directions for the label and counts. A channel reads one integer count and gives a decreasing score such that a positive vacant insertion increments precisely the label and that count. The identity [free_identity](../lean/ObservedSlice.lean) also works with a general deterministic update, including preservation of the residual label.

For a score with parameters $\lambda,v$, the checked bounds for (9) and (10) are

$$
\begin{aligned}
C_{\rm src}&=1024(q/p)\sqrt v+|q/p-1|\lambda+2048q\lambda,\\
C_{\rm tgt}&=4096\left(\sqrt{v+\lambda}+(\lambda/t)\sqrt t\right)+C_{\rm src}.
\end{aligned}
$$

For the auxiliary difference in (11), add the two source costs and the two target costs. The sum of all four divided by the positive mean gap bounds $a_0$ in (2). No monotonicity of the difference is needed. For every retained channel bound the two costs divided by its positive mean by $d,e$ respectively. Omit zero means separately.

Two model-specific estimates remain as inputs. **Ordinary** bounds the difference of expectations between consecutive levels by $bV_0+hW$. **FluxBound** tests each vacant arrival against its intended label shift, using the difference of scores. Its permitted error is the mean gap times $bV_0+hW$. Both follow from expected displacements by telescoping along unit steps. [SliceFlux](../lean/SliceFlux.lean) proves the balance from these bounds. With these data, use **slice_direct** for a bounded mean and **slice_poisson** with the retained list for (6). The source code names the coefficient $h$ as $c$.

## Verification boundary

The files below contain 90 checked theorems. Each check file prints the axiom dependencies. See the [abstract comparison](bridges-statements.txt) and the [uniform sample comparison](slice-poisson-statements.txt) for the printed hypotheses.

| Module | Theorems and checks | Axiom output |
|---|---:|---|
| [BoxShift](../lean/BoxShift.lean) | [8](../lean/CheckBoxShift.lean) | [Log](box-shift-axioms.txt) |
| [BoxAverage](../lean/BoxAverage.lean) | [7](../lean/CheckBoxAverage.lean) | [Log](box-average-axioms.txt) |
| [BridgeAdvance](../lean/BridgeAdvance.lean) | [2](../lean/CheckBridgeAdvance.lean) | [Log](bridge-advance-axioms.txt) |
| [BridgeLadder](../lean/BridgeLadder.lean) | [4](../lean/CheckBridgeLadder.lean) | [Log](bridge-ladder-axioms.txt) |
| [BoxCommutator](../lean/BoxCommutator.lean) | [6](../lean/CheckBoxCommutator.lean) | [Log](box-commutator-axioms.txt) |
| [BridgeEquation](../lean/BridgeEquation.lean) | [4](../lean/CheckBridgeEquation.lean) | [Log](bridge-equation-axioms.txt) |
| [BridgeInputs](../lean/BridgeInputs.lean) | [4](../lean/CheckBridgeInputs.lean) | [Log](bridge-inputs-axioms.txt) |
| [SliceBand](../lean/SliceBand.lean) | [4](../lean/CheckSliceBand.lean) | [Log](slice-band-axioms.txt) |
| [CentralSlices](../lean/CentralSlices.lean) | [6](../lean/CheckCentralSlices.lean) | [Log](central-slices-axioms.txt) |
| [SliceChanges](../lean/SliceChanges.lean) | [4](../lean/CheckSliceChanges.lean) | [Log](slice-changes-axioms.txt) |
| [ThreeMarks](../lean/ThreeMarks.lean) | [5](../lean/CheckThreeMarks.lean) | [Log](three-marks-axioms.txt) |
| [SliceWitness](../lean/SliceWitness.lean) | [2](../lean/CheckSliceWitness.lean) | [Log](slice-witness-axioms.txt) |
| [SliceTools](../lean/SliceTools.lean) | [10](../lean/CheckSliceTools.lean) | [Log](slice-tools-axioms.txt) |
| [VacantMass](../lean/VacantMass.lean) | [5](../lean/CheckVacantMass.lean) | [Log](vacant-mass-axioms.txt) |
| [TerminalMass](../lean/TerminalMass.lean) | [5](../lean/CheckTerminalMass.lean) | [Log](terminal-mass-axioms.txt) |
| [ObservedSlice](../lean/ObservedSlice.lean) | [5](../lean/CheckObservedSlice.lean) | [Log](observed-slice-axioms.txt) |
| [SliceFlux](../lean/SliceFlux.lean) | [4](../lean/CheckSliceFlux.lean) | [Log](slice-flux-axioms.txt) |
| [SlicePoisson](../lean/SlicePoisson.lean) | [5](../lean/CheckSlicePoisson.lean) | [Log](slice-poisson-axioms.txt) |

The [finite grid theorem](../lean/FixedOptimum.lean) now checks the displacement estimates, the grid channels, the product comparison and the conditional bound. The asymptotic simplification and the residual-label conclusion remain paper arguments. The [Bernoulli theorem](../lean/ConditionalOptimum.lean) has its own separate formal proof.
