# Conditional Poisson comparison for uniform samples and growing region lists

[Main finite theorem](../lean/FixedOptimum.lean) · [Printed statements](fixed-optimum-statements.txt) · [Hypergraph comparison](../lean/RegionReplacement.lean) · [Build commands](../README.md#fixed-size-grid-and-hypergraph-comparison)

A uniform sample has a fixed number of points. Revealing the whole nonisolated set would reveal the total number of isolates. We show how much weaker a particular observation is, namely the size of a largest admissible subset. In this note the main finite bound for the original optimum is checked in Lean. Section 4 gives a paper proof of an asymptotic consequence with a growing number of regions.

## 1. Setting and conclusions

Let $S$ be a uniform $m$-subset of the square grid of side $n$, with $m=\lfloor dn\rfloor$ and $0<c\le d\le C$ for fixed $c,C$. Let $M$ be the maximum size of a subset of $S$ with no three collinear. Call a selected point isolated if it belongs to no collinear triple of $S$. Write $I$ for the total number of isolates and $V_i$ for their counts in deterministic pairwise disjoint regions $U_i$. The regions may depend on $n$ and need not cover the grid. Isolation is tested against all of $S$.

Use the exact **Bernoulli** means $\mu_i=\mathbb E_p V_i$ and $\mu=\mathbb E_p I$ at $p=d/n$. Let $Q$ be the product of the Poisson laws of means $\mu_i$. For an integer label $Z$ write

$$
\mathcal D(Z)=\sum_{j:\Pr_m(Z=j)>0}\Pr_m(Z=j)
 d_{\rm TV}(\mathcal L_m(V\mid Z=j),Q).
$$

**Finite theorem (Lean).** Under the conditions of Section 3, $\mathcal D(M)$ is at most the lesser of the sum of the one-coordinate bounds below and $4098\,\mu_{\cup U_i}+s\,\eta_n$, where $s$ is the number of regions, $\mu_{\cup U_i}=\sum_i\mu_i$ and $\eta_n$ is the [Bernoulli comparison error](stein.md). The proof permits empty regions and requires no lower bound on the ratio of two positive means. The constants are conservative. The resulting numerical bound can exceed one.

**Growing lists (paper proof).** Put $L=\log n$, $r=\min(1,6c^2/\pi^2)$ and $\kappa=r/128$. Uniformly for $s\le L^\kappa$,

$$
\mathcal D(M)+\mathcal D(M-I)=O_{c,C}(L^{-\kappa}).
\tag{1}
$$

The two labels are considered separately. Observing them jointly determines $I$. The same rate holds with the actual fixed-size means as Poisson parameters. The estimate averages over attained labels. It allows exceptional conditioning values. The exponent is a sufficient choice, with no claim of optimality.

## 2. A criterion for finite hypergraphs

Let $H$ be a finite hypergraph on $N$ vertices with every singleton legal. Here legal means containing no edge. Use the independence number of the induced sample as rank $M$. Keep the definitions of isolates and regional counts with edges in place of triples. For a score $w_x(S)\in[0,1]$ decreasing in $S$, write $S+x=S\cup\{x\}$,

$$
A_w=p\sum_x w_x(S+x),\qquad
J_w=\sum_{x\in S}w_x(S),\qquad
\lambda_w=\mathbb E_p A_w=\mathbb E_p J_w,\quad v_w=\operatorname{Var}_p A_w.
$$

The free score $u$ indicates isolation of $x$ in $S+x$. Its restriction to $U_i$ is $u_i$. Thus $\lambda_u=\mu$ and $\lambda_{u_i}=\mu_i$. Choose $w$ equal to one at every vacant free arrival and require $g=\lambda_w-\mu>0$. We write $\lambda=\lambda_w$.

### One certificate for two kinds of loss

For each $y$ specify a symmetric graph on the other vertices, with neighbor sets $G_y(z)$, $G_y(y)=\varnothing$ and size bound $K_0\ge1$. Require that whenever a vacant $x$ of positive score destroys the isolation of $y$, some $z\in S$ belongs to $G_y(x)$. This is [Detects](../lean/ArrivalDamage.lean).

**Rank certificate.** If the same insertion fails to increase the rank, take an optimizer $T\subseteq S$. Every point of $T$ is isolated within $T$. The arrival has positive score on $T$ by monotonicity, and $T+x$ contains an edge through $x$. As singletons are legal, this edge destroys the isolation of some $y\in T$. Apply detection on $T$ itself. This supplies the rank witness required by the [Bernoulli witness argument](scores.md), without a separate optimizer hypothesis. See [detect_certifies](../lean/HereditaryMoves.lean).

For ordinary arrivals use a second family $G^0$ detecting all losses, with

$$
\max_y\sum_z |G^0_y(z)|\le R.
$$

For example in a simple triple system take $G^0_y(z)=\{x:\{x,y,z\}\in H\}$ with distinct entries. Then the row sum is twice the vertex degree. To relax a collection of triples one can test isolation using only the retained constraints. For positive-score arrivals, the corresponding graphs of the released triples suffice for $G$.

### Ordinary arrivals need only the first row moment

Set $t=Np$, $q=m/(N-m+1)$, and let $Y$ denote a uniform $(m-1)$-set. Assume $p\le1/2$, $t\ge16384$ and $m=\lfloor t\rfloor$. Write $B(S)$ for the isolate set and

$$
F(S)=\sum_{z\in S}\sum_{y\in B(S)} |G^0_y(z)|.
$$

Conditional on $Y$, summing isolate losses over all vacant arrivals costs at most $F(Y)$ by detection and symmetry. In the Bernoulli model force $z$ in the inner sum. It can destroy existing isolates. Its only possible new isolate is itself, whose diagonal weight is zero. Consequently

$$
\mathbb E_p F\le p R\mu,\qquad
\mathbb E_{m-1}F\le27648\,pR\mu.
\tag{2}
$$

The second step is [transfer for at most three marked sites](bridges.md). Each summand has at most two prescribed sites and a decreasing isolation test after forcing $y$. See [LinkRows](../lean/LinkRows.lean). This avoids a second moment of the unrestricted family.

For an arriving point uniform in the result, the chance of creating an isolate is $\mathbb E_m I/m\le2048\mu/m$. A deletion outside an optimizer preserves its rank, so the mean rank increment is at most $\mathbb E_m M/m\le1024\,\mathbb E_p M/m$. The latter transfer uses monotonicity. Together with (2) this gives the ordinary displacement bounds.

### Auxiliary arrivals

Write $A=1024\,\mathbb E_p M$ and

$$
H_2=27648\,t(\lambda^2+v_w+\lambda),\qquad
D(x,h)=K_0(xh+H_2/h),\quad h>0 .
$$

For each selected $y$ define
$J_y=K_0^{-1}\sum_{z\in Y}\sum_{x\in G_y(z)}w_x(Y+x)$.
The [square-load estimate](../lean/SliceWitness.lean) gives $\mathbb E_{m-1}\sum_{y\in Y}J_y^2\le H_2$.
A vacant arrival has auxiliary weight $q(w_x-u_x)(Y+x)/g$. It cannot create an isolate. Bound its losses via $K_0\sum_{y\in B(Y)}J_y$, and its failures to raise the rank via the corresponding sum over an optimizer. The rank sum excludes occupied arrivals exactly. Applying $J_y\le h+J_y^2/h$ in each sum gives [AuxiliaryLoss](../lean/AuxiliaryLoss.lean).

Thus for arbitrary positive thresholds $a,b$, the following common bounds cover both the ordinary and auxiliary displacements, relative to their intended increments,

$$
b_M=\max\{A/m,\ qD(A,a)/g\},\qquad
b_I=\max\{(2048\mu+27648 qpR\mu)/m,\ qD(2048\mu,b)/g\}.
\tag{3}
$$

A lost isolate changes at most one count by disjointness. The proofs in [OrdinaryMove](../lean/OrdinaryMove.lean) and [AuxiliaryMove](../lean/AuxiliaryMove.lean) apply to every test with controlled unit differences.

## 3. Computing the finite bound

For any score with mean $x$ and outgoing variance $v$ define

$$
S(x,v)=1024(q/p)\sqrt v+|q/p-1|x+2048qx,\qquad
T(x,v)=S(x,v)+4096(\sqrt{v+x}+x/\sqrt t).
$$

Use score subscripts to indicate the corresponding parameters. These bound the mean absolute deviations at the source and target of a vacancy, respectively, as proved in [the central-level estimates](bridges.md). Let

$$
a_0=(S_w+T_w+S_u+T_u)/g .
$$

Drop empty regions for purposes of the sum. At each replacement keep the suffix of regions still to be replaced. Write $j$ for its length, $\nu$ for the first mean in this suffix, and

$$
d_*=\sum_{i\text{ in suffix}} S_{u_i}/\mu_i,\qquad
e_*=\sum_{i\text{ in suffix}} T_{u_i}/\mu_i .
$$

Every nonempty region has positive Bernoulli mean for $0<p<1$. In the general hypergraph comparison take $\alpha=\nu(a_0+d_*)$, $\beta=\nu(b_M+b_I)$. For integers $B\ge1$, $k\ge0$, $1\le T_0\le B^k$ define $C_{j,0}=0$, $C_{j,l+1}=3+6j C_{j,l}$ and

$$
u_*=(a_0+d_*+e_*)T_0+4 b_M+4 B b_I .
$$

Here $T_0$ can be chosen separately for each region. Charge the smaller of

$$
\frac{6\alpha+12\beta}{\sqrt\nu}
\quad\text{and}\quad
2(j+1)C_{j,k}u_*+
\frac{6\alpha}{\sqrt\nu}+\frac{12\beta}{T_0\sqrt\nu}
+\frac{6(j+1)T_0}{\sqrt\nu}.
\tag{4}
$$

The [one-coordinate theorem](../lean/RegionReplacement.lean) holds on an arbitrary finite hypergraph with the given hypotheses. Its proof combines the displacements with the [discrete smoothing argument](bridges.md). One vacant free arrival in a given region raises the rank and that count, leaving all other counts unchanged. The large score minus the free score supplies the comparison with a rank-only shift. These identities hold for the actual joint law at size $m$.

**Grid specialization.** Take $N=n^2$ and choose $1\le K\le n$, $K_0=K^2$ with

$$
D_K=\exp((6c^2/\pi^2)\log K-12C^2-12C^3)>1 .
$$

Use $w$ testing that every line through the arrival with more than $K_0$ other grid sites has at most one other selected point. Use the other points on each short line for the auxiliary neighbor sets, and the full lines for the ordinary family, excluding the two specified points. The [grid certificates](../lean/GridDetection.lean) verify both detection conditions and $R=9(1+\log n)n^2$. The [amplification bound](../lean/ShortComparison.lean) gives $\lambda\ge D_K\mu$. All hypotheses on scores and witnesses are discharged in [grid_replace](../lean/GridReplacement.lean).

For $dn\ge16384$, $d/n\le1/2$, sum (4) by replacing each head and averaging out its independent Poisson variable. [GridList](../lean/GridList.lean) puts the zero coordinates back exactly. Each attained rank permits a different event in the count vector. Taking the corresponding joint test and then the supremum gives the [averaged conditional estimate](../lean/SliceEvents.lean). For the alternative bound, setting the counts to zero costs at most $4096\mu_{\cup U_i}$ in the uniform law, by deletion transfer and the bound two on a test difference. Under the product law, pass through the Bernoulli counts at cost $s\eta_n$, then set these counts to zero at cost $2\mu_{\cup U_i}$. This proves the claimed minimum in [fixed_optimum](../lean/FixedOptimum.lean). The Lean argument named $m$ in the intermediate modules denotes the predecessor size, one less than $m$ in this note.

## 4. Proof of the growing-list estimate

This section uses the finite inequalities above with parameters depending on $n$. In particular we need the explicit cutoff dependence in the variance bound. Convergence at each fixed cutoff alone would not suffice.

**Input estimates.** From [site probabilities](../lean/RegionalVariance.lean), [potential variance](../lean/PotentialVariance.lean) and [released variance](../lean/ShortComparison.lean),

$$
\mu=O(n^{1-r}),\qquad
v_{u_i}/\mu_i=O(n^{-r}(1+L)^2),\qquad
v_w/\lambda\le C/n+e^{C^2K^2+12C^3}O(n^{-r}(1+L)^2).
$$

The free variance bound also holds for the whole grid. Here the equality between the score variance and potential variance is [free_spread](../lean/GridReplacement.lean). We use the rate

$$
\mathbb E_p M=O(n\sqrt{\log L/L}).
\tag{5}
$$

Indeed the proof of [sparse_layer](../lean/GridRankMean.lean) bounds the mean by $1+\lceil\pi\,\mathrm{scale}(q_n,n)\rceil$ eventually, for $q_n=\sqrt L/n$. Substituting this value into [the scale definition](../lean/RandomGrid/Scales.lean) gives depth $\log L$ and (5). This rate is read from the proof's explicit witness.

Take $K=\lfloor L^{1/32}\rfloor$. Then $D_K\gg L^{r/32}$, $K_0\le L^{1/16}$ and $v_w/\lambda\le n^{-r+o(1)}$. If $\mu\le L^{-r/64}$, the sparse bound suffices for $M$. For either label one can compare with the zero vector at cost $O(\mu)$ by the fixed-size first moment and the Poisson means. Hence assume $\mu>L^{-r/64}$. Then $\lambda\gg L^{r/64}$, $g\sim\lambda$, $H_2=O(n\lambda^2)$, $q=O(1/n)$ and $q/p=1+O(1/n)$. Since all score means are at most $t=dn$, the endpoint bounds give

$$
S(x,v)=O(n^{-r/4}\sqrt x),\qquad T(x,v)=O(\sqrt x)
$$

for the scores in use. Thus $a_0=O(1/\sqrt\lambda)$. Sort regions by increasing mean. The joint distance is unchanged by permuting coordinates. At every positive head of mean $\nu$ we have
$d_*=O(s n^{-r/4}/\sqrt\nu)$ and $e_*=O(s/\sqrt\nu)$.
All implicit constants in this section can depend on $c,C$, independently of the regions.

**Displacement choices.** Use $a=\lambda L^{1/4}$ and $b=\lambda n^{r/2}$ in (3). In the rank term the auxiliary contribution is
$O(L^{1/16}(L^{1/4}\sqrt{\log L/L}+L^{-1/4}))$ by (5). In the count term the auxiliary contribution is $O(L^{1/16} n^{-r/2})$, and the ordinary contribution is $O((1+L)n^{-r})$ by (2). Consequently

$$
b_M=O(L^{-1/6}),\qquad b_I=O(n^{-r/3}).
$$

Choose $B=\lfloor n^{r/6}\rfloor$, $k=\lceil4/r\rceil$, $\rho=L^{-1/12}$ and $T_0=\max(1,\lfloor\rho\sqrt\nu\rfloor)$ for each region. This width works even for empty regions and is eventually at most $B^k$ since $\nu\le Cn$ and $rk/6\ge2/3$.

**Summing the errors.** The common first term $6\alpha/\sqrt\nu$ in (4) has sum

$$
O\left(\sqrt{s\mu/\lambda}+s^2 n^{-r/4}\right)
=O\left(L^{-3r/256}+s^2 n^{-r/4}\right)
$$

by disjointness and Cauchy–Schwarz. If $\rho\sqrt\nu<2$ use the direct bound. Otherwise use the smoothed bound and $T_0\ge\rho\sqrt\nu/2$. In either case the total contribution involving $\beta$ is $O(s(b_M+b_I)/\rho)$. For the smoothed heads $u_*=O(s\rho+b_M+B b_I)$. The recursion gives $C_{j,k}=O_k(j^{k-1})$ for $j\ge1$. The two remaining contributions summed over the smoothed heads are at most

$$
O_k\big(s^{k+1}(s\rho+b_M+B b_I)+s^2\rho\big).
$$

All these bounds are $O(L^{-\kappa})$. In particular $(k+2)\kappa\le(4+3r)/128\le7/128$ and $7/128+1/128<1/12$. This proves (1) for $M$ with the stated uniformity.

For $M-I$ append the complement if necessary, which only changes the list length by one. The estimates above still hold for $s=O(L^\kappa)$. From the ordinary and auxiliary label bounds in [the finite comparison](bridges.md), an integer translation by $h$ of the law of $M$ costs at most $a_0|h|+4b_M$ on unit tests. Indeed sum $|h|$ translates of a test, whose first difference telescopes to two endpoints. Apply the joint comparison for $M$ and subtract the count total from the label. In the independent model replace the subtracted Poisson sum by an independent copy. Their expected absolute difference is at most $\sqrt{2\mu}$, so this costs $O(\sqrt{\mu/\lambda}+b_M)=O(L^{-\kappa})$. Project onto the last marginal and use the triangle inequality to restore the actual law of $M-I$. Dropping the extra count proves the second assertion.

Finally [mean_error](../lean/VacantMass.lean) gives $|\mathbb E_m V_i-\mu_i|\le S_{u_i}$ in both regimes, including when $\mu$ is small. The Poisson square-root comparison in [Section 4 of the earlier note](bridges.md) bounds the change of product law by $O(s n^{-r/4})$. This completes the paper argument.

## Verification record

The [subsequent Lean proof](uniform-optimum.md) establishes convergence for the original optimum uniformly over fixed list sizes and for some unbounded list size. It uses Bernoulli means and leaves the explicit power of the logarithm in Section 4 open to formalization.

The following 74 theorems build on the [90 earlier finite lemmas](bridges.md). The proof of **fixed_optimum** uses the exact finite sample space. Its assumptions involve density, sample size, disjointness, the release cutoff and numerical parameters. It has no unproved displacement or Stein comparison hypothesis. Later Lean proofs cover the [residual label and an unspecified diverging list length](grid-residual.md). The explicit logarithmic growth rate and the rate for replacing means in Section 4 remain paper arguments. The [analytic comparison in the boundary manuscript](../manuscripts/boundary/joint.tex) uses a separate proof for fixed lists.

| Module | Theorems and checks | Axiom output |
|---|---:|---|
| [ArrivalDamage](../lean/ArrivalDamage.lean) | [3](../lean/CheckArrivalDamage.lean) | [Log](arrival-damage-axioms.txt) |
| [LinkRows](../lean/LinkRows.lean) | [5](../lean/CheckLinkRows.lean) | [Log](link-rows-axioms.txt) |
| [VacancyFlow](../lean/VacancyFlow.lean) | [6](../lean/CheckVacancyFlow.lean) | [Log](vacancy-flow-axioms.txt) |
| [IsolateView](../lean/IsolateView.lean) | [5](../lean/CheckIsolateView.lean) | [Log](isolate-view-axioms.txt) |
| [OrdinaryMove](../lean/OrdinaryMove.lean) | [3](../lean/CheckOrdinaryMove.lean) | [Log](ordinary-move-axioms.txt) |
| [AuxiliaryLoss](../lean/AuxiliaryLoss.lean) | [6](../lean/CheckAuxiliaryLoss.lean) | [Log](auxiliary-loss-axioms.txt) |
| [AuxiliaryMove](../lean/AuxiliaryMove.lean) | [2](../lean/CheckAuxiliaryMove.lean) | [Log](auxiliary-move-axioms.txt) |
| [HereditaryMoves](../lean/HereditaryMoves.lean) | [7](../lean/CheckHereditaryMoves.lean) | [Log](hereditary-moves-axioms.txt) |
| [GridDetection](../lean/GridDetection.lean) | [7](../lean/CheckGridDetection.lean) | [Log](grid-detection-axioms.txt) |
| [RegionView](../lean/RegionView.lean) | [5](../lean/CheckRegionView.lean) | [Log](region-view-axioms.txt) |
| [MovePrices](../lean/MovePrices.lean) | [3](../lean/CheckMovePrices.lean) | [Log](move-prices-axioms.txt) |
| [RegionReplacement](../lean/RegionReplacement.lean) | [1](../lean/CheckRegionReplacement.lean) | [Log](region-replacement-axioms.txt) |
| [GridReplacement](../lean/GridReplacement.lean) | [6](../lean/CheckGridReplacement.lean) | [Log](grid-replacement-axioms.txt) |
| [GridHead](../lean/GridHead.lean) | [4](../lean/CheckGridHead.lean) | [Log](grid-head-axioms.txt) |
| [GridList](../lean/GridList.lean) | [4](../lean/CheckGridList.lean) | [Log](grid-list-axioms.txt) |
| [SliceEvents](../lean/SliceEvents.lean) | [3](../lean/CheckSliceEvents.lean) | [Log](slice-events-axioms.txt) |
| [SparseRegion](../lean/SparseRegion.lean) | [3](../lean/CheckSparseRegion.lean) | [Log](sparse-region-axioms.txt) |
| [FixedOptimum](../lean/FixedOptimum.lean) | [1](../lean/CheckFixedOptimum.lean) | [Log](fixed-optimum-axioms.txt) |
