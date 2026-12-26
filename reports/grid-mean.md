# The full Bernoulli isolation mean on a square grid

[Formal theorem](../lean/GridMean.lean) · [Printed statements and definitions](grid-mean-statement.txt) · [Critical window](../lean/IsolateWindow.lean) · [Manuscript](../manuscripts/boundary/boundary.tex)

## Result

In $\{0,\ldots,n-1\}^2$ retain sites independently with probability $d/n$. Let $I$ count retained sites belonging to no collinear triple of retained sites. Set $A=6/\pi^2$, $L=\log n$, $\ell=\log L$, $W=L\ell$ and $\Lambda_n(d)=n^{1-Ad^2}/W$.

For every $0<c\le C$ the theorem **bernoulli_isolate_mean** proves, uniformly over $c\le d\le C$,

$$
\frac{\mathbb E_{d/n} I}{K(d)\Lambda_n(d)}\longrightarrow 1,
\qquad K(d)=\frac{4}{Ad}\int_0^1 H_d(y)\,dy.
$$

The [local calculation](edge-probability.md) defines $H_d$ and verifies positivity and continuity of $K$. The Lean numerator is the finite sum over subsets $S$ of the grid of the number of isolated sites in $S$ times $(d/n)^{|S|}(1-d/n)^{n^2-|S|}$. Collinearity is tested by an integer determinant. For the stated parameter range $d/n$ is eventually at most $1/2$.

This completes the Bernoulli mean assertion of the isolation theorem in the manuscript. The proof below gives an alternative to the manuscript's subdivision by powers of $L$.

## A uniform bound outside a fixed band

Let $B_n(T)$ be the union of the four strips of scaled depth less than $T$. The earlier [band calculation](boundary-band.md) gives the relative contribution $1-e^{-Ad^2 T}+o(1)$ for each fixed $T$. The additional estimate, **tail_estimate**, holds for all sufficiently large $n$, all $T\ge1$ and all $d\in[c,C]$ simultaneously. Write $I(R)$ for the number of sites in $R$ that are isolated in the full sample. Then

$$
\frac{\mathbb E_{d/n} I(B_n(T)^c)}{\Lambda_n(d)}
\le \frac{24C}{T}\, e^{12 C^3+3 C^2}
\left[24\left(\frac{192}{c^2}\right)^4+2\right].
$$

The constants are deliberately loose. The sufficient conditions in **DeepGrid** include $\ell\ge2048$. They are proved to hold eventually and give no practical numerical threshold for finite boards.

### 1. Count directions even near a corner

Rotate a site $x$ so the left edge is a nearest side. Write $a$ for its distance to the left, $a'$ for the distance to the right, and $b\le B$ for the distances to the two horizontal sides. Thus $a\le b\le B\le a'$ and $B\ge n/3$ for $n\ge3$. Set $t=aW/n$. Only $t\ge1$ is needed, so $a>0$ and eventually $\log a\ge L/2$.

Let $Q_x$ count unordered pairs of sites on opposite rays through $x$. One slope orientation already contributes at least

$$
\sum_{u=2}^a
\sum_{\substack{1\le h<u\\(u,h)=1}}
\left\lfloor\frac au\right\rfloor
\left\lfloor\frac Bu\right\rfloor
\ \ge\ \frac{aB}{4}\sum_{u=2}^a\frac{\varphi(u)}{u^2}.
$$

Indeed the two available step counts are at least the displayed floors since $h<u$, $b\ge a$ and $a'\ge B$. The finite totient estimate bounds the sum below by $A\log a-1$. With $A\ge1/4$ this yields $Q_x\ge anL/192$. See [slope_baseline](../lean/SlopeLower.lean).

For $1\le t\le\ell^2$ and $bt^2\ge n$, the inequality $b/a\ge W/t^3$ gives

$$
\log\lfloor b/a\rfloor\ge \ell+\log\ell-3\log t-\log 2\ge\ell/2.
$$

The [complete-period slope estimate](opposite-rays.md) then gives $Q_x\ge anL\ell/192$ by **slope_enhanced**. The main term for that orientation is at least $anL\ell/48$ and the absolute error is at most $11an(1+L)$.

### 2. A summable envelope for the row average

For $t\ge\ell^2$ the baseline yields $192Q_x/n^2\ge t/\ell\ge\sqrt t$. The enhanced bound gives the same inequality when $1\le t\le\ell^2$ and $bt^2\ge n$. Thus outside the two short end intervals the scaled depth satisfies

$$
t\le(192Q_x/n^2)^2.
$$

Let $w_x$ be the probability of isolation conditional on retaining $x$ and $z=(d/n)^2Q_x$. The single-site expansion gives $n^{Ad^2}w_x\le e^{12C^3+3C^2}e^{-z}$. Since $t^2\le(192/c^2)^4 z^4$ and $z^4\le24 e^z$, the scaled weight is at most $e^{12C^3+3C^2}24(192/c^2)^4/t^2$. See [depth_square and regular_decay](../lean/DepthDecay.lean).

At the exceptional ends we have $1\le b<n/t^2$ because $a>0$ and the left edge is nearest. There are at most $2n/t^2$ such sites at that depth. Bounding each by $e^{12C^3+3C^2}$ gives a total row bound of $nR/t^2$, where $R=e^{12C^3+3C^2}[24(192/c^2)^4+2]$. The count excludes zero, avoiding an extra endpoint term.

### 3. Sum the rows and the four orientations

For $w=W/n\le1$, $T\ge1$ and $t=aw\ge T$,

$$
\frac{w}{t^2}\le6\left(\frac1{T+t}-\frac1{T+t+w}\right).
$$

The right side stays nonnegative when $t<T$. Telescoping over all $a$ gives at most $6/T$. See [depth_step and depth_sum](../lean/TailRows.lean). A rotation preserves line cardinalities. Summing over four orientations covers every site outside the band, and ties can only enlarge this upper bound. The exact conversion from a sum of scaled conditional probabilities to $\mathbb E I(R)/\Lambda_n(d)$ contributes the factor $dw/n$. This proves the stated estimate. The positive continuous function $K$ has positive minimum on $[c,C]$, so the [uniform tail criterion](../lean/BandUniform.lean) completes the mean proof.

## Two consequences

[IsolateWindow](../lean/IsolateWindow.lean) proves the following under independent retention.

* **critical_mean.** If $d_n$ is eventually nonnegative and $Ad_n^2L-L+\log L+\log\ell\to v\in\mathbb R$, then $d_n\to c_*=A^{-1/2}$ and $\mathbb E I\to K(c_*)e^{-v}$. The scale equals the exponential of the negative window coordinate.
* **bernoulli_extinction.** If $d_n$ eventually lies in a fixed compact positive interval and $\Lambda_n(d_n)\to0$, then $\Pr(I=0)\to1$. The finite probability weights sum to one, and $1-\mathbb E I\le\Pr(I=0)\le1$.

The [regional variance proof](regional-variance.md) establishes concentration in the diverging regime under independent retention. The [factorial moment argument](poisson.md) proves the critical Poisson limit under the same sampling model. The [fixed-size transfer](fixed-critical.md) covers the critical window. A [pathwise argument](last-isolate.md) gives the last occurrence in a uniform random ordering.

## Verification

The five added modules were compiled with Lean 4.19.0 using cached dependencies. The [statement printer](../lean/PrintGridMean.lean) was run with **--trust=0**. The 49 named theorem checks below report only propext, Classical.choice and Quot.sound or subsets thereof. See the [README commands](../README.md#uniform-bernoulli-mean-and-extinction) to reproduce the checks. A fresh dependency installation was not tested.

| Module | Theorem checks | Axiom output |
| --- | --- | --- |
| SlopeLower | [10](../lean/CheckSlopeLower.lean) | [Log](slope-lower-axioms.txt) |
| DepthDecay | [9](../lean/CheckDepthDecay.lean) | [Log](depth-decay-axioms.txt) |
| TailRows | [11](../lean/CheckTailRows.lean) | [Log](tail-rows-axioms.txt) |
| GridMean | [9](../lean/CheckGridMean.lean) | [Log](grid-mean-axioms.txt) |
| IsolateWindow | [10](../lean/CheckIsolateWindow.lean) | [Log](isolate-window-axioms.txt) |
