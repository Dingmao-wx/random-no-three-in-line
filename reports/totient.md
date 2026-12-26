# Totient asymptotics and the left-edge exponent

These modules verify the two totient estimates in the side lemma of the [boundary paper](../manuscripts/boundary/boundary.tex). They connect the [finite degree calculation](ray-degree.md) to the decay exponent of the single-site isolation probability.

Write $A=6/\pi^2$ and $F_n=\sum_{d=2}^n\varphi(d)/d^2$. The sum from one in the paper is $1+F_n$ for $n\ge1$.

## A finite estimate for the leading term

In [TotientScale](../lean/TotientScale.lean), **harmonic_convolution** rearranges the divisor identity $\sum_{d\mid j}\varphi(d)=j$ to give
$$
H_n=\sum_{d=1}^n\frac{\varphi(d)}{d^2}\sum_{k\le n/d}\frac1{k^2}.
$$

The inner sum runs over positive integers. By **zetaCut_bounds**, extending it to infinity adds at most $2/(\lfloor n/d\rfloor+1)$. After weighting by $\varphi(d)/d^2$, the loss for each d is at most $2/n$. Consequently

$$
H_n\le \frac{\pi^2}{6}(1+F_n)\le H_n+2,\qquad
|F_n-A\log n|\le1.
$$

The second inequality follows from $\log n\le H_n\le 1+\log n$ and $\pi^2>9$. This proof of **totient_error** does not require cancellation in the Möbius function.

## Additive constant and unweighted sum

[TotientConstant](../lean/TotientConstant.lean) uses Möbius inversion. Let $\gamma$ be Euler's constant and set
$$
C_\varphi=\sum_{d\ge1}\frac{\mu(d)}{d^2}(\gamma-\log d).
$$

**phi_convolution** rewrites $1+F_n$ as a weighted sum of $H_{\lfloor n/d\rfloor}$. In **divided_harmonic**, the inequalities $d\lfloor n/d\rfloor\le n<d(\lfloor n/d\rfloor+1)$ squeeze $H_{\lfloor n/d\rfloor}-\log n$ to $\gamma-\log d$ for fixed d. In **centered_limit**, the summable majorant $2/d^2+2/d^{3/2}$ justifies taking the limit through the series, including the indices $d>n$. The Lean series starts at zero with a zero summand. Comparing the coefficient with **totient_ratio** yields **mu_total**, then **totient_constant** gives

$$
F_n-A\log n\longrightarrow C_\varphi-1.
$$

The subtraction of one is essential for the spatial profile. For the unweighted sum, **divisor_reindex** groups pairs by their product. With $m=\lfloor n/d\rfloor$ and $r=n/d$, the bound $|m(m+1)-r^2|\le r$ controls rounding. The Möbius tail costs at most $n$ after rescaling. **summatory_error** proves for every $n\ge1$
$$
\left|\sum_{j=1}^n\varphi(j)-\frac A2 n^2\right|
\le \frac n2(\log n+3).
$$

## Grid consequences

Let $D_x$ count triples through $x$ and $B_x$ count those with $x$ between the other two sites. **degree_main** yields uniformly
$$
|D_x-B_x-An^2\log n|\le3n^2.
$$

For $p=c/n$ with $0<c\le n/2$, write $w_x$ for the probability of isolation conditional on retaining $x$. By **site_main**,

$$
|\log w_x+p^2 B_x+Ac^2\log n|\le12c^3+3c^2.
$$

On the left edge let $E=12c^3+13c^2/4$. Then **edge_power** gives
$$
e^{-E} n^{-Ac^2}\le w_{(0,b)}\le e^E n^{-Ac^2}.
$$

For fixed positive c, **edge_exponent** proves $\log w_{(0,b_n)}/\log n\to-Ac^2$ for every sequence of valid heights. The Lean theorem indexes board sides by $n+1$ so that a point exists at the initial index. The unconditional site probability is $p w_x$. These inequalities alone do not identify the limiting multiplier in the boundary layer or the asymptotic mean across the board. The spatial residue sum and the opposite-ray contribution at positive distance from the edge still need finer estimates.

[Scale audit](totient-scale-axioms.txt) · [Constant audit](totient-constant-axioms.txt) · [Scale checks](../lean/CheckTotientScale.lean) · [Constant checks](../lean/CheckTotientConstant.lean)
