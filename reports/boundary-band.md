# From a local isolation law to a four-sided boundary band

The [boundary manuscript](../manuscripts/boundary/boundary.tex) predicts a full-grid mean $K(c)\Lambda_n(c)$ for the number of retained sites in no retained collinear triple. The results below establish the entire contribution from each fixed scaled band, the corresponding lower bound on the full mean, and an equivalence isolating the remaining tail estimate. They concern independent retention with probability $p=c/n$.

## Normalization and statements

Write $A=6/\pi^2$, $W_n=\log n\log\log n$, $\Lambda_n(c)=n^{1-Ac^2}/W_n$. The grid has coordinates $0,\ldots,n-1$ on each axis. Let $I(R)$ count sites in $R$ that are retained and isolated in the **full** retained grid. The definitions of $H_c$ and $K(c)$ are in the [local limit report](edge-probability.md).

**One side.** For $T\ge0$ and $0\le Y\le1$, set

$$
R_n(T,Y)=\{(a,b): aW_n/n<T,\ b/n<Y\}.
$$

For $c_n\to c_0>0$, [strip_mean_limit](../lean/StripMass.lean) gives

$$
\frac{\mathbb E_{c_n/n} I(R_n(T,Y))}{\Lambda_n(c_n)}
\longrightarrow
\frac{1-e^{-Ac_0^2T}}{Ac_0}\int_0^Y H_{c_0}(y)\,dy.
$$

**All four sides.** Let $B_n(T)$ be the union of the four rotations of $R_n(T,1)$. Each site is counted once. For every compact $J\subset(0,\infty)$, [uniform_band](../lean/BandUniform.lean) gives, uniformly in $c\in J$,

$$
\frac{\mathbb E_{c/n} I(B_n(T))}{K(c)\Lambda_n(c)}
=1-e^{-Ac^2T}+o(1).
$$

In particular, for each $\varepsilon>0$, [uniform_whole_lower](../lean/BandUniform.lean) proves that for all sufficiently large $n$ and all $c\in J$,

$$
\mathbb E_{c/n} I(\mathrm{grid})>(1-\varepsilon)K(c)\Lambda_n(c).
$$

Here the denominator is the predicted leading term. These statements do not assume that the full mean already has the claimed asymptotic.

## Proof details

1. **Integrate a triangular array.** In [StripMesh](../lean/StripMesh.lean), a sample at $jw$ occupies $(jw,(j+1)w]$ when $jw<T$. Its integral is exactly $w$ times the sample. The last cell may extend beyond $T$ by at most $w$. The proof dominates the step functions on $(0,T+1]$ once $w\le1$. Interior convergence for every sequence of sample locations approaching the same coordinate suffices. The theorem **rectangle_limit** applies this argument twice. It requires no endpoint convergence, continuity of the arrays or positive lower bound on the samples.
2. **Apply the local theorem.** The normal and tangential spacings are $W_n/n$ and $1/n$. For a site $x$, let $w_x$ be the conditional probability of isolation given its retention and $B_x$ the number of pairs on opposite rays through $x$. For $0\le c\le C$ and $c/n\le1/2$, **siteScale_bound** in [StripMass](../lean/StripMass.lean) gives

$$
n^{Ac^2}w_x \le \exp(12C^3+3C^2)\exp(-(c/n)^2 B_x).
$$

   Discarding the second factor gives a uniform bound for each fixed rectangle. The exact Bernoulli sum in **region_mean** equals $\sum_{x\in R}p w_x$. Multiplying the sum of scaled conditional probabilities by $cW_n/n^2$ therefore gives the required normalized expectation. The local limit and elementary integration yield the formula for $R_n(T,Y)$.

3. **Account for corners exactly.** In [BoundaryBand](../lean/BoundaryBand.lean), let $m_T(x)$ count the sides whose strips contain $x$. A site in the union contributes $p w_x/m_T(x)$ to each such side. The determinant and all punctured line cardinalities are invariant under a quarter turn, so the four allocations sum to four times the left allocation. This finite identity is **band_allocation**. At any fixed interior pair $0<t<T$, $0<y<1$, the three other scaled distances diverge. The multiplicity is eventually one by **single_side**. The same dominating bound works for the allocated weights.
4. **Uniformity and exhaustion.** Compactness yields a convergent subsequence of any proposed counterexample parameters. Continuity and positivity of $K$ then give the uniform band formula. Taking $T$ large after fixing a limit parameter, and using nonnegativity of the complement, gives the full-grid lower bound.

## Remaining analytic estimate

For $0<a\le b$, [mean_iff_tail](../lean/BandUniform.lean) proves that the full mean asymptotic uniformly on $[a,b]$ is equivalent to

$$
\forall\varepsilon>0\ \exists T\ge0\ \exists n_0\ \forall n\ge n_0\ \forall c\in[a,b],
\qquad
\frac{\mathbb E_{c/n} I(B_n(T)^c)}{K(c)\Lambda_n(c)}<\varepsilon .
$$

The cutoff must be independent of both $n$ and $c$. Fixed-depth convergence alone cannot rule out mass moving to increasing depths. The manuscript uses a lower bound for $B_x$ away from the sides to control that contribution. This estimate has yet to be combined with the spatial sum in Lean. The fixed-size model and the Poisson process limit are outside these four modules.

## Checks

The [README](../README.md#expected-isolation-counts-in-boundary-rectangles-and-bands) gives the commands. All declarations below are in the namespace **Conditioning.Square**. The recorded runs used Lean 4.19.0 with cached dependencies.

| Module | Theorem checks | Axiom output |
| --- | --- | --- |
| StripMesh | [10](../lean/CheckStripMesh.lean) | [Log](strip-mesh-axioms.txt) |
| StripMass | [11](../lean/CheckStripMass.lean) | [Log](strip-mass-axioms.txt) |
| BoundaryBand | [17](../lean/CheckBoundaryBand.lean) | [Log](boundary-band-axioms.txt) |
| BandUniform | [7](../lean/CheckBandUniform.lean) | [Log](band-uniform-axioms.txt) |
