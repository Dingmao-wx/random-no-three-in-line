# Opposite rays and the full boundary-layer degree

This note gives a complete-period proof of the opposite-ray limit in the [boundary paper](../manuscripts/boundary/boundary.tex). It also records the finite error estimate used in Lean. Throughout, $\alpha=6/\pi^2$, $L=\log n$ and $\ell=\log L$.

## The result

Take sites $x=(a,b)$ on boards of side $n\to\infty$, with
$$
aL\ell/n\longrightarrow t>0,\qquad b/n\longrightarrow y\in(0,1).
$$

Let $D_x$ count collinear triples containing the site and $B_x$ count those with the site strictly between the other two points. Then
$$
\frac{B_x}{n^2}\longrightarrow y(1-y)+\alpha t,\qquad
\frac{D_x}{n^2}-\alpha L\longrightarrow D(y)+y(1-y)+\alpha t.
$$

Both conclusions hold for arbitrary sequences of board sizes tending to infinity. See **cross_limit** and **layer_degree_limit** in [SlopePairs](../lean/SlopePairs.lean). The second uses the [same-ray spatial profile](edge-residues.md), which defines $D(y)$.

## Exact decomposition

Put $A=n-1-a$ and $B=n-1-b$. For the positive slopes define
$$
S(a,b,A,B;n)=
\sum_{\substack{1\le u\le a,\ 1\le h\le n\\\gcd(u,h)=1}}
\min(\lfloor a/u\rfloor,\lfloor b/h\rfloor)
\min(\lfloor A/u\rfloor,\lfloor B/h\rfloor).
$$

The finite equality **cross_exact** is
$$
B_x=bB+aA+S(a,b,A,B;n)+S(a,B,A,b;n).
$$

Order the endpoints by column and then by row. The vertical and horizontal cases give the two axis terms. For strictly positive slope the distances from the center to the two endpoints have the form $(ku,kh)$ and $(lu,lh)$. Divide the first displacement by its gcd to recover the unique primitive pair $(u,h)$. The determinant equation and coprimality force the second displacement to be a positive multiple of the same pair. The two minima count the independent choices of $k,l$. Reflection of the second coordinate gives the negative slopes. In Lean the sum starts at height zero, where natural division by zero is zero and the summand vanishes. Both axes are counted separately.

## A finite bound from complete periods

[**slope_error**](../lean/SlopeSum.lean) holds for all integers $1\le a\le b\le n$ and $0\le B\le A\le n$. Let $K=\lfloor b/a\rfloor$. Then
$$
\left|S(a,b,A,B;n)-\alpha aB\log a\log K\right|
\le 11an(1+\log n).
$$

Fix $u\le a$. For $h<u$, the row contribution is at most $an/u$. For $h\ge Ku$, it is bounded by $bB\sum_{h\ge Ku}h^{-2}\le 4an/u$ using $b\le2Ka$.

For $u\le h<Ku$, the two real lengths before rounding are $a/u$ and $B/h$. Both are at most $n/h$, so dropping the floors costs at most $2nH_n$ in this row, with $H_n$ the harmonic sum. Each complete block $ju\le h<(j+1)u$ contains exactly $\varphi(u)$ coprime heights. Thus
$$
\frac{\varphi(u)}{u}(H_K-1)
\le\sum_{\substack{u\le h<Ku\\\gcd(u,h)=1}}\frac1h
\le\frac{\varphi(u)}{u}(H_K-1/K).
$$

The absolute error from replacing the middle sum by $(\varphi(u)/u)\log K$ is at most 2. After multiplying by $aB/u$, the total row error is at most $2nH_n+7an/u$. Summation over $u$ costs at most $9anH_n$. The [finite totient estimate](totient.md) bounds the difference between $\sum_{u\le a}\varphi(u)/u^2$ and $\alpha\log a$ by 2. This proves the stated inequality, also when $K=1$.

## Passing to the boundary scale

[SlopeLimit](../lean/SlopeLimit.lean) proves $a/n\to0$, $a(1+L)/n\to0$, $\log a/L\to1$ and $K/(L\ell)\to y/t$. In particular $\log K/\ell\to1$. Since $A/n\to1$ and $B/n\to1-y$, both slope orientations eventually satisfy the finite bound. Dividing by $n^2$ gives limits $\alpha t(1-y)$ and $\alpha ty$, respectively. The horizontal term vanishes and the vertical term tends to $y(1-y)$.

This is a deterministic degree limit. The proof does not yet evaluate the summed logarithmic remainder of the Bernoulli line factors or justify the spatial summation for the mean. It uses positive finite scaled depth and an interior tangential limit. It gives no uniform bound for integration over a growing range of depths.

[Sum checks](../lean/CheckSlopeSum.lean) · [Sum axioms](slope-sum-axioms.txt) · [Limit checks](../lean/CheckSlopeLimit.lean) · [Limit axioms](slope-limit-axioms.txt) · [Pair checks](../lean/CheckSlopePairs.lean) · [Pair axioms](slope-pairs-axioms.txt)
