# Local isolation probabilities near an edge

This verifies the first assertion of Proposition **prop:profile** in the [boundary manuscript](../manuscripts/boundary/boundary.tex) and the regularity of the constant in equation **eq:K**. All theorem names below are in the namespace **Conditioning.Square**.

## What converges

On the grid $\{0,\ldots,n-1\}^2$, retain sites independently with probability $p=c_n/n$. Write $w_x$ for the probability that no retained collinear triple contains $x$, conditional on retaining $x$. Set $A=6/\pi^2$. Suppose $n\to\infty$, $c_n\to c_0>0$, $x=(a,b)$ and

$$
\frac{a\log n\log\log n}{n}\to t\in(0,\infty),
\qquad b/n\to y\in(0,1).
$$

[EdgeProbability](../lean/EdgeProbability.lean) proves **layer_probability**

$$
n^{A c_n^2} w_x\longrightarrow H_{c_0}(y)\exp(-A c_0^2 t).
$$

The normalization uses the varying $c_n$. Replacing it by $c_0$ in the exponent could change the limit. The theorem **layer_site_mass** starts from the finite Bernoulli sum over subsets in which $x$ is retained and isolated. Multiplying this probability by $n\cdot n^{A c_n^2}$ gives the same limit times $c_0$. For sites exactly on the left edge, **left_probability** gives the limit $H_{c_0}(y)$ after conditional normalization, including $y=0,1$. The edge theorem assumes $a=0$ throughout.

## From finite lines to a convergent series

[FixedRays](../lean/FixedRays.lean) indexes lines by primitive integer vectors $v$ with the first nonzero coordinate positive. For a fixed site $x$, let $m_v$ count the other sites on the line through $x$ parallel to $v$. The theorem **ray_sum** rewrites any sum of $f(m_v)$ over occupied directions as an infinite sum if $f(0)=0$. Here a direction is occupied when the grid contains another site on that line, irrespective of random retention. The theorem **ray_card** counts the integer steps available in each orientation.

Let $\lambda_v(s,y)$ be the length of the interval of real parameters $r$ for which $(s,y)+rv$ belongs to the closed unit square. The length is measured in the parameter $r$. As $x/n\to(s,y)$, the ratio $m_v/n$ tends to $\lambda_v(s,y)$ for each fixed $v$.

[RayCorrection](../lean/RayCorrection.lean) uses the probability $F_p(m)$ of retaining at most one among $m$ other sites. Write $g(z)=\log(1+z)-z+z^2/2$ and $k=\max(m-1,0)$. For $0\le p\le1/2$ the exact identity is

$$
\log F_p(m)+p^2\binom{m}{2}=k g(-p)+g(kp).
$$

At each fixed direction the right side converges to $g(c_0\lambda_v(s,y))$. For $0\le c_n\le C$, its absolute value is at most $\frac23(2C)^3\|v\|_\infty^{-3}$ once $p\le1/2$. This uses the bound $m_v/n\le 2/\|v\|_\infty$. The majorant is summable by **height_summable**. Thus **ray_series_limit** passes the limit through the sum, giving

$$
\log w_x+p^2 d_x\longrightarrow \sum_v g(c_0\lambda_v(s,y)),
\qquad d_x=\sum_v\binom{m_v}{2}.
$$

## Combining the limits

The [centered degree calculation](opposite-rays.md) gives $d_x/n^2-A\log n\to D(y)+y(1-y)+At$ in the stated layer. Taking $s=0$ above and exponentiating gives the claimed limit with

$$
H_c(y)=\exp\left(-c^2[D(y)+y(1-y)]+\sum_v g(c\lambda_v(0,y))\right).
$$

[EdgeConstant](../lean/EdgeConstant.lean) proves absolute summability on the closed square. The same summable bound for a bounded range of $c$ proves joint continuity of $H_c(y)$ for $c\ge0$ and $0\le y\le1$ via **edgeH_seq** and **clamped_continuous**. Theorems **edgeK_pos** and **edgeK_continuous** give positivity and continuity on $(0,\infty)$ of

$$
K(c)=\frac4{Ac}\int_0^1 H_c(y)\,dy.
$$

The [boundary band calculation](boundary-band.md) integrates this limit on fixed rectangles, includes corner overlaps exactly, and gives a uniform lower bound for the second assertion of **prop:profile**. The upper bound still requires control at large scaled depths. The Poisson process limit and the transfer of this asymptotic to fixed-size sampling are separate questions.

## Reproducibility

Run the four module checks in the [README](../README.md#isolation-probabilities-in-the-boundary-layer). The recorded checks used Lean 4.19.0 and cached dependencies. The 53 theorem checks use only propext, Classical.choice and Quot.sound or subsets thereof.

| Module | Theorem checks | Axiom output |
| --- | --- | --- |
| FixedRays | [21](../lean/CheckFixedRays.lean) | [Log](fixed-rays-axioms.txt) |
| RayCorrection | [14](../lean/CheckRayCorrection.lean) | [Log](ray-correction-axioms.txt) |
| EdgeProbability | [5](../lean/CheckEdgeProbability.lean) | [Log](edge-probability-axioms.txt) |
| EdgeConstant | [13](../lean/CheckEdgeConstant.lean) | [Log](edge-constant-axioms.txt) |
