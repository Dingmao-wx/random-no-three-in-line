# Central window estimates for the fixed-size comparison

Let $b_j=\binom Nj p^j(1-p)^{N-j}$ denote a binomial mass throughout this note. Assume $0<p<1$ and a positive integer mean $m=Np$. Let $R$ be a nonnegative integer. All estimates are finite unless a limit is explicitly stated.

## Relative errors

For every $k$ with $|k-m|\le R$,

$$
0\le b_m-b_k\le\frac{R(R+1)}{2m(1-p)}b_m.
$$

Use $(j+1)(1-p)b_{j+1}=(m-jp)b_j$. The mass increases up to the mode $m$ and decreases afterwards. On the left, $m(1-p)(b_{j+1}-b_j)\le(m-j)b_{j+1}$. On the right, $m(1-p)(b_j-b_{j+1})\le(j+1-m)b_j$. Summing toward the mode gives the bound.

Now assume $p\le1/2$ and $2R(R+1)\le m$. For any two indices $k,j$ in the window, the denominator is at least $b_m/2$ and

$$
\left|\frac{b_k}{b_j}-1\right|\le\frac{2R(R+1)}m.
$$

The Lean theorem **uniform_ratio** quantifies over all pairs of indices simultaneously. For sequences or filters with the center assumptions and $p\le1/2$ eventually, $R^2/m\to0$ suffices since $R(R+1)\le2R^2$ for integer radii. The proof includes radius zero.

## Absolute scale

Define $F_j=j(1-p)b_j$. The same recurrence yields $F_{j+1}-F_j=(m-j)b_j$. Splitting the sum at $m$ and telescoping gives the exact identity

$$
\sum_{j=0}^N |j-m|b_j=2m(1-p)b_m.
$$

For integer $r\ge1$ the interval $[m-r,m+r)$ has at most $2r$ integer indices. The mass outside it is bounded by the absolute moment divided by $r$. Thus $r\le[2r^2+2m(1-p)]b_m$. Taking $r=\lfloor\sqrt m\rfloor$ gives $b_m\ge1/(8\sqrt m)$. For the upper bound take $n=\lfloor\sqrt m/2\rfloor$. Each of the $n+1$ terms from $m-n$ to $m$ is at least $b_m/2$ when $p\le1/2$. Hence under the preceding window conditions

$$
\frac1{16\sqrt m}\le b_k\le\frac4{\sqrt m}.
$$

These constants are sufficient for the application. The proof uses only finite sums and the binomial recurrence.

## Fixed-size density bounds

For $m-R\le s\le s+i\le m+R$ and $s+i\le N$, the common lower bound in the [partition estimates](partition.md) is now explicit. Under their other assumptions, **mid_window** gives the multiplier $32\sqrt m\,e^{(A+4)b}\pi_i$ on the full core mass. **far_window** gives the multiplier $16\sqrt m\,(\binom Ni(p/(1-p))^i+\mu^i/i!)$ on the unextended sample mass.

These estimates cover the binomial part of the fixed-size comparison. The good-core approximation still needs bounds for sampling without replacement and for local conflicts. The random-grid tail estimates remain separate.
