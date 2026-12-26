# Explicit errors in the single-site approximation

This supplements the [boundary manuscript](../manuscripts/boundary/boundary.tex), section “Isolation at a prescribed site”. The [Lean proof](../lean/IsolationBounds.lean) separates the analytic and geometric inputs.

## Independent block tests

Let $0\le p\le 1/2$. For an arbitrary finite collection of block sizes $m_i$, set $f_p(m)=\Pr(\mathrm{Bin}(m,p)\le 1)$ and $W=\prod_i f_p(m_i)$. Then

$$
-\frac23 p^3\sum_i m_i
\le \log W+p^2\sum_i\binom{m_i}{2}
\le \frac23 p^3\sum_i m_i^3.
$$

The theorem **block_error** bounds the product directly. For a 3-uniform hypergraph, it applies to isolation at a fixed retained vertex if its link graph is a disjoint union of cliques. Use the clique sizes as the block sizes. Under independent vertex sampling, the vertex is isolated precisely when every clique contains at most one other retained vertex. A link graph with overlapping cliques generally does not yield this product.

For $m\ge1$, write $k=m-1$ and $r(t)=\log(1+t)-t+t^2/2$. The error per block is $kr(-p)+r(kp)$. Since $0\le r'(t)=t^2/(1+t)\le2t^2$ on $[-1/2,\infty)$, the first term lies between $-2kp^3/3$ and zero, while the second lies between zero and $2k^3p^3/3$. This explains the different moments in the two bounds. No smallness assumption on $mp$ is needed.

## Square grid

For the punctured lines through $x$, write $D_x=\sum_L\binom{|L|}{2}$ and $T_x=\sum_L|L|^3$. Their sizes sum to $n^2-1$ by the [partition theorem](grid-isolation.md). For $n\ge1$, $p=c/n\le1/2$, $c\ge0$, put $S=\sum_x p\exp(-p^2 D_x)$. The Bernoulli isolate count satisfies

$$
e^{-2c^3/(3n)} S \le \mathbb E I.
$$

**scaled_lower** needs no geometric moment estimate. If $T_x\le C n^3$ for every site, **scaled_upper** gives

$$
\mathbb E I \le e^{2c^3 C/3} S.
$$

The [grid moment proof](grid-moment.md) discharges the third moment hypothesis with C = 18. For fixed positive c, only the lower multiplier tends to one in these estimates. A two-sided asymptotic equivalent would require additional analysis. Neither inequality supplies a concentration estimate or a fixed-size sampling result.
