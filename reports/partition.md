# Partition and fixed-size density estimates

Fix a core $D=C(D)\subseteq V$ in a finite hypergraph. For $D\subseteq S\subseteq V$ put

$$
Z(S)=\sum_{a\subseteq S:\,C(a)=D}w^{|a|-|D|},\qquad Z_D=Z(V),\qquad w\ge0.
$$

Write $U$ for the number of available sites at $D$, $B=wU$, and $d_x,d$ for the [distinct-residual risk and its maximum](site-loss.md) evaluated at $w$.

## Sequential insertion

For $x$ initially available and outside $S$, erasing $x$ gives

$$
Z(S\cup\{x\})-Z(S)=w\sum_{a\subseteq S:\,C(a)=D,\ x\text{ available at }a} w^{|a|-|D|}.
$$

The weights truncated to $S$ satisfy the one-sided deletion inequality with parameter $w$. The increment thus lies between $w(1-d_x)Z(S)$ and $w Z(S)$ and is nonnegative. For the ratio $R=Z(S\cup\{x\})/Z(S)$, use $1-1/R\le\log R\le R-1$. Summing over available sites gives the finite bounds

$$
\sum_{x\text{ available}}w(1-d_x-w)\le\log Z_D\le B.
$$

In particular $\log Z_D\ge B(1-2d)$ on a nonempty host. No rank bound or smallness assumption enters this inequality. The lower estimate may be negative for large activity. The proof uses the deletion argument on truncated weights and does not require a product association theorem.

## Change of measure

Let $0\le p<1$, $w=p/(1-p)$, and $q(a)=p^{|a|}(1-p)^{|V|-|a|}$. Then $Q_D=\sum_{C(a)=D}q(a)=q(D)Z_D$. For $\mu>0$, $E=|B-\mu|+\mu d$ and $B\le2\mu$ the preceding bound gives

$$
e^\mu q(D)\le e^{4E} Q_D.
$$

Use the [fixed-size masses](conflicts.md) $F_D,R_D$ with $s=|D|$, $s+i\le N=|V|$, $z=e^{-\mu}$ and $w_i=\pi_i=e^{-\mu}\mu^i/i!$. Let $m_j=\binom Nj p^j(1-p)^{N-j}$. The two exact identities are

$$
F_D m_{s+i}=\binom Ui w^i q(D),\qquad R_D m_s=(\mu^i/i!)q(D).
$$

Assume $0<L\le\min(m_s,m_{s+i})$. For $0\le i\le A\mu$ and $E\le b$, retaining $B\le2\mu$, **mid_density** proves

$$
F_D+R_D\le \frac{2\pi_i}{L}\exp((A+4)b)\,Q_D.
$$

Here $\binom Ui w^i\le B^i/i!\le e^{A|B-\mu|}\mu^i/i!$. Without restrictions on $E$ or $B$, **far_density** proves

$$
F_D+R_D\le \frac{\binom Ni w^i+\mu^i/i!}{L}\,q(D).
$$

These supply the two density multipliers in the [ordinary-tail argument](exceptional.md). For band $n$ use $b=18t_{n+1}$ in the first bound. The common binomial lower bound, tail decay and good-core comparison are separate inputs. No uniform asymptotic estimate on the random grid is asserted here.
