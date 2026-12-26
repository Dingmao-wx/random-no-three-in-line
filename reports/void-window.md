# Quantitative normalization of a rare zero count

This note gives the inputs and constants for [VoidWindow.lean](../lean/VoidWindow.lean). The reference weights can come from any distribution. No independence between counts at different sample sizes is assumed.

## Finite statement

Let $x\ge0$, $0\le e\le1/8$. On a finite index set of nonnegative integers take weights $w_i\ge0$ with $1-e\le\sum w_i\le1$. Suppose $\sum P_i\le1$ and $\sum Q_i\ge1-e$. For every index require

$$
F_i\ge(1-e)x-e,\qquad (1-e)B_i\le x+e,
$$

$$
P_i\ge w_i((1-e)F_i-e),\qquad Q_i\le w_i((1+e)B_i+e).
$$

Then $|x-1|\le8e$. Indeed, summing the lower bounds gives
$1\ge(1-2e)x\sum w_i-2e\sum w_i\ge(1-3e)x-2e$.
Multiplying the upper bounds by $1-e$ before summing gives
$(1-e)^2\le(1+e)x+2e$.
Thus $1-4e\le(1+e)x$, while $x-1\le5e/(1-3e)\le8e$.
The Lean limit theorem allows a separate window for every requested tolerance and every sufficiently late index.

## Application to Theorem 2 of the [conditioning manuscript](../manuscripts/conditioning-v2/conditioning-v2.tex)

Write $z=\exp(-\mu)$ and $b_j=\Pr(I_j=0)$. Choose a cutoff $T$ and use indices $0\le i\le T$.

| Lean input | Fixed-size model |
|---|---|
| $x,w_i$ | $b_j/z,\ z\mu^i/i!$ |
| $F_i,B_i$ | $b_{j+T-i}/z,\ b_{j-i}/z$ |
| $P_i,Q_i$ | $\Pr(I_{j+T}=i),\ \Pr(I_j=i)$ |
| forward, backward | Persistence from $j$ to $j+T-i$ and from $j-i$ to $j$, divided by $z$ |
| lower, upper | Sum the two atom comparisons over covered sets at total sizes $j+T$ and $j$ |
| wlo, qlo | Tail budgets at most $e$ for the reference and observed count |

In the independent model set $F_i=B_i=x$ and use the same law twice. For finite support, the first moment bound $\mathbb E I\le (T+1)e$ suffices for the observed tail by the finite Markov lemma in this file. The infinite Poisson tail needs its own estimate. For each fixed tolerance choose the cutoff multiple first, then take the sample size large enough for all comparisons in the enlarged window.

## Transfer at a target level

For level $k$ at size $m$, use the preceding window at **$j=m-k$**. Take $a=z\mu^k/k!>0$. On covered sets $D$ take the joint mass $P(D)=\Pr(C(S_m)=D,I_m=k)$ and $R(D)=(a/z)\Pr(C(S_j)=D,I_j=0)$. Then $\sum R=ax$.

Suppose $e\le1/16$, the masses are nonnegative, $|P-R|\le eR$ on good atoms, and the sum of $P+R$ on exceptional atoms is at most $ea$. Then the observed level has positive mass,

$$
\left|\frac{\sum P}{a}-1\right|\le11e,\qquad
\sum_D\left|\frac{P(D)}{\sum P}-\frac{R(D)}{\sum R}\right|\le6e.
$$

The second bound gives total variation at most $3e$ under the half-L1 convention. The proof uses $a/2\le\sum R\le2a$ to put the exceptional budget on the reference scale. No absolute lower bound on $a$ is needed.

The formal results are conditional on the displayed inputs. Deriving persistence, atom comparisons, tail and exceptional estimates for the random grid, and proving the sampling couplings, remain separate tasks.
