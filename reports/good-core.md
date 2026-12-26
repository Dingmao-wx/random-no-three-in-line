# Finite conditioning from ordinary tails and count truncation

The [Lean file](../lean/GoodCore.lean) gives a quantitative sufficient condition on a finite hypergraph. All errors below are explicit. The ordinary deviation tails, truncation bounds and parameter choices must still be established in applications.

The [alternative cutoff criterion](truncation.md) derives the truncation bounds from the other hypotheses and a numerical inequality. The direct interface below remains available for sharper model-specific estimates.

## What the theorem delivers

Write $I$ for isolate count and $C$ for the covered set. A subscript on a probability indicates a uniform sample of that size. Let $Z_j$ be the family of isolate-free $j$-sets, $b_j=\Pr_j(I=0)$ and $\pi_i=e^{-\mu}\mu^i/i!$.

Under the hypotheses below, **OrdinaryWindow.base** gives $|b_j/e^{-\mu}-1|\le8e$. For each $0\le i\le T$, **OrdinaryWindow.conditional** proves positivity of the level and

$$
\left|\frac{\Pr_{j+i}(I=i)}{\pi_i}-1\right|\le11e,\qquad
\sum_{D\in Z_j}\left|\Pr_{j+i}(C=D\mid I=i)-\frac1{|Z_j|}\right|\le6e.
$$

The second bound gives total variation at most $3e$. The [fixed-size identity](fixed-level.md) identifies the atoms in the formal statement. For a prescribed final size $s$ and count $i$, use center $j=s-i$. Uniformity at one final size requires the hypotheses for all relevant centers.

## Parameters and hypotheses

* The host has $n$ vertices and rank at most $r$. The Bernoulli rate satisfies $0<p\le1/2$ with positive integer mean $m=np$. Put $w=p/(1-p)$.
* Take $\mu>0$, $A\ge1$, $0\le e\le1/16$, $1\le T\le\min(j,A\mu)$ and $j+T\le n$. Require $[j-T,j+T]\subseteq[m-R,m+R]$ and $2R(R+1)\le m$.
* Both the Poisson mass and the observed count mass through $T$ at size $j$ must be at least $1-e$. The Poisson partial sum must also be at most one. Require $2T\mu/(j-T+1)\le e$.
* Let $B=wU$, where $U$ is availability. Use the [distinct-residual peak](site-loss.md) $d$ at odds $w$, and $E=|B-\mu|+\mu d$. Let $Q(t)=\Pr_p(E(S)>t)$ for an ordinary Bernoulli sample.
* Choose thresholds $t_0,\ldots,t_N$ and a far cutoff $b\le\min(\mu,18t_N)$ with $8rb\le\mu$. Put $a=18t_0$, $\eta=2R(R+1)/m$, $\lambda=(2A)^r a$, and $\tau=A(1+A)a$. Require $a,Aa\le\mu/2$, $\lambda\le1$ and

$$
e^{Aa}(1+\eta)\le1+e,\qquad \tau+\lambda+\eta\le e.
$$

Here the exponential uses Euler's number and the additive error is the parameter $e$.

For each $0\le i\le T$ define

$$
D_i(t)=32\sqrt m\,\exp(18(A+4)t)\pi_i,\qquad
F_i=16\sqrt m\left(\binom ni w^i+\mu^i/i!\right).
$$

Require $M_i\ge0$ and a common $0\le\rho<1$ satisfying

$$
D_i(t_{h+1})Q(t_h)\le M_i\rho^h\quad(0\le h<N),\qquad
F_i Q(b)+2M_i/(1-\rho)\le e\pi_i.
$$

These are ordinary tail estimates weighted by the [density factors](binomial-window.md). The observed count truncation above is a separate hypothesis.

## Why the good cores work

On $E(D)\le a$, one has $B\ge\mu/2$ and $\mu w\le\mu d\le a$. In particular $i\le U$ and $i/U\le2Aw$. For $M=\binom Ui w^i$ and $P=\mu^i/i!$, the descending factorial bound and Bernoulli's inequality give

$$
(1-\tau)P\le M\le\exp(Aa)P.
$$

Each residual of size $t$ is included with probability at most $(i/U)^t$. Every residual has at least two sites, so summing the incident weights gives $2\sum_f w^{|f|}\le Bd$. The [conflict loss cap](conflicts.md) is therefore at most $\lambda\binom Ui$. The binomial ratio costs at most $\eta$. The two error requirements above supply both good-core inequalities in the [exceptional mass argument](exceptional.md).

The proof of **ordinary_budget** then combines the Bernoulli deletion moments, partition estimates and tail sums. The final two declarations apply the [one-isolate comparison](one-isolate.md) and normalization. They do not prove the grid concentration estimates, sampling couplings or the deterministic no-three-in-line conjecture.
