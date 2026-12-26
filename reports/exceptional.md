# Exceptional cores from ordinary tails

The [Lean proof](../lean/Exceptional.lean) works with nonnegative sample weights $q(a)$ on all subsets of a finite host. Write $C(a)$ for the covered part and put

$$
Q_x=\sum_{C(a)=x}q(a),\quad E(x)=|B(x)-\mu|+\mu d(x),\quad
T(u)=\sum_{E(a)>u}q(a).
$$

All fibre inequalities below are expressed before division by $Q_x$. They include zero-mass fibres.

## From two moments to a tail comparison

On the intermediate cores suppose $\mu,d(x)\ge0$, $B(x)\le2\mu$ and, summing over the fibre,

$$
\sum_a |B(x)-B(a)|q(a)\le B(x)d(x)Q_x,\qquad
8\sum_a(d(x)-d(a))_+q(a)\le d(x)Q_x.
$$

Outside two sets each of mass at most $Q_x/4$, one has $|B(x)-B(a)|\le4B(x)d(x)$ and $d(x)\le2d(a)$. Thus

$$
E(x)\le |B(a)-\mu|+9\mu d(x)\le18E(a).
$$

The proof uses strict failure events even when thresholds vanish. The number 18 is a sufficient constant. No optimality is claimed.

For $B=wU$ with $w\ge0$, the lemma **availability_moment** derives the first inequality if each initially available site disappears on mass at most $d(x)Q_x$. The lemma **support_loss** covers sums of nonnegative weights, each vulnerable to failures on at most $r$ sites. If the total loss is bounded by the sum of weights charged once per failed site, and each site fails on mass at most $\delta Q_x$, the integrated loss is at most $r\delta Q_x$ times the total weight. Dependencies between sites are unrestricted. Taking weights of total $d(x)$, $\delta=d(x)$ and $8r d(x)\le1$ suffices for the second moment inequality above, provided the charging inequality is verified for those weights. Both bounds concern first moments of losses.

## From ordinary tails to an error budget

Use the [local conflict notation](conflicts.md) and set $P_x=F_x+R_x$, the sum of unrestricted and target mass. Let $t_0,\ldots,t_N$ be thresholds, $b\le18t_N$, and consider void cores of a fixed size with $E(x)>18t_0$.

* For $E(x)>b$ assume $P_x\le Cq(x)$. Such a core witnesses its own deviation because $C(x)=x$.
* Otherwise assume the two moment bounds above and $P_x\le A_n Q_x$ whenever $18t_n<E(x)\le18t_{n+1}$.

For nonnegative coefficients, **exceptional_sum** bounds the sum of $P_x$ over these cores by

$$
C T(b)+2\sum_{n<N}A_n T(t_n).
$$

Indeed each intermediate fibre has at least half its mass above the ordinary threshold. Different cores have disjoint fibres. Charging a sample at multiple thresholds is allowed by the outer sum.

If $A_n T(t_n)\le M T_* \rho^n$ with $0\le\rho<1$, the total is at most $C T(b)+2M T_* /(1-\rho)$. The theorem **budget_from_tails** uses this bound at most $e w_i$, together with the two good-core inequalities in the conflict criterion, to prove **Budget**. The weight $w_i$ is the target count probability. Its factor must be retained for rare counts.

## Applying the estimate to the conditioning manuscript

Use $t_n=\epsilon(h_0+n)$, $N=H-h_0$, $b=\epsilon H$ for integer cutoffs $H\ge h_0$. The ordinary tail hypothesis gives $T(t_n)\le\exp(-h_0-n)$. If $A_n\le D w_i\exp((h_0+n)/2)$, take $M=D w_i$, $T_*=\exp(-h_0/2)$ and $\rho=\exp(-1/2)$. The factor $D$ must include the cost of selecting a fixed sample size. The very large deviations still require a separate bound on $C T(b)$.

This substitution is a guide to the finite theorem. The Lean file does not establish the ordinary tail hypothesis, the density bounds for unrestricted masses, or the site failure and charging hypotheses for a concrete grid. These remain inputs to the application.
