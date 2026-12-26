# A deletion proof of conditional site loss

Fix a finite hypergraph on a nonempty host $V$ and a covered set $D$. Work in the fibre of samples $a$ with $C(a)=D$. All sums in this note are over that fibre unless stated otherwise. Write $Q=\sum_a q(a)$ for its nonnegative mass. The Lean statements hold also when $Q=0$. Interpretations as probabilities require $Q>0$.

## Deletion and forced inclusion

Suppose that, for $x\in a\setminus D$ and $u\ge0$,

$$
(1-u)q(a)\le u q(a\setminus\{x\}).
$$

Deletion preserves the core. Given a forced set $T$ outside $D$ with $x\notin T$, erasing $x$ injects the samples containing $T\cup\{x\}$ into the samples containing $T$ but missing $x$. Summing and rearranging bounds the first mass by $u$ times the mass containing $T$. Induction yields

$$
\sum_{a\supseteq T}q(a)\le u^{|T|}Q.
$$

Bernoulli weights $p^{|a|}(1-p)^{|V|-|a|}$ satisfy equality in the deletion hypothesis for $u=p$. The inequality persists for larger $u$. This also accommodates non-product weights satisfying the same local bound. Uniform samples at a prescribed size do not generally satisfy it for $u<1$.

## Local loss

Use the [distinct residual family](conflicts.md) at cutoff $|V|$. For each vertex define

$$
d_x(D;u)=u+\sum_{f\ni x}u^{|f|-1},\qquad d(D;u)=\max_{x\in V}d_x(D;u).
$$

Unavailable vertices contribute only the baseline $u$. An initially available vertex $x$ disappears from the available set if it is selected or if some incident residual $f$ has $f\setminus\{x\}\subseteq a$. Forced inclusion and a union bound show that this loss has mass at most $d_x(D;u)Q$. In the test hypergraph two parent triples give the same residual pair. The risk bound at $p=1/4$ is $1/2$.

## Supplying the exceptional-core estimates

Write $B=wU$ for any $w\ge0$, and abbreviate $d(D;u)$ by $d(D)$. If the residuals at $D$ have size at most $r$, the Lean results imply

$$
\sum_a |B(D)-B(a)|q(a)\le B(D)d(D)Q,\qquad
\sum_a (d(D)-d(a))_+ q(a)\le r d(D)^2 Q.
$$

For the second inequality fix a maximizing vertex at $D$. Each of its residual terms survives unchanged if its sites all remain available. Charge the missing terms to failed sites. Each term has at most $r$ sites, each failing on mass at most $d(D)Q$. No independence between failures is used.

If $8r d(D)\le1$, these are the two inputs of the [exceptional-core argument](exceptional.md). For $\mu\ge0$, $B(D)\le2\mu$ and $E=|B-\mu|+\mu d$, at least half the mass satisfies $E(D)\le18 E(a)$.

The Lean theorem **bern_comparison** uses $u=p$ with a separate nonnegative activity multiplier $w$. The theorem **bern_odds_moments** sets $u=w=p/(1-p)$ for $0\le p<1$. The manuscript counts residuals with multiplicity. Here equal residuals contribute once. The resulting odds-based risk is bounded above by the manuscript's risk, so upper tail estimates for its deviation also upper-bound the corresponding deduplicated tails. Density estimates involving this new deviation require their own justification. The fixed-size density ratios and random-grid concentration are outside this file.
