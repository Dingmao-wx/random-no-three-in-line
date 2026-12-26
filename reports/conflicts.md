# Fixed-size conditioning via distinct local conflicts

Use the [fixed-level notation](fixed-level.md). For a core $D$ with $s$ vertices, let $A$ be the outside vertices that are isolated if added alone, and $U=|A|$. For each edge remove $D$, discard empty residuals, residuals outside $A$ and those larger than $i$, and identify equal residuals. Write $\mathcal F_i$ for this family and $c_t$ for the number of its members of size $t$. Each has size at least two. A singleton residual would contradict the definition of $A$.

## Finite estimates proved in Lean

An allowed extension is exactly an $i$-subset of $A$ containing no member of $\mathcal F_i$. Each size-$t$ residual rules out $\binom{U-t}{i-t}$ candidates. Consequently, with

$$
M=\binom Ui,\qquad L=\min\left(M,\sum_{t=2}^i c_t\binom{U-t}{i-t}\right),
$$

the compatible count lies between $M-L$ and $M$. For $i\le2$ the count is exactly $M-|\mathcal F_i|$. These identities include impossible levels with $U<i$. In the tests, two different edges leave one residual pair. Another test shows why summing hits can overcount at level three.

Divide $M,L$ by $\binom N{s+i}$ to obtain $F,J$. Put $R=w_i/(z\binom Ns)$ for positive scale $z$. For $s+i\le N$, the error of the joint atom relative to its target in absolute units is bounded by

$$
E_D=\begin{cases}
\left|F-|\mathcal F_i|/\binom N{s+i}-R\right| & i\le2,\\
\max(F-R,R-F+J) & i>2.
\end{cases}
$$

The Lean predicate **LocalTest** requires

$$
\sum_{D\in Z_s}E_D\le e w_i(b_s/z+1).
$$

This supplies the extension budget directly. With the same numerical window and tail assumptions as in the [finite test](fixed-level.md), the sparse family of local tests yields $|b_j/z-1|\le8e$. At a target level with $s=j$, $w_i>0$ and $e\le1/16$, the base bound and target test give relative level error at most $11e$ and conditional total variation at most $3e$. The input still involves the void family. No efficient way of listing that family is assumed.

An alternative sufficient condition for the extension budget is $F\le(1+e)R$ and $(1-e)R+J\le F$ on good cores, plus total $F+R$ at most $ew_i$ on the complement. This last condition may be stronger than a bound on actual joint mass when many candidates are rejected.

## Relation to the manuscript's local parameters (analytic observation)

For $1\le i\le U$ the relative loss satisfies

$$
L/M\le\sum_{t=2}^i c_t\prod_{h=0}^{t-1}\frac{i-h}{U-h}
\le\sum_{t=2}^i c_t(i/U)^t.
$$

For bounded rank $r$ and $i/U\le Cq$ with odds $q=p/(1-p)$, this is at most
$\max(1,C)^r\sum_t c_t q^t$. In the manuscript's notation the latter sum without the prefactor is at most $Uq\,d(D)/2$, by summing the incident weights over sites. Each residual contributes at least twice, and duplicates only increase the manuscript's sum. On a good core with $Uq\sim\mu$ and $\mu d(D)=o(1)$ the relative loss therefore vanishes for $i=O(\mu)$. The finite test itself needs no bound on rank.

This final comparison is a pen-and-paper estimate. The Lean file proves the finite combinatorial and probability implications. The unrestricted binomial ratio, exceptional-core mass and observed tail still require model-specific control.
