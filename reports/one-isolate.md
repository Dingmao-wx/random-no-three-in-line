# Fixed-size normalization from count comparisons

Write $p_{s,i}$ for the probability of exactly $i$ isolated vertices in a uniform $s$-subset of a finite hypergraph on $N$ vertices. Write $b_s=p_{s,0}$. No restriction on edge sizes is needed.

## One level controls a whole interval

For $j<N$ and $0\le k\le N-j$,

$$
b_{j+k}\ge b_j-\frac{k}{j+1}p_{j+1,1}.
$$

To see this, let $Z_j$ be the family of void starts (no isolated vertices). For $D\in Z_j$ let $U(D)$ count vertices outside $D$ that become isolated if added alone. Insertion gives a bijection between such marked starts and sets of size $j+1$ with exactly one isolate. Its inverse removes the unique isolate, which cannot have witnessed coverage of any other vertex. Hence

$$
\sum_{D\in Z_j} U(D)=\binom N{j+1}p_{j+1,1}.
$$

In a uniform permutation, failure to remain void from a void start requires hitting at least one of its initially available vertices. Given $D$, this has probability at most $kU(D)/(N-j)$. Averaging over all starts gives the stated loss bound, even for the event of staying void at every intermediate step. The [Lean proof](../lean/OneIsolate.lean) proves the endpoint bound by [counting safe extensions](persistence.md). It handles $b_j=0$ separately. The permutation argument for intermediate steps is given here in prose.

The coefficient is attained for $k=1$ by a single edge on two of three vertices, with $j=2$. Then $b_2=1/3$, $b_3=0$, and $p_{3,1}=1$.

## A criterion with no separate persistence assumption

Let $1\le T\le j$, $j+T\le N$, $0\le e\le1/8$, $z>0$. Suppose the weights $w_i$ for $0\le i\le T$ are nonnegative and satisfy

$$
1-e\le\sum_{i=0}^T w_i\le1,\qquad
\sum_{i=0}^T p_{j,i}\ge1-e,\qquad
\frac{2T w_1}{(j-T+1)z}\le e.
$$

Assume the following comparisons for $0\le i\le T$, with the upper bound for $j-T\le s\le j$,

$$
p_{j+T,i}\ge w_i\left((1-e)b_{j+T-i}/z-e\right),\qquad
p_{s+i,i}\le w_i\left((1+e)b_s/z+e\right).
$$

Then $|b_j/z-1|\le8e$. Indeed the upper bound at level one gives $p_{s+1,1}\le (2w_1/z)(b_s+z)$. For every $0\le k\le T$ the loss bound thus yields

$$
b_{s+k}/z\ge(1-e)b_s/z-e.
$$

Taking $(s,k)=(j,T-i)$ and $(j-i,i)$ supplies both directions of the [two-window argument](void-window.md). Only the level-one upper bound is used away from the diagonal $s+i=j$ in the upper comparison.

## Scope for the conditioning paper

Take $z=\exp(-\mu)$ and $w_i=z\mu^i/i!$. For $T=\lfloor A\mu\rfloor$ with fixed sufficiently large $A$, the numerical condition costs $O_A(\mu^2/j)$ when $\mu$ is bounded below and $\mu^2=o(j)$. The argument requires no estimate on the distribution of $U$ within the void family beyond what is implicit in the level comparisons. It does not remove the concentration work used to prove those comparisons, the tail estimate, or the atom estimates needed for conditional laws.
