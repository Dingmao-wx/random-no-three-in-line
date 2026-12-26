# Fixed-size conditioning from extension counts

Let $V$ have $N$ vertices. The core $C(A)$ is the set of vertices on edges contained in $A$. Write $I(A)=|A\setminus C(A)|$ and $Z_s=\{D\subseteq V:|D|=s,\ C(D)=D\}$. Let $b_s=|Z_s|/\binom Ns$. For $D\in Z_s$, let $a_i(D)$ count disjoint $i$-sets $Y\subseteq V\setminus D$ such that every edge in $D\cup Y$ is contained in $D$.

## Exact identity

For any statistic $f$ valued in an additive commutative monoid,

$$
\sum_{\substack{|A|=s+i\\I(A)=i}} f(C(A))
=\sum_{D\in Z_s} a_i(D) f(D).
$$

The inverse maps are union and splitting into the core and all isolates. Taking indicators gives the joint masses of core and count under uniform sampling. In particular for $s+i\le N$,

$$
P_D=\frac{a_i(D)}{\binom N{s+i}},\qquad
p_{s+i,i}=\Pr(I=i)=\sum_{D\in Z_s}P_D.
$$

## A finite test

Fix $z>0$, $w_i\ge0$, and $0\le e\le1/8$. Define $R_D=w_i/(z\binom Ns)$. For a pair $(s,i)$ require

$$
\sum_{D\in Z_s}|P_D-R_D|\le e w_i(b_s/z+1).
$$

One sufficient test is relative error at most $e$ on good cores and combined $P+R$ mass at most $e w_i$ on the rest. This follows by splitting the sum. Cancellation is unnecessary. In particular the test can be used before the scale of $b_s$ is known.

Let $1\le T\le j$, $j+T\le N$. Assume

$$
1-e\le\sum_{i=0}^T w_i\le1,\qquad
\sum_{i=0}^T p_{j,i}\ge1-e,\qquad
2Tw_1\le e(j-T+1)z.
$$

The conclusion $|b_j/z-1|\le8e$ follows from the test on just these pairs:

* $(j+T-i,i)$ and $(j-i,i)$ for $0\le i\le T$.
* $(s,1)$ for $j-T\le s\le j$.

This is at most $3(T+1)$ pairs for one center. The first two families give the two truncated sums. The last supplies [persistence](one-isolate.md). The Lean proof retains the earlier rectangular criterion as a corollary.

## Conditional law

For a target count $i$ at size $m$, center the preceding criterion at $j=m-i$. Also require the test at $(j,i)$, $m\le N$, $w_i>0$ and $e\le1/16$. The level has positive probability and

$$
\left|p_{m,i}/w_i-1\right|\le11e,\qquad
\sum_{D\in Z_j}\left|\frac{P_D}{p_{m,i}}-\frac1{|Z_j|}\right|\le6e.
$$

Indeed $r=\sum R_D$ lies between $w_i/2$ and $2w_i$. The error sum is at most $e(r+w_i)$, hence at most both $3ew_i$ and $3er$. The first bound controls the count. Normalization multiplies the second bound by at most $2/r$, giving total variation at most $3e$ under the half-L1 convention.

The proof is finite and conditional. For the grid one still needs uniform estimates on extension counts, exceptional mass and the observed tail. The result does not establish any speedup for computing the counts themselves.
