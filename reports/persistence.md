# Persistence from mean availability

For a finite hypergraph on $V$ with $N$ vertices, write $Z_j$ for the family of $j$-sets in which every vertex belongs to an induced edge. Put $b_j=|Z_j|/\binom Nj$. For $D\in Z_j$, let $U(D)$ count the outside vertices that would be isolated if added alone. No uniformity or codegree assumption is needed.

## A finite sufficient condition

Fix $G\subseteq Z_j$, $j<N$, $0\le k\le N-j$, and $0\le e\le1$. If

$$
k\sum_{D\in G} U(D)\le e(N-j)|G|,
$$

then

$$
b_{j+k}\ge(1-e)\frac{|G|}{\binom Nj}.
$$

This permits variation of $U$ within $G$, including exceptional individual values. The statement also covers the empty family without division by its size.

## Proof and scope

Set $n=N-j$. For a fixed start $D$, a $k$-set $Y$ outside $D$ keeps every intermediate set free of isolates **in every ordering** exactly when $Y$ avoids all initially available vertices. Necessity follows by testing each singleton first. For sufficiency, an edge witnessing coverage remains present in every larger induced set. There are exactly $\binom{n-U(D)}k$ such choices. This is a sufficient event for a given random ordering. A safe endpoint alone does not imply a safe path, as the two-vertex example in [the tests](../lean/CheckPersistence.lean) shows.

Map each safe pair $(D,Y)$ to $(D\cup Y,D)$. The inverse on the image takes a set difference. Counting possible starting subsets of each endpoint yields

$$
\sum_{D\in G}\binom{n-U(D)}k\le |Z_{j+k}|\binom{j+k}j.
$$

The elementary inequality
$n\binom{n-u}k\ge(n-ku)\binom nk$
follows by summing Pascal differences or by a union bound. Sum it over $G$, apply the mean assumption, and cancel using
$\binom N{j+k}\binom{j+k}j=\binom Nj\binom nk$.
The endpoint argument avoids any need to formalize a probability space of permutations.

## Connection to the [normalization lemma](void-window.md)

For $z>0$, assume also $|Z_j\setminus G|/\binom Nj\le ez$. The theorem `scaled_stay` proves

$$
(1-e)b_j/z-e\le b_{j+k}/z.
$$

For index $i$ in a window of width $T$, use start $j$ and increment $T-i$ for the forward inequality. Use start $j-i$ and increment $i$ and rearrange for the backward inequality. The chosen starting family may vary with the start and increment.

In the conditioning paper take $z=\exp(-\mu)$. A pointwise upper bound on $U$ over good sets implies the mean assumption, but the latter also allows direct control by a truncated first moment. The required bounds on that moment and the discarded mass in a particular random grid still need their own proof. The formal endpoint inequality alone does not construct the joint sampling coupling.
