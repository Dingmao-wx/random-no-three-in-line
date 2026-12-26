# Uniform asymptotics for the same-ray contribution

In the [boundary manuscript](../manuscripts/boundary/boundary.tex), the function $D(y)$ describes a spatial correction to the logarithmic cost of same-ray pairs. The following statement also treats interior points and corners. The proof uses the [finite count](ray-degree.md) and the [totient constant](totient.md).

## Uniform theorem

For $x=(a,b)\in\{0,\ldots,n-1\}^2$, let $D_x$ count collinear triples through $x$, and let $B_x$ count triples with $x$ strictly between the other two sites. Put $A=6/\pi^2$. For $0\le u,v\le1$ and $0<s\le1$, define

$$
R(u,s)=1+\lfloor u/s\rfloor+\lfloor(1-u)/s\rfloor,
\qquad
G(u,v,s)=s\left[R(u,s)R(v,s)-1-s^{-2}\right].
$$

The function
$$
P(u,v)=C_\varphi-1+A\int_0^1 G(u,v,s)\,ds
$$
is continuous on the closed square, and

$$
\sup_{x=(a,b)}
\left|\frac{D_x-B_x}{n^2}-A\log n-P(a/n,b/n)\right|\longrightarrow0.
$$

The Lean theorem **uniform_same_ray** uses the equivalent formulation with a common threshold for all sites at each tolerance. It gives no quantitative rate.

## A reusable weighted limit

[TotientMesh](../lean/TotientMesh.lean), theorem **weighted_limit**, allows any positive integer sizes $N_i\to\infty$. Let the real arrays $f_i(d)$ be uniformly bounded for $1\le d\le N_i$. Suppose that for almost every $s\in(0,1)$, every integer sequence with $d_i/N_i\to s$ satisfies $f_i(d_i)\to g(s)$. The exceptional set must be independent of the sequence. Then

$$
\frac{1}{N_i}\sum_{d=1}^{N_i}\frac{\varphi(d)}{d}f_i(d)
\longrightarrow A\int_0^1 g(s)\,ds.
$$

**Proof.** Use $\varphi(d)/d=\sum_{k\mid d}\mu(k)/k$. For fixed positive $k$, form a step function of value $f_i(kj)$ on $((j-1)k/N_i,jk/N_i]$ for $1\le j\le\lfloor N_i/k\rfloor$, with value zero on the final incomplete cell. The weighted sum is exactly the sum of the step integrals with coefficients $\mu(k)/k^2$. At each admissible interior point, the selected grid coordinate tends to $s$. Dominated convergence applies first on the unit interval and then over $k$, since the step functions have a common bound and $\sum k^{-2}$ converges. The coefficient sum is $A$ by **mu_total**.

## Application and uniformity

[EdgeResidues](../lean/EdgeResidues.lean) proves **residue_exact** by counting offsets on both sides of a coordinate. Let
$$
R_{n,d}(a)=1+\lfloor a/d\rfloor+\lfloor(n-1-a)/d\rfloor.
$$
Take $f(1)=0$ and for $2\le d\le n$ take
$$
f(d)=\frac dn\left[R_{n,d}(a)R_{n,d}(b)-1-(n/d)^2\right].
$$
By **spatial_identity** the weighted sum equals $(D_x-B_x)/n^2-F_n$, where $F_n=\sum_{d=2}^n\varphi(d)/d^2$. The bound $|f(d)|\le2$ is uniform even at small divisors.

For scaled coordinates converging to $(u,v)$, the floors stabilize away from the countable set of positive ratios $r/k$ for $r\in\{u,1-u,v,1-v\}$ and positive integers $k$. The limiting array value is $G(u,v,s)$. The zero numerator case is handled separately, allowing corner limits. The weighted limit and $F_n-A\log n\to C_\varphi-1$ prove **degree_profile_limit**.

The same floor argument and $|G|\le2$ give sequential continuity of $P$ by dominated convergence (**profile_seq**). If uniformity failed, a sequence of offending sites would have scaled coordinates with a convergent subsequence in the closed square. The sequential limit for the counts and continuity of $P$ contradict the fixed error along this subsequence.

## Left edge and scope

**profile_edge** identifies $P(0,y)=D(y)$ with the manuscript's integral. **edge_same_ray** applies whenever $a/n\to0$ and $b/n\to y$. Exactly on the left edge, $B_{(0,b)}=b(n-1-b)$, so **left_degree_limit** gives

$$
D_{(0,b)}/n^2-A\log n\longrightarrow D(y)+y(1-y).
$$

The [opposite-ray proof](opposite-rays.md) gives the full centered degree limit at positive scaled distance from the edge. The logarithmic remainder from individual directions is also needed for the isolation probability multiplier. The uniform theorem above is for the same-ray term only.

[Mesh checks](../lean/CheckTotientMesh.lean) · [Mesh axioms](totient-mesh-axioms.txt) · [Grid checks](../lean/CheckEdgeResidues.lean) · [Grid axioms](edge-residues-axioms.txt)
