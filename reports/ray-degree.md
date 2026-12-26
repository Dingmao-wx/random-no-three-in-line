# From collinear triples to the finite totient profile

This [Lean proof](../lean/RayDegree.lean) covers the gcd identity in the [boundary manuscript](../manuscripts/boundary/boundary.tex), the uniform residue estimate in the proof of the side lemma, and the opposite-ray term on the left edge. It builds on the [grid moment estimates](grid-moment.md).

## Exact counts

Use the board $\{0,\ldots,n-1\}^2$. Fix a site $x$, and let $D_x$ be the number of collinear triples through it. For a line through $x$, write $a,b$ for the numbers of other sites on the two open rays. Put $B_x=\sum ab$ over these lines.

* **middle_card** counts sites strictly between $x$ and $z\ne x$. The integer linear functional $s(i,j)=ni+j$ is injective on the board. On a line it orders the two rays on either side of $x$. Let $g$ be the gcd of the coordinate differences. A Bézout identity gives each intermediate lattice point an integer index $t$ satisfying $g(s(y)-s(x))=t(s(z)-s(x))$. For each $0<t<g$, coordinate interpolation yields a grid point, including on vertical lines and lines of negative slope.
* **ray_pairs** counts same-ray pairs by the farther endpoint. **degree_gcd** uses the partition into punctured lines and the identity $\binom{a+b}{2}=\binom a2+\binom b2+ab$.
* **degree_totient** gives the exact identity below via the divisor sum for Euler's totient. Here $R_d(i)$ counts board coordinates congruent to $i$ modulo $d$.

$$
D_x-B_x=\sum_{z\ne x}(\gcd(|z_1-x_1|,|z_2-x_2|)-1)
=\sum_{d=2}^n\varphi(d)(R_d(x_1)R_d(x_2)-1).
$$

## Uniform finite estimates

Let $F_n=\sum_{d=2}^n \varphi(d)/d^2$. The initial index matters when comparing constants with a sum starting at one. **residue_bounds** counts complete blocks of length $d$ and allows one partial block. With $q=n/d\ge1$ each count lies between $q-1$ and $q+1$, so the product minus one differs from $q^2$ by at most $2q$. Using $\varphi(d)\le d$, **degree_error** gives

$$
|D_x-B_x-n^2 F_n|\le 2n^2.
$$

For $p=c/n$ with $0\le p\le 1/2$, let $w_x$ be the product of the line factors. When $p>0$ this is the isolation probability conditional on retention. At $p=0$ the product is defined directly. Combining the degree estimate with the cubic remainder, **site_profile** gives

$$
|\log w_x+p^2 B_x+c^2 F_n|\le 12c^3+2c^2.
$$

At $x=(0,b)$ every site preceding $x$ in the order $s$ lies in its column. Hence **left_cross** gives $B_x=b(n-1-b)$ exactly. By **left_profile**,

$$
|\log w_{(0,b)}+c^2 F_n|\le 12c^3+\tfrac94c^2.
$$

## Scope

The explicit inequalities are finite and uniform. The [totient estimates](totient.md) give the leading term $(6/\pi^2)\log n$ and the additive constant of $F_n$. The exact edge identity does not control the opposite-ray term at positive distance from the edge. Recovering a leading multiplicative constant for the mean requires finer estimates than a bounded error in the logarithm.

[Audit script](../lean/CheckRayDegree.lean) · [Axiom dependencies](ray-degree-axioms.txt)
