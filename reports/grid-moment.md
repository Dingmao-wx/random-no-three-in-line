# Uniform moments for punctured grid lines

The [Lean module](../lean/GridMoment.lean) connects the primitive directions used in RandomGrid to the determinant-based [isolation formula](grid-isolation.md). It supplies the geometric input to the [single-site estimates](isolation-bounds.md) in the [boundary manuscript](../manuscripts/boundary/boundary.tex).

## Finite bounds

For any site $x$ of the $n$ by $n$ grid, let $m_L$ count the **other** sites on each line through $x$. Then **grid_second** and **grid_third** give

$$
\sum_L m_L^2 \le 9 n^2(1+\log n),\qquad
\sum_L m_L^3 \le 18 n^3.
$$

**direction_rep** represents every nonempty punctured line by a primitive normal, including the exceptional axis. **moment_transfer** selects one representative per line and compares nonnegative sums with the sum over all directions. For a normal of height $h$, **block_length** uses the integer cap $\lfloor n/h\rfloor+1$ before deleting the apex. Thus $m_L\le n/h$.

The existing **shell_card** gives at most $9h$ directions at height $h$. Summing the square bound uses **harmonic_dirs**. For cubes, **squares_bound** telescopes $1/h^2\le 2/h-2/(h+1)$. For every integer cutoff $H\ge0$, **grid_tail** gives

$$
\sum_{d:\,h(d)>H} m_d^3 \le \frac{18 n^3}{H+1}.
$$

## What can be truncated

Let $p=c/n$ with $n\ge1$ and $0\le p\le1/2$. Let $f_p(m)$ be the probability of at most one success in $m$ trials. By **tail_log**,

$$
\left|\log\prod_{h(d)>H} f_p(m_d)
+p^2\sum_{h(d)>H}\binom{m_d}{2}\right|
\le \frac{12c^3}{H+1}.
$$

The quadratic term must be retained. The bound controls the remainder uniformly in the site, including boundary sites. It makes no claim that the total contribution from tall directions vanishes.

## Consequence for the mean

Write $D_x=\sum_L\binom{m_L}{2}$ and $S=\sum_x p\exp(-p^2D_x)$. Combining **scaled_lower** with **grid_upper** gives

$$
e^{-2c^3/(3n)}S \le \mathbb E I \le e^{12c^3} S.
$$

This comparison has no additional moment hypothesis. The constants are coarse. For fixed positive c, determining a leading constant for the mean still requires control of the low directions and the spatial distribution of $D_x$. The estimates concern independent sampling.

[Audit script](../lean/CheckGridMoment.lean) · [Axiom dependencies](grid-moment-axioms.txt)
