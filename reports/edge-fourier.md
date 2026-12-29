# A second-order formula for an arithmetic cosine series

This is a companion calculation to [Section 8 of the boundary paper](../manuscripts/edge-law/edge-law.pdf#page=22). It explains which part of the argument survives without the grid geometry. The calculation concerns the cosine series $G_2$ in [I. Petrykiewicz, Differentiability of arithmetic Fourier series arising from Eisenstein series](https://arxiv.org/pdf/1411.5871), defined on p. 1. Theorems 1 and 2 there concern differentiability. The question here is the remainder after subtraction of the tangent. We make no claim of bibliographic priority for the formula.

## Statement

Let $\sigma_1(n)=\sum_{j\mid n}j$ and

$$
G_2(x)=\sum_{n\ge1}\frac{\sigma_1(n)}{n^3}\cos(2\pi n x).
$$

For irrational $x\in(0,1)$ put $\kappa=\liminf b^2\log b\,|x-a/b|$ over reduced fractions with denominator tending to infinity. Then

$$
\liminf_{h\to0}
\frac{G_2(x+h)-G_2(x)-hG_2'(x)}{h^2\log(1/|h|)}
=\frac{\pi^2}{2}-\frac{\pi^4}{24\kappa}.
$$

The right side is negative infinity for $\kappa=0$ and $\pi^2/2$ for $\kappa=\infty$. In the latter case the full limit exists. The sign is reversed from the upper limit for the log density because the derivative jumps of the cosine series are downward.

## Reduction to a sawtooth

The Fourier coefficients of the periodic continuation of $B_2(t)=t^2-t+1/6$ on $[0,1]$ are zero at frequency zero and $1/(2\pi^2 j^2)$ at nonzero integer frequencies $j$, by integration by parts twice. The series converges absolutely. Regrouping the absolutely convergent double sum gives

$$
G_2(x)=\pi^2\sum_{k\ge1}\frac{B_2(\{kx\})}{k^3},
\qquad
\frac{1}{n^2}\sum_{k\mid n}\frac1k=\frac{\sigma_1(n)}{n^3}.
$$

The Lipschitz constants of the summands including the prefactor are at most $\pi^2/k^2$. Thus one can take one-sided derivatives by dominated convergence. In particular all irrational points have an ordinary derivative. Put $V=-G_2/(2\pi^2)$. With $S$ from [Lemma 8.2](../manuscripts/edge-law/local.tex),

$$
V'(x)=S(x)-\zeta(2)/2,\qquad
V'_+(a/b)-V'_-(a/b)=\zeta(2)/b^2 .
$$

In the first identity take corresponding limits at rational points. For the second identity the contributing indices are the multiples of $b$. This reduction is specific to the cosine series.

## Proof of the limit

Write $H=|h|$, $T=\log(1/H)$, $q=a/b$, $e=|x-q|$ and $Z=e+H$. Let $P=H-e$ if the segment from $x$ to $x+h$ crosses $q$, and $P=0$ otherwise. For $Z<1/2$, integration of Lemma 8.2 and subtraction of the tangent at $x$ give

$$
V(x+h)-V(x)-hV'(x)
=-\tfrac12 H^2\log b+\frac{\zeta(2)}{b^2}P
+O\big(HZ(1+(b^2 Z)^2+|\log(b^2 Z)|)\big).
$$

This is the analogue of (8.4). There are no reciprocal changes of variable or ray terms here.

If $\kappa>0$, including infinity, choose $Q=\lceil H^{-1/2}T^{1/8}\rceil$ and use the pigeonhole principle to obtain $b\le Q$ and $e\le1/(bQ)$. Then $b\gg_x Q/T$ by the lower bound on $b^2 e\log b$. Thus $\log b=T/2+O_x(\log T)$ and $Z\ll_x HT^{3/4}$. Also $b^2 Z$ lies between a positive multiple of $T^{-7/4}$ and $1+O(T^{1/4})$. For $b^2H\le1$ we have $b^2 Z\le2$, and for $b^2H>1$ we have $Z\le2H$. In either case the error is $o(H^2T)$.

Use $4eP\le H^2$. The normalized remainder for $V$ has upper limit at most $-1/4+\zeta(2)/(8\kappa)$, and tends to $-1/4$ if $\kappa=\infty$ by nonnegativity of $P$. For finite positive $\kappa$ use approximants attaining the lower limit and reflect across each one with $h=2(q-x)$. Now $P=e$, $T\sim2\log b$, and the error is $O_x(e^2\log\log b)$. This attains the bound. If $\kappa=0$, reflect along approximants with $w=b^2e$ satisfying $w\log b\to0$. Then $wT\to0$ and $w|\log w|\to0$. Both the smooth term and the error are $o(e/b^2)$, so the normalized remainder tends to positive infinity on this sequence. Multiplication by $-2\pi^2$ and $\zeta(2)=\pi^2/6$ give the claimed lower limit.

## Critical quadratic remainder

When $\kappa=1/(2A)$, put $D_x$ as in [Theorem 8.5](../manuscripts/edge-law/critical.tex). The same calculation gives

$$
\liminf_{h\to0}\frac{G_2(x+h)-G_2(x)-hG_2'(x)}{h^2}
=\pi^2\big(1+\log(2A)-D_x\big).
$$

Indeed (8.5) gives the increment of $V'$ near $q=a/b$ directly, with logarithm $\log(1/(b|z|))$, constant 1 and error $O(b^2z^2)$. Its jump is $1/(A b^2)$. In (8.8) and (8.9) one therefore takes $C(q)=1/A$ and replaces $B_c(x)$ by 1. The upper bound argument uses only the leading expansion in this note, which forces near reflection on every sequence where the quadratic quotient for $V$ is bounded below. Reflection along the fractions defining $D_x$ gives the reverse bound, including the infinite cases. The change of sign from $V$ to $G_2$ exchanges the two limits.

## Scope of verification

The [finite block and hinge tests](../manuscripts/edge-law/check_local.py) and [Lean inequalities](../lean/EdgeLocal.lean) concern shared steps only. The Fourier reduction and the asymptotic result in this note have not been formalized. The note is separate from the boundary submission candidate.
