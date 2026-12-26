# Uniform conditioning at the integer mean

[Lean source](../lean/ExponentialTail.lean) · [Original conditioning criterion](../manuscripts/conditioning-v2/conditioning-v2.tex)

## Formal statement

Consider a sequence of finite hypergraphs of rank at most a fixed $r$. The hosts and vertex types may vary. Write $N$ for host size, $m=Np$ for a positive integer mean with $0<p\le1/2$, and $\mu\ge u>0$ for the isolate parameter. Use odds $w=p/(1-p)$, availability $U$, and the [distinct-residual peak](site-loss.md) $d$ at odds $w$. Define $E=|wU-\mu|+\mu d$. Assume integer thresholds $1\le a\le b$ and $\delta\ge0$ with

$$
\Pr_p(E(S)>\delta h)\le\exp(-h)\qquad(a\le h\le b,\ h\text{ integral}).
$$

Here $S$ is an ordinary independent Bernoulli sample. The four scalar limits required by **centered_limit** are

$$
\mu^2/m\to0,\qquad \delta a\to0,\qquad
\delta b/\mu\to0,\qquad \sqrt m\exp(-a/2)\to0.
$$

For every fixed $C\ge1$, also assume eventually

$$
\mu+C\mu\log(1+2m/\mu)+a/2\le b.
$$

Let $K$ be any nonnegative integer sequence bounded by $B\mu$ for fixed $B$. For the uniform sample of size $m$, all levels $0\le i\le K$ eventually have positive mass, and uniformly over them

$$
\left|\frac{\Pr_m(I=i)}{\exp(-\mu)\mu^i/i!}-1\right|\to0,\qquad
\sum_{D\in Z_{m-i}}\left|
\Pr_m(C(S)=D\mid I=i)-\frac1{|Z_{m-i}|}\right|\to0.
$$

Here $Z_j$ consists of isolate-free $j$-sets. The conditional atoms are expressed in Lean through the [exact extension counts](fixed-level.md). The sum is twice total variation. The limit statement quantifies over every positive tolerance before the index and over all counts after the index. In particular it includes the rare zero-count asymptotic even when $\mu$ diverges.

## From tails to a finite window

For an error parameter $0<e\le1/16$ choose

$$
A=\max(1,B,(4+e)/e,1/u),\qquad T=\lfloor A\mu\rfloor,\qquad R=2T.
$$

The proof fixes $A$ before taking the limit. The extra width allows the same window to handle every shifted center $m-i$. The theorem **centered_window** verifies the window and truncation constraints from explicit smallness tests, including $16A^2\mu^2/m\le e/2$.

Let $\pi_k=\exp(-\mu)\mu^k/k!$. For the [far density factor](good-core.md), cancellation of $k!$ and $Np=m$ give

$$
F_k\le32\sqrt m\,\pi_k\exp\big(\mu+T\log(1+2m/\mu)\big).
$$

Thus the far contribution is bounded by $M_k=32\sqrt m\exp(-a/2)\pi_k$. On band $h=a+n$, the condition $18(A+4)\delta\le1/4$ bounds the middle contribution before the fibre factor of two by $M_k(2/3)^n$. The sum including the far part is at most $7M_k$. It suffices that $224\sqrt m\exp(-a/2)\le e$. The [truncation proof](truncation.md) reuses this bound at level one. No extra conditional tail assumption is required.

## Checking the manuscript's scales

This substitution is proved in the [logarithmic window supplement](log-window.md). Suppose $N\to\infty$, $p=o(1)$, $L=\log N$, $a=\lceil L^2\rceil$, $b=\lceil(\mu+1)L^3\rceil$, $b^2=o(m)$ and $\delta L^4=o(1)$ as in the manuscript. Then:

* Eventually $p\le1/2$ and $\mu^2/m\le b^2/m\to0$.
* The ceiling bounds give $\delta a\le\delta(L^2+1)\to0$ and $\delta b/\mu\le\delta((1+1/u)L^3+1/u)\to0$.
* Since $m\le N$, the fourth expression is at most $\exp((L-L^2)/2)$.
* For fixed $C$, $\log(1+2m/\mu)\le L+\log(1+2/u)$ for $N\ge1$. Dividing the far condition's left side by $(\mu+1)L^3$ gives $O_{C,u}(1/L)$, so the condition holds eventually.
* The manuscript counts equal residuals with multiplicity. Removing duplicate nonnegative summands can only decrease the peak and therefore the deviation. Its ordinary tail estimate suffices for this version.

The formal theorem also accommodates other scales. For example, with $m\to\infty$, $a=\lceil 2\log m\rceil$ and $b=\lceil(\mu+1)\log m\log\log m\rceil$, the scalar conditions follow from $\mu^2=o(m)$ and $\delta\log m\log\log m=o(1)$ for $\mu\ge u$. This observation requires an ordinary tail bound starting at that earlier threshold. A bound starting only at $\lceil(\log N)^2\rceil$ does not supply it automatically.

## Scope

The formal asymptotic result concerns the count and the conditional core law at final size $m$. **TailWindow.fixed** also handles other final sizes satisfying its finite hypotheses. The random-grid concentration estimate, the two sampling couplings and the independent-sampling limit are separate claims. No proof of the deterministic extremal conjecture is implied.
