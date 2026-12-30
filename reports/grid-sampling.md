# When do isolated grid points reveal the sampling rule?

Research supplement to [Joint Boolean outputs on a slice and on the cube](../manuscripts/report-laws/laws.pdf), Theorem 1.2. The upper bound below uses that theorem. The converse uses a different argument. The [numerical checks](grid-sampling-check.txt) are finite and independent of the asymptotic estimates.

## Statement

On the square of side $n$ with $N=n^2$ lattice sites, observe just the set of sampled sites that lie in no collinear triple of sampled sites. Let $D_n$ be the total variation distance between this report under uniform sampling of $m$ sites and independent sampling with probability $p=m/N$. Assume $m\to\infty$ and $m\le N/2$. Write $t=m\sqrt{\log n}/n$.

**Theorem.** We have $D_n\to0$ if and only if $t\to\infty$. If $t\to0$ then $D_n\to1$. On each compact subinterval of $0<t<\infty$, the distance is bounded away from zero for large $n$. In that range **one count** suffices for a positive lower bound. Count the isolates either in a small corner square or in a small central square, chosen before sampling using $n,m$.

This does not identify the limiting distance at fixed positive $t$. It compares the two sampling rules directly. Testing independence of the individual reports is a different question.

## A coupling for arbitrary triple systems

Consider a simple 3-uniform hypergraph with $N$ vertices, maximum degree $\Delta$ and maximum pair degree $L$. Write $d_v$ for the degrees and $d_{vx}$ for pair degrees. Suppose

$$
 m=Np\to\infty,\qquad p=o(1),\qquad p^2\Delta=O(1),\qquad pL=O(1).
$$

Take deterministic weights $|w_v|\le1$. Let $F(S)$ be the sum of the weights of the isolates of $S$. Use a random permutation to generate nested uniform samples $S_j$, and let $K\sim{\rm Bin}(N,p)$ be independent of that permutation. Write $X=S_K$, so $X$ has independent coordinates. For a general bias $q$, let $\mathbb E_q$ denote product expectation. Define the response

$$
 b=\frac1N\left.\frac{d}{dq}\mathbb E_q F\right|_{q=p}.
$$

**Coupling lemma.** Uniformly for such weights, $b=O(1)$, $\operatorname{Var} F(X)=O(m)$, and

$$
 F(S_K)=F(S_m)+b(K-m)+o_{\Pr}(\sqrt m). \tag{1}
$$

In particular if $\liminf |b|>0$, the two laws of $F$ have total variation bounded away from zero. This conclusion needs no central limit theorem for $F$.

The coupling is related to the use of add-one costs in [Penrose and Yukich, 2001](https://doi.org/10.1214/aoap/1015345393). We give a direct finite-host argument using pair degrees, without a spatial stabilization assumption.

### Concentration of the conditional increment

Use $X_v$ also for membership indicators. For each $z$ put

$$
 T_z=\sum_{\{z,v,x\}\in E}X_v X_x,\qquad
 A_z=1+\sum_{v\ne z} d_{zv}X_v .
$$

For any fixed integer $j\ge1$ we have $\mathbb E T_z^j=O_j(1)$ and $\mathbb E A_z^j=O_j(p^{-j})$, uniformly even after forcing any bounded number of coordinates to zero or one. Indeed expand into ordered products. Given the previously required vertices and forced ones, a new pair in the link of $z$ adds total weighted cost at most $\Delta p^2+O_j(Lp+1)$ according as it uses two, one or no new vertices. A new singleton in $A_z$ costs at most $1+2\Delta p+O_j(L)$. Terms requiring a forced zero contribute nothing. Constants may depend on the bounds in the hypotheses and on the number of forced vertices.

Adding $z$ changes $F$ by at most $1+2T_z$ in absolute value. The product variance bound $\operatorname{Var} f\le p(1-p)\sum_z\mathbb E(\partial_z f)^2$, with $\partial_z$ the one-minus-zero difference, now gives the variance assertion. Differentiating the product expectation gives $Nb=\sum_z\mathbb E\partial_z F$, hence $b=O(1)$.

Let $H(S)=\sum_{x\notin S}(F(S\cup\{x\})-F(S))$. Then $\mathbb E H(X)=(N-m)b$. For $v$ isolated let $B_v(S)$ count the missing vertices that would destroy its isolation if added. Thus

$$
 H(S)=\sum_{x\notin S} w_x\,{\bf1}_{T_x=0}
      -\sum_{v\ {\rm isolated}}w_v B_v(S).
$$

Compare $S$ omitting $z$ with $S\cup\{z\}$. In the first sum the eligible sites lost number at most $A_z$. In the second sum any new isolate $z$ contributes at most $A_z$. For surviving isolates, $z$ was not a destroying vertex and the total increase of the counts is at most $\sum_{v\in S}d_{zv}$. Each lost isolate belongs to some triple completed by $z$ and its former count is at most $A_v$ evaluated before the addition. We get

$$
 |\partial_z H|\le 3A_z+\sum_{\{z,v,x\}\in E}X_vX_x(A_v+A_x),
$$

where the right side is evaluated with $z$ absent. By Cauchy–Schwarz the square of the last sum is at most $2T_z\sum X_vX_x(A_v^2+A_x^2)$. For each summand condition on $v,x$ present. The conditional expectation of $T_z A_v^2$ is $O(p^{-2})$ by the second and fourth moment bounds. Summation gives $O(\Delta p^2 p^{-2})=O(p^{-2})$. Hence

$$
 \operatorname{Var} H(X)=O(N/p).
$$

### From product concentration to the chain

Write $G(S)=H(S)/(N-|S|)$ for $|S|<N$. It is the predictable increment of $F(S_j)$ given the permutation prefix. For fixed $C$ let $J$ be the integer interval $|j-m|\le C\sqrt m$ rounded outwards. There $N-j\ge N/2$ eventually, and the binomial mass of each $j$ is at least $c_C/\sqrt m$ by Stirling's formula. The variance bound for $H$ and $(K-m)b=O_{L^2}(\sqrt m)$ imply

$$
 \sum_{j\in J}\mathbb E |G(S_j)-b|^2=O_C(m^{-1/2}).
$$

Indeed on $K\in J$ the squared discrepancy is at most $8((H-\mathbb EH)^2+b^2(K-m)^2)/N^2$ and the product expectation with that indicator is $O(1/m)$. Thus the sum of absolute drift errors over $J$ is $O_C(1)$ in expectation.

For the actual increments, the sum of their second moments over $J$ is $O_C(\sqrt m)$. To see this, mix over $K\in J$ and bound the expected squared increment by the product expectation of $(2/N)\sum_z(1+2T_z)^2$. Use the same lower bound on the binomial masses. After subtracting the predictable increments the resulting martingale has expected squared maximum from the left end of $J$ of order $O_C(\sqrt m)$ by Doob's inequality. This controls both directions from $m$. Let $m\to\infty$ and then $C\to\infty$ to prove (1).

Center both $F$ variables at $\mathbb E F(X)$ and divide by $\sqrt m$. Both sequences are tight by the variance bound and (1). If the distance tended to zero along a subsequence, pass further to a limit $W$ of the fixed-size statistic and $b\to b_0\ne0$. Independence and the binomial central limit theorem force $W$ and $W+b_0 Z$ to have the same law for an independent standard normal $Z$. Their characteristic functions differ near zero. This proves the lemma.

## Computing the response

If also $pL=o(1)$, then uniformly in the weights,

$$
 b=\frac1N\sum_v w_v e^{-p^2d_v}(1-2p^2d_v)+o(1). \tag{2}
$$

Indeed let $\alpha_v(q)$ be the probability the link graph of $v$ contains no sampled edge. In the derivative of this probability the term for a vertex $x$ is minus the probability of no edge away from $x$ and at least one sampled neighbor of $x$. For a specific neighbor $y$, the probability of $y$ present and no edge away from $x$ is $q(\alpha_v(q)+O(qL))$. Forcing $x$ absent and $y$ present can change the no-edge event only via edges at $x$ or $y$, of total probability $O(qL)$ by a common-bit coupling. The error of adding these probabilities at $x$ is at most $\binom{d_{vx}}2 q^2$. Summing over $x$ gives

$$
 \alpha_v'(q)=-2q d_v\alpha_v(q)+O(q^2 L d_v).
$$

Multiply by $\exp(q^2d_v)$ and integrate from zero to $p$. Since $p^2\Delta=O(1)$ the result is $\alpha_v(p)=e^{-p^2d_v}+O(pL)$, and differentiation of $\sum_v w_v q\alpha_v(q)$ gives (2).

Two consequences apply to any such triple systems.

* If a positive fraction of the numbers $p^2d_v$ stay a fixed positive distance from $1/2$, the labelled isolate laws have distance bounded away from zero. Use the indicators of one of the two separated groups, taking the larger group. The exceptional value $1/2$ is where the response vanishes. No converse is claimed for regular systems there.
* If $p^2\Delta\to0$, take all weights one. Then $b\to1$ and $\operatorname{Var}(|X|-F(X))=o(m)$. Indeed the absolute increment of the nonisolate count is bounded by $3T_z$, and $\mathbb E T_z^2=O(\Delta p^2)$ by retaining the first pair cost in the moment argument. Consequently for $\mu=\mathbb E F(X)$, $(F(X)-\mu)/\sqrt m$ tends in law to a standard normal, while $(F(S_m)-\mu)/\sqrt m\to0$ in probability by (1). Testing membership in a fixed small interval about zero and then shrinking it proves distance tending to one.

## Geometry and proof of the theorem

Write $U_n=\sum_{k\le n}\varphi(k)/k^2\sim(6/\pi^2)\log n$ by summing $\varphi(k)/k=\sum_{a\mid k}\mu(a)/a$ and using the absolutely convergent series for $1/\zeta(2)$. Here $\mu(a)$ is the Möbius function. For $k\ge2$ there are $4\varphi(k)$ unoriented primitive directions with maximum absolute coordinate $k$. Exactly half have positive slope. The four directions at $k=1$ cost $O(n^2)$ in degree estimates. If $M$ other sites are on a line through $v$, it contributes $\binom M2$ to $d_v$. Always $M\le n/k$, so $\Delta\le 2 n^2 U_n+O(n^2)$, and $L\le n$.

For every site, choose coordinate signs pointing into a quadrant of extent at least $(n-1)/2$ on each axis. Its $2\varphi(k)$ directions for $2\le k\le n/8$ each have $M\ge\lfloor(n-1)/(2k)\rfloor$. This gives $d_v\gg n^2\log n$ uniformly. Two regions give a stronger contrast. Use coordinates from $0$ through $n-1$.

* Within sup distance $\delta n$ of the center each direction has $M\ge(1-2\delta)n/k-O(1)$. Hence $d_v\ge2(1-2\delta)^2n^2 U_n-O(n^2)$, summing the rounding errors $O(n/k+1)$ per direction.
* Within sup distance $\delta n$ of $(0,0)$ the positive slopes contribute at most $n^2 U_n+O(n^2)$. Of the negative slopes, those with smaller absolute component below $\sqrt\delta\,k$ number at most $2\sqrt\delta\, k$ per $k$. On every remaining negative slope both rays hit a low coordinate boundary after at most $\sqrt\delta\,n/k$ steps each. Thus $d_v\le n^2 U_n+O(\sqrt\delta\,n^2\log n+n^2)$.

Fix $\delta>0$ small enough that the corner upper bound is below $1.3 n^2 U_n$ and the central lower bound above $1.7 n^2 U_n$ for all sufficiently large $n$. Each region contains a positive fraction of sites. For $t$ bounded above and bounded away from zero, $p^2n^2 U_n$ is also bounded above and bounded away from zero, and $pL=o(1)$. The two scaled degree intervals have a gap bounded below. Choose the corner if $1/2$ is at or above $1.5p^2n^2 U_n$, and the center otherwise. All selected responses have one sign and magnitude bounded below. Equations (1) and (2) prove the critical assertion. For $t\to0$ use the second consequence of (2).

For $t\to\infty$ it suffices to show $\max_v\alpha_v(p)\to0$. First take any fixed $c>0$ and $q=c/(n\sqrt{\log n})$. At this bias the proof of (2) applies, and the uniform degree lower bound gives $\max_v\alpha_v(q)\le\exp(-c_0c^2)+o_c(1)$ for an absolute $c_0>0$. Eventually $p\ge q$. Use monotonicity and then let $c\to\infty$. The mean isolate fraction $h/m$ therefore tends to zero. Theorem 1.2 of the linked paper with $r=2$ gives $D_n\to0$. Every sequence on which $t$ fails to diverge has a subsequence tending to a finite nonnegative value, proving necessity.

## Review boundaries

The nonvanishing assertion uses a bounded test of a regional count via weak limits, not a claim that distinct variances alone imply positive distance. The theorem concerns detection of the sampling rule. It does not settle the maximum size of a deterministic set in general position. The argument is a draft for independent checking, with no priority claim. Run [the Python script](../manuscripts/report-laws/check_grid_sampling.py) with Python 3.10 or later and assertions enabled. It enumerates all subsets of the grids of side three and four using a signed weight vector, and checks the identities at every integer mean from one through half the number of sites. The finite checks test the drift and response identities on small hosts, not the uniform estimates or the limiting law.
