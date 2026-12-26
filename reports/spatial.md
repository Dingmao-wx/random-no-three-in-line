# Where the isolated sites lie

An isolated site belongs to the sample and lies in no collinear triple of sampled points. In the critical window we can approximate **the entire random set of isolated sites** in total variation by independent site indicators. This gives the joint laws of counts in disjoint moving regions, even when the regions do not have regular shapes.

This note accompanies the subsection “The limiting point process” of the [boundary draft](../manuscripts/boundary/boundary.tex). The [Lean statements](spatial-statements.txt) cover the discrete comparison, all finite collections of disjoint boxes, the tail estimate and the conditional law of the unique isolate. A [second proof in Lean](process.md) gives weak convergence by a direct recursion for bounded continuous functionals and covers every fixed conditional count.

## Two sampling schemes, one comparison law

Write $A=6/\pi^2$, $c_*=1/\sqrt A$, $L=\log n$ and $\ell=\log L$. Assume $d_n$ is eventually nonnegative and

$$
A d_n^2L-L+\log L+\log\ell\longrightarrow v\in\mathbb R.
$$

On the $n$ by $n$ grid let $X_n$ be the isolate set for independent sampling at $p=d_n/n$ and $Y_n$ the isolate set for a uniform sample of size $\lfloor d_n n\rfloor$. Put $q_x=\Pr(x\in X_n)$, including the probability of selection. Form $Z_n$ by including each site independently with probability $q_x$. The [critical mean](grid-mean.md) is $\lambda=K(c_*)e^{-v}>0$.

The three distances $d_{\rm TV}(X_n,Z_n)$, $d_{\rm TV}(Y_n,X_n)$ and $d_{\rm TV}(Y_n,Z_n)$ all tend to zero. Here distances refer to laws on the power set of the grid. In particular the error bound applies to any sequence of events determined by the isolate set. The comparison for $Y_n$ uses the **Bernoulli** probabilities $q_x$ as well.

## A comparison for finite random sets

For two random subsets $X,Y$ of a common finite set define $J(S)=\Pr(S\subseteq X)$, $K(S)=\Pr(S\subseteq Y)$ and

$$
L_k(J)=\sum_{|S|=k}J(S),\qquad D_k=\sum_{|S|=k}|J(S)-K(S)|.
$$

For any real function $g$ on subsets with $|g|\le1$ and any integer $m\ge0$, **pattern_bound** gives

$$
|\mathbb E g(X)-\mathbb E g(Y)|
\le 2^m(L_m(J)+L_m(K))+\sum_{k<m}2^kD_k.
$$

To see the truncation error, set $b(S)=\sum_{T\subseteq S}(-1)^{|S|+|T|}g(T)$ and approximate $g(U)$ by the sum of $b(S)$ over $S\subseteq U$ of size less than $m$. Adding a new element $x$ splits the sum into the old sum and the corresponding truncation at $m-1$ for $g(T\cup\{x\})-g(T)$. This difference has norm at most two. Induction using Pascal's identity bounds the error by $2^m\binom{|U|}{m}$. Take expectations and use $|b(S)|\le2^{|S|}$ to obtain the displayed bound.

If $L_k(J)\to\mu^k/k!$ and $D_k\to0$ for every fixed $k$, the right side tends to $2(2\mu)^m/m!$ for fixed $m$. Now send $m$ to infinity. Taking the sign of the difference of the atom masses as the test yields twice the total variation distance. The absolute value **inside** $D_k$ is essential for this proof. Agreement of count moments alone cannot distinguish singleton sets supported at different sites.

For $X_n,Z_n$ the second inclusion probability is $\prod_{x\in S}q_x$. On $0<c\le d_n\le C$ with $p\le1/2$, **grid_defect** gives, for fixed $k$ and $n>0$,

$$
(k+1)!\,D_{k+1}\le
O_{k,c,C}\left(\frac{(1+\log n)^2}{n^{Ac^2}}\right)(\mathbb E|X_n|)^k .
$$

The [moment estimates](poisson.md) give the required limits of $L_k(J)$. This argument also works for a convergent finite mean on such a compact parameter interval. The bound alone does not settle the criterion in the draft for diverging means.

## Transfer to an exact sample size

The next estimate applies to a finite hypergraph on $N$ vertices. Expose a uniform ordering and let $U_i$ be the isolated set after $i$ vertices. Write $\mu_i=\mathbb E|U_i|$. A previously exposed vertex can lose isolation only once. Consequently the number of changes at step $i+1$ is

$$
|U_i\triangle U_{i+1}|=|U_i|-|U_{i+1}|+2|U_{i+1}\setminus U_i|.
$$

The expected last term before multiplication by two is $\mu_{i+1}/(i+1)$, nonincreasing by [the arrival argument](last-isolate.md). The expected sum of changes from $a$ to $b$ is at most $B=\mu_a-\mu_b+2(b-a)\mu_a/a$. For $1\le a\le m\le b\le N$, $0\le p\le1$, $\delta>0$ and $a+\delta\le Np\le b-\delta$, **transfer_bound** gives

$$
|\mathbb E g(U_m)-\mathbb E g(U_{\rm Bern})|
\le 2B+2Np/\delta^2,\qquad |g|\le1.
$$

Indeed the Bernoulli sample is a mixture of uniform samples by size. Inside the bracket, each change costs at most two in the test. Outside it, use the binomial variance bound $Np$.

Take $N=n^2$, $a,b=\lfloor(d_n\mp 2n^{-1/8})n\rfloor$ respectively and $\delta=n^{7/8}$. Both endpoint means tend to $\lambda$ by the [fixed-size theorem](fixed-critical.md), and $(b-a)/a\to0$. Both error terms vanish. This controls the whole set even when its cardinality stays constant while its members change.

## From moving regions to boxes

For a fixed finite family of deterministic regions $R_{n,i}$, assume eventual pairwise disjointness and $\sum_{x\in R_{n,i}}q_x\to\mu_i$ for every $i$. For each count vector $k$, **joint_regions** gives in both models

$$
\Pr\big(\forall i,\ |U\cap R_{n,i}|=k_i\big)
\longrightarrow \prod_i e^{-\mu_i}\frac{\mu_i^{k_i}}{k_i!}.
$$

The independent field factors across disjoint regions. Apply the comparison first to the joint event and then to each marginal, for which the [regional Poisson law](poisson.md) is available.

Use four rotated local coordinate systems. Assign each site to one nearest side with a fixed choice in ties. In that frame a site $(a,b)$ with zero-based coordinates has $t=aL\ell/n$ and $y=b/n$. For the scaled strip $t<T$, the loss from assigning each site once is bounded by the sum of the four raw strip means minus the mean of their union. This tends to zero by the [boundary band estimates](boundary-band.md). Subtracting strip means gives the following intensity on a single side for $B=[t_0,t_1)\times[y_0,y_1)$ with $0\le t_0\le t_1$ and $0\le y_0\le y_1\le1$.

$$
\nu(B)=c_* e^{-v}\left(\int_{y_0}^{y_1} H_{c_*}(y)\,dy\right)
(e^{-t_0}-e^{-t_1}).
$$

The identity $Ac_*^2=1$ gives $\nu(E)=\lambda$ on the four copies together. **spatial_counts** gives the joint limit above with these box masses. For each $T\ge0$, **normal_tail** gives expected count at depth $t\ge T$ tending to $\lambda e^{-T}$ in both models.

For an arbitrary moving region with limiting mean $\mu$, apply the two-region formula to counts $(1,0)$ in the region and its complement. Divide by the probability of one isolate, which tends to $\lambda e^{-\lambda}>0$. The resulting conditional probability tends to $\mu/\lambda$ by **one_location**. In particular **single_normal** gives $\Pr(t\ge T\mid |U|=1)\to e^{-T}$.

## Alternative proof of weak convergence by rounding

This rounding argument is a paper proof. Let $E$ be the disjoint union of four copies of $[0,\infty)\times[0,1]$ and $\xi_n$ the counting measure of the marked isolates. Draw a Poisson variable of mean $\lambda$ and place that many independent points with distribution $\nu/\lambda$ to form $\xi$. Conditional multinomial probabilities, summed over the count outside the chosen boxes, give the independent Poisson box probabilities above.

Fix a bounded continuous functional $F$ on finite measures with the weak topology. Choose an integer $M$ and a depth $T$ large enough that the probability of more than $M$ points or any point at depth at least $T$ is arbitrarily small for $\xi$ and eventually for $\xi_n$. This follows from Markov's inequality, convergence of the two total means and **normal_tail**. The edge $y=1$ has zero limiting intensity and contains no finite-grid marks.

Partition each $[0,T)\times[0,1)$ into finitely many half-open boxes of small mesh. Move all points in each box to one representative, discard points outside and evaluate $F$ on the resulting measure, returning zero if the retained count exceeds $M$. Its expectation converges by a finite sum of the joint count probabilities. On the good event there is no discarded point. For each $0\le r\le M$ the map

$$
(x_1,\ldots,x_r)\longmapsto F\left(\sum_{j=1}^r\delta_{x_j}\right)
$$

is uniformly continuous on the $r$-fold product of the compact union of the four closed truncated rectangles. Hence a common mesh gives arbitrarily small error on that event. On the exceptional event the error is at most $2\|F\|_\infty$. Letting the two errors go to zero proves $\mathbb E F(\xi_n)\to\mathbb E F(\xi)$, as required for convergence in distribution.

The continuous limit is a weak limit. The discrete total variation comparisons above take place on a common finite grid at each $n$. The [conditional comparison](scores.md) verifies the Bernoulli count law given the optimum. The deterministic extremal problem remains open in this work.

## Reproduction

See the [build commands](../README.md#spatial-counts-and-pattern-comparison) and the [printed definitions and principal statements](spatial-statements.txt). The local run used Lean 4.19.0 with cached dependencies. The counts link to the individual axiom queries. The logs record their output.

| Lean module | Theorems checked | Axiom output |
|---|---:|---|
| [PatternSieve](../lean/PatternSieve.lean) | [5](../lean/CheckPatternSieve.lean) | [Log](pattern-sieve-axioms.txt) |
| [PatternComparison](../lean/PatternComparison.lean) | [6](../lean/CheckPatternComparison.lean) | [Log](pattern-comparison-axioms.txt) |
| [IndependentField](../lean/IndependentField.lean) | [4](../lean/CheckIndependentField.lean) | [Log](independent-field-axioms.txt) |
| [PatternLimit](../lean/PatternLimit.lean) | [6](../lean/CheckPatternLimit.lean) | [Log](pattern-limit-axioms.txt) |
| [FieldIndependence](../lean/FieldIndependence.lean) | [4](../lean/CheckFieldIndependence.lean) | [Log](field-independence-axioms.txt) |
| [PathVariation](../lean/PathVariation.lean) | [6](../lean/CheckPathVariation.lean) | [Log](path-variation-axioms.txt) |
| [PatternTransfer](../lean/PatternTransfer.lean) | [5](../lean/CheckPatternTransfer.lean) | [Log](pattern-transfer-axioms.txt) |
| [GridPattern](../lean/GridPattern.lean) | [9](../lean/CheckGridPattern.lean) | [Log](grid-pattern-axioms.txt) |
| [FixedPattern](../lean/FixedPattern.lean) | [6](../lean/CheckFixedPattern.lean) | [Log](fixed-pattern-axioms.txt) |
| [JointRegions](../lean/JointRegions.lean) | [4](../lean/CheckJointRegions.lean) | [Log](joint-regions-axioms.txt) |
| [SideAssignment](../lean/SideAssignment.lean) | [8](../lean/CheckSideAssignment.lean) | [Log](side-assignment-axioms.txt) |
| [SpatialIntensity](../lean/SpatialIntensity.lean) | [9](../lean/CheckSpatialIntensity.lean) | [Log](spatial-intensity-axioms.txt) |
| [SpatialCounts](../lean/SpatialCounts.lean) | [7](../lean/CheckSpatialCounts.lean) | [Log](spatial-counts-axioms.txt) |
| [SingleLocation](../lean/SingleLocation.lean) | [3](../lean/CheckSingleLocation.lean) | [Log](single-location-axioms.txt) |
