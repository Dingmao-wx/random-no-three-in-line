# The last isolated point in a uniform random ordering

[Formal statements](last-isolate-statements.txt) · [Last-occurrence theorem](../lean/LastIsolate.lean) · [Boundary manuscript](../manuscripts/boundary/boundary.tex) · [Verification commands](../README.md#last-occurrence-in-a-random-ordering)

Expose the $n^2$ grid points in uniform random order. Let $S_j$ be the first $j$ points and let $I_j$ be the set of points in $S_j$ lying in no collinear triple of $S_j$. Put $J_n=\max\{j:I_j\ne\varnothing\}$, using zero for an empty maximum. Write $L=\log n$, $\ell=\log L$, $A=6/\pi^2$, $c_*=1/\sqrt A$ and $K=K(c_*)$ for the [boundary constant](grid-mean.md).

For every real $v$, the Lean theorem `last_isolate` gives

$$
\Pr\!\left(A(J_n/n)^2 L-L+\log L+\log\ell\le v\right)
\ \longrightarrow\ \exp(-K e^{-v}).
$$

The CDF counts rank permutations satisfying the displayed inequality and divides by the number of all rank permutations. The [calculation of the integer cutoff](../lean/LastIsolate.lean) accounts for the difference between a strict and a weak inequality.

There is also a simultaneous statement about the sets themselves. Take eventually nonnegative $d_n$ with $A d_n^2 L-L+\log L+\log\ell\to v$, and $j=\lfloor d_n n\rfloor$. The theorem `nested_after_window` gives

$$
\Pr\bigl(I_b\subseteq I_a \text{ for every }j\le a\le b\le n^2\bigr)\longrightarrow 1.
$$

A point that has already joined a triple stays covered. The possible obstruction to nesting is the arrival of a new isolated point.

## A finite bound for any hypergraph

Let $H$ be a hypergraph on $N$ vertices and let $I_i$ denote the set of sampled vertices covered by no edge contained in $S_i$. For $1\le i\le N$ put $r_i=\mathbb E|I_i|/i$. The [prefix calculation](../lean/UniformOrder.lean) gives a uniform $i$-subset. [Swapping two ranks within the prefix](../lean/BirthRate.lean) shows that the probability of an isolated arrival at step $i$ is $r_i$. The [deletion inequality](fixed-critical.md) implies that $r_i$ decreases weakly.

Let $J$ be the last nonempty time. If $I_j$ is empty and some later $I_b$ is nonempty, any vertex in $I_b$ must have arrived after $j$ and been isolated on arrival. The same witness works when $I_b$ fails to be contained in an intermediate $I_a$. Thus for $1\le j\le m\le k\le N$,

$$
0\le \Pr(I_j=\varnothing)-\Pr(J<j)
\le \sum_{i=j+1}^N r_i
\le (m-j)r_j + k r_m + N r_k.
$$

The probability of any failure of nesting after $j$ is bounded by the same sum. These [path bounds](../lean/LastVisit.lean) and the [nesting criterion](../lean/NestedIsolates.lean) require no independence between times.

For $0\le p\le1$ put $t=Np$, and write $B(p)$ for the Bernoulli mean of the isolate count. A useful [multiplicative comparison](../lean/LateBirth.lean) is

$$
4\le t,\quad 2t\le k\le N\quad\Longrightarrow\quad t r_k\le 2B(p).
$$

Indeed, for sample size $s\le k$, the uniform mean at $s$ is at least $s r_k$. When $s>k$, we have $s\le(s-t)^2/2$ because $s-t\ge t\ge4$ and $s\le2(s-t)$. Averaging over the binomial sample size therefore loses at most $r_k t/2$ by its variance bound. This estimate remains useful when the Bernoulli mean is extremely small.

## Three ranges of arrival times

The [critical fixed-size theorem](fixed-critical.md) gives $n r_j\to K e^{-v}/c_*$ and $\Pr(I_j=\varnothing)\to\exp(-K e^{-v})$. Choose a second fixed coordinate $w>v$ and set

$$
m=\left\lfloor n\sqrt{\frac{L-\log L-\log\ell+w}{AL}}\right\rfloor,
\qquad k=\lfloor 5c_* n\rfloor.
$$

1. The [window inversion](../lean/WindowTime.lean) gives $j\le m$ eventually and $j/n,m/n\to c_*$. Thus $(m-j)r_j\to0$.
2. The same fixed-size theorem at $w$ gives $k r_m\to5K e^{-w}$.
3. For the remaining arrivals, take $p=2c_*/n$. The [site estimate](../lean/RegionalVariance.lean) gives $B(p)\le Np\,C(2c_*)/n^4$, where $C$ is the explicit function `scaleBound`. The multiplicative comparison applies eventually and gives $N r_k\le 2C(2c_*)/n^2$.

Taking $w$ arbitrarily large makes the upper limit of the [expected number of future isolated arrivals](../lean/FutureIsolates.lean) zero. The last-occurrence CDF now follows from the fixed-size void probability. At an exact real cutoff the CDF uses $J_n<j+1$. To bound it from above, increasing the density parameter by $2n^{-1/8}$ moves the integer cutoff by at least one and changes the window coordinate by $o(1)$.

## Scope and checks

The two-window argument proves a vanishing error for the whole future. The explicit $O(n^{-2})$ bound applies only to arrivals beyond $k$. The sharper $O_v(1/\log n)$ estimate in the manuscript's proof for the initial range has not been formalized here. The [spatial argument](spatial.md) uses the same arrival estimates to control the full isolate set at a fixed sample size. The [conditional argument](scores.md) treats Bernoulli counts given the optimum. The deterministic no-three-in-line problem remains open in this work.

Lean 4.19.0 compiled these nine modules with cached dependencies. The [statement printer](../lean/PrintLastIsolate.lean) ran with `--trust=0`. The 50 theorem checks report only propext, Classical.choice and Quot.sound or subsets thereof. A fresh installation of the dependencies was not tested.

| Module | Theorem checks | Axiom output |
| --- | --- | --- |
| [UniformOrder](../lean/UniformOrder.lean) | [6](../lean/CheckUniformOrder.lean) | [Log](uniform-order-axioms.txt) |
| [BirthRate](../lean/BirthRate.lean) | [10](../lean/CheckBirthRate.lean) | [Log](birth-rate-axioms.txt) |
| [LastVisit](../lean/LastVisit.lean) | [7](../lean/CheckLastVisit.lean) | [Log](last-visit-axioms.txt) |
| [LateBirth](../lean/LateBirth.lean) | [1](../lean/CheckLateBirth.lean) | [Log](late-birth-axioms.txt) |
| [NestedIsolates](../lean/NestedIsolates.lean) | [3](../lean/CheckNestedIsolates.lean) | [Log](nested-isolates-axioms.txt) |
| [WindowTime](../lean/WindowTime.lean) | [8](../lean/CheckWindowTime.lean) | [Log](window-time-axioms.txt) |
| [LastTail](../lean/LastTail.lean) | [5](../lean/CheckLastTail.lean) | [Log](last-tail-axioms.txt) |
| [FutureIsolates](../lean/FutureIsolates.lean) | [3](../lean/CheckFutureIsolates.lean) | [Log](future-isolates-axioms.txt) |
| [LastIsolate](../lean/LastIsolate.lean) | [7](../lean/CheckLastIsolate.lean) | [Log](last-isolate-axioms.txt) |
