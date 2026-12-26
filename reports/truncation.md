# Deriving the count truncation bounds

Use the parameters of the [finite conditioning criterion](good-core.md). Keep its ordinary deviation bounds, window constraints and shift condition. Replace the three observed and Poisson partial-sum hypotheses by the single numerical condition

$$
(4+e)\mu\le(T+1)e.
$$

Then **WindowInputs.conclusions** gives the same finite bounds for the void probability, count probabilities and conditional core laws. This is a sufficient cutoff. It can require a large multiple of the mean when the desired error is small.

## A marked deletion identity

Let $q(a)$ be the Bernoulli sample mass, $I(a)$ the number of isolated vertices, $U(d)$ the number of individually available sites, $w=p/(1-p)$ and $B(d)=wU(d)$. For $j\ge1$,

$$
\sum_{|a|=j} I(a)q(a)=\sum_{|d|=j-1}B(d)q(d).
$$

Removing a marked isolate gives a smaller sample and an available vertex. Inserting that vertex gives the inverse and multiplies the weight by $w$. The smaller sample can have other isolates. Restricting it to a void family would count only samples with one isolate.

## Reusing the first-level cost

Write $m_j$ for the binomial probability of size $j$, $n$ for the host size and $Q(b)$ for the ordinary deviation tail at the far cutoff. On $E(d)\le b\le\mu$, one has $B(d)\le2\mu$. Elsewhere $B(d)\le nw$. Thus

$$
(T+1)m_j\Pr_j(I>T)\le 2\mu m_{j-1}+nw Q(b).
$$

The [central window](binomial-window.md) includes both sizes because $1\le T\le j$. Hence $m_{j-1}\le2m_j$ and $m_j\ge1/(16\sqrt m)$. The level-one exceptional cost already implies

$$
16\sqrt m\,(nw+\mu)Q(b)\le e\pi_1\le e\mu.
$$

Consequently $\Pr_j(I>T)\le(4+e)\mu/(T+1)\le e$. The Poisson estimates follow from the exact infinite sum and first moment proved in the same Lean file. No further distributional estimate is used.

## Quantifiers for a common final size

The theorem **uniform_fixed_size** allows the host and hypergraph to vary with the index. Given final size $J$ and maximum count $K$, it requires that for every tolerance $\delta>0$, eventually for **all** $i\le K$ we have $i\le J$ and finite inputs centered at $j=J-i$ with $i\le T$, $e\le\delta$ and the numerical cutoff above. The radius, count cutoff and scale multiplier may depend on the tolerance, index and count. Then the level probabilities are eventually positive and the relative Poisson errors and conditional core L1 errors tend uniformly to zero.

For fixed accuracy one may first choose a sufficiently large multiple of the mean for $T$, subject to the remaining numerical conditions. As accuracy increases, the required multiplier can grow. A single fixed multiplier does not make this Markov bound vanish. Establishing the remaining inputs from the manuscript's asymptotic hypotheses and checking random-grid concentration are separate tasks.

The direct **OrdinaryWindow** interface still accepts alternative truncation proofs. Its common fields now reside in the parent structure **WindowInputs**. Named field access is preserved. Positional constructor calls need to pass the parent structure first.
