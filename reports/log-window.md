# Logarithmic thresholds and square-grid specialization

The [Lean proof](../lean/LogWindow.lean) verifies the scale substitution in the [exponential-tail theorem](exponential-tail.md) for fixed-size counts and the conditional core at the integer mean. The [grid file](../lean/GridConditioning.lean) connects this statement to the determinant definition of no three in line.

## Two sufficient sets of growth assumptions

Let $N\to\infty$, $L=\log N$, $a=\lceil L^2\rceil$, $b=\lceil(\mu+1)L^3\rceil$. In both results the rank is bounded, $m=Np$ is a positive integer, $\mu\ge u>0$, $\delta\ge0$, and the ordinary Bernoulli deviation satisfies
$\Pr(E(S)>\delta h)\le\exp(-h)$ for every integer $a\le h\le b$. The deviation uses the manuscript's edge-indexed residuals.

| Lean result | Sampling rate | Width | Deviation scale |
|---|---|---|---|
| manuscript_limit | $p\to0$ | $b^2/m\to0$ | $\delta L^4\to0$ |
| log_window_limit | $0<p\le1/2$ eventually | $\mu^2/m\to0$ | $\delta L^3\to0$ |

Both give **CountCoreLimit**. Uniformly for all $0\le i\le K\le B\mu$ for fixed $B$, the level probabilities are eventually positive, their ratios to $\exp(-\mu)\mu^i/i!$ tend to one, and the conditional core laws approach the uniform isolate-free laws of size $m-i$ in L1.

The second row relaxes scalar conditions for these conclusions only. The same ordinary tail interval is required. No claim about relaxing the hypotheses of the sampling couplings follows.

## Proof details

* The indexed peak uses one summand for every original edge with an eligible residual. For the distinct-residual peak each residual is counted once. Summing over its nonempty preimage proves domination, which also orders the two deviation tails. An unavailable site has only the baseline term, so taking the maximum over the full nonempty board includes the empty-availability convention.
* For $L\ge1$, $\mu\le b$, $a\le2L^3$ and $b\le(1+2/u)\mu L^3$. These inequalities preserve the integer ceilings. For $L\ge4$, $\sqrt m\exp(-a/2)\le\exp(-L)$.
* For every fixed $C\ge1$, once $L\ge4C$ and $L\ge\log(1+2/u)$, the estimate $\log(1+2m/\mu)\le2L$ gives $\mu+C\mu\log(1+2m/\mu)+a/2\le b$. This checks the far-density condition.

## What is proved for the grid

The board is indexed by $n$ with side $s=n+1$ to ensure it is nonempty. A forbidden edge is a three-element set failing [RandomGrid.Legal](../lean/RandomGrid/Basic.lean). **Square.legal_iff** proves equality of the two notions of legality on every subset. **Square.grid_maximum** proves the unconditional identity

$$
M(S)=M(C(S))+I(S).
$$

Here $M$ is the largest size of a no-three-in-line subset of the given sample, and an isolate lies on no collinear triple within that sample.

**Square.grid_limit** takes $m=s$ and $p=1/s$. It proves the host cardinality, rank and centering conditions and passes the remaining estimates to the second row above. The parameter bounds $\mu\ge u$, $\mu^2/s\to0$, $\delta\log^3(s^2)\to0$ and the ordinary tail inequality still need to be established for the selected grid parameters. This specialization does not prove grid concentration, either sampling rule, or the deterministic extremal conjecture.
