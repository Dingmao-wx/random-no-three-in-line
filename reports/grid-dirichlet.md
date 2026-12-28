# A one-observation test for sharp recovery

[Section 20, pp. 91–95](../manuscripts/grid/grid.pdf#page=91) · [Source](../manuscripts/grid/dirichlet.tex) · [Finite solver](../manuscripts/grid/check_dirichlet.py) · [Checks](grid-dirichlet-checks.txt) · [Two observations](grid-plantcentre.md)

[Section 21](grid-obstacle.md) sharpens the comparison and gives an exact expression under a further concentration hypothesis.

## What can be checked without the hidden set?

At independent half height, let r(X) be the chance of high posterior overlap for the hidden edge X. Section 18 reduces sharpness to the variance of r(X) going to zero. Theorem 20.1 compares that variance with a quantity computed from the law of one observation. The criterion still requires expectations under this law. A single sample cannot estimate those expectations on its own.

On states S containing a possible edge, let Z(S) be the prior mass of the edges contained in S. The deletion probability qᵢ is Z(S−i)/Z(S), and Q is the sum of (1−qᵢ)² over the observed sites divided by the edge size k. Let ν denote the observation law at independent noise rate p. For a test g taking values in [0,1], the objective is

    Eν[(1 − K(1−Q))g²] − p Eν[sum over missing i of (g(S+i)−g(S))²].

Maximise it at fixed K. Take the upper limit with growing size and only then send K to infinity. Vanishing of this limit is equivalent to attainment of the Gaussian width bound for every pair of interior levels in both grid experiments. The criterion has not yet been verified for the grid. The asymptotic theorem assumes the local normalisation, binary overlap and deletion estimates of Section 18. The finite optimisation requires none of those limiting hypotheses.

## Reusable finite certificates

Proposition 20.3 works for any finite reversible generator and real potential. Every unit-box function gives a lower bound and every strictly positive function gives an upper bound. Start at one, add the local residual divided by A and cap at one. Use A larger than both zero and the exit rate minus the potential. The best gap after T steps is at most the mean of A divided by T. This controls the number of updates. Listing the underlying states may still take exponential space.

Run `python -B manuscripts/grid/check_dirichlet.py` with Python 3.10 or later. To use the solver on other hypergraphs, import the module from its directory.

```python
from fractions import Fraction as F
from check_dirichlet import observation_chain, certificates

# Two singleton edges on two vertices. Each bit mask is one edge.
law, rate, Q = observation_chain(2, {1: 1, 2: 1}, F(1, 2))
b = {s: 1 - 8*(1-q) for s, q in Q.items()}
for lower, upper, test, certificate in certificates(law, rate, b, 50):
    if upper - lower < F(1, 10**15):
        break
print(lower <= F(2, 7) <= upper)
```

Use rational inputs for exact arithmetic. The solver uses A = exit rate + |b| + 1. The two singleton edges have symmetric optimal values 1 at each singleton and 1/7 at the pair, giving 2/7. The matching dual certificate is the same vector. The checks cover 126 additional weighted chains, all 76 legal triples of the three-by-three grid at two settings, and a separate numerical test of the unclipped Gaussian inequality. The grid parameters are finite examples, without a half-height assumption.

## Proof audit

1. Detailed balance makes the upward contribution equal the downward one. Count each undirected edge once. The positive function inequality is a ground state transform, a classical method discussed by [Keller, Pinchover and Pogorzelski](https://arxiv.org/abs/1612.04051). The reverse bound here follows from the clipped iteration.
2. The upper bound on the defect allows a different positive function on each noise cube conditional on the plant. After averaging, the energy of the original test agrees with the observation energy. The shift by twice the positive part of the plant threshold avoids a logarithmic divergence at the moving endpoint.
3. The lower bound uses a test of S alone. Predict the gain in log Z after adding more sites. New additions are independent of the hidden edge given S. If i was deleted, it can return with probability ρ. The factor 1−ρ in (20.12) accounts for this.
4. Differentiating the Gaussian second moment minus twice the distribution function gives 2aΦ(a). This gives a strict excess for a dispersed threshold, even with mass escaping to infinity. The clipping error is controlled before sending R to infinity. No priority claim is made and the probabilistic arguments await independent review.

## Lean verification

[DirichletBox](../lean/DirichletBox.lean) · [19 theorem statements](dirichlet-box-statements.txt) · [Axiom dependencies](dirichlet-box-axioms.txt)

* `reversible_duality` identifies the greatest primal value with the infimum over strictly positive functions. The state space is finite, the weights μ are strictly positive, the rates r are nonnegative and μᵢrᵢⱼ = μⱼrⱼᵢ. The potential is arbitrary. Neither irreducibility nor normalisation of μ is required. The proof does not assume that the dual infimum is attained.
* `test_eq` counts each undirected edge with half the double sum. The weighted matrix has entries cᵢⱼ = μᵢrᵢⱼ and an additional diagonal μᵢ(bᵢ − ∑ⱼrᵢⱼ). `chainIter_eq` also weights the denominator by μᵢ so that the update agrees with the original chain.
* `reversible_gap` gives one index j < T at which the same iterate certifies both bounds within (∑ᵢμᵢAᵢ)/T. This implies the bound using separate best values. It assumes T > 0 and Aᵢ > max(0, ∑ⱼrᵢⱼ − bᵢ).

The module covers the general finite identity in Theorem 20.1 and the general iteration bound in Proposition 20.3. Verifying detailed balance for the specific observation law, evaluating its mean exit rate, analysing the Gaussian limits and proving the grid criterion remain outside this module. The Python implementation is checked separately.

To reproduce from the repository root with the pinned dependencies, run

```sh
cd lean
lake build DirichletBox
lake env lean --trust=0 -o .lake/build/lib/lean/DirichletBox.olean DirichletBox.lean
lake env lean --trust=0 CheckDirichletBox.lean
lake env lean --trust=0 PrintDirichletBox.lean
```

The local runs used Lean 4.19.0 with the pinned Mathlib cache and two separate output directories. The statement and axiom reports agreed byte for byte.
