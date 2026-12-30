# Filling capacity slack and the shape of weighted sets in random grids

[Twelve-page note](../manuscripts/capacity/capacity.pdf) · [Proof source](../manuscripts/capacity/capacity.tex) · [Python solver](../manuscripts/capacity/capacity.py) · [Finite checks](../manuscripts/capacity/check_capacity.py) · [Transcript](capacity-check.txt)

### How to apply the result

Suppose every submeasure must have energy at most its own mass. Check monotonicity, homogeneity of degree $r>1$, increasing increments (1.1) and continuity on monotone chains as stated on page 1. Theorem 1.1 gives a feasible enlargement of a feasible input with mass $m$ and energy $e>0$ to mass at least $m(m/e)^{1/(r-1)}$. It need not be a constant multiple of the input. Corollary 1.3 computes the supremum of feasible masses from the energy infimum over all probability measures.

For a finite uniform hypergraph the energy used by the solver is $\sum_E c_E\prod_{i\in E}x_i$. Vertices are indexed from zero. Run this example inside `manuscripts/capacity` with Python 3.

~~~python
from fractions import Fraction as F
from capacity import enlarge
edges = [((0, 1, 2), 3), ((2, 3, 4), F(1, 2))]
y, error, blocks = enlarge([1]*5, edges, rank=3)
assert y == [1, 1, 1, 2, 2]
assert [q for block, q in blocks] == [1, F(1, 4)]
~~~

The first edge has energy equal to its mass. Uniform enlargement therefore fails. The second block can double its masses even though it shares an edge with the first block. Use integers or rational inputs for precise prices. Each positive price $q$ specifies an exact multiplier $q^{-1/(r-1)}$. The routine returns a feasible rational vector, an upper bound on additive rounding loss, and the exact chain. The rounded mass plus the error bound meets the guaranteed mass. If all prices vanish then arbitrarily large multiples are feasible and the routine returns a doubling.

The solver uses rational minimum cuts. Run `python -B manuscripts/capacity/check_capacity.py` from the repository root. Small cases check the starting constraints, every chosen ratio and every output vertex subset by independent enumeration for ranks two through five. The larger example has 120 vertices and a known chain of 40 blocks.

### Scope of the proofs

* In Lemma 1.2 it is essential to divide the accumulated mass by the current multiplier before applying the preceding price bound. In Corollary 1.3 discarded mass at the highest price may be nonzero. It is at most the starting energy divided by that price.
* Theorem 2.1 needs an energy given by a power of a positive transform. Unique recovery of the optimiser requires injectivity. The two-site example tests sharpness in this general class.
* Theorem 3.1 uses [Theorems 10.1 and 11.1 of the companion grid draft](https://github.com/Dingmao-wx/random-no-three-in-line/blob/6128ab2a18b41ffdefbdc8986b9dc3283c544c78/manuscripts/grid/grid.pdf#page=45). It transfers Hausdorff convergence to a common limiting shape for all near-optima of a strictly positive continuous weight. Equation (3.1) retains the unknown Hausdorff error. The theorem gives neither an intersection estimate nor a new range of sampling probabilities.

For related finite density decompositions see [Chekuri, Quanrud and Torres](https://chekuri.cs.illinois.edu/papers/densest-subgraph-soda22.pdf). The nested optimisation and cut methods have precedents. The claims to review here are the feasible rescaling of the entire chain, the mass guarantee, the stability estimate and the application to weighted shapes. This comparison does not settle priority.

### Lean formalisation

[Module](../lean/Capacity.lean) · [Statements](capacity-statements.txt) · [Axiom report](capacity-axioms.txt)

The module uses nonnegative vectors, an additive mass functional M and a real-valued energy E. The assumptions in `Laws` include natural-degree homogeneity and increasing increments. In `Chain`, each step must supply the optimality inequality `Priced` for the proposed block, a positive multiplier $t$ with $t^r q=t$, and nondecreasing multipliers. The initial prefix D need not be used in the output.

* `split`, `extension` and `chain_invariant` prove feasibility for all fractional restrictions of every output prefix of such a chain. They do not require disjoint blocks.
* `cubic_tangent` and `cubic_chain_bound` prove the cubic Jensen estimate by induction. Given a chain with D zero, total price at most e and $u\ge0$ with $u^2 e=M(A)$, `cubic_extension` gives feasibility and output mass at least $u M(A)$. In this statement e is an input bound on cost. Supplying this bound from the price construction is part of the paper.
* `cubic_gap`, `nested_prices` and `holder_step` verify scalar inequalities from the proofs.

The module does not construct an optimal chain, verify the cut implementation, take measure limits or prove the grid convergence and Fourier arguments.

~~~sh
lake build Capacity
lake env lean --trust=0 CheckCapacity.lean
lake env lean --trust=0 PrintCapacity.lean
~~~

### Checking the square constants

[Proof and table](../manuscripts/capacity/capacity.pdf#page=9) · [Source](../manuscripts/capacity/certificates.tex) · [Driver](../manuscripts/capacity/check_projection.py) · [Expected output](capacity-projection-check.txt)

Run `python -B manuscripts/capacity/check_projection.py` at the repository root with Python 3.10 or later and assertions enabled. Allow several minutes. The check uses the standard library. No optimiser or floating-point tolerance is needed.

* [Step integration](../manuscripts/capacity/projection_step.py) reads the trial masses. It integrates each cubic spline between changes of knot order and encloses logarithms by a series with a remainder.
* [Dual verification](../manuscripts/capacity/projection_dual.py) uses the four polynomial tests. The flat test bounds the minimum from below. The outer and inner tests bound the radial moment and two weighted optima. The spread test controls the collision integral by its mean and variance under the uniform law. Section 6 describes the integer scales and rounding directions.
* Theorem 4.1 applies to positive transforms under the hypotheses of Section 2. The existence of arbitrarily precise certificates for polynomial weights also uses the deterministic allocation lemma of the grid draft. The program verifies the particular witnesses in Theorem 5.1. It does not implement the general search.
* Theorem 5.1 concerns a variational problem. For the sample interpretation see the [grid draft](../manuscripts/grid/grid.pdf#page=3), Theorems 1.2, 10.1 and 11.1. In particular the almost-sure bound in Corollary 5.2 uses the displacement inequality for independent retention with probability 1/n or sampling exactly n sites uniformly. The [deterministic marginal problem](https://rstation.ai/problems/no_three_in_line/papers/132) involves additional constraints. These constants do not solve the full-grid problem.

### Lean checks for the projection bounds

[Module](../lean/ProjectionBounds.lean) · [Eleven statements](capacity-projection-statements.txt) · [Axiom report](capacity-projection-axioms.txt)

* `signed_cubic` and `projection_bound` prove the tangent inequality for signed tests and its finite weighted sum. `submeasure_envelope` proves the equivalence between testing all fractional restrictions and testing a positive part. `cover` gives the finite weak duality inequality.
* `gram_one` obtains the variance bound from all linear combinations of two tests. `spline_cubic` checks the endpoint identity after termwise integration.
* `energy_bounds`, `mass_bounds`, `radius_bounds`, `collision` and `displacement` check the implications of the indicated real inequalities, using the rounded constants in the report and Mathlib bounds on pi. The last two use finite real quantities. Infinite values are handled separately in the manuscript.

The proofs take the witness enclosures as hypotheses. The Python verifier, measure arguments, strong duality, weighted profile calculations and random-grid limit theorems are outside this module. From the `lean` directory run

~~~sh
lake build ProjectionBounds
lake env lean --trust=0 CheckProjectionBounds.lean
lake env lean --trust=0 PrintProjectionBounds.lean
~~~
