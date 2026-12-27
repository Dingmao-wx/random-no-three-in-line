# Random transversals and the Sibuya law at the first moment threshold

[Ten-page draft](../manuscripts/transversals/transversals.pdf) · [Proofs](../manuscripts/transversals/transversals.tex) · [Window calculator](../manuscripts/transversals/windows.py) · [Checks](../manuscripts/transversals/check_rows.py) · [Output](transversal-checks.txt)

### Questions answered

A candidate chooses one site in each of k rows of size q. Sample sites independently. At the density giving an expected count of one, what is the chance of a hit? What does a successful sample look like? If a uniform candidate was planted, how often can one identify it?

Theorem 1.1 gives an exponential hit cost and a conditional distribution on the positive integers. For example, the probability of exactly one solution given a hit tends to one half, while the conditional mean diverges. The results require p tending to zero, the expected row size qp tending to infinity, and for this limit, h = k(1−p)/(qp) tending to infinity. At bounded h there is a mixed Poisson limit instead. Theorems 1.2 and 1.3 treat the two windows and give an equivalent for rare hits. Theorem 1.4 estimates an entire class of expectations with vanishing relative error across all these regimes, including testing risk with any cost ratio.

### Which families qualify?

For an index-one orthogonal array every assignment on any d rows extends uniquely. More generally, use the projection variance test (3.2) for a family of distinct transversals, with discrepancy tending to zero. This condition is equivalent to a bound on the second factorial moment for all positive row-size vectors. Section 3 constructs families of arbitrary cardinality when q is a prime power and k ≤ q. A separate finite Poisson criterion (Theorem 2.1) uses just one sparse row and is independent of the design example.

The [packing manuscript](witness-moments.md) gives errors in logarithms bounded by a constant times rank at fixed order. Here, for arrays, the error is at most |a−1| log(1+exp(h)) for orders 0 ≤ a ≤ 2. It is sublinear even when exponentially many different intersections are possible. At mean one the order h is necessary for the original packing. Conditioning first on row sizes accounts for this discrepancy.

### Review points

1. In (2.2) count ordered pairs with the same last site separately. Collapsing repeated requests for a site before bounding their total can invalidate the comparison.
2. In (3.2) the diagonal pairs contribute exactly the family size. The factor in the upper bound is measured after fixing the row sizes.
3. In (1.5) zero rows have zero weight even at tilt zero. In particular K(0) need not be near zero. For the equivalent (1.8) use the exact binomial cumulants. The simplified equivalent (1.4) requires k/(qp)² tending to zero.
4. For the local integral the normal approximation error must be little-o of the reciprocal standard deviation. No arithmetic assumption on a logarithmic lattice is needed. In Theorem 1.4 the exceptional sets are controlled relative to the target, which can be exponentially small.

### Verification and prior work

From the repository root with Python 3.10 or later run

```sh
python -B manuscripts/transversals/check_rows.py
python -B manuscripts/transversals/windows.py
```

The first script checks both directions of the projection criterion against direct counting in every nonempty family on three binary rows. It includes rational tests of the one-row estimate and compares the tilt calculator to direct summation. The second reports numerical evaluations of asymptotic expressions. Its final columns are the **expected row sizes** at the two centres and at mean one. They are not observed frequencies or certified error intervals. The calculations do not require generating the full array.

[Potukuchi, FSTTCS 2019](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.25) proves a sharp multiplicative threshold for the full-length polynomial case. [Letac](https://arxiv.org/abs/1808.08704) treats the Sibuya distribution. Neither the existence of a multiplicative threshold for that example nor the distribution itself is claimed as new. Independent assessment of priority and of the proofs is still needed. This model is distinct from the full square-grid no-three-in-line problem.

### Lean 4.19.0 supplement

[Module](../lean/TransversalRows.lean) · [18 statements](transversals-statements.txt) · [Axiom dependencies](transversals-axioms.txt)

* `fixed_rows_iff` proves the two directions of the projection test with integer sizes between one and q, in the normalized ordered-pair formulation. The sum on the right counts pairs of distinct indices, including all their agreement factors. To get the probabilistic statement, multiply by the square of the retention probability of one edge. The evaluation of the two inclusion probabilities for a uniform subset and factorization across independent rows are mathematical inputs, not probability-library results here.
* `projection_criterion` covers arbitrary nonnegative affine factors. It combines counting within every projection fibre, diagonal removal and expansion over all subsets. Thus testing singleton and full rows already controls all intermediate row sizes. The finite results allow repeated labels for the same transversal.
* `factorial_split` starts from marginal and joint inclusion moments of the row. `average_split` then averages the identity over outside outcomes. `variance_collisions` and `error_eleven` give (2.2) and the final algebraic inequality used for (2.1). The coupling, Taylor estimate, tilted normal approximation and limit laws remain paper proofs.

From `lean/` with the pinned dependencies available, run

```sh
lake build TransversalRows
lake env lean --trust=0 CheckTransversalRows.lean
lake env lean --trust=0 PrintTransversalRows.lean
```

For this release the compiler used cached dependencies and two separate output directories with `--trust=0` on the module and both inspection files. The printed statements and dependency lists agreed byte for byte.
