## Independent checks for the probability version

[Theorem 1.1 and Section 6](../manuscripts/edge-law/edge-count.pdf) · [Lean proofs](../lean/EdgeCount.lean) · [Statements](edge-count-statements.txt) · [Axiom report](edge-count-axioms.txt) · [Finite checks](edge-count-check.txt)

The module uses finite weight functions on a finset. For nonnegative weights summing to one with mean-zero marks, `finite_projection` identifies the variation lost within a class. `outside_support` gives exact vanishing once the absolute offset dominates every mark. `integrated_gain` integrates over a real interval from −R to R. For any shift b with |b| ≤ R and |b + Xᵢ| ≤ R on the support, the integral of the shifted gain equals the second moment. In this theorem the weights may even have either sign. The proof evaluates the translated absolute values using real interval integrals.

The algebraic lemmas cover the score decomposition, expansion about a root, root slope and simplification of the atom coefficient. They assume the analytic inputs. They do not establish the grid estimates, uniform derivative approximation, passage to unbounded marks, rapid-phase averaging or vague convergence. The article gives the corresponding proof arguments.

From the repository root run `python -B manuscripts/edge-law/check_count.py`. For the formal checks run the following inside `lean/` with the pinned dependencies.

~~~sh
lake build EdgeCount
lake env lean --trust=0 CheckEdgeCount.lean
lake env lean --trust=0 PrintEdgeCount.lean
~~~

### The pair correction and visibility

[Section 4](../manuscripts/edge-law/arithmetic.tex) · [Section 8](../manuscripts/edge-law/locations.tex) · [Lean proofs](../lean/EdgeVisibility.lean) · [Statements](edge-arithmetic-statements.txt) · [Axiom report](edge-arithmetic-axioms.txt) · [Finite checks](edge-arithmetic-check.txt)

The second module has 11 theorems. The double centring operation on a finite space kills any sum of separate one-site functions and a constant. Each centred row has weighted sum zero. Other lemmas give the product expansion, the numerator identity in the merge, the count recentering identity, the gcd/lcm factor in a residue collision and the coefficient for parity.

The last theorem, `visibility`, takes as inputs a signed mass function on the natural numbers with zero sum and zero value at zero, its divisor-ratio representation on positive integers, nonnegative weights, the stated bounds on the weight at one and the prime weights. It proves that the infinite sum of absolute values equals twice the deficit at one. Its proof obtains the positive sign at each larger integer using just one prime divisor. This does not formalise the construction of the limiting probability law, convergence of the grid potentials, uniform factorial estimates, tightness, the prime product bound or convergence of the signed error. These inputs still need independent mathematical review.

Run `python -B manuscripts/edge-law/check_arithmetic.py` from the repository root. In `lean/` run the following commands.

~~~sh
lake build EdgeVisibility
lake env lean --trust=0 CheckEdgeVisibility.lean
lake env lean --trust=0 PrintEdgeVisibility.lean
~~~

### Shifted gcd weights and loss for an entire list

[Sections 7 and 8](../manuscripts/edge-law/edge-count.pdf) · [Lean proofs](../lean/EdgeShift.lean) · [Statements](edge-shifts-statements.txt) · [Axiom report](edge-shifts-axioms.txt) · [Finite checks](edge-shifts-check.txt)

Thirteen theorems isolate steps in Sections 7 and 8.

* `defect_bound`, `forced_congruence` and `normal_vector` give the integer obstruction in the joint volume bound and the horizontal components of the cross product. The coordinate hypothesis uses the sum of absolute coordinates for the first witness and separate component bounds for the second. Passing from Euclidean norms costs at most a constant.
* `overlap_bound` and `recover_mass` turn a common lower approximation with integrated error into convergence in mean absolute error. The measures may vary with the index. The common limiting mass and the existence of approximations of arbitrarily high mass are assumptions.
* `cell_loss` proves the strict inequality for an integrable real function with negative integral and a positive region of positive measure. `array_loss` sums over cells, absorbing the probability of each label into its measure. It derives the existence of a negative cell from cancellation and a positive cell. The sign reversal in every negative cell and summability of both absolute masses are hypotheses.
* `transverse_product` bounds the squared Fourier product in (7.6) once a common exceptional direction is excluded. `shift_primes` gives the exact count of distinct prime factors of the determinant of a shift, with shared primes counted just once.
* `rare_cardinality` gives the union estimate for a family of nonnegative witness weights. `prime_tail` gives the finite second moment inequality for the lower tail used twice in Section 7.3.
* `rare_test` tests the error against a subset of shifts and pays for the reference mass and the cutoff approximation. `rare_transfer` derives the eventual lower bound for the error from a lower bound for omitted mass, vanishing reference mass on that subset and a smaller approximation error.

The bounds for divisor sums, the first and second moments of the prime counts and the actual mass on the rare shifts are analytic inputs. These statements leave the Fourier estimates, construction of the cutoffs, law of the residue array, chord singularity and the probabilistic asymptotics to the manuscript. The three modules do not certify any complete grid limit.

Run `python -B manuscripts/edge-law/check_shifts.py` from the repository root. From `lean/` run

~~~sh
lake build EdgeShift
lake env lean --trust=0 CheckEdgeShift.lean
lake env lean --trust=0 PrintEdgeShift.lean
~~~
