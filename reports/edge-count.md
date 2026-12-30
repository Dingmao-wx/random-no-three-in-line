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

## Reconstructing the locations

[Theorem 6.1](../manuscripts/edge-law/edge-count.pdf#page=20) · [Proof](../manuscripts/edge-law/reconstruction.tex) · [Finite comparison](../manuscripts/edge-law/check_reconstruction.py) · [Output](edge-reconstruction-check.txt)

The statistic is the number of isolates. The sampling rule is unknown and the window coordinate is known. A single randomisation from this statistic must approximate the two full configuration laws in total variation. The maximum of the two errors is minimised. Preserving the observed count is an additional constraint. The binary testing reduction is classical, as discussed in [Jenčová](https://arxiv.org/abs/1110.4792). The issue here is the precise cost for the two grid laws.

* At fixed window coordinate, multiply each cost by $2n/\log n$. The limits are the maximum and the sum, respectively, of the count weights in Section 6.4. The equal-prior gain from locations can be much smaller than either cost.
* First check the scale $4n$ in Lemma 6.2. In passing to (6.10), a large prior shift could magnify a small error. Clipping the reference score at $L^3$ makes the comparison uniform. In (6.11) the projection of the centered signed measure vanishes.
* Check the difference of the two class offsets. At a moving window only $j+k=2x$ can give two positive counts on the same scale. In Corollary 6.3, $n$ tends to infinity before the limiting integer mean $h$ tends to infinity.

Run `python -B manuscripts/edge-law/check_reconstruction.py` with SciPy. The script compares rational formulas to 240 floating-point linear programs for 120 finite experiments, including zero masses and empty classes. Each program optimises the full simulation kernel directly. The tolerance is $2\cdot 10^{-8}$. No grid limit follows from these checks.

### Uniform comparison over all priors

[Lean module](../lean/Reconstruction.lean) · [Statements](edge-reconstruction-statements.txt) · [Axiom dependencies](edge-reconstruction-axioms.txt)

For each finite class define $F(d)=\sum_i |d_i|-|\sum_i d_i|$. For nonnegative base measures $h,k$, signed weights $d,e$, any real shift $t$ and every $R\ge0$, `uniform_comparison` proves

$$
|F(d+th)-F(e+tk)|\le 2\|d-e\|_1+2R\|h-k\|_1+2\sum_i(|e_i|-Rk_i)_+.
$$

This gives the comparison in (6.10) directly on finite supports. The estimate for large shifts follows from the sign of the shift and requires a tail estimate on just the reference law. For the Poisson reference one can restrict the calculation to finite count cutoffs, then pass to the limit for each shift by absolute summability. The bound is independent of the shift. Take $R=L^3$.

Other results check the prior scaling, mixture upper bound at each output, a lower certificate for any class-preserving kernel, the weighted conditional triangle inequality, the budget for a sum of hinges and the exact offset between two counts. The module does not prove the minimax theorem, the representation of every reward envelope, the grid score estimate, the Poisson limit or the asymptotic constants.

~~~sh
lake build Reconstruction
lake env lean --trust=0 CheckReconstruction.lean
lake env lean --trust=0 PrintReconstruction.lean
~~~

### When the number of isolates grows

[Theorem 6.4, pp. 23–25](../manuscripts/edge-law/edge-count.pdf#page=23) · [Source](../manuscripts/edge-law/count-lattice.tex) · [Checks](../manuscripts/edge-law/check_count_lattice.py) · [Transcript](edge-count-lattice-check.txt)

Write $h$ for the **actual** expected number in independent sampling. Take $c\to c_*$ and $h\to\infty$ together. The theorem uses $h=n^{o(1)}$. No fixed power of n is included. With $L=\log n$, the relevant width in units of one count is $\sqrt h/L$.

* When the width tends to zero, the nearest integer to each root matters. In particular the two means $k^2$ and $k^2+k$ with $1\ll k\ll L$ have different equal-prior gains on the scale $L\sqrt h/n$.
* For a positive finite limiting width, the periodic sum in (6.12)–(6.13) accounts for overlapping count classes. One root can be placed exactly on an integer by optimising the prior. At equal priors both roots are prescribed.
* When the width tends to infinity the gain in success probability at equal priors, $G_n/2$, is asymptotic to the unrestricted Le Cam deficiency. The simulator required to keep the count still pays an extra factor asymptotic to $2L/(\pi c_*\sigma\varphi_0(1))$.

The proof uses the conditional coupling to avoid summing a factorial inversion with an exponentially growing bound. Check first that a single occupied site can be removed even when the original line has only one occupant. Then use the signed change of each marginal to turn a loss estimate into a mismatch estimate. In the final summation verify the bound where the two roots approach one another.

Run `python -B manuscripts/edge-law/check_count_lattice.py` with Python 3.10 or later. It checks 36 conditional line laws exactly, compares 707 periodised normal gains against a Fourier sum and tests six finite Poisson score calculations with a fair sign as the first mark and zero centred second mark. Each pair of numbers compares the finite score and the asymptotic formula in the normalisations of (6.12)–(6.14). The last two checks use floating point and truncated tails. The synthetic model has $\sigma=1$. It is a check on the calculation, with no numerical inference about the grid.

### Lean checks for simultaneous growth

[CountLattice](../lean/CountLattice.lean) · [Statements](edge-count-lattice-statements.txt) · [Axiom dependencies](edge-count-lattice-axioms.txt)

* `keep_valid` and `keep_law` verify the line retention probability and the singleton deletion bound. `mismatch`, `coupled_test` and `replacements` check the conversion to a disagreement bound, the weighted coupling estimate and the telescope.
* `complete_square`, `distance_product`, `two_roots`, `periodic_pair` and `root_tail` verify the count algebra, the two translated arguments at a breakpoint and the tail inequality near the vertex.
* `harmonic_max` and `harmonic_strict` compare convergent cosine series to the sum of their nonnegative coefficients. The second proof requires a positive coefficient with cosine strictly below one.

The geometric probability bounds, the derivation of the Fourier coefficients, the central limit step and passage to a growing count sum remain paper arguments. The module does not formalise Theorem 6.4 in full.

~~~sh
lake build CountLattice
lake env lean --trust=0 CheckCountLattice.lean
lake env lean --trust=0 PrintCountLattice.lean
~~~
