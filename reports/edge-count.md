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
