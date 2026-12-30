# What isolated vertices reveal about sample size

[Manuscript](../manuscripts/safe-moves/moves.pdf) · [Source](../manuscripts/safe-moves/moves.tex) · [Checks](../manuscripts/safe-moves/check_moves.py) · [Transcript](safe-moves-check.txt)

## What to check on a new host

Take $m=Np\to\infty$, $p\to0$. Reveal only the set of sampled vertices lying in no fully sampled edge. For each edge size $2\le s\le r$ with $r$ fixed, check that a given $i$-set extends to at most $O(p^{i-s})$ edges of size $s$ for every $1\le i<s$. Compute

$$
 \tau=\sum_{s=2}^r s|\mathcal H_s|p^{s-1}/N .
$$

If $\liminf\tau>0$, the report laws at fixed size and under independent sampling are mutually contiguous. For **every** report event, the fixed-size probability is at most a constant times the independent probability plus a stretched exponential error. In the reverse direction one can use a fixed positive power of the fixed-size probability with an analogous error. The constants can depend on the codegree bounds, rank and lower bound on $\tau$. Section 7 shows why a power and the forward additive error matter. If $\tau\to0$, a count test distinguishes with vanishing sum of errors. These alternatives characterize mutual contiguity under the stated bounds, including oscillating sequences via subsequences.

For the distinct question of a positive lower bound on testing distance, compute the derivative of a weighted mean in Proposition 5.1. A response bounded away from zero suffices. There is no claim that the converse holds. Lemma 2.1 and Proposition 2.2 also apply to other reports whenever their safe moves meet the stated conditions.

## Review priorities

1. In (2.3), the forward walk is uniform among moves preserving the report. The numerator for each likelihood factor is the reverse fraction at the **next** set. Stop at the first bad set, including that last step in the variation. A lower bound is needed only for the denominators. The split by direction is made once for the starting event before averaging over lengths. The reverse inequality in (1.2) needs the additional concentration estimate (2.4).
2. In Lemma 3.1, planting protected vertices inside a positive-density core does not alone guarantee a safe move. Avoid every completion involving an unforced site in the whole host. Check decreasing-event association under the independent law before comparing to a uniform sample.
3. In (3.1) a vertex already covered by a proposed completion can acquire protection via a different edge. The second sum covers such changes. In Lemma 3.3 count the designated root with its factor in (3.2). When joining terms, start at the shared vertex even when it is not that root. Center under independent sampling, then compare the increasing upper-tail event to the slice.
4. The normalization of the [modified log-Sobolev estimate](https://arxiv.org/pdf/2004.05833#page=4) gives a rate $1/N$ for each transposition. In Lemma 4.1 clipping is necessary for the rare exceptional set estimate. Compare the add-one coupling with [Penrose and Yukich](https://doi.org/10.1214/aoap/1015345393). The host here is finite and may have no geometry.
5. At large grid densities, use the unsafe counts and variance on a slice. Forcing a bounded number of sites must preserve the small probability of link avoidance. This explains the deletion of entire lines before the estimate (6.3).

## Scope and overlap

The [preliminary proof](grid-sampling.md) contains the lower bound and the coupling for triples, and uses [the joint comparison](report-laws.md) in the dense regime. This draft supplies the other half of the critical window, the general transfer criterion and an independent grid proof in the dense regime. Treat the note as superseded where the results overlap. Neither the limiting critical distance nor the deterministic no-three-in-line problem is solved.

The [boundary manuscript](boundary-pairs.md) compares the labelled law with **independent reports**. Here the two models instead have different sampling rules for the vertices and the same deterministic reporting function. At $m=n$, (6.3) is not intended to yield the precise error needed for the entropy analysis there. Keep its one-sided estimate and disclose shared unchanged-move ideas when submitting. No priority or peer-review claim is made.

## Reproduction

Run `python -B manuscripts/safe-moves/check_moves.py` with Python 3.10 or later and assertions enabled. The program tests every simple host on four vertices using any subset of the possible edges of sizes two through four, plus three specified nine-vertex hosts. It verifies the edge balance by exact report, both endpoint values of the linear inequalities for (3.1), and the weighted drift bound by maximizing over all weights. For both walk directions it enumerates paths of length at most three, stopping when one safe fraction vanishes. It compares exact forward and reverse probabilities and checks the cumulative variation bound at every prefix. It does not test the asymptotic estimates. Build moves.tex in its own directory with three passes of `pdflatex -no-shell-escape -halt-on-error moves.tex`.

## Lean scope

[Proofs](../lean/SafeMoves.lean) · [Statements and hypotheses](safe-moves-statements.txt) · [Axiom report](safe-moves-axioms.txt)

* `slice_step` proves local uniform incidence on adjacent levels. `reverse_chain` and `unrestricted_balance` express the corresponding path product identity. `next_fraction` and `prefix_bound` compare the mass of each retained prefix with its reverse. No lower bound on the final reverse fraction is required.
* `variation_budget`, `discard_cost`, `terminal_budget` and `path_comparison` prove the finite weighted comparison from the expected variation, unrestricted identity, starting direction and terminal mass bounds. The variation threshold is positive. One may increase the bound on the mean change if needed. `band_transfer` and `overlap` give the finite mixture inequality and the resulting gap from one.
* The module does not construct the stopped-walk space from a report or verify the reversal injection and the conditional estimates on that space. The hypergraph estimates, concentration, limit theory and grid geometry are mathematical arguments in the paper. The reverse power estimate is not formalized.

The 14 theorems were checked with Lean 4.19.0 using the prebuilt pinned Mathlib and `--trust=0`. With the dependencies installed, run in lean

~~~sh
lake build SafeMoves
lake env lean --trust=0 CheckSafeMoves.lean
lake env lean --trust=0 PrintSafeMoves.lean
~~~
