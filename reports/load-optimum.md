# Conditional isolation with mixed edge sizes

[Supplement](../manuscripts/mixed-edges/mixed-edges.pdf) · [LaTeX](../manuscripts/mixed-edges/mixed-edges.tex) · [Printed statements](load-optimum-statements.txt) · [Reproduction](../README.md#mixed-edges-and-residues)

## What the criterion needs

Fix a finite hypergraph $H$ with legal singletons. Write $M$ for its independence number on the sample and $I$ for the number of isolated sampled vertices. The counts in a disjoint list of regions refer to isolation in the whole sample. The comparison keeps the actual distribution of $M$ at fixed size $m=\lfloor Np\rfloor$ and replaces the counts by independent Poisson variables with means from independent retention at $p$. The error is averaged over the attained values of $M$.

For an $(m-1)$-set $Y$, count each vacant $x$ that would complete exactly one edge through $x$. Charge one unit to **each old vertex** in this edge. Let $J_y$ denote the resulting load of vertex $y$. The sum of loads over any optimizer bounds the number of these arrivals failing to increase the rank. The sum over isolates counts the old isolates lost on these arrivals. This uses the full completed edge, so a pair representation of a link is unnecessary. See [ConflictLoad](../lean/ConflictLoad.lean).

Two inputs involve a uniform $(m-1)$-set. One is an upper bound $W$ on $\mathbb E\sum_{y\in Y}J_y^2$. The other is the expectation of $D_0$, the total number of lost isolates over **all** possible insertions, including arrivals completing several edges. The remaining moment hypotheses concern independent sampling. Proposition 2.1 lists the inequalities.

## Using the Lean results

1. Supply **RankOf** and legality of singletons. In [LoadOptimum](../lean/LoadOptimum.lean) supply **LoadTest** with Lean index $m-1$ and score **singleScore**. **single_conditional** bounds the mean conditional event distance by $S$ times **unitLoss**, for at most $S$ disjoint regions. **load_conditional** accepts a general score extending the free score, with its own weighted loads.
2. The shared [comparison](../lean/ResetProduct.lean) now takes the insertion inequalities directly. The [triple-system criterion](triple-optimum.md) retains its original interface. Both proofs use the same ordering, replacement and restoration of coordinates with zero mean.
3. **rank_translation** in [RankTranslation](../lean/RankTranslation.lean) applies to nonnegative integral shifts $j$. The displacement term $4\delta^2$ is paid only once because the difference of a sum of translates telescopes. Negative shifts in the paper follow by translation of both laws on the integers.
4. **single_residue** in [RankResidues](../lean/RankResidues.lean) compares regional counts and $M\bmod q$ jointly with a product of the Poisson law and the uniform law on residues. For tests bounded by one, the error is at most $S$ times **unitLoss** plus $q$ times **endpointPrice** plus $4\delta^2$. This is an unconditional joint comparison. Conditioning on the exact rank fixes its residue.

## What remains on paper

Theorem 1.1 uses dense top degrees, bounded completions within every layer, the logarithmic range and a sublinear expected rank. Sections 4 and 5 estimate the variance, damage and square load. Section 6 checks the hypotheses of [Schacht, Theorem 3.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v184-n2-p01-p.pdf#page=10) when the top layer has dense supersaturation. Corollary 7.1 treats collisions of sums of multisets after cancellation. This includes three-term progressions for Sidon sets. The conditional law is stated separately for $M$ and $M-I$. Revealing both would give the total $I$ exactly.

The [growing-list proof](critical-lists.md) now formalizes the limit from moment assumptions. The [residual label and more general corrections](grid-residual.md) have since been checked in Lean. The host estimates and the arithmetic application remain on paper. The application and the general theorem are drafts for independent review. No priority claim is made.

## Checks

The [exact test](../manuscripts/mixed-edges/check_mixed.py) enumerates all samples for $B_2$ on ten integers and $B_3$ on nine, together with all 2,048 subfamilies of edges of sizes three through five containing vertex 1 on five vertices. It compares legality with multiset sums, checks the anchored counting formula before removing coincidences, and tests loads, restoration, deletion counts and the square expansion. The [output](mixed-edges-check.txt) records finite examples only.

Lean 4.19.0 checked the seven modules below in a separate build directory with cached dependencies. The 37 theorem declarations include 19 in the five load and residue modules and 18 in the two shared modules. Three of the shared declarations were added for [growing lists](critical-lists.md). The previous **TripleOptimum** entry point was rechecked. Axiom reports contain only standard Lean axioms. The statement log was produced with trust level zero.

| Module | Theorems and checks | Axiom output |
|---|---:|---|
| [ConflictLoad](../lean/ConflictLoad.lean) | [5](../lean/CheckConflictLoad.lean) | [Log](conflict-load-axioms.txt) |
| [ConflictMoves](../lean/ConflictMoves.lean) | [4](../lean/CheckConflictMoves.lean) | [Log](conflict-moves-axioms.txt) |
| [LoadOptimum](../lean/LoadOptimum.lean) | [3](../lean/CheckLoadOptimum.lean) | [Log](load-optimum-axioms.txt) |
| [RankTranslation](../lean/RankTranslation.lean) | [3](../lean/CheckRankTranslation.lean) | [Log](rank-translation-axioms.txt) |
| [RankResidues](../lean/RankResidues.lean) | [4](../lean/CheckRankResidues.lean) | [Log](rank-residues-axioms.txt) |
| [ResetChannel](../lean/ResetChannel.lean) | [4](../lean/CheckResetChannel.lean) | [Log](reset-channel-axioms.txt) |
| [ResetProduct](../lean/ResetProduct.lean) | [14](../lean/CheckResetProduct.lean) | [Log](reset-product-axioms.txt) |
