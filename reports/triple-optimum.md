# Two insertion scores for the conditional law

[Paper supplement](../manuscripts/single-conflict/single-conflict.pdf) · [Source](../manuscripts/single-conflict/single-conflict.tex) · [Printed statements](triple-optimum-statements.txt) · [Build commands](../README.md#two-scores-for-conditional-comparison)

## What has changed

The [previous finite comparison](fixed-optimum.md) charges failures and lost isolates using the second moment of the arrival score $w$. The [new lemma](../lean/WitnessReset.lean) permits a second score $v$. Its only additional local requirement is

$$
w_x(S+x+y)\le v_x(S+x)\qquad
(y\notin S,\ z\in S,\ x\in G_y(z)).
$$

Here $G_y$ detects an arrival that destroys the isolation of $y$. The comparison only needs to hold for the indicated links. Setting $v=w$ always works by monotonicity, though the old constant is then sharper. For triples choose $w$ to allow at most one completed edge through the arriving point. After forcing the linked vertex $y$, that allowance is used. Removing $y$ leaves the point free. Thus $v$ can be the ordinary free score $u$. This fact holds for every simple triple system, including nonregular systems and those with identical links.

At independent retention $p$ on $N$ vertices, write $T=Np$, $\mu=\mathbb E_p I$, $\lambda=\mathbb E_p A_w$, with $A_v=p\sum_x v_x(S+x)$. The factor $55296\,T$ in the witness bound now multiplies

$$
(\mathbb E_p A_v)^2+\operatorname{Var}_p A_v+\mathbb E_p A_v .
$$

For dense triple systems in the paper with $\mu$ bounded below, $\lambda/\mu$ is of order $\tau=Np^2$. Using $v=u$ saves a factor of order $\tau^2$ in the squared rank estimate. In particular, the rank input needed in the paper is just $\mathbb E_p M=o(T)$.

## How to use the Lean criterion

1. Start with a finite vertex type, a hypergraph with every singleton legal and a function giving the independence number on every induced sample. Supply the two detecting families and the score comparison above. For triples supply the pair-degree bound and use **triple_optimum** in [TripleOptimum](../lean/TripleOptimum.lean). The detection, score comparison and row bounds are supplied automatically.
2. Check **MomentTest** in [ResetMoments](../lean/ResetMoments.lean). The Lean sample parameter is the predecessor of $\lfloor Np\rfloor$. All expectations and variances in this test use independent sampling. The two auxiliary displacement cutoffs are eliminated algebraically. The inequalities appear in Proposition 2.2 of the paper.
3. The conclusion bounds the event supremum conditional on each attained independence number, averaged using its actual probability at the terminal level. The reference is the product law with Bernoulli isolate means. No ordering, coverage or minimum mean condition on the disjoint regions is needed. For the bounded-test version one can use **reset_joint** with the intermediate data.

## Verification scope

Lean 4.19.0 compiled the eight modules in a second build directory using cached dependencies. The original 31 declarations and nine later generalizations for the [mixed-edge comparison](load-optimum.md) and [growing lists](critical-lists.md) have axiom reports. Only standard Lean axioms appeared. The printed statement log uses trust level zero.

The [exact test](../manuscripts/single-conflict/check_single.py) uses integer arithmetic. It checks every labelled triple system on five vertices, the three-term progressions on eleven integers and the doubled progression system on five integers. It checks the local score implication, insertion effects, deterministic charges and independent square-load estimate at $p=1/3$. A separate check compares the two total variation formulas using the count marginal as a rational reference. The [results](single-conflict-check.txt) do not test the large-sample assumptions.

For this criterion the pair estimates, asymptotic theorem, residual and modular labels, and interval and replicated interval applications are **paper arguments**. Separate proofs use the [mixed-edge comparison](load-optimum.md) and [corrected labels](grid-residual.md). The interval rank input uses the [random Roth theorem of Kohayakawa, Łuczak and Rödl](https://users.ime.usp.br/~yoshi/MSs/ap3/ap3.pdf). Neither a priority claim nor an independent review is implied.

| Module | Theorems and checks | Axiom output |
|---|---:|---|
| [WitnessReset](../lean/WitnessReset.lean) | [4](../lean/CheckWitnessReset.lean) | [Log](witness-reset-axioms.txt) |
| [SingleConflict](../lean/SingleConflict.lean) | [4](../lean/CheckSingleConflict.lean) | [Log](single-conflict-axioms.txt) |
| [ResetMoves](../lean/ResetMoves.lean) | [2](../lean/CheckResetMoves.lean) | [Log](reset-moves-axioms.txt) |
| [HypergraphOrder](../lean/HypergraphOrder.lean) | [5](../lean/CheckHypergraphOrder.lean) | [Log](hypergraph-order-axioms.txt) |
| [ResetChannel](../lean/ResetChannel.lean) | [4](../lean/CheckResetChannel.lean) | [Log](reset-channel-axioms.txt) |
| [ResetProduct](../lean/ResetProduct.lean) | [14](../lean/CheckResetProduct.lean) | [Log](reset-product-axioms.txt) |
| [ResetMoments](../lean/ResetMoments.lean) | [4](../lean/CheckResetMoments.lean) | [Log](reset-moments-axioms.txt) |
| [TripleOptimum](../lean/TripleOptimum.lean) | [3](../lean/CheckTripleOptimum.lean) | [Log](triple-optimum-axioms.txt) |
