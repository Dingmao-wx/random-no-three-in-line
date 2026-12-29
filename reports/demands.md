# Multicolouring random restrictions with vertex demands

[Eight-page note](../manuscripts/demands/demands.pdf) · [Proofs](../manuscripts/demands/demands.tex) · [Calculator](../manuscripts/demands/demand_density.py) · [Checks](../manuscripts/demands/check_demands.py) · [Transcript](demands-check.txt)

## How to apply the transfer

Fix a host, an independent sample rate p and independent integer marks between zero and M. Divide each expected mark by M to form a. A colour is a legal subset, and a sampled vertex needs its mark in distinct colours. Compute the largest ratio of total edge cost to vertex mass in a restriction, using the product of the a values for an edge and their sum for a vertex set.

* **Theorem 2.2** needs an upper bound for ordinary colouring on every deterministic restriction with uniform failure probability. Each palette gets an independent vertex sample before ordinary sampling. There may be strong dependence between palettes. The number of palettes is bounded for fixed accuracy even when M grows arbitrarily fast.
* **Theorem 1.1** uses polynomial bounds on block sizes and degrees and linearity of the blocks. When the weighted density is bounded below on the stated scale, fractional and integral costs agree to first order. The normalized answer is additive when the density tends to zero.
* **Corollary 2.3** provides an upper bound under a polynomial saving on the maximum pair degree in a triple system. The tripartite example precludes equality in general.
* **Theorem 1.2** treats the square with 1 ≤ np ≤ (log n)^C. Check (1.4) before using the local term near or below the transition. Above the transition a positive lower bound on the average of a suffices. For fixed i.i.d. marks of mean m and maximum M with positive mass, at np asymptotic to α√(log n / log log n) the limiting cost in units of log n / log log n is max(M, αm√3/π).
* **Proposition 5.1** gives a convex homogeneous approximation for block systems. The distinct-edge density and the block-power formula need not agree exactly. The repeated-index bound is uniform over mean profiles.

## Independent checks of the inputs

The transfer lemma and theorem are finite probability arguments followed by limits. The applications also rely on the following previous research drafts. None of the checks here independently validates those inputs.

| Input | Use |
|---|---|
| [Block theorem 23.1, p. 113](../manuscripts/blocks/blocks.pdf#page=113) | Ordinary upper bound after intersecting blocks with the palette subset. Retain the full ground set. |
| [Block lemma 13.2, p. 48](../manuscripts/blocks/blocks.pdf#page=48) | Partition bound at the weighted tangent. First delete very small means and short blocks to meet the degree assumptions. |
| [Triple theorem 1.1, p. 1](../manuscripts/triples/triples.pdf#page=1) | Ordinary bound for simple triple systems. |
| [Grid theorems 10.1](../manuscripts/extremes/extremes.pdf#page=15) and [14.1](../manuscripts/extremes/domains.tex) | Conditional on a palette, apply the result for a deterministic positive-density subset. A constant enlargement handles bounded np. |
| [Grid lemma 8.1, p. 11](../manuscripts/extremes/extremes.pdf#page=11) | Entropy inequality on the maximizing subset for the weighted middle lines. Check the error terms on p. 6 of the new note. |

The general graph framework of [Kelly and Postle](https://arxiv.org/abs/1811.11806) concerns fractional colourings with local demands. The new note uses a density allocation on random restrictions and compares integer and fractional optima. No literature priority is claimed.

## Exact certificates

From manuscripts/demands run `python -B check_demands.py`. For another input, put the following in example.json and run `python -B demand_density.py example.json`.

~~~json
{"means":["1","2/3","1/2","1/10"],"edges":[[0,1,2],[1,2,3]]}
~~~

The answer is 11/68. Each row of costs follows increasing vertex order within the input edge. The function `verify(means, edges, cert)` independently checks the maximizing subset and the allocated edge costs. These are costs before dividing by the product of the means. The calculator accepts explicit simple uniform hypergraphs and uses rational capacities. Expanding all collinear triples in a large grid can be expensive.

The test compares the cut output to all subsets on three small hosts, evaluates the dual at a maximizing corner after clearing roots, rejects three corrupted certificates and checks palette rounding. It does not simulate the asymptotic probability limits.

## Lean verification

[VertexDemands.lean](../lean/VertexDemands.lean) · [Nine statements](demands-statements.txt) · [Axiom report](demands-axioms.txt)

* `allocation_bound` gives an upper bound for every inside edge set from feasible rows and vertex capacities. `certified_optimum` uses a tight witness on a family with positive masses. Zero-mass subsets of a nonnegative product instance have zero cost.
* `conditional_load` and `influence_squares` check the two scalar estimates used before concentration. `palette_cover` proves the deterministic covering and colour-count implication in (2.3) using class multiplicities. `fractional_lower` proves the weighted score bound for an arbitrary finite cover.
* `power_tangent`, `price_sum` and `support_iff` prove the unit-sublevel equivalence behind (5.1) for any nonnegative real incidence matrix. Set h = r − 1 and b = r! for the manuscript. The test ranges over the whole box. The reduction to corners and passage by homogeneity are in the paper.

The Lean module does not formalize the Python solver, concentration inequalities, the entropy estimates in the earlier drafts or the asymptotic applications. In lean with the pinned dependencies run

~~~sh
lake build VertexDemands
lake env lean --trust=0 CheckVertexDemands.lean
lake env lean --trust=0 PrintVertexDemands.lean
~~~
