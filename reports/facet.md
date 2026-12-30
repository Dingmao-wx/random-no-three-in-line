# Boundary concentration in large sets with no three collinear points

[12-page review draft](../manuscripts/facet/facet.pdf) · [Source](../manuscripts/facet/facet.tex) · [Shared appendix](../manuscripts/grid/entropy.tex) · [Checks](../manuscripts/facet/check_facet.py) · [Transcript](facet-check.txt)

## What changes for the random grid

The earlier [location and shape manuscript](https://github.com/Dingmao-wx/random-no-three-in-line/blob/4f4dac03cbeb846fa19291ffe6e29c6fac071d05/manuscripts/grid/grid.pdf) identifies weak limits. A weak limit alone gives no quantitative control of shrinking cells. Here $G_R$ divides each cell count by the average over all $R^2$ cells of that particular legal set. Both sampling laws are covered in the range on page 1.

* At expected size $n$, take $d=(\log\log n)/2$ and $R=\lceil d^3\rceil$. Every maximum has a cell with relative occupancy at least $cd$ near each of the four sides. The cells can depend on the set and need not be disjoint. The estimate is asymptotic with unspecified constants.
* Bounding all relative occupancies by $T$ costs at least $cT^{-3}-C(R^{-1}+d^{-3})$ in relative size. For fixed $T$ and increasing resolution this gives a positive asymptotic loss. The bound can be vacuous when the two errors dominate. No matching construction is claimed.
* The cubic moment on any fixed side band diverges for every sequence of asymptotically optimal sets and growing resolutions, on a common probability-one event by summability. This conclusion leaves the second moment of the limiting measure open.
* The result about the sample maximum uses the lower bound in Theorem 12.1 of the linked location draft. The deterministic-root version in Theorem 4.1 needs only the one-point entropy estimate included as Appendix A. The appendix is shared source from the earlier draft and is not a new contribution. Evaluate this paper with that draft for overlap. No statement is made about the maximum on the full deterministic lattice.

## Reusable parts

1. Lemma 2.1 and Proposition 2.2 bound the increase in the minimum under exclusion of a region. In finite uniform hypergraphs the cost is controlled by the weight of pairs inside the region and two lower-order terms. The nonnegative edge weights, reference and admissibility requirements matter. Without a penalty or constraints an ordinary simple hypergraph has zero minimum on the probability simplex. The multiple-region inequality controls overlaps by pair multiplicities.
2. Theorem 3.1 works on a planar convex body where a band cut permits the stated affine expansion. An unregularized cubic-energy minimizer cannot have an area density in $L^3$ on any such band. This does not assert that it has an area density. A normalized objective gap $\epsilon$ and entropy weight $\tau$ allow the proof down to a constant times $\epsilon+\tau^3$.
3. In (3.4), translate away from the support only for directions close to the normal. The pointwise density on the line is never assumed uniformly bounded. In (3.7) summation at exponent two loses a logarithm. The exponent $5/2$ avoids it. In (3.8) the geometric weights keep highly concentrated mass from being counted repeatedly.
4. Section 4 uses the information bound on a class with fixed cell counts. It does not apply a smooth-density conclusion to a discrete point mass. Check both the total variation error after smoothing and the bounded multiplicity when the fine and coarse grids are not nested.

## Reproduction

Run `python -B manuscripts/facet/check_facet.py` with Python 3.10 or later. The tests use rational or integer arithmetic except for a separate scalar entropy test with a tolerance of $10^{-13}$. They test finite identities and examples, not the limiting results. Run `pdflatex -no-shell-escape -halt-on-error facet.tex` three times inside manuscripts/facet with the sibling grid directory in place.
