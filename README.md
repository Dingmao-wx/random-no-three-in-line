# Counting and overlap in the random no-three-in-line problem

[Read the paper (PDF)](paper/RandomGridOverlap.pdf) | [LaTeX source](paper/RandomGridOverlap.tex) | [Lean verification guide](lean/REVIEW.md)

**Research draft for independent review.** How large a subset of a random square grid can we keep if no three selected points may be collinear? The paper studies independent retention and uniform sampling of a fixed number of grid points in a sparse regime. It relates the maximum size to a cubic projection energy and describes how the overlap between solutions changes across the threshold.

## Where to start

- [Theorem 1](lean/RandomGrid/PaperMain.lean) covers the maximum, counts, upper tails and overlap. It includes the special case of sampling exactly $n$ points from an $n$ by $n$ grid.
- [Theorem 2](lean/RandomGrid/PaperRates.lean) gives the large deviation principle and moment estimates.
- [Printed theorem statements](reports/paper-signatures.txt) and the [proof guide](lean/REVIEW.md) help compare the formal statements with the draft. The critical overlap distribution and the deterministic full-grid problem remain open in this work.

## Reproduce the checks

From the repository root, with Lean 4.19.0 and Lake installed, run

```sh
cd lean
lake build
lake env lean CheckPaper.lean
lake env lean AllAxioms.lean
lake env lean Audit.lean
```

## Verification record

Lean 4.19.0 compiled the 273 proof modules and the root in a separate build tree using cached dependencies. The [aggregate check](reports/all-axioms.txt) covered 3,153 safe declarations, including generated ones. Only propext, Classical.choice and Quot.sound occurred. The [individual checks](reports/audit-full.txt) cover 564 selected declarations before PhaseSlope was added. CheckPaper prints the two additional axiom lists. The aggregate check and signatures cover the final source.

The local checks used a prebuilt Mathlib cache at the pinned revision. A fresh installation elsewhere has not been tested. [SHA256SUMS](SHA256SUMS) lists checksums of all other tracked files in this snapshot.
