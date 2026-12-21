# Counting and overlap in the random no-three-in-line problem

## Reproducing the formal results

The formalization follows [the supplied manuscript](../paper/RandomGridOverlap.tex). The project pins Lean 4.19.0 and a Mathlib revision in [lakefile.toml](lakefile.toml). From the directory containing this file, with Lean and Lake available, run

```sh
lake build
lake env lean CheckPaper.lean
lake env lean AllAxioms.lean
lake env lean Audit.lean
```

The first build may need network access to obtain the dependencies. The local verification used the installed Lean compiler and a prebuilt Mathlib dependency tree. It compiled the proof modules into a separate output directory. No project binaries are required in the source archive.

[CheckPaper](CheckPaper.lean) displays the statements to compare against the manuscript. [AllAxioms](AllAxioms.lean) starts from all safe declarations in the imported project modules, including private helpers, and traverses their transitive dependencies with Lean's axiom collector. It rejects project axioms and any dependence on axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Compiler-generated unsafe records are excluded as starting points. [Audit](Audit.lean) independently prints individual axiom lists for selected declarations. Its repeated traversals take longer.

## What to check first

1. [Basic](RandomGrid/Basic.lean) defines the integer determinant, legal layers, their sizes and the maximum. [Scales](RandomGrid/Scales.lean) defines the density regime, the spatial scale and the speed. [PrimalMinimum](RandomGrid/PrimalMinimum.lean) defines the constant using the infimum of the cubic projection energy and proves attainment.
2. [PaperMain](RandomGrid/PaperMain.lean) contains the public statements for Theorem 1, the sample of size n, Lemma 3, equation (12), the planted diameter and the symmetric relative entropy comparison. [PaperRates](RandomGrid/PaperRates.lean) contains Theorem 2. All names in these files begin with `RandomGrid.Paper`. The hypotheses on the almost sure results impose marginal distributions for sufficiently large n. They impose no independence between sizes.
3. [Retirement](RandomGrid/Retirement.lean) proves `RandomGrid.Scan.Params.counts : CountInputs Directions.gamma`. This is where the abstract counting input used in the probability arguments is discharged. The public proof of Lemma 3 uses the scan construction directly. [Lemma4](RandomGrid/Lemma4.lean) proves the restricted fractional moment estimates independently of that construction. [Coupling](RandomGrid/Coupling.lean) proves Lemma 5.

## Correspondence and proof choices

| Manuscript | Files and conventions |
|---|---|
| (1)–(3) | [FiniteEnergy](RandomGrid/FiniteEnergy.lean), [Unique](RandomGrid/Unique.lean), [Interior](RandomGrid/Interior.lean), [Arithmetic](RandomGrid/Arithmetic.lean) and [Equation3](RandomGrid/Equation3.lean). The smooth planar density in Lean is relative to Lebesgue measure. Multiply by four to obtain the manuscript's density relative to uniform probability on the square. |
| (4)–(7) | [Caps](RandomGrid/Caps.lean), [ScanMixed](RandomGrid/ScanMixed.lean), [Equation6](RandomGrid/Equation6.lean) and [Retirement](RandomGrid/Retirement.lean). The scan uses a threshold of n divided by the 32nd power of log n. [Prepare](RandomGrid/Prepare.lean) verifies the required trial cap and logarithmic lower bound. |
| Stopping and retirement | [Extension](RandomGrid/Extension.lean) uses injectivity for two short directions and extracts an inverse height for all other terms. [GlobalStop](RandomGrid/GlobalStop.lean) counts all line indices with multiplicity. [LowTail](RandomGrid/LowTail.lean) bounds the tilted 24th moment. [Billed](RandomGrid/Billed.lean) checks that a successful witness preceded the trial charged to a pair counter. [HighIteration](RandomGrid/HighIteration.lean) iterates the bound on separated endpoints. |
| Entropy and size | [ScanEntropy](RandomGrid/ScanEntropy.lean) controls the entropy of the actual output. [OutputSize](RandomGrid/OutputSize.lean) controls the second moment about the target. [SizeEntropy](RandomGrid/SizeEntropy.lean) records the output size and encodes extra or missing sites to pass to the exact layer. |
| (8)–(11) | [Formula8](RandomGrid/Formula8.lean), [Formula9](RandomGrid/Formula9.lean), [ExtractGrid](RandomGrid/ExtractGrid.lean), [GridLimit](RandomGrid/GridLimit.lean) and [LineMass](RandomGrid/LineMass.lean). Equation (10) holds for every spatial limit. Any finite normalized information bound attained infinitely often must dominate the full energy of that limit. The proof of Lemma 4 also gives a direct route via separation on the compact square. |
| Sections 5 and 6 | [PhaseSlope](RandomGrid/PhaseSlope.lean) verifies the derivative and uniform limit. [Phase](RandomGrid/Phase.lean) uses finite differences to establish monotonicity. [Conditioning](RandomGrid/Conditioning.lean) and [FixedTail](RandomGrid/FixedTail.lean) transfer estimates to fixed size by conditioning and truncation. [Planting](RandomGrid/Planting.lean) and [FixedComparison](RandomGrid/FixedComparison.lean) identify the planted law. |

At order zero the moment is the probability of a nonempty layer. The statements include eventual positivity when taking real logarithms. At the threshold the tail result gives a zero normalized logarithm. The small-diameter conclusion requires a strictly supercritical layer. The critical overlap distribution, transition width, positive-density linear layers and deterministic extremal conjecture remain outside these claims.

Lean verifies the formal implications. An independent reader should still check that the definitions and quantifiers match the intended mathematical model. This archive makes no claim about publication priority.
