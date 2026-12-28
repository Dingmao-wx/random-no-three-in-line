# Full grid moments via a change of prime factors

[Theorem 24.1, pp. 106–112](../manuscripts/grid/grid.pdf#page=106) · [Section source](../manuscripts/grid/change.tex) · [Previous estimate](grid-priced.md) · [Finite checks](../manuscripts/grid/check_change.py) · [Transcript](change-checks.txt)

Let L = log n and d = log(n p √L) tend to infinity with d ≤ C₀ log L. Assume k/(n √(d/L)) stays in a fixed compact subinterval of (0,∞). In either independent retention or uniform sampling of p n² sites, Z counts all legal k-sets, μ = E Z and h = max(1,μ).

For each **fixed** η > 0, set R = (log d)^η. Theorem 24.1 gives constants b,c > 0 with

    0 ≤ log (E Z^(1+t) / (μ h^t)) ≤ t k exp(−bd)      for 0 < t ≤ c/R.

It follows that every fixed positive γ gives an admissible t = (log d)^(−γ) eventually, by choosing η < γ. The constant b may depend on this choice. The bound holds for the full family at criticality. Unlike the bound in Section 23, its order range needs no estimate of the supremum density beyond the qualitative conclusion of Lemma 2.1. The proof does not give a fixed t, the full second moment, or the finer error scale in Section 14.

## A route for checking the main estimate

1. Use [Lemma 23.3](../manuscripts/grid/priced.tex) with one histogram. The good predictions give x ≤ Lᴮ/N pointwise. The weighted charge controls Eₓ, the cubic remainder in (23.5). To prove Lemma 24.2, suppose the two labels of that measure have vanishing mixed line mass relative to the smaller part s.
2. In (24.3) the projected measure is **weighted by G** from the normal heights between n^(1/3) and n^(1/2). Verify the projective fraction λₗ for each denominator, with full prime powers. In (24.5) use line weights w³, apply the Gram bound to the ratios (x−w)/w on positive lines, then sum over normals. This supplies the spectral estimate without a density factor growing with d.
3. Use only harmonic moduli in (n^(1/20),n^(1/10)]. The totient factor can be removed in probability. Bessel for the ambient grid controls the high denominators up to n^(1/5), which includes the least common multiples of two such moduli. Flatness and the small mixed line mass force accurate binary prediction.
4. First discard primes above L^F in the Fourier expansion. Next condition on the smaller label and cap the first-site density. For ⌈d²⌉ independent moduli their intermediate prime parts are pairwise coprime with high probability. Only the small-prime parts may be shared. Check the entropy chain against the uniform law on their common product with the least common multiple of those small parts. The O(d) budget implies vanishing conditional divergence for a single intermediate part. This gives (24.9).
5. A fixed number of prime groups depends on η. Resample one group per step. In (24.10) only primes in the changing group have two possible parents. For the character sum use divisibility under the actual harmonic laws. The independent exponent approximation controls typical group sizes and predictor quality, with no summation of total variation errors over frequencies.
6. In (24.11) two laws can have different underlying spaces. Each adjacent pair must be determined by a common observation with the specified chi-squared cost. Under the reference law only the endpoints must be independent. Coprimality gives that independence with probability bounded away from zero over the parent moduli. The contradiction is relative to s even if s tends to zero.
7. In (23.9), when s is at most a fixed multiple of Ru/d all costs fit Ru/d. For larger s, Lemma 24.2 pays the square-root error and the potential terms. Fix the mixing constants before shrinking the cutoff exponent. The summation over levels is then the one in Theorem 23.1.

The planting tail and the cost of changing the prior in Corollary 23.2 use R in place of T. In [the companion packing paper](witness-moments.md), Theorem 10.1 also transfers (24.1) at the same order. The fixed-size penalty divided by t is at most O(k√d exp(−d)), which is absorbed by reducing b.

Run `python -B manuscripts/grid/check_change.py` from the repository root. The projective counts and the distributions of paths between prime-power factors are exact rational checks. The factor test uses gcd of a uniform integer and a fixed modulus, which realizes independent capped exponents. The three prediction tests use two-dimensional residue observations with uniform, tilted and sparse-label inputs. These are finite examples. They do not verify the asymptotic approximation of harmonic moduli, the Fourier bounds or the entropy argument.

## Formal scope

[ResiduePath.lean](../lean/ResiduePath.lean) · [13 statements](change-statements.txt) · [Axiom report](change-axioms.txt)

The main formal result is `binary_path` for J = n+1 in (24.11). It takes the product identity for the endpoint event and the two local comparisons for each adjacent pair. The separate theorem `from_observation` derives those local comparisons from a finite density and two pushforward identities. The two laws may live on different finite types. The proof includes the triangle chain, the endpoint comparison and the constants in (24.11). The lemma `minority` gives a pointwise estimate used to turn a small cross product into a binary predictor. No asymptotic theorem or arithmetic independence assertion is assumed to be formalized here.

From `lean/` run `lake build ResiduePath`, then `lake env lean --trust=0 CheckResiduePath.lean` and `lake env lean --trust=0 PrintResiduePath.lean`. The recorded runs use Lean 4.19.0 and cached Mathlib in two separate output directories at trust level zero.
