import RandomGrid

/-! Public interfaces for the paper. Run with lake env lean CheckPaper.lean. -/
open RandomGrid
set_option pp.proofs false

-- Theorems 1 and 2, the sample of size n, and the Section 6 comparison
#check Paper.maximum
#check Paper.sample_n
#check Paper.below
#check Paper.tail
#check Paper.fixed_tail
#check Paper.diameter
#check Paper.fixed_diameter
#check Paper.large_deviations
#check Paper.small_moments
#check Paper.large_moments
#check Paper.fixed_large_moments
#check Paper.symmetric_KL

-- Lemmas 3, 4 and 5, and the count without an extra counting hypothesis
#check Paper.lemma3
#check lemma4
#check lemma4_fixed
#check Coupling.lemma5
#check Paper.equation12
#check Scan.Params.counts

-- Projection energy and weak limits of the tilted marginals
#check Directions.finite_dual_formula
#check Directions.energy_lsc
#check Directions.energy_minimizer
#check Directions.unique_minimizer
#check Directions.interior_infimum
#check Directions.Interior.equation3
#check Directions.extract_grid
#check Directions.GridLimit.equation10

-- The sequential construction
#check Scan.Params.mixed
#check Scan.Params.global_stop
#check Scan.Params.equation6
#check Scan.Params.retirement
#check Scan.Params.equation7
#check Scan.Params.entropy_scaled

-- Independent calculus verification of the phase transition
#check phi_deriv
#check phi_uniform
#print axioms RandomGrid.phi_deriv
#print axioms RandomGrid.phi_uniform
