import SiteLoss
open Conditioning Finset

private def H : Finset (Finset ℕ) := {{1,2},{1,3,4},{2,3,4}}
private def V : Finset ℕ := {1,2,3,4,5}

-- Two original triples give a single residual pair. Vertex 3 is
-- selected in one sample and blocked in a different sample.
example : incident H V {1,2} 3 = {{3,4}} := by decide
example : 3 ∈ available H V {1,2} ∧ 3 ∉ available H V {1,2,3} ∧
    3 ∉ available H V {1,2,4} := by decide
example : siteRisk H V {1,2} 3 (1/4) = 1/2 := by
  unfold siteRisk
  rw [show incident H V {1,2} 3 = {{3,4}} by decide, sum_singleton,
    show (({3,4} : Finset ℕ).erase 3).card = 1 by decide]
  norm_num

#print axioms Conditioning.fibre_erase
#print axioms Conditioning.bern_erase
#print axioms Conditioning.insert_bound
#print axioms Conditioning.forced_bound
#print axioms Conditioning.outside_available
#print axioms Conditioning.missing_cause
#print axioms Conditioning.site_loss
#print axioms Conditioning.bern_site_loss
#print axioms Conditioning.incident_survives
#print axioms Conditioning.risk_charge
#print axioms Conditioning.site_peak
#print axioms Conditioning.peak_nonneg
#print axioms Conditioning.peak_site_loss
#print axioms Conditioning.peak_moment
#print axioms Conditioning.local_moments
#print axioms Conditioning.bern_comparison
#print axioms Conditioning.erase_mono
#print axioms Conditioning.bern_odds_moments
