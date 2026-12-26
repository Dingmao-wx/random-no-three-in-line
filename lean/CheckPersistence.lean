import Persistence
open Conditioning

-- A safe endpoint need not have a safe first step.
example : core ({({1,2} : Finset ℕ)}) {1,2} = {1,2} := by decide
example : ¬ Stable ({({1,2} : Finset ℕ)}) ∅ {1,2} := by
  intro h
  have bad := h {1} (by decide)
  revert bad
  decide

#print axioms Conditioning.core_mono
#print axioms Conditioning.available_anti
#print axioms Conditioning.stable_iff
#print axioms Conditioning.stable_count
#print axioms Conditioning.avoid_bound
#print axioms Conditioning.endpoint_pairs
#print axioms Conditioning.persistence
#print axioms Conditioning.scaled_stay
