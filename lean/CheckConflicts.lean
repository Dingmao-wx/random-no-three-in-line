import Conflicts
open Conditioning

-- Two different edges leave the same residual pair.
private def H : Finset (Finset ℕ) := {{1,2},{1,3,4},{2,3,4}}
private def V : Finset ℕ := {1,2,3,4,5}
example : conflicts H V {1,2} 2 = {{3,4}} := by decide
example : (extensions H V {1,2} 2).card = 2 := by
  have hc := small_exact H V {1,2} (i := 2) le_rfl
  rw [show (conflicts H V {1,2} 2).card = 1 by decide,
      show (available H V {1,2}).card = 3 by decide] at hc
  norm_num [Nat.choose] at hc
  omega

-- Overlapping forbidden pairs hit the same triple {1,2,3}.
private def G : Finset (Finset ℕ) := {{1,2},{2,3}}
example : lossCap G V ∅ 3 = 6 := by decide
example : ((conflicts G V ∅ 3).biUnion
    (fun f => hits (available G V ∅) f 3)).card = 5 := by decide

#print axioms Conditioning.conflict_size
#print axioms Conditioning.extension_iff
#print axioms Conditioning.hits_count
#print axioms Conditioning.rejected_eq
#print axioms Conditioning.extension_bounds
#print axioms Conditioning.small_exact
#print axioms Conditioning.atom_interval
#print axioms Conditioning.atom_error
#print axioms Conditioning.budget_of_conflicts
#print axioms Conditioning.budget_of_good_cores
#print axioms Conditioning.void_from_conflicts
#print axioms Conditioning.conditional_from_conflicts
