import Conditioning

open Conditioning

-- A single available vertex can become blocked when another one enters.
example : iso ({({1,2,3} : Finset ℕ)}) {1,2} = {1,2} := by decide
example : iso ({({1,2,3} : Finset ℕ)}) {1,2,3} = ∅ := by decide
example : core ({({1,2,3} : Finset ℕ)}) {1,2,3,4} = {1,2,3} := by decide

#print axioms Conditioning.core_sub
#print axioms Conditioning.edge_sub
#print axioms Conditioning.core_fixed
#print axioms Conditioning.rebuild
#print axioms Conditioning.split
#print axioms Conditioning.join
#print axioms Conditioning.fibre_sum
#print axioms Conditioning.extend
#print axioms Conditioning.restrict
#print axioms Conditioning.best_iff
#print axioms Conditioning.level_mass
#print axioms Conditioning.recover
#print axioms Conditioning.best_size
#print axioms Conditioning.path_step
