import OneIsolate
open Conditioning

-- Vertex 3 is isolated in the host. At size 2 the only void set is {1,2}.
-- For one more draw the loss bound is attained.
example : (voidSets ({({1,2} : Finset ℕ)}) {1,2,3} 2).card = 1 := by decide
example : (voidSets ({({1,2} : Finset ℕ)}) {1,2,3} 3).card = 0 := by decide
example : (oneSets ({({1,2} : Finset ℕ)}) {1,2,3} 3).card = 1 := by decide

#print axioms Conditioning.insert_available
#print axioms Conditioning.one_count
#print axioms Conditioning.one_loss
#print axioms Conditioning.stay_of_one
#print axioms Conditioning.level_total
#print axioms Conditioning.stay_from_level
#print axioms Conditioning.void_from_levels
