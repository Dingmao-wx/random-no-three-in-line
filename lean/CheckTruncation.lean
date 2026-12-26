import Truncation
open Finset Conditioning

private def H : Finset (Finset ℕ) := {{1,2}}
private def V : Finset ℕ := {1,2,3}

-- At size two both nonvoid samples have two possible marks.
example : (∑ a ∈ V.powersetCard 2, (iso H a).card) = 4 := by decide
example : (∑ d ∈ V.powersetCard 1, (available H V d).card) = 4 := by decide

-- At mean zero the entire Poisson mass lies in the singleton window.
example : 1 - (0 : ℝ) ≤ (∑ k ∈ range (0+1), poissonMass 0 k) ∧
    (∑ k ∈ range (0+1), poissonMass 0 k) ≤ 1 :=
  poisson_window (by norm_num) (by norm_num)

#print axioms Conditioning.poisson_total
#print axioms Conditioning.poisson_first
#print axioms Conditioning.poisson_window
#print axioms Conditioning.marked_sum
#print axioms Conditioning.size_weight_sum
#print axioms Conditioning.weighted_deletion
#print axioms Conditioning.weighted_layer
#print axioms Conditioning.weighted_markov
#print axioms Conditioning.activity_tail
#print axioms Conditioning.observed_from_first_cost
#print axioms Conditioning.WindowInputs.observed
#print axioms Conditioning.WindowInputs.complete
#print axioms Conditioning.WindowInputs.conclusions
#print axioms Conditioning.uniform_fixed_size
