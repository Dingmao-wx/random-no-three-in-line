import Exceptional
open Conditioning Finset

-- Zero threshold and zero expected loss, including a zero-mass outlier.
example : 4 * (∑ a ∈ range 2, if (0 : ℝ) < (a : ℝ) then
    (if a = 0 then (1 : ℝ) else 0) else 0) ≤
    ∑ a ∈ range 2, if a = 0 then (1 : ℝ) else 0 := by
  apply quarter_markov (range 2) (fun a => if a = 0 then 1 else 0)
    (fun a => (a : ℝ)) 0
  · intro a _
    split <;> norm_num
  · intro a _
    positivity
  · norm_num [sum_range_succ]

-- Only the right endpoint needs to reach the cutoff.
example : ∃ n ∈ range 3, (n : ℝ) < 3 ∧ (3 : ℝ) ≤ (↑(n+1 : ℕ) : ℝ) := by
  exact locate_band (fun n => (n : ℝ)) (by norm_num) (by norm_num)

#print axioms Conditioning.witness_nonneg
#print axioms Conditioning.witness_total
#print axioms Conditioning.self_witness
#print axioms Conditioning.half_witness
#print axioms Conditioning.locate_band
#print axioms Conditioning.exceptional_sum
#print axioms Conditioning.quarter_markov
#print axioms Conditioning.half_from_moments
#print axioms Conditioning.deviation_half
#print axioms Conditioning.geometric_cost
#print axioms Conditioning.budget_from_tails
#print axioms Conditioning.support_loss
#print axioms Conditioning.availability_moment
