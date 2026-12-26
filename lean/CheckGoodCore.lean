import GoodCore
open Conditioning Finset

-- Sampling all vertices attains the hypergeometric bound.
example : (((5-2 : ℕ).choose (5-2) : ℝ)) ≤ ((5 : ℝ)/5)^2 * Nat.choose 5 5 :=
  hit_ratio (by decide : 5 ≤ 5) (by decide) (by decide : 2 ≤ 5)

-- Sampling fewer vertices gives a strict inequality for this pair.
example : (((5-2 : ℕ).choose (3-2) : ℝ)) < ((3 : ℝ)/5)^2 * Nat.choose 5 3 := by
  norm_num [Nat.choose]

#print axioms Conditioning.hit_ratio
#print axioms Conditioning.falling_lower
#print axioms Conditioning.conflict_weight
#print axioms Conditioning.relative_loss
#print axioms Conditioning.good_count
#print axioms Conditioning.combine_errors
#print axioms Conditioning.good_fixed
#print axioms Conditioning.rank_residual
#print axioms Conditioning.ordinary_budget
#print axioms Conditioning.OrdinaryWindow.budget
#print axioms Conditioning.OrdinaryWindow.base
#print axioms Conditioning.OrdinaryWindow.conditional
