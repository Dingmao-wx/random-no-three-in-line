import ExponentialTail

-- Both the endpoint and the first band allow equality.
example : Conditioning.midFactor 1 0 0 1 ((1/288 : ℝ) * (↑(1+(0+1) : ℕ) : ℝ)) *
    Real.exp (-(↑(1+0 : ℕ) : ℝ)) ≤
    Conditioning.bandCost 1 0 1 1 * (2/3)^0 :=
  Conditioning.mid_decay 1 0 0 (by norm_num) (by norm_num) (by norm_num) le_rfl

#print axioms Conditioning.far_ratio
#print axioms Conditioning.far_decay
#print axioms Conditioning.mid_decay
#print axioms Conditioning.total_cost
#print axioms Conditioning.TailWindow.inputs
#print axioms Conditioning.TailWindow.fixed
#print axioms Conditioning.centered_window
#print axioms Conditioning.centered_limit
