import GridConditioning
open Conditioning Finset

private def H : Finset (Finset ℕ) := {{1,2},{1,3,4},{2,3,4}}
private def V : Finset ℕ := {1,2,3,4,5}

-- Repeated residuals give genuinely different risk parameters.
example : indexedRisk H V {1,2} 3 (1/4) = 3/4 := by
  unfold indexedRisk
  rw [show indexedIncident H V {1,2} 3 = {{1,3,4},{2,3,4}} by decide,
    sum_insert (by decide),sum_singleton]
  rw [show (({1,3,4} : Finset ℕ) \ {1,2}).card = 2 by decide,
    show (({2,3,4} : Finset ℕ) \ {1,2}).card = 2 by decide]
  norm_num

example : ¬ Conditioning.Legal (Square.triples 3) {(0,0),(1,1),(2,2)} := by
  rw [Square.legal_iff]
  intro h
  exact h (0,0) (by decide) (1,1) (by decide) (2,2) (by decide)
    (by decide) (by decide) (by decide) (by decide)

#print axioms Conditioning.log_order
#print axioms Conditioning.log_end_bound
#print axioms Conditioning.log_cost_bound
#print axioms Conditioning.log_far_bound
#print axioms Conditioning.risk_le_indexed
#print axioms Conditioning.peak_le_indexed
#print axioms Conditioning.ordinary_le_indexed
#print axioms Conditioning.log_window_limit
#print axioms Conditioning.manuscript_limit
#print axioms Conditioning.Square.triple_rank
#print axioms Conditioning.Square.legal_iff
#print axioms Conditioning.Square.maximum_iff
#print axioms Conditioning.Square.grid_maximum
#print axioms Conditioning.Square.board_pos
#print axioms Conditioning.Square.board_card
#print axioms Conditioning.Square.board_growth
#print axioms Conditioning.Square.board_center
#print axioms Conditioning.Square.grid_limit
