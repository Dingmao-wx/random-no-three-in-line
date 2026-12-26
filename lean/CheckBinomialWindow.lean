import BinomialWindow
open Conditioning Finset

-- Center 4, radius 1: equality at the finite radius threshold.
private theorem centered : Center (range 8) (1/2) 4 := by
  constructor <;> norm_num

example : |sizeMass (range 8) (1/2) 3 / sizeMass (range 8) (1/2) 5 - 1| ≤ 1 := by
  have bound := centered.ratio_explicit (R := 1) (j := 5) (k := 3)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  exact bound.trans (by norm_num)

-- The smallest positive integer mean allows the singleton window.
example : 1 / (16 * Real.sqrt 1) ≤ sizeMass (range 2) (1/2) 1 := by
  have h : Center (range 2) (1/2) 1 := by constructor <;> norm_num
  simpa using (h.mass_bounds (R := 0) (k := 1) (by norm_num)
    (by decide) (by decide) (by norm_num)).1

#print axioms Conditioning.Center.nonneg
#print axioms Conditioning.Center.total
#print axioms Conditioning.Center.recurrence
#print axioms Conditioning.Center.left_step
#print axioms Conditioning.Center.right_step
#print axioms Conditioning.Center.window
#print axioms Conditioning.Center.mode
#print axioms Conditioning.Center.close
#print axioms Conditioning.Center.mean_le
#print axioms Conditioning.Center.abs_moment
#print axioms Conditioning.Center.mode_lower
#print axioms Conditioning.Center.sqrt_lower
#print axioms Conditioning.Center.sqrt_upper
#print axioms Conditioning.Center.mass_bounds
#print axioms Conditioning.Center.ratio
#print axioms Conditioning.Center.ratio_explicit
#print axioms Conditioning.Center.mid_window
#print axioms Conditioning.Center.far_window
#print axioms Conditioning.Center.uniform_ratio
