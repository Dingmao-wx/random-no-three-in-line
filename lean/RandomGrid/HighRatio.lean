import RandomGrid.IterLog

/-! The logarithmic number of high pairs gives a polynomial saving
in log n. -/
namespace RandomGrid.Scan
open Filter Real
noncomputable section

def repetitions (n : ℕ) := ⌈30*log (logN n)⌉₊

theorem repetitions_le :
    ∀ᶠ n : ℕ in atTop, (repetitions n:ℝ) ≤ logN n := by
  filter_upwards [iterlog_top.eventually_ge_atTop 1,eventually_iterlog 60 1] with n h he
  rw [pow_one] at he
  unfold repetitions
  linarith [ceil_twice (show 1 ≤ 30*log (logN n) by linarith)]

theorem high_ratio {n : ℕ} (hp : 0 < logN n) (hl : 1 ≤ log (logN n)) :
    exp 1*(1/200)^repetitions n ≤ 1/(2*logN n^16) := by
  have he : (1:ℝ)/200 ≤ exp (-1) := by
    rw [exp_neg,← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (exp_pos _) (by linarith [Real.exp_one_lt_d9])
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) he (repetitions n))
    (exp_pos 1).le).trans ?_
  rw [← exp_nat_mul,← exp_add,le_div_iff₀ (by positivity),← exp_log
    (show 0 < 2*logN n^16 by positivity),← exp_add,exp_le_one_iff,log_mul
    (by norm_num) (by positivity),log_pow]
  have hh : 30*log (logN n) ≤ (repetitions n:ℝ) := Nat.le_ceil _
  norm_num
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end
end RandomGrid.Scan
