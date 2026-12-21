import RandomGrid.ExtensionEstimate

namespace RandomGrid.Scan
open Real Filter
noncomputable section

theorem eventually_polylog (A : ℝ) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, A*logN n^m ≤ n := by
  filter_upwards [((tendsto_exp_div_pow_atTop m).comp logN_top).eventually_ge_atTop A,
    logN_top.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n h hl hn
  change A ≤ exp (logN n)/logN n^m at h
  rw [show exp (logN n) = (n:ℝ) from exp_log (by positivity)] at h
  exact (le_div_iff₀ (pow_pos hl m)).mp h

theorem root_decay (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A*(60000*logN n^42/root3 n)^36 ≤ 1/(n:ℝ)^10 := by
  filter_upwards [eventually_polylog (A*60000^36) (42*36),eventually_gt_atTop (0:ℕ)]
    with n h hn
  have he : root3 n^36 = (n:ℝ)^12 := by
    rw [show 36 = 3*12 by decide,pow_mul,root3_cube hn]
  rw [div_pow,he,mul_pow,← pow_mul,← mul_div_assoc,← mul_assoc]
  refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (n:ℝ)^12)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm,← pow_succ]
  exact pow_le_pow_right₀ (by exact_mod_cast hn) (by decide)

theorem gaussian_decay {n : ℕ} (hn : 0 < n) (hl : 20 ≤ logN n) :
    exp (-(logN n^2)/2) ≤ 1/(n:ℝ)^10 := by
  have he : exp (logN n) = (n:ℝ) := exp_log (by positivity)
  refine (exp_le_exp.mpr (show -(logN n^2)/2 ≤ -((↑(10:ℕ):ℝ)*logN n) by
    norm_num; nlinarith)).trans_eq ?_
  rw [exp_neg,exp_nat_mul,he,one_div]

end
end RandomGrid.Scan
