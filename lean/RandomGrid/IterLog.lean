import RandomGrid.LogDecay

/-! Logarithmic scales used for retirement. -/
namespace RandomGrid.Scan
open Filter Real
noncomputable section

theorem iterlog_top : Tendsto (fun n => log (logN n)) atTop atTop :=
  tendsto_log_atTop.comp logN_top

theorem eventually_iterlog (A : ℝ) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, A*log (logN n)^m ≤ logN n := by
  filter_upwards [((tendsto_exp_div_pow_atTop m).comp iterlog_top).eventually_ge_atTop A,
    iterlog_top.eventually_gt_atTop 0,logN_top.eventually_gt_atTop 0] with n h hl hn
  change A ≤ exp (log (logN n))/log (logN n)^m at h
  rw [exp_log hn] at h
  exact (le_div_iff₀ (pow_pos hl m)).mp h

theorem low_ratio {M L a : ℝ} (hp : 1 ≤ L) (hm : 0 ≤ M) (ha : 0 ≤ a)
    (he : 2*M*(4*600)^24*log L^24 ≤ L) (hb : a ≤ 600*log L) :
    M*a^24/(L/4)^24 ≤ 1/(2*L^16) := by
  have hl := zero_lt_one.trans_le hp
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,div_pow,le_div_iff₀ (by norm_num)]
  calc
    _ ≤ M*(600*log L)^24*(2*L^16)*4^24 := by gcongr
    _ = 2*M*(4*600)^24*log L^24*L^16 := by ring
    _ ≤ L*L^16 := mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ _ := by rw [mul_comm,← pow_succ]; exact pow_le_pow_right₀ hp (by decide)

end
end RandomGrid.Scan
