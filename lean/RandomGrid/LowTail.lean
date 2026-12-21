import RandomGrid.LowMoment
import RandomGrid.TiltedEvent
import RandomGrid.IterLog

/-! The low-height part of the tilted retirement tail. -/
namespace RandomGrid.Scan.Params
open Filter Real Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n}

theorem tilted_markov (c : Params n) (x : Point n) (A : State n → Prop)
    (V : State n → ℝ) {r : ℝ} (hr : 0 < r)
    (hn : ∀ s, c.Reached s → 0 ≤ V s) (hv : ∀ s, c.Reached s → A s → r ≤ V s) :
    c.tilted x A ≤ c.expect (fun t => t.Z x * V t)/r := by
  rw [le_div_iff₀ hr,mul_comm,tilted,expect,← Process.run_mul]
  apply Process.run_mono
  intro s hs
  have ht := c.reached_final hs
  have hz := (ht.weight_bounds x).1
  split
  next ha => rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hv s ht ha) hz
  next => rw [mul_zero]; exact mul_nonneg hz (hn s ht)

theorem Tuning.log_cut (h : c.Tuning) (hl : 1 ≤ log (logN n)) :
    54*(logN (cutoff n)+1)+48 ≤ 600*log (logN n) := by
  have hp := h.log_pos
  have hh := h.cut_bounds.1
  have he := log_le_log (by positivity) h.cut_bounds.2.1
  rw [log_mul (by norm_num) (by positivity),log_pow] at he
  change logN (cutoff n) ≤ _ at he
  norm_num at he
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem low_tail :
    ∀ᶠ n : ℕ in atTop, ∀ c : Params n, c.Tuning → ∀ x,
      c.tilted x (fun t => logN n/4 < c.Y x t) ≤ 1/(2*logN n^16) := by
  filter_upwards [iterlog_top.eventually_ge_atTop 1,
    eventually_iterlog (2*lowConst*(4*600)^24) 24] with n hl he
  intro c h x
  have hp := h.log_pos
  have hh := pow_pos (show 0 < logN n/4 by positivity) 24
  have ht := c.tilted_markov x (fun t => logN n/4 < c.Y x t) (fun t => c.Y x t^24) hh
    (fun _ _ => by positivity) (fun _ _ ha => pow_le_pow_left₀ (by positivity) ha.le _)
  have hd := Directions.logN_nn h.cut_bounds.1
  exact ht.trans ((div_le_div_of_nonneg_right (h.low_moment x) hh.le).trans
    (low_ratio (by linarith [h.large]) (exp_pos _).le (by positivity) he (h.log_cut hl)))

end
end RandomGrid.Scan.Params
