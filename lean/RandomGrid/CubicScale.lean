import RandomGrid.TotalCost

/-! The exact cubic normalization in the limiting information cost. -/
namespace RandomGrid
open Real Filter Topology
noncomputable section

theorem choose_three_real (k : ℕ) :
    6*(k.choose 3:ℝ) = (k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2) := by
  rcases k with _|(_|k)
  · norm_num
  · norm_num [show Nat.choose 1 3 = 0 by decide]
  have h₁ : ((k+2).choose 3:ℝ) * (3:ℝ) = (k+2).choose 2 * (k:ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq (k+2) 2
  have h₂ : ((k+2).choose 2:ℝ) * (2:ℝ) = ((k:ℝ)+2) * ((k:ℝ)+1) := by
    have hh := Nat.choose_succ_right_eq (k+2) 1
    rw [Nat.choose_one_right,show k+2-1=k+1 by omega] at hh
    exact_mod_cast hh
  push_cast
  linarith [congrArg (fun a : ℝ => a*k) h₂]

variable {p : ℕ → ℝ} {k : ℕ → ℕ} {x : ℝ}

theorem Regime.cubic_scale (h : Regime p) :
    ∀ᶠ n in atTop, (scale p n)^3*logN n = (n:ℝ)^2 * speed p n := by
  filter_upwards [h.grows.eventually_gt_atTop 0,logN_top.eventually_gt_atTop 0] with n hd hn
  have hs : (scale p n)^2 = (n:ℝ)^2 * (depth p n / logN n) := by
    rw [scale,mul_pow,sq_sqrt (div_nonneg hd.le hn.le)]
  rw [pow_succ,hs,speed]
  field_simp
  ring

theorem Regime.choose_limit (h : Regime p)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) :
    Tendsto (fun n => 6*((k n).choose 3:ℝ)*logN n / ((n:ℝ)^2*speed p n))
      atTop (𝓝 (x^3)) := by
  have ht (a : ℝ) : Tendsto (fun n => ((k n:ℝ)-a)/scale p n) atTop (𝓝 x) := by
    simpa only [sub_div,sub_zero] using hk.sub ((tendsto_const_nhds (x := a)).div_atTop h.scale_top)
  have hh := (hk.mul (ht 1)).mul (ht 2)
  rw [← pow_two,← pow_succ] at hh
  refine hh.congr' ?_
  filter_upwards [h.cubic_scale,logN_top.eventually_gt_atTop 0] with n hs hn
  rw [choose_three_real, ← hs, mul_div_mul_right _ _ hn.ne',div_mul_div_comm,
    div_mul_div_comm,← pow_two,← pow_succ]

end
end RandomGrid
