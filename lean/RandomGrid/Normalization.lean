import RandomGrid.FixedMean

/-! Normalization of factorials and the unpenalized counting terms
of (9) and (12). No asymptotic version of Stirling's formula is needed. -/
namespace RandomGrid
open Real Finset Filter Topology Coupling
noncomputable section

theorem factorial_slack (k : ℕ) (hk : (0:ℝ) < k) :
    0 ≤ k * log (k:ℝ) - log (k.factorial:ℝ) ∧
    k * log (k:ℝ) - log (k.factorial:ℝ) ≤ k := by
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hu := log_le_log hf (show (k.factorial:ℝ) ≤ (k:ℝ)^k by exact_mod_cast Nat.factorial_le_pow k)
  rw [log_pow] at hu
  have hl := log_le_log (div_pos (pow_pos hk k) hf) (pow_div_factorial_le_exp k hk.le k)
  rw [log_div (pow_pos hk _).ne' hf.ne',log_pow,log_exp] at hl
  exact ⟨sub_nonneg.mpr hu,hl⟩

theorem log_over_self {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) :
    Tendsto (fun n => log (d n)/d n) atTop (𝓝 0) := by
  have hg := tendsto_log_atTop.comp hd
  refine ((tendsto_exp_div_pow_atTop 1).comp hg).inv_tendsto_atTop.congr' ?_
  filter_upwards [hd.eventually_gt_atTop 0] with n hn
  simp only [Pi.inv_apply,Function.comp_apply,exp_log hn,pow_one,inv_div]

variable {p : ℕ → ℝ} {k : ℕ → ℕ} {x : ℝ}

def logRatio (p : ℕ → ℝ) (k : ℕ → ℕ) (n : ℕ) :=
  log (((grid n).card:ℝ) * p n / k n)

theorem Regime.log_ratio (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) :
    Tendsto (fun n => logRatio p k n / depth p n) atTop (𝓝 1) := by
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub
    ((log_over_self h.grows).div_const 2)).sub ((hk.log hx.ne').div_atTop h.grows)
  rw [zero_div,sub_zero,sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.mean_size, h.grows.eventually_gt_atTop 0, h.scale_top.eventually_gt_atTop 0,
    h.layer_pos hx hk] with n he hd hm hkn
  rw [logRatio,he,log_div (by positivity) hkn.ne',log_div (mul_pos hm (exp_pos _)).ne' (by positivity),
    log_mul hm.ne' (exp_pos _).ne',log_exp,log_sqrt hd.le,log_div hkn.ne' hm.ne']
  field_simp
  ring

theorem Regime.main_term (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) :
    Tendsto (fun n => (k n:ℝ)*logRatio p k n / speed p n) atTop (𝓝 x) := by
  have ht := hk.mul (h.log_ratio hx hk)
  rw [mul_one] at ht
  simpa only [speed, div_mul_div_comm] using ht

def freeLog (n k : ℕ) := (k:ℝ) * log ((grid n).card:ℝ) - log (k.factorial:ℝ)

theorem log_ratio_expand (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) :
    ∀ᶠ n in atTop, logRatio p k n =
      log ((grid n).card:ℝ) + log (p n) - log (k n:ℝ) := by
  filter_upwards [h.valid,h.layer_pos hx hk,eventually_gt_atTop (0:ℕ)] with n hp hn hn'
  have hN : (0:ℝ) < (grid n).card := by rw [grid_size]; positivity
  rw [logRatio,log_div (mul_pos hN hp.1).ne' hn.ne', log_mul hN.ne' hp.1.ne']

theorem Regime.free_log (h : Regime p) (hx : 0 < x)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) :
    Tendsto (fun n => (freeLog n (k n) + k n*log (p n)) / speed p n) atTop (𝓝 x) := by
  have ht := h.main_term hx hk
  have hu := ht.add (layer_over_speed h hk)
  rw [add_zero] at hu
  apply ht.squeeze' hu
  · filter_upwards [h.layer_pos hx hk,log_ratio_expand h hx hk,h.speed_top.eventually_gt_atTop 0]
      with n hn he hv
    rw [he,freeLog]
    exact div_le_div_of_nonneg_right (by linarith [(factorial_slack _ hn).1]) hv.le
  · filter_upwards [h.layer_pos hx hk,log_ratio_expand h hx hk,h.speed_top.eventually_gt_atTop 0]
      with n hn he hv
    rw [he,freeLog, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith [(factorial_slack _ hn).2]) hv.le

end
end RandomGrid
