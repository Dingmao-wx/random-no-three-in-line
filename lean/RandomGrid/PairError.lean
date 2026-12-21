import RandomGrid.TotalCost
import RandomGrid.Centres

/-! The accumulated pair error is o(v) on the truncated height range. -/
namespace RandomGrid.Tagged
open Finset Real Filter Topology Coupling
noncomputable section

theorem loss_nn {n k i : ℕ} (L : PrefixLaw (alphabet (grid n)) k) (hi : i+1 < k) :
    0 ≤ informationLoss L i := by
  apply sum_nonneg
  intro a ha
  rcases (L.nn a).eq_or_lt with hz|hz
  · rw [← hz,zero_mul]
  exact mul_nonneg hz.le ((L.step hi ha hz).increment_nonneg _ (fun _ _ => zero_le_one))

theorem weighted_loss {n k : ℕ} (L : PrefixLaw (alphabet (grid n)) (k+2)) :
    ∑ i ∈ range k, weight k i * informationLoss L i ≤
      ((k:ℝ)+2)^2 * log (2*((grid n).card:ℝ)) := by
  have hh : ∑ i ∈ range k, informationLoss L i ≤ log (2*((grid n).card:ℝ)) := by
    refine le_trans ?_ (loss_budget L)
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ k)) (fun i hi _ =>
      loss_nn L (by have := mem_range.mp hi; omega))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have he := mem_range.mp hi
  have hi' : (i:ℝ) < k := by exact_mod_cast he
  refine mul_le_mul_of_nonneg_right ?_ (loss_nn L (by omega))
  rw [weight,pow_two]
  exact mul_le_mul (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]) (by linarith)
    (by positivity) (by positivity)

theorem log_grid_small {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n : ℕ => log (2*((grid n).card:ℝ)) / exp (δ*logN n)) atTop (𝓝 0) := by
  have ht := logN_top.const_mul_atTop hd
  have h₁ := ((tendsto_exp_div_pow_atTop 1).comp ht).inv_tendsto_atTop
  have h₂ := (tendsto_const_nhds (x := log 2)).div_atTop (tendsto_exp_atTop.comp ht)
  have hh := h₂.add (h₁.const_mul (2/δ))
  rw [mul_zero,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Pi.inv_apply,Function.comp_apply,pow_one,inv_div]
  rw [grid_size,log_mul (by norm_num) (by positivity),log_pow,logN]
  push_cast
  field_simp
  ring

theorem scale_small {p : ℕ → ℝ} (h : Regime p) :
    Tendsto (fun n => scale p n / (n:ℝ)) atTop (𝓝 0) := by
  have ht := h.sparse.sqrt
  rw [sqrt_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [scale,mul_div_cancel_left₀ _ (by positivity)]

theorem pair_error_limit {p : ℕ → ℝ} {k : ℕ → ℕ} {x δ : ℝ} (h : Regime p)
    (hk : Tendsto (fun n => (k n:ℝ)/scale p n) atTop (𝓝 x)) (hd : 0 < δ) :
    Tendsto (fun n => ((k n:ℝ)^2 * (n:ℝ)^(-(1:ℝ)-δ) *
      log (2*((grid n).card:ℝ))) / speed p n) atTop (𝓝 0) := by
  have ht := ((layer_over_speed h hk).mul (hk.mul (scale_small h))).mul (log_grid_small hd)
  simp only [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ), h.scale_top.eventually_gt_atTop 0] with n hn hs
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [rpow_sub hn', rpow_neg hn'.le, rpow_one, rpow_def_of_pos hn' δ,logN,
    mul_comm (log (n:ℝ)) δ]
  field_simp
  ring

end
end RandomGrid.Tagged
