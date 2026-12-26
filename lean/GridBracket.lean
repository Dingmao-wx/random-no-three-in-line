import SliceLimit
import CriticalPoisson

/-! Bernoulli brackets for the actual floor of a linear sample size. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid Slices
noncomputable section
open scoped Classical
variable {n : ℕ} {d : ℕ → ℝ} {v c : ℝ}


def radius (n : ℕ) := (1:ℝ)/(n:ℝ)^(1/8:ℝ)
def shift (d : ℕ → ℝ) (a : ℝ) (n : ℕ) := d n + a * radius n
def sample (d : ℕ → ℝ) (n : ℕ) := ⌊d n * n⌋₊

theorem radius_zero : Tendsto radius atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp tendsto_natCast_atTop_atTop)

theorem radius_log : Tendsto (fun n => radius n * log (n:ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => log (n:ℝ)/(n:ℝ)^(1/8:ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  simpa only [radius,one_div,div_eq_inv_mul,mul_one] using h

theorem shift_limit (h : Tendsto d atTop (𝓝 c)) (a : ℝ) :
    Tendsto (shift d a) atTop (𝓝 c) := by
  simpa only [shift,mul_zero,add_zero] using h.add (radius_zero.const_mul a)

theorem shift_window (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) (a : ℝ) :
    Tendsto (fun n => windowCoord n (shift d a n)) atTop (𝓝 v) := by
  have h := window_parameter hd hv
  have hh := hv.add ((((shift_limit h a).add h).mul radius_log).const_mul (6/π^2*a))
  rw [mul_zero,mul_zero,add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  unfold windowCoord shift
  ring

theorem sample_limit (hc : 0 < c) (h : Tendsto d atTop (𝓝 c)) :
    Tendsto (fun n => (sample d n:ℝ)/n) atTop (𝓝 c) := by
  have hh : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := h.sub hh
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
    unfold sample
    linarith [Nat.lt_floor_add_one (d n*n)]
  · filter_upwards [eventually_gt_atTop 0,h.eventually_const_lt hc] with n hn hd
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)

theorem size_mean (n : ℕ) (x : ℝ) :
    ((univ : Finset (Point n)).card:ℝ)*(x/n) = x*n := by
  simp only [card_univ,Point,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  by_cases hn : n = 0
  · simp [hn]
  · field_simp; ring

theorem shift_ratio (hc : 0 < c) (h : Tendsto d atTop (𝓝 c)) (a : ℝ) :
    Tendsto (fun n => (univ : Finset (Point n)).card * (shift d a n / n) / sample d n)
      atTop (𝓝 1) := by
  have ht := (shift_limit h a).div (sample_limit hc h) hc.ne'
  rw [div_self hc.ne'] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [size_mean,Pi.div_apply,div_div_eq_mul_div]

theorem penalty_formula (hn : 0 < n) (m : ℕ) (x : ℝ) :
    penalty m (radius n * n) (x*n) =
      2*((m:ℝ)/n)*(3*x^2+x/n) / (n:ℝ)^(1/2:ℝ) := by
  have hp : (0:ℝ) < n := by positivity
  have he : ((n:ℝ)^(1/8:ℝ))^4 = (n:ℝ)^(1/2:ℝ) := by
    rw [← Real.rpow_mul_natCast hp.le]; norm_num
  have hs : ((n:ℝ)^(1/2:ℝ))^2 = (n:ℝ) := by
    rw [← Real.rpow_mul_natCast hp.le]; norm_num
  rw [penalty,radius,mul_pow,div_pow,he,one_pow]
  field_simp
  linear_combination 2*m*(3*(x*n)^2+x*n)*(n:ℝ)^2 * hs

theorem shift_penalty (hc : 0 < c) (h : Tendsto d atTop (𝓝 c)) (a : ℝ) :
    Tendsto (fun n => penalty (sample d n) (radius n * n)
      ((univ : Finset (Point n)).card * (shift d a n / n))) atTop (𝓝 0) := by
  have ha := shift_limit h a
  have ht := (((sample_limit hc h).const_mul 2).mul
    (((ha.pow 2).const_mul 3).add (ha.div_atTop tendsto_natCast_atTop_atTop))).div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [size_mean,penalty_formula hn]
  rfl

theorem radius_size (hn : 0 < n) : 1 ≤ radius n * n := by
  have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [radius,div_mul_eq_mul_div,one_mul,one_le_div (by positivity)]
  exact (Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (1/8:ℝ) ≤ 1)).trans_eq
    (Real.rpow_one _)

theorem grid_bracket (hc : 0 < c) (h : Tendsto d atTop (𝓝 c)) :
    Bracket (fun n => (univ : Finset (Point n))) (sample d)
      (fun n => shift d (-2) n / n) (fun n => shift d 2 n / n) (fun n => radius n*n) := by
  refine ⟨?_,shift_ratio hc h _,shift_ratio hc h _,shift_penalty hc h _,shift_penalty hc h _⟩
  have hl := shift_limit h (-2)
  have hr := shift_limit h 2
  have hu := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop 0,h.eventually_const_lt hc,
    hl.eventually_const_lt hc,hr.eventually_const_lt hc,
    (hl.div_atTop hu).eventually_lt_const zero_lt_one,
    (hr.div_atTop hu).eventually_lt_const zero_lt_one,
    (sample_limit hc h).eventually_const_lt hc] with n hn hd h₁ h₂ h₃ h₄ h₅
  have hpos : (0:ℝ) < sample d n := by
    simpa using (lt_div_iff₀ (show (0:ℝ) < n by positivity)).mp h₅
  have hs := radius_size hn
  have hb : 0 < radius n*n := by linarith
  have he : (sample d n:ℝ) ≤ d n*n := Nat.floor_le (by positivity)
  have ha : d n*n < (sample d n:ℝ)+1 := Nat.lt_floor_add_one _
  have hx : (sample d n:ℝ) + radius n*n ≤
      (univ : Finset (Point n)).card * (shift d 2 n/n) := by
    rw [size_mean,shift]
    linarith
  refine ⟨by exact_mod_cast hpos,?_,hb,⟨by positivity,h₃.le⟩,⟨by positivity,h₄.le⟩,?_,hx⟩
  · have hy := mul_le_of_le_one_right
      (Nat.cast_nonneg (α := ℝ) (univ : Finset (Point n)).card) h₄.le
    exact_mod_cast ((le_add_of_nonneg_right hb.le).trans (hx.trans hy))
  · rw [size_mean,shift]
    linarith

end
end Conditioning.Square
