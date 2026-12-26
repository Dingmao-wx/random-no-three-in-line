import PencilCovariance

/-! Uniform equidispersion on deterministic regions, including moving regions. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple
noncomputable section
open scoped Classical

variable {n : ℕ} {x y z : Point n} {I : Finset (Point n)} {p C : ℝ}

variable {c d ε : ℝ}

def peakSite (n : ℕ) (c C : ℝ) := C/n * (scaleBound C / (n:ℝ)^((6/π^2)*c^2))

theorem site_bound (x : Point n) (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) :
    siteProb (d/n) x ≤ peakSite n c C := by
  have hn : 0 < n := Nat.zero_lt_of_lt x.1.isLt
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp := hc.trans_le hd
  have hpos := product_pos (by positivity : 0 ≤ d/n) hu x
  apply mul_le_mul (div_le_div_of_nonneg_right hC (Nat.cast_nonneg _)) _ hpos.le
    (div_nonneg (hp.le.trans hC) (Nat.cast_nonneg _))
  rw [le_div_iff₀ (by positivity),mul_comm]
  have he := siteScale_bound x hp.le hC hu
  have h : siteScale d x ≤ scaleBound C := (le_abs_self _).trans
    (he.trans (mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))))
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hh
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hd 2) (by have := Real.pi_pos; positivity)))
      hpos.le).trans h

theorem error_row_bound (hn : 0 < n) (hd : 0 ≤ d) (hC : d ≤ C) :
    errorRow n (d/n) ≤ (n:ℝ) * (9*C + 81*C^3) * (log (n:ℝ)+1)^2 := by
  have hh : 0 ≤ log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hm : 0 ≤ rowBound n := by unfold rowBound; positivity
  have h₁ := div_le_div_of_nonneg_right hC (Nat.cast_nonneg (α := ℝ) n)
  have hp := hd.trans hC
  unfold errorRow
  refine (add_le_add (mul_le_mul_of_nonneg_right h₁ hm)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ 3) (sq_nonneg _))).trans ?_
  unfold rowBound
  have h₂ : (C/n)*(9*(log (n:ℝ)+1)*(n:ℝ)^2) = 9*C*n*(log (n:ℝ)+1) := by field_simp; ring
  have h₃ : (C/n)^3*(9*(log (n:ℝ)+1)*(n:ℝ)^2)^2 =
      81*C^3*n*(log (n:ℝ)+1)^2 := by field_simp; ring
  rw [h₂,h₃]
  have he : log (n:ℝ)+1 ≤ (log (n:ℝ)+1)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 9*C*n by positivity)]

def varCost (C : ℝ) := C * scaleBound C * (1 + covCost C * (9*C + 81*C^3))

def varRate (n : ℕ) (c C : ℝ) :=
  varCost C * ((log (n:ℝ)+1)^2 / (n:ℝ)^((6/π^2)*c^2))

theorem rate_bound (hn : 0 < n) (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C) :
    peakSite n c C * (1 + covCost C * errorRow n (d/n)) ≤ varRate n c C := by
  have hp := hc.trans_le hd
  have hb := hp.trans_le hC
  have hv := covCost_pos hb.le
  have hs : 0 < scaleBound C := Real.exp_pos _
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hh : 1 ≤ (n:ℝ)*(log (n:ℝ)+1)^2 :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (by nlinarith)
  have hm : 0 ≤ peakSite n c C := by unfold peakSite; positivity
  refine (mul_le_mul_of_nonneg_left
    (add_le_add hh (mul_le_mul_of_nonneg_left (error_row_bound hn hp.le hC) hv.le)) hm).trans_eq ?_
  unfold peakSite varRate varCost
  field_simp
  ring

theorem regional_bound (R : Finset (Point n)) (hn : 0 < n)
    (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) :
    |regionVariance R (d/n) - regionMean R (d/n)| ≤ regionMean R (d/n) * varRate n c C := by
  have hp := hc.trans_le hd
  have hb := hp.trans_le hC
  have hdn : 0 < d/n := by positivity
  have hm : 0 ≤ regionMean R (d/n) := by
    rw [region_mean]
    exact sum_nonneg fun x _ => (siteProb_pos x hdn hu).le
  have hs : 0 < scaleBound C := Real.exp_pos _
  have he : d/n*(n:ℝ) ≤ C := by rw [div_mul_cancel₀ _ (by positivity)]; exact hC
  exact (region_var_error R hdn hu he (by unfold peakSite; positivity)
    (fun x => site_bound x hc hd hC hu)).trans
      (mul_le_mul_of_nonneg_left (rate_bound hn hc hd hC) hm)

theorem var_rate_zero (hc : 0 < c) (C : ℝ) :
    Tendsto (fun n => varRate n c C) atTop (𝓝 0) := by
  let r := (6/π^2)*c^2/2
  have hr : 0 < r := by have := Real.pi_pos; unfold r; positivity
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)/(n:ℝ)^r) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => 1/(n:ℝ)^r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop)
  have h := ((hl.add hh).pow 2).const_mul (varCost C)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← one_div,← add_div,div_pow,sq ((n:ℝ)^r),← Real.rpow_add (by positivity),
    show r+r = 6/π^2*c^2 by unfold r; ring]
  rfl

theorem uniform_regional_variance (hc : 0 < c) (C : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C, ∀ R : Finset (Point n),
      |regionVariance R (d/n) - regionMean R (d/n)| ≤ ε * regionMean R (d/n) := by
  have hu : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,(var_rate_zero hc C).eventually_lt_const hε,
    hu.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hn hr hcn d hd R
  have he := (div_le_div_of_nonneg_right hd.2 (Nat.cast_nonneg (α := ℝ) n)).trans hcn.le
  rw [mul_comm ε]
  refine (regional_bound R hn hc hd.1 hd.2 he).trans (mul_le_mul_of_nonneg_left hr.le ?_)
  have hp := hc.trans_le hd.1
  rw [region_mean]
  exact sum_nonneg fun x _ => (siteProb_pos x (by positivity) he).le

end
end Conditioning.Square
