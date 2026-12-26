import ShortLift
import ScoreGrid

/-! Uniform variance and arbitrarily large fixed amplification. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple Stein
noncomputable section
open scoped Classical
variable {n : ℕ} {p c C d μ : ℝ} {x y : Point n} (K : ℕ)

theorem total_lift (hk : 0 < K) (hn : K ≤ n)
    (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) :
    regionMean (univ : Finset (Point n)) (d/n) * liftFloor K c C ≤
      (longScore (K^2) n).total (d/n) := by
  rw [region_mean,sum_mul,long_total]
  exact sum_le_sum fun x _ => lift_lower K x hk hn hc hd hC hu

theorem lift_unbounded (hc : 0 < c) (C : ℝ) :
    Tendsto (fun k : ℕ => liftFloor k c C) atTop atTop := by
  have ht : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh := (ht.const_mul_atTop (by positivity : (0:ℝ) < 6/π^2)).const_mul_atTop
    (by positivity : 0 < c^2)
  have hs : Tendsto (fun k : ℕ => c^2 * (6/π^2 * log (k:ℝ)) - 12*C^2 - 12*C^3)
      atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [hh.eventually_ge_atTop (a + 12*C^2 + 12*C^3)] with k hk
    linarith only [hk]
  exact Real.tendsto_exp_atTop.comp hs

def releaseRate (n : ℕ) (c C : ℝ) := C/n + liftCeiling K C * varRate n c C

theorem release_rate_zero (hc : 0 < c) (C : ℝ) :
    Tendsto (fun n => releaseRate K n c C) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [mul_zero,add_zero] using
    ht.add ((var_rate_zero hc C).const_mul (liftCeiling K C))

theorem release_variance (hn : 0 < n)
    (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) :
    (longScore K n).spread (d/n) ≤ (longScore K n).total (d/n) * releaseRate K n c C := by
  have h := hc.trans_le hd
  have hp : 0 < d/n := by positivity
  have hx : 0 < liftCeiling K C := Real.exp_pos _
  have hp' := h.trans_le hC
  have hh : 0 ≤ peakSite n c C := by
    have : 0 < scaleBound C := Real.exp_pos _
    unfold peakSite
    positivity
  have hb (x : Point n) : longProb K (d/n) x ≤ liftCeiling K C * peakSite n c C := by
    rw [mul_comm]
    exact (lift_upper K x h hC hu).trans
      (mul_le_mul_of_nonneg_right (site_bound x hc hd hC hu) hx.le)
  have hm : 0 ≤ (longScore K n).total (d/n) := by
    rw [long_total]
    exact sum_nonneg fun x _ => (long_positive K x hp hu).le
  have he : d/n*(n:ℝ) ≤ C := by rw [div_mul_cancel₀ _ (by positivity)]; exact hC
  refine (long_variance K hp hu he (mul_nonneg hx.le hh) hb).trans
    (mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hC (Nat.cast_nonneg _))
      ?_) hm)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (rate_bound hn hc hd hC) hx.le

end
end Conditioning.Square
