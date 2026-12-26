import JointDefect

/-! Uniform finite-size estimate and factorial moments for moving regions. -/
namespace Conditioning.Square
open Finset Real RandomGrid RandomGrid.Scan Decouple
noncomputable section
open scoped Classical

variable {n : ℕ} {x y z : Point n} {I : Finset (Point n)} {p C : ℝ}

open Conditioning.Factorial Filter Topology
variable {c d : ℝ}

def momentRate (k n : ℕ) (c C : ℝ) :=
  (((k:ℝ)+1)*((k:ℝ)^2+momentCost k C*k*(9*C+81*C^3))+(k:ℝ)^2) *
    (C * scaleBound C) * ((log (n:ℝ)+1)^2 / (n:ℝ)^((6/π^2)*c^2))

theorem moment_rate_bound (k : ℕ) (hn : 0 < n) (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C) :
    ((k:ℝ)+1)*(peakSite n c C * ((k:ℝ)^2*n + momentCost k C * (k * errorRow n (d/n)))) +
      (k:ℝ)^2 * peakSite n c C ≤ momentRate k n c C := by
  have hp := hc.trans_le hd
  have hb := hp.trans_le hC
  have hs : 0 < scaleBound C := Real.exp_pos _
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have ht : 1 ≤ (log (n:ℝ)+1)^2 := by nlinarith
  have hh := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n) ht
  have hv : 0 ≤ momentCost k C := by unfold momentCost; positivity
  have hm : 0 ≤ peakSite n c C := by unfold peakSite; positivity
  have h₁ := add_le_add (mul_le_mul_of_nonneg_left hh (sq_nonneg (k:ℝ)))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (error_row_bound hn hp.le hC)
      (Nat.cast_nonneg k)) hv)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hm)
    (show 0 ≤ (k:ℝ)+1 by positivity)
  have h₃ := le_mul_of_one_le_right (mul_nonneg (sq_nonneg (k:ℝ)) hm)
    ((show (1:ℝ) ≤ n by exact_mod_cast hn).trans hh)
  refine (add_le_add h₂ h₃).trans_eq ?_
  unfold peakSite momentRate
  field_simp
  ring

theorem regional_moment_bound (R : Finset (Point n)) (k : ℕ) (hn : 0 < n)
    (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2) :
    |regionMoment R (d/n) (k+1) - regionMean R (d/n)^(k+1)| ≤
      momentRate k n c C * regionMean R (d/n)^k := by
  have hp := hc.trans_le hd
  have hb := hp.trans_le hC
  have hs : 0 < scaleBound C := Real.exp_pos _
  have hm : 0 ≤ peakSite n c C := by unfold peakSite; positivity
  have he : d/n*(n:ℝ) ≤ C := by rw [div_mul_cancel₀ _ (by positivity)]; exact hC
  have ht : 0 < d/n := by positivity
  have hq (x : Point n) := (siteProb_pos x ht hu).le
  have hw (x : Point n) := site_bound x hc hd hC hu
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hr : 0 ≤ errorRow n (d/n) := by unfold errorRow rowBound; positivity
  rw [moment_expansion,region_mean]
  refine (transfer R hq hw hm k (fun I => jointMass I (d/n)) (charge (d/n) k C)
    (D := peakSite n c C * ((k:ℝ)^2*n + momentCost k C * (k * errorRow n (d/n))))
    (by unfold momentCost; positivity)
    (fun _ hi => joint_defect (mem_powersetCard.mp hi).2 ht hu he)
    (fun U hi => charge_row R U (mem_powersetCard.mp hi).2 ht.le hb.le hm hw)).trans ?_
  exact mul_le_mul_of_nonneg_right (moment_rate_bound k hn hc hd hC)
    (pow_nonneg (sum_nonneg fun x _ => hq x) _)

theorem moment_rate_zero (k : ℕ) (hc : 0 < c) (C : ℝ) :
    Tendsto (fun n => momentRate k n c C) atTop (𝓝 0) := by
  let r := (6/π^2)*c^2/2
  have hr : 0 < r := by have := Real.pi_pos; unfold r; positivity
  have hl : Tendsto (fun n : ℕ => log (n:ℝ)/(n:ℝ)^r) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => 1/(n:ℝ)^r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop)
  have h := ((hl.add hh).pow 2).const_mul
    ((((k:ℝ)+1)*((k:ℝ)^2+momentCost k C*k*(9*C+81*C^3))+(k:ℝ)^2)*(C * scaleBound C))
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← one_div,← add_div,div_pow,sq ((n:ℝ)^r),← Real.rpow_add (by positivity),
    show r+r = 6/π^2*c^2 by unfold r; ring]
  rfl

theorem regional_moments_along {N : ℕ → ℕ} (ht : Tendsto N atTop atTop)
    {a : ℕ → ℝ} {μ : ℝ} (hc : 0 < c)
    (hd : ∀ᶠ n in atTop, a n ∈ Set.Icc c C) (R : ∀ n, Finset (Point (N n)))
    (hm : Tendsto (fun n => regionMean (R n) (a n/N n)) atTop (𝓝 μ)) (k : ℕ) :
    Tendsto (fun n => regionMoment (R n) (a n/N n) k) atTop (𝓝 (μ^k)) := by
  cases k with
  | zero => simp only [regionMoment,Nat.descFactorial_zero,Nat.cast_one,one_mul,
      bern_total,pow_zero,tendsto_const_nhds]
  | succ k =>
    have hu : Tendsto (fun n : ℕ => C/N n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)
    have h := ((moment_rate_zero k hc C).comp ht).mul (hm.pow k)
    rw [zero_mul] at h
    have he : Tendsto (fun n => regionMoment (R n) (a n/N n) (k+1) -
        regionMean (R n) (a n/N n)^(k+1)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
        (Eventually.of_forall fun n => norm_nonneg _) ?_
      filter_upwards [ht.eventually (eventually_gt_atTop 0),hd,
        hu.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with n hn ha hcn
      rw [Real.norm_eq_abs]
      exact regional_moment_bound _ k hn hc ha.1 ha.2
        ((div_le_div_of_nonneg_right ha.2 (by positivity)).trans hcn.le)
    simpa only [sub_add_cancel,zero_add] using he.add (hm.pow (k+1))

theorem regional_moments {a : ℕ → ℝ} {μ : ℝ} (hc : 0 < c)
    (hd : ∀ᶠ n in atTop, a n ∈ Set.Icc c C) (R : ∀ n, Finset (Point n))
    (hm : Tendsto (fun n => regionMean (R n) (a n/n)) atTop (𝓝 μ)) (k : ℕ) :
    Tendsto (fun n => regionMoment (R n) (a n/n) k) atTop (𝓝 (μ^k)) :=
  regional_moments_along tendsto_id hc hd R hm k

end
end Conditioning.Square
