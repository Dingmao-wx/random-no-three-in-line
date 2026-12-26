import RegionalVariance

/-! Relative concentration on moving regions and the full Bernoulli grid. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple
noncomputable section
open scoped Classical

variable {n : ℕ} {x y z : Point n} {I : Finset (Point n)} {p C : ℝ}

variable {c ε : ℝ} {d : ℕ → ℝ}

def deviationMass (R : Finset (Point n)) (p ε : ℝ) :=
  ∑ s ∈ (univ : Finset (Point n)).powerset.filter
    (fun s => ε * regionMean R p ≤ |((R ∩ iso (triples n) s).card:ℝ) - regionMean R p|),
    bernWeight univ p s

theorem chebyshev_region (R : Finset (Point n)) (hp : 0 ≤ p) (hu : p ≤ 1) (hε : 0 < ε)
    (hm : 0 < regionMean R p) :
    0 ≤ deviationMass R p ε ∧
    deviationMass R p ε * (ε * regionMean R p)^2 ≤ regionVariance R p := by
  have hq := sub_nonneg.mpr hu
  have h (s : Finset (Point n)) : 0 ≤ bernWeight univ p s := by unfold bernWeight; positivity
  refine ⟨sum_nonneg (fun _ _ => h _),?_⟩
  rw [deviationMass,regionVariance,sum_filter,sum_mul]
  apply sum_le_sum
  intro s _
  split
  · rename_i he
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (h s)
    simpa only [sq_abs] using pow_le_pow_left₀ (mul_pos hε hm).le he 2
  · rw [zero_mul]
    exact mul_nonneg (sq_nonneg _) (h s)

theorem moving_concentration (hc : 0 < c) (hd : ∀ᶠ n in atTop, d n ∈ Set.Icc c C)
    (R : ∀ n, Finset (Point n)) (hε : 0 < ε)
    (hm : Tendsto (fun n => regionMean (R n) (d n/n)) atTop atTop) :
    Tendsto (fun n => deviationMass (R n) (d n/n) ε) atTop (𝓝 0) := by
  have hu : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n => (2/ε^2) / regionMean (R n) (d n/n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hm
  have h : ∀ᶠ n in atTop, 0 ≤ deviationMass (R n) (d n/n) ε ∧
      deviationMass (R n) (d n/n) ε ≤ (2/ε^2)/regionMean (R n) (d n/n) := by
    filter_upwards [hd,hu.eventually_lt_const zero_lt_one,hm.eventually_gt_atTop 0,
      uniform_regional_variance hc C zero_lt_one] with n hn hcn hmn hv
    have hpn := (div_le_div_of_nonneg_right hn.2 (Nat.cast_nonneg (α := ℝ) n)).trans hcn.le
    obtain ⟨hl,hr⟩ := chebyshev_region _ (div_nonneg (hc.le.trans hn.1) (by positivity)) hpn hε hmn
    have he := (abs_le.mp (hv _ hn (R n))).2
    refine ⟨hl,?_⟩
    rw [le_div_iff₀ hmn,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hmn
    linarith only [hr,he]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (h.mono fun _ hi => hi.1) (h.mono fun _ hi => hi.2)

theorem growing_mean (hc : 0 < c) (hd : ∀ᶠ n in atTop, d n ∈ Set.Icc c C)
    (hz : Tendsto (fun n => meanScale n (d n)) atTop atTop) :
    Tendsto (fun n => gridExpectation n (d n)) atTop atTop := by
  have hp : Set.Icc c C ⊆ Set.Ioi 0 := fun _ hr => hc.trans_le hr.1
  obtain ⟨i,hi⟩ := hd.exists
  obtain ⟨r,hr,hmin⟩ := isCompact_Icc.exists_isMinOn (show (Set.Icc c C).Nonempty from ⟨d i,hi⟩)
    (edgeK_continuous.mono hp)
  have hk := edgeK_pos (show 0 < r from hp hr)
  have h₁ := (mean_ratio_seq hc hd).pos_mul_atTop zero_lt_one hz
  have h₂ := h₁.const_mul_atTop hk
  apply tendsto_atTop_mono' _ _ h₂
  filter_upwards [hd,h₁.eventually_gt_atTop 0,deep_eventually] with n hn hpos hg
  have hh := mul_le_mul_of_nonneg_right (hmin hn) hpos.le
  refine hh.trans_eq ?_
  rw [← mul_assoc,mul_comm (edgeK _),mean_recover hg (hc.trans_le hn.1)]

theorem bernoulli_concentration (hc : 0 < c) (hd : ∀ᶠ n in atTop, d n ∈ Set.Icc c C)
    (hz : Tendsto (fun n => meanScale n (d n)) atTop atTop) (hε : 0 < ε) :
    Tendsto (fun n => deviationMass (univ : Finset (Point n)) (d n/n) ε) atTop (𝓝 0) :=
  moving_concentration hc hd (fun _ => univ) hε (growing_mean hc hd hz)

end
end Conditioning.Square
