import GridMean

/-! Critical mean and extinction in independent sampling. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid
noncomputable section

variable {d : ℕ → ℝ} {v c C : ℝ}

def criticalC := Real.sqrt (1/(6/π^2))

def windowCoord (n : ℕ) (d : ℝ) :=
  (6/π^2)*d^2*log (n:ℝ) - log (n:ℝ) + log (log (n:ℝ)) + log (log (log (n:ℝ)))

def gridExpectation (n : ℕ) (d : ℝ) := regionMean (univ : Finset (Point n)) (d/n)

theorem critical_pos : 0 < criticalC := by
  have := Real.pi_pos
  unfold criticalC
  positivity

theorem mean_scale_window {n : ℕ} (hg : DeepGrid n) (d : ℝ) :
    meanScale n d = Real.exp (-(windowCoord n d)) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by linarith [hg.size])
  have h₁ : 0 < log (n:ℝ) := by linarith [hg.large]
  have h₂ : 0 < log (log (n:ℝ)) := show 0 < iterLog n by linarith [hg.iter]
  rw [meanScale,Real.rpow_def_of_pos hn,windowCoord,
    show -((6/π^2)*d^2*log (n:ℝ) - log (n:ℝ) + log (log (n:ℝ)) +
        log (log (log (n:ℝ)))) =
      log (n:ℝ)*(1-(6/π^2)*d^2) - log (widthScale n) by
        rw [widthScale,log_mul h₁.ne' h₂.ne']; ring,
    Real.exp_sub,Real.exp_log hg.width]

theorem window_parameter (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    Tendsto d atTop (𝓝 criticalC) := by
  have h : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh := tendsto_log_atTop.comp h
  have h₀ := log_small h
  have h₁ := (log_small hh).mul h₀
  have hA : (0:ℝ) < 6/π^2 := by have := Real.pi_pos; positivity
  have he := (((((hv.div_atTop h).add_const 1).sub h₀).sub h₁).div_const (6/π^2))
  rw [zero_add,mul_zero,sub_zero,sub_zero] at he
  have hs : Tendsto (fun n => d n ^ 2) atTop (𝓝 (1/(6/π^2))) := by
    apply he.congr'
    filter_upwards [deep_eventually] with n hg
    have hl : 0 < log (n:ℝ) := by linarith [hg.large]
    have hl' : 0 < log (log (n:ℝ)) := show 0 < iterLog n by linarith [hg.iter]
    simp only [Function.comp_apply,windowCoord]
    have := Real.pi_pos
    field_simp
    ring
  exact hs.sqrt.congr' (hd.mono fun _ hi => Real.sqrt_sq hi)

theorem mean_ratio_seq (hc : 0 < c) (hd : ∀ᶠ n in atTop, d n ∈ Set.Icc c C) :
    Tendsto (fun n => wholeRatio n (d n) / edgeK (d n)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [uniform_grid_mean hc C hε,hd] with n hn hdn
  rw [Real.dist_eq]
  exact hn _ hdn

theorem mean_recover {n : ℕ} (hg : DeepGrid n) {r : ℝ} (hr : 0 < r) :
    wholeRatio n r / edgeK r * edgeK r * meanScale n r = gridExpectation n r := by
  have hn : 0 < n := by linarith [hg.size]
  have hm : 0 < meanScale n r := div_pos (by positivity) hg.width
  rw [div_mul_cancel₀ _ (edgeK_pos hr).ne',wholeRatio,div_mul_cancel₀ _ hm.ne']
  rfl

theorem critical_mean (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hv : Tendsto (fun n => windowCoord n (d n)) atTop (𝓝 v)) :
    Tendsto (fun n => gridExpectation n (d n)) atTop
      (𝓝 (edgeK criticalC * Real.exp (-v))) := by
  have h := window_parameter hd hv
  have hb : ∀ᶠ n in atTop, d n ∈ Set.Icc (criticalC/2) (criticalC+1) := by
    filter_upwards [h.eventually_const_lt (show criticalC/2 < criticalC by linarith [critical_pos]),
      h.eventually_lt_const (show criticalC < criticalC+1 by linarith)] with n hl hu
    exact ⟨hl.le,hu.le⟩
  have hs : Tendsto (fun n => meanScale n (d n)) atTop (𝓝 (Real.exp (-v))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp hv.neg).congr'
      (deep_eventually.mono fun _ hg => (mean_scale_window hg _).symm)
  have hm := ((mean_ratio_seq (half_pos critical_pos) hb).mul
    (edgeK_tendsto critical_pos h)).mul hs
  rw [one_mul] at hm
  apply hm.congr'
  filter_upwards [deep_eventually,h.eventually_const_lt critical_pos] with n hg hn
  exact mean_recover hg hn

theorem vanishing_mean (hc : 0 < c) (hd : ∀ᶠ n in atTop, d n ∈ Set.Icc c C)
    (hz : Tendsto (fun n => meanScale n (d n)) atTop (𝓝 0)) :
    Tendsto (fun n => gridExpectation n (d n)) atTop (𝓝 0) := by
  have hp : Set.Icc c C ⊆ Set.Ioi 0 := fun _ hr => hc.trans_le hr.1
  obtain ⟨i,hi⟩ := hd.exists
  obtain ⟨r,_,hr⟩ := isCompact_Icc.exists_isMaxOn (show (Set.Icc c C).Nonempty from ⟨d i,hi⟩)
    (edgeK_continuous.mono hp)
  have hs : Tendsto (fun n => edgeK (d n) * meanScale n (d n)) atTop (𝓝 0) := by
    have hu := hz.const_mul (edgeK r)
    rw [mul_zero] at hu
    have hm : ∀ᶠ n in atTop, 0 ≤ meanScale n (d n) := by
      filter_upwards [deep_eventually] with n hg
      exact div_nonneg (by positivity) hg.width.le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [hm,hd] with n hn hdn
      exact mul_nonneg (edgeK_pos (hc.trans_le hdn.1)).le hn
    · filter_upwards [hm,hd] with n hn hdn
      exact mul_le_mul_of_nonneg_right (hr hdn) hn
  have h := (mean_ratio_seq hc hd).mul hs
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [deep_eventually,hd] with n hg hn
  rw [← mul_assoc,mean_recover hg (hc.trans_le hn.1)]

theorem bern_total {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    (∑ S ∈ (univ : Finset α).powerset, bernWeight univ p S) = 1 := by
  have h := Finset.prod_add (fun _ : α => p) (fun _ => 1-p) univ
  rw [show (∏ _ : α, (p + (1-p))) = 1 by simp] at h
  rw [h]
  apply sum_congr rfl
  intro S _
  rw [prod_const,prod_const,← Finset.compl_eq_univ_sdiff,Finset.card_compl,bernWeight,card_univ]

def voidMass (n : ℕ) (p : ℝ) :=
  ∑ S ∈ (univ : Finset (Point n)).powerset.filter (fun S => iso (triples n) S = ∅),
    bernWeight univ p S

theorem void_bounds {n : ℕ} {r : ℝ} (hp : 0 ≤ r/n) (hu : r/n ≤ 1) :
    1 - gridExpectation n r ≤ voidMass n (r/n) ∧ voidMass n (r/n) ≤ 1 := by
  have h (S : Finset (Point n)) : 0 ≤ bernWeight univ (r/n) S := by
    have := sub_nonneg.mpr hu
    unfold bernWeight
    positivity
  constructor
  · rw [sub_le_iff_le_add,← bern_total (α := Point n) (r/n),voidMass,sum_filter,
      gridExpectation,regionMean,← sum_add_distrib]
    apply sum_le_sum
    intro S _
    rw [univ_inter]
    split
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (h _))
    · rename_i hs
      rw [zero_add]
      have hcard : 1 ≤ (iso (triples n) S).card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      exact le_mul_of_one_le_left (h _) (by exact_mod_cast hcard)
  · rw [← bern_total (α := Point n) (r/n)]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => h _)

theorem bernoulli_extinction (hc : 0 < c) (hd : ∀ᶠ n in atTop, d n ∈ Set.Icc c C)
    (hz : Tendsto (fun n => meanScale n (d n)) atTop (𝓝 0)) :
    Tendsto (fun n => voidMass n (d n/n)) atTop (𝓝 1) := by
  have hu : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h : ∀ᶠ n in atTop, 1 - gridExpectation n (d n) ≤ voidMass n (d n/n) ∧
      voidMass n (d n/n) ≤ 1 := by
    filter_upwards [hd,hu.eventually_lt_const zero_lt_one] with n hn hcn
    exact void_bounds (div_nonneg (hc.le.trans hn.1) (by positivity))
      ((div_le_div_of_nonneg_right hn.2 (by positivity)).trans hcn.le)
  have hl := (vanishing_mean hc hd hz).const_sub 1
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (h.mono fun _ hi => hi.1) (h.mono fun _ hi => hi.2)

end
end Conditioning.Square
