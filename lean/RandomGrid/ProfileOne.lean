import RandomGrid.RawMass
import RandomGrid.ProfileEnergy

/-! The line profile has mean one separately on every axis. Sampling
the levels of one direction suffices to normalize the whole grid. -/
namespace RandomGrid.Directions
open Real MeasureTheory Finset Filter
noncomputable section

variable {n : ℕ} {δ B K : ℝ} {μ : Measure Box} [IsProbabilityMeasure μ] {f : Plane → ℝ}

theorem Interior.profile_one (hf : Interior μ f) (l : Label) {y : ℝ}
    (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
    (∫ z in (-1:ℝ)..1, profile f l y z)/2 = 1 := by
  let a : Axis := (l,⟨y,hy⟩)
  have he := hf.planeLaw.height a (measurable_const (a := (1:ENNReal)))
  simp only [lintegral_const,measure_univ,mul_one,one_mul,hf.profile_mass] at he
  obtain ⟨_,_,ht⟩ := hf.profile_regular
  have hc : Continuous (fun z : Height => evaluate (profile f) (a,z)) :=
    ht.continuous_eval.comp (continuous_const.prodMk continuous_id)
  have hi := hc.integrable_of_hasCompactSupport (μ := heights) (HasCompactSupport.of_compactSpace _)
  have hn : 0 ≤ᶠ[ae heights] (fun z : Height => evaluate (profile f) (a,z)) :=
    Eventually.of_forall (fun z => (ht.eval_range _).1)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at he
  have hh := congrArg ENNReal.toReal he.symm
  rw [ENNReal.toReal_one,ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)] at hh
  rw [← height_integral]
  exact hh

theorem Interior.ideal_sum (hf : Interior μ f) (ht : Admissible (profile f) B K)
    (hn : 0 < n) (d : Normal n δ) :
    |(∑ k ∈ Finset.range (count d), idealMass f d k) - 1| ≤ 2*K/count d := by
  have hp : 0 < count d := by unfold count; have := high_pos d; positivity
  have hy := slope_range d
  let g := profile f d.1 (slopeY d)
  have hl : ∀ x ∈ Set.Icc (-1:ℝ) 1, ∀ z ∈ Set.Icc (-1:ℝ) 1, |g x-g z| ≤ K*|x-z| := by
    intro x hx z hz
    simpa only [sub_self,abs_zero,zero_add] using ht.diff d.1 _ hy _ hx _ hy _ hz
  have hg : LipschitzOnWith ⟨K,ht.lip⟩ g (Set.Icc (-1:ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx z hz
    simpa only [Real.dist_eq] using hl x hx z hz
  have hq := quadrature hg.continuousOn ht.lip hl hp (location d)
    (fun k _ => node_cell hn (high_pos d) (low d) _ _ k)
  unfold g at hq
  rw [hf.profile_one d.1 hy,mul_one] at hq
  simp only [idealMass,← sum_div]
  rw [div_sub_one (by positivity : (count d:ℝ) ≠ 0),abs_div,abs_of_pos (by positivity : (0:ℝ)<count d)]
  exact div_le_div_of_nonneg_right hq (by positivity)

theorem full_window {h j : ℕ} (hn : 0 < n) :
    (h,j) ∈ window n 0 ↔ 0 < j ∧ j < h ∧ h.Coprime j ∧ h ≤ n := by
  rw [mem_window,zero_mul,exp_zero,mul_zero,sub_zero,one_mul,logN,exp_log (by positivity)]
  norm_cast
  omega

def shortNormal (hn : 2 ≤ n) : Normal n 0 :=
  ((false,false),⟨(2,1),(full_window (by omega : 0 < n)).mpr
    ⟨by decide,by decide,by decide,hn⟩⟩)

theorem short_count (hn : 2 ≤ n) : count (shortNormal hn) = n*3 := rfl

end
end RandomGrid.Directions
