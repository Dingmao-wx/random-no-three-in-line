import RandomGrid.Midpoint

/-! All minimizers have exactly the same labelled projections. -/
namespace RandomGrid.Directions
open Real MeasureTheory Filter
noncomputable section

theorem eq_of_mid_cube {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : ((a+b)/2)^3 = (a^3+b^3)/2) : a = b := by
  by_contra h
  have hp : 0 < a+b := by
    rcases lt_or_gt_of_ne h with h'|h' <;> linarith
  linarith only [he,mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr h))]

theorem minimum_finite : minimumEnergy ≠ ⊤ := by
  obtain ⟨μ,_,hf,hm,_⟩ := energy_minimizer
  rwa [← hm]

variable {μ ν : Measure Box} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem minimizer_density (hu : J μ = minimumEnergy) (hv : J ν = minimumEnergy) :
    density μ =ᵐ[xi] density ν := by
  have h₁ : J μ ≠ ⊤ := hu.trans_ne minimum_finite
  have h₂ : J ν ≠ ⊤ := hv.trans_ne minimum_finite
  have hi := mid_integrable h₁ h₂
  have hj : Integrable (fun s => (density μ s^3+density ν s^3)/2) xi :=
    (((J_finite.mp h₁).2.add (J_finite.mp h₂).2).div_const 2)
  have hl : (fun s => mid μ ν s ^ 3) ≤ᵐ[xi] (fun s => (density μ s^3+density ν s^3)/2) :=
    Eventually.of_forall (mid_le μ ν)
  have he : (∫ s, mid μ ν s^3 ∂xi) = ∫ s, (density μ s^3+density ν s^3)/2 ∂xi := by
    apply le_antisymm (integral_mono_ae hi hj hl)
    rw [integral_div,integral_add (J_finite.mp h₁).2 (J_finite.mp h₂).2]
    change (cubeIntegral μ+cubeIntegral ν)/2 ≤ _
    rw [← J_real h₁,← J_real h₂,hu,hv,add_self_div_two]
    exact le_of_mul_le_mul_left (mid_lower h₁ h₂) constant_pos
  filter_upwards [(integral_eq_iff_of_ae_le hi hj hl).mp he] with s hs
  exact eq_of_mid_cube (density_nn _ _) (density_nn _ _) hs

theorem minimizer_projection (hu : J μ = minimumEnergy) (hv : J ν = minimumEnergy) :
    rho μ = rho ν := by
  have ha := (J_finite.mp (hu.trans_ne minimum_finite)).1
  have hb := (J_finite.mp (hv.trans_ne minimum_finite)).1
  have he : (rho μ).rnDeriv xi =ᵐ[xi] (rho ν).rnDeriv xi := by
    filter_upwards [minimizer_density hu hv,(rho μ).rnDeriv_lt_top xi,
      (rho ν).rnDeriv_lt_top xi] with s hs h₁ h₂
    exact (ENNReal.toReal_eq_toReal_iff' h₁.ne h₂.ne).mp hs
  exact (Measure.withDensity_rnDeriv_eq _ _ ha).symm.trans
    ((withDensity_congr_ae he).trans (Measure.withDensity_rnDeriv_eq _ _ hb))

end
end RandomGrid.Directions
