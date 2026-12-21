import RandomGrid.PrimalMinimum

/-! Cubic homogeneity, including singular projection measures. -/
namespace RandomGrid.Directions
open MeasureTheory Real
open scoped NNReal ENNReal
noncomputable section
variable (μ : Measure Box) [IsProbabilityMeasure μ] (a : ℝ≥0)

theorem rho_scale : rho (a • μ) = a • rho μ := by
  have he : angles.prod (a • μ) = a • (angles.prod μ) := by
    ext s hs
    rw [Measure.prod_apply hs,Measure.smul_apply,Measure.prod_apply hs]
    simp only [Measure.smul_apply,ENNReal.smul_def,smul_eq_mul]
    exact lintegral_const_mul' _ _ ENNReal.coe_ne_top
  rw [rho,he,Measure.map_smul,rho]

theorem density_scale :
    ∀ᵐ z ∂xi, density (a • μ) z = (a:ℝ)*density μ z := by
  filter_upwards [Measure.rnDeriv_smul_left (rho μ) xi a] with z hz
  rw [density,density,rho_scale,hz]
  simp [ENNReal.smul_def,ENNReal.toReal_mul]

theorem energy_scale (ha : a ≠ 0) : J (a • μ) = (a:ℝ≥0∞)^3*J μ := by
  have h₀ : (a:ℝ≥0∞) ≠ 0 := by exact_mod_cast ha
  have he : rho (a • μ) ≪ xi ↔ rho μ ≪ xi := by
    rw [rho_scale]
    constructor
    · intro h s hs
      have hh := h hs
      rw [Measure.smul_apply,ENNReal.smul_def,smul_eq_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left h₀
    · intro h s hs
      rw [Measure.smul_apply,h hs,smul_zero]
  unfold J
  rw [he]
  split
  · rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)]
    apply lintegral_congr_ae
    filter_upwards [density_scale μ a] with z hz
    rw [hz,mul_pow,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity)]
    simp
  · rw [ENNReal.mul_top (pow_ne_zero _ h₀)]

end
end RandomGrid.Directions
