import RandomGrid.MeasurableTest
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! A finite dual bound excludes singular mass. Then it tests every
bounded truncation of the Radon–Nikodym derivative. -/
namespace RandomGrid.Directions
open Real MeasureTheory Filter Set
noncomputable section

variable {μ : Measure Box} [IsProbabilityMeasure μ] {c : ℝ}

theorem constant_pos : 0 < constant := by unfold constant; positivity

theorem EnergyLE.ac (h : EnergyLE μ c) : rho μ ≪ xi := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  by_contra hn
  have hp : 0 < (rho μ).real s := ENNReal.toReal_pos hn (measure_ne_top _ _)
  let D := 3*constant*(rho μ).real s
  have ha := constant_pos
  have hd : 0 < D := by unfold D; positivity
  let t := max 1 (c/D+1)
  have ht : 1 ≤ t := le_max_left _ _
  have ht' : 0 ≤ t := zero_le_one.trans ht
  let f := s.indicator (fun _ => t)
  have hf : Measurable f := measurable_const.indicator hs
  have hr (x : Screen) : f x ∈ Icc 0 t := by
    by_cases hx : x ∈ s
    · simpa [f,hx] using ht'
    · simpa [f,hx] using ht'
  have he (k : ℕ) (hk : k ≠ 0) : (fun x => f x ^ k) = s.indicator (fun _ => t^k) := by
    funext x
    by_cases hx : x ∈ s <;> simp [f,hx,zero_pow hk]
  have hh := h.measurable ht' hf hr
  unfold dualValue at hh
  rw [he 2 (by decide),he 3 (by decide),integral_indicator_const _ hs,
    integral_indicator_const _ hs,smul_eq_mul,smul_eq_mul,show xi.real s = 0 by simp [Measure.real,hz]] at hh
  have hlt : c/D < t := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hl := mul_le_mul_of_nonneg_left (show t ≤ t^2 by nlinarith) hd.le
  have hu := (div_lt_iff₀ hd).mp hlt
  unfold D at hl hu
  linarith only [hh,hl,hu]

def density (μ : Measure Box) (s : Screen) := ((rho μ).rnDeriv xi s).toReal

theorem density_nn (μ : Measure Box) (s : Screen) : 0 ≤ density μ s := ENNReal.toReal_nonneg

theorem density_measurable (μ : Measure Box) : Measurable (density μ) :=
  ((rho μ).measurable_rnDeriv xi).ennreal_toReal

theorem density_integral (ha : rho μ ≪ xi) (g : Screen → ℝ) :
    (∫ s, g s ∂rho μ) = ∫ s, density μ s * g s ∂xi := by
  have hh := integral_withDensity_eq_integral_toReal_smul
    ((rho μ).measurable_rnDeriv xi) ((rho μ).rnDeriv_lt_top xi) g
  rw [Measure.withDensity_rnDeriv_eq _ _ ha] at hh
  exact hh

end
end RandomGrid.Directions
