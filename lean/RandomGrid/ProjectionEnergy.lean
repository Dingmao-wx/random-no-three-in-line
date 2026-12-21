import RandomGrid.Truncation

/-! The extended projection energy and the dual formula (1), expressed
via all finite real upper bounds so that infinite energies are covered. -/
namespace RandomGrid.Directions
open Real MeasureTheory Filter Set
noncomputable section
open scoped Classical

def J (μ : Measure Box) : ENNReal :=
  if rho μ ≪ xi then ∫⁻ s, ENNReal.ofReal (density μ s ^ 3) ∂xi else ⊤

variable {μ : Measure Box} {c : ℝ}

theorem J_finite : J μ ≠ ⊤ ↔ rho μ ≪ xi ∧ Integrable (fun s => density μ s ^ 3) xi := by
  unfold J
  split
  next ha =>
    rw [and_iff_right ha]
    exact lintegral_ofReal_ne_top_iff_integrable
      ((density_measurable μ).pow_const 3).aestronglyMeasurable
      (Eventually.of_forall (fun s => pow_nonneg (density_nn μ s) 3))
  next ha => simp [ha]

theorem J_real (hf : J μ ≠ ⊤) : (J μ).toReal = cubeIntegral μ := by
  obtain ⟨ha,hi⟩ := J_finite.mp hf
  have hh : 0 ≤ᶠ[ae xi] (fun s => density μ s ^ 3) :=
    Eventually.of_forall (fun s => pow_nonneg (density_nn μ s) 3)
  rw [J,if_pos ha,← ofReal_integral_eq_lintegral_ofReal hi hh,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hh)]
  rfl

variable [IsProbabilityMeasure μ]

theorem primal_upper (hf : J μ ≠ ⊤) : EnergyLE μ (constant*(J μ).toReal) := by
  obtain ⟨ha,hi⟩ := J_finite.mp hf
  intro T B K ht
  let f := evaluate T
  have hm : Measurable f := ht.continuous_eval.measurable
  have hp := density_mul ha (bounded_power hm ht.eval_range 2)
  have hq := bounded_power (μ := xi) hm ht.eval_range 3
  have hh : (∫ s, 3*(density μ s*f s^2)-2*f s^3 ∂xi) ≤ cubeIntegral μ := by
    refine integral_mono ((hp.const_mul 3).sub (hq.const_mul 2)) hi ?_
    intro s
    change 3*(density μ s*f s^2)-2*f s^3 ≤ density μ s^3
    rw [mul_comm (density μ s),← mul_assoc]
    exact cubic_tangent (density_nn μ s) (ht.eval_range s).1
  rw [integral_sub (hp.const_mul 3) (hq.const_mul 2),integral_const_mul,integral_const_mul] at hh
  rw [ht.pairing,J_real hf,density_integral ha]
  exact mul_le_mul_of_nonneg_left hh constant_pos.le

theorem energy_iff : EnergyLE μ c ↔ J μ ≠ ⊤ ∧ constant*(J μ).toReal ≤ c := by
  constructor
  · intro h
    have hf := J_finite.mpr ⟨h.ac,h.integrable⟩
    exact ⟨hf,by rw [J_real hf]; exact h.cube_bound⟩
  · rintro ⟨hf,hc⟩ T B K ht
    exact (primal_upper hf T B K ht).trans hc

theorem dual_formula :
    (∀ (T : Test) (B K : ℝ), Admissible T B K →
      3*(∫ s, evaluate T s ^ 2 ∂rho μ) - 2*(∫ s, evaluate T s ^ 3 ∂xi) ≤ c) ↔
      J μ ≠ ⊤ ∧ (J μ).toReal ≤ c := by
  have he : (∀ (T : Test) (B K : ℝ), Admissible T B K →
      3*(∫ s, evaluate T s ^ 2 ∂rho μ) - 2*(∫ s, evaluate T s ^ 3 ∂xi) ≤ c) ↔
      EnergyLE μ (constant*c) := by
    constructor
    · intro h T B K ht
      rw [ht.pairing]
      exact mul_le_mul_of_nonneg_left (h _ _ _ ht) constant_pos.le
    · intro h T B K ht
      have hh := h T B K ht
      rw [ht.pairing] at hh
      exact le_of_mul_le_mul_left hh constant_pos
  rw [he,energy_iff]
  exact and_congr_right' ⟨fun h => le_of_mul_le_mul_left h constant_pos,
    fun h => mul_le_mul_of_nonneg_left h constant_pos.le⟩

end
end RandomGrid.Directions
