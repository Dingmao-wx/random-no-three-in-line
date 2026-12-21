import RandomGrid.EnergyScale

/-! Scaling admissible tests extends the probability dual formula
to measures of arbitrary positive mass. -/
namespace RandomGrid.Directions
open MeasureTheory Real
open scoped NNReal ENNReal
noncomputable section
variable {T : Test} {B K : ℝ}

def dilate (a : ℝ) (T : Test) : Test := fun l y z => a*T l y z

theorem Admissible.dilate_test (ht : Admissible T B K) {a : ℝ} (ha : 0 ≤ a) :
    Admissible (dilate a T) (a*B) (a*K) := by
  refine ⟨mul_nonneg ha ht.bound,mul_nonneg ha ht.lip,?_,?_⟩
  · intro l y hy z hz
    exact ⟨mul_nonneg ha (ht.range l y hy z hz).1,
      mul_le_mul_of_nonneg_left (ht.range l y hy z hz).2 ha⟩
  · intro l y hy z hz u hu v hv
    rw [dilate,dilate,← mul_sub,abs_mul,abs_of_nonneg ha,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ht.diff l y hy z hz u hu v hv) ha

def functional (μ : Measure Box) (T : Test) :=
  3*(∫ s, evaluate T s ^ 2 ∂rho μ) - 2*(∫ s, evaluate T s ^ 3 ∂xi)

theorem functional_scale (μ : Measure Box) [IsProbabilityMeasure μ] (a : ℝ≥0) (T : Test) :
    functional (a • μ) (dilate a T) = (a:ℝ)^3 * functional μ T := by
  have he (s : Screen) : evaluate (dilate a T) s = a*evaluate T s := rfl
  unfold functional
  rw [rho_scale]
  simp only [he,mul_pow,ENNReal.smul_def,integral_smul_measure,ENNReal.coe_toReal,
    smul_eq_mul,integral_const_mul]
  ring

theorem scaled_dual (μ : Measure Box) [IsProbabilityMeasure μ] (a : ℝ≥0) (ha : a ≠ 0) (c : ℝ) :
    (∀ T B K, Admissible T B K → functional (a • μ) T ≤ c) ↔
      J (a • μ) ≠ ⊤ ∧ (J (a • μ)).toReal ≤ c := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast (pos_of_ne_zero ha)
  have hc : (a:ℝ≥0∞) ≠ 0 := by exact_mod_cast ha
  rw [energy_scale μ a ha,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal]
  constructor
  · intro h
    have hb : J μ ≠ ⊤ ∧ (J μ).toReal ≤ c/(a:ℝ)^3 := by
      apply dual_formula.mp
      intro T B K ht
      have hu := h _ _ _ (ht.dilate_test hp.le)
      rw [functional_scale] at hu
      exact (le_div_iff₀ (pow_pos hp 3)).mpr ((mul_comm _ _).trans_le hu)
    exact ⟨ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hb.1,
      (mul_comm _ _).trans_le ((le_div_iff₀ (pow_pos hp 3)).mp hb.2)⟩
  · rintro ⟨hf,hh⟩ T B K ht
    have hm : J μ ≠ ⊤ := fun he => hf (ENNReal.mul_eq_top.mpr (Or.inl ⟨pow_ne_zero _ hc,he⟩))
    have hu := dual_formula.mpr (And.intro hm (le_refl (J μ).toReal))
      _ _ _ (ht.dilate_test (inv_nonneg.mpr hp.le))
    have he : dilate a (dilate (a:ℝ)⁻¹ T) = T := by
      funext l y z
      simp [dilate,mul_inv_cancel_left₀ hp.ne']
    rw [← he,functional_scale]
    exact (mul_le_mul_of_nonneg_left hu (pow_nonneg hp.le 3)).trans hh

end
end RandomGrid.Directions
