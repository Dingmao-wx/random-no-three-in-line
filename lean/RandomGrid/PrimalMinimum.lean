import RandomGrid.ProjectionEnergy
import RandomGrid.DualMoments

/-! Identification of the constant in the paper, and existence of an
energy minimizer on the square without any regularity assumption. -/
namespace RandomGrid.Directions
open MeasureTheory Real Set
noncomputable section

def energies : Set ENNReal := {v | ∃ μ : Measure Box, IsProbabilityMeasure μ ∧ J μ = v}
def minimumEnergy := sInf energies
def gamma := 2/π^2 * minimumEnergy.toReal

theorem energy_floor (μ : Measure Box) [IsProbabilityMeasure μ] (hf : J μ ≠ ⊤) :
    dualConstant ≤ constant*(J μ).toReal :=
  finite_dual.2.2.1 μ inferInstance _ (primal_upper hf)

theorem energy_minimizer :
    ∃ μ : Measure Box, IsProbabilityMeasure μ ∧ J μ ≠ ⊤ ∧
      J μ = minimumEnergy ∧ constant*(J μ).toReal = dualConstant := by
  obtain ⟨μ,hμ,hu⟩ := finite_dual.2.2.2.2
  obtain ⟨hf,hc⟩ := energy_iff.mp hu
  refine ⟨μ,hμ,hf,?_,le_antisymm hc (energy_floor μ hf)⟩
  apply le_antisymm _ (sInf_le (show J μ ∈ energies from ⟨μ,hμ,rfl⟩))
  apply le_sInf
  rintro _ ⟨ν,hν,rfl⟩
  by_cases hv : J ν = ⊤
  · rw [hv]; exact le_top
  exact (ENNReal.toReal_le_toReal hf hv).mp
    (le_of_mul_le_mul_left (hc.trans (energy_floor ν hv)) constant_pos)

theorem gamma_eq : gamma = dualConstant := by
  obtain ⟨μ,_,_,hm,hc⟩ := energy_minimizer
  rw [gamma,← hm]
  exact hc

theorem gamma_pos : 0 < gamma := gamma_eq.symm ▸ finite_dual.1

theorem gamma_bounds : 2/π^2 ≤ gamma ∧ gamma ≤ 64*(2/π^2)+1 := by
  rw [gamma_eq]
  exact ⟨(dual_floor ⟨_,finite_bound⟩).1,finite_dual.2.1⟩

theorem jensen (μ : Measure Box) [IsProbabilityMeasure μ] : 1 ≤ J μ := by
  by_cases hf : J μ = ⊤
  · rw [hf]; exact le_top
  have hh := constant_test.energy μ inferInstance _ (primal_upper hf)
  have h₁ : 1 ≤ (J μ).toReal :=
    le_of_mul_le_mul_left (by rw [mul_one]; exact hh) constant_pos
  exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hf).mp (by simpa using h₁)

theorem gamma_dual : DualLower gamma := by rw [gamma_eq]; exact finite_dual.2.2.2.1

end
end RandomGrid.Directions
