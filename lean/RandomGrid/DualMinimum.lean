import RandomGrid.EnergyGame
import RandomGrid.ExplicitUpper

/-! The least finite dual bound is attained as soon as a finite
competitor exists. Separation replaces compactness of a minimizing
sequence, without any assertion about uniqueness. -/
namespace RandomGrid.Directions
open MeasureTheory Real Set
noncomputable section

def bounds : Set ℝ := {c | ∃ μ : Measure Box, IsProbabilityMeasure μ ∧ EnergyLE μ c}
def dualConstant := sInf bounds

theorem bounds_lower : constant ∈ lowerBounds bounds := by
  rintro c ⟨μ,hμ,hc⟩
  exact constant_test.energy μ hμ c hc

theorem dual_floor (hn : bounds.Nonempty) : constant ≤ dualConstant ∧ EnergyFloor dualConstant := by
  refine ⟨le_csInf hn bounds_lower,?_⟩
  intro μ hμ c hc
  exact csInf_le (show BddBelow bounds from ⟨constant,bounds_lower⟩) ⟨μ,hμ,hc⟩

theorem attained (hn : bounds.Nonempty) : dualConstant ∈ bounds := by
  rcases energy_alternative dualConstant with ⟨f,hf,hg⟩ | h
  · obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty f.continuous.continuousOn
    obtain ⟨c,⟨μ,hμ,hc⟩,hlt⟩ := exists_lt_of_csInf_lt hn (hg x)
    have hh : (∫ _ : Box, f x ∂μ) ≤ ∫ y, f y ∂μ :=
      integral_mono (integrable_const _)
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun y => hx (mem_univ y))
    simp [integral_const,Measure.real] at hh
    exact False.elim (not_le.mpr hlt (hh.trans (payoff_bound hc hf)))
  · exact h

theorem exists_minimizer (hn : bounds.Nonempty) :
    ∃ μ : Measure Box, IsProbabilityMeasure μ ∧ EnergyLE μ dualConstant ∧
      EnergyFloor dualConstant ∧ DualLower dualConstant := by
  obtain ⟨μ,hμ,hc⟩ := attained hn
  have hl := (dual_floor hn).2
  exact ⟨μ,hμ,hc,hl,hl.uniform⟩

end
end RandomGrid.Directions
