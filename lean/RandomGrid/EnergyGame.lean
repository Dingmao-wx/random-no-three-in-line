import RandomGrid.Separation
import RandomGrid.PotentialContinuity
import RandomGrid.DualLower

/-! Minimax formulation of the lower bound for the continuum energy. -/
namespace RandomGrid.Directions
open MeasureTheory Real Finset
noncomputable section

def payoff (T : Test) (x : Box) := potential T x - penalty T

def payoffs : Set C(Box,ℝ) :=
  {f | ∃ (T : Test) (B K : ℝ), Admissible T B K ∧ ∀ x, f x = payoff T x}

theorem Admissible.continuous_payoff {T : Test} {B K : ℝ} (ht : Admissible T B K) :
    Continuous (payoff T) := ht.continuous_potential.sub continuous_const

theorem payoffs_zero : (0 : C(Box,ℝ)) ∈ payoffs := by
  refine ⟨fun _ _ _ => 0,0,0,?_,?_⟩
  · constructor
    · exact le_rfl
    · exact le_rfl
    · intros; exact ⟨le_rfl,le_rfl⟩
    · intros; simp
  · intro x
    simp [payoff,potential,penalty,traceSq,cubeMean,average,integral]

theorem payoffs_mix : Envelope.Mixes payoffs := by
  rintro f ⟨T,B,K,ht,hf⟩ g ⟨U,C,L,hu,hg⟩ a b ha hb he
  have hm := ht.mix_test hu ha hb he
  refine ⟨⟨payoff (mix a b T U),hm.continuous_payoff⟩,
    ⟨_,_,_,hm,fun _ => rfl⟩,?_⟩
  intro x
  change a*f x+b*g x ≤ payoff (mix a b T U) x
  rw [hf,hg,payoff,payoff,payoff,ht.potential_mix hu ha hb x.property]
  linarith only [ht.penalty_mix hu ha hb he]

/-- A real upper bound on the scaled dual energy, also meaningful when
the measure has singular projections (then no finite bound exists). -/
def EnergyLE (μ : Measure Box) (c : ℝ) :=
  ∀ (T : Test) (B K : ℝ), Admissible T B K → (∫ x, payoff T x ∂μ) ≤ c

def EnergyFloor (γ : ℝ) : Prop :=
  ∀ μ : Measure Box, IsProbabilityMeasure μ → ∀ c : ℝ, EnergyLE μ c → γ ≤ c

theorem energy_alternative (c : ℝ) :
    (∃ f ∈ payoffs, ∀ x, c < f x) ∨
    (∃ μ : Measure Box, IsProbabilityMeasure μ ∧ EnergyLE μ c) := by
  by_cases hn : c < 0
  · exact Or.inl ⟨0,payoffs_zero,fun _ => hn⟩
  by_cases he : ∃ f ∈ payoffs, ∀ x, c < f x
  · exact Or.inl he
  obtain ⟨μ,hμ,hu⟩ := Envelope.alternative payoffs_mix payoffs_zero (not_lt.mp hn) he
  refine Or.inr ⟨μ,hμ,fun T B K ht => ?_⟩
  exact hu ⟨payoff T,ht.continuous_payoff⟩ ⟨T,B,K,ht,fun _ => rfl⟩

variable {γ : ℝ}

theorem EnergyFloor.uniform (h : EnergyFloor γ) : DualLower γ := by
  intro ε he
  rcases energy_alternative (γ-ε) with ⟨f,⟨T,B,K,ht,hf⟩,hl⟩ | ⟨μ,hμ,hu⟩
  · refine ⟨T,B,K,ht,fun x hx => ?_⟩
    exact (hl ⟨x,hx⟩).le.trans_eq (hf ⟨x,hx⟩)
  · exact False.elim (not_le.mpr (sub_lt_self γ he) (h μ hμ _ hu))

theorem payoff_bound {μ : Measure Box} [IsProbabilityMeasure μ] {c : ℝ}
    (hu : EnergyLE μ c) {f : C(Box,ℝ)} (hf : f ∈ payoffs) : (∫ x, f x ∂μ) ≤ c := by
  obtain ⟨T,B,K,ht,he⟩ := hf
  simp_rw [he]
  exact hu _ _ _ ht

theorem DualLower.energy (h : DualLower γ) : EnergyFloor γ := by
  intro μ hμ c hu
  by_contra! hn
  obtain ⟨T,B,K,ht,hs⟩ := h ((γ-c)/2) (by linarith)
  have hh : (∫ _ : Box, γ-(γ-c)/2 ∂μ) ≤ ∫ x, payoff T x ∂μ :=
    integral_mono (integrable_const _) (ht.continuous_payoff.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun x => hs _ x.property)
  simp [integral_const,Measure.real] at hh
  linarith only [hh,hu T B K ht,hn]

end
end RandomGrid.Directions
