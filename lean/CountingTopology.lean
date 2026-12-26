import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! Continuity of addition and unit point masses in the weak topology. -/
namespace Conditioning.Pattern
open Filter Topology MeasureTheory
noncomputable section
variable {Z : Type*} [MeasurableSpace Z]

def unitAtom (z : Z) : FiniteMeasure Z := ⟨Measure.dirac z, inferInstance⟩

variable [TopologicalSpace Z] [OpensMeasurableSpace Z]

theorem weak_add : ContinuousAdd (FiniteMeasure Z) := by
  constructor
  apply continuous_iff_continuousAt.mpr
  intro a
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have he (b c : FiniteMeasure Z) :
      (∫ x, f x ∂(↑(b + c) : Measure Z)) =
      (∫ x, f x ∂(↑b : Measure Z)) + ∫ x, f x ∂(↑c : Measure Z) :=
    integral_add_measure (f.integrable _) (f.integrable _)
  simp only [he]
  exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
      (continuous_fst.tendsto a) f).add
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (continuous_snd.tendsto a) f)

theorem unitAtom_continuous [MeasurableSingletonClass Z] : Continuous (unitAtom (Z := Z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  change Tendsto (fun i => ∫ x, f x ∂Measure.dirac i) (𝓝 z) (𝓝 (∫ x, f x ∂Measure.dirac z))
  simp only [integral_dirac]
  exact f.continuous.tendsto z

end
end Conditioning.Pattern
