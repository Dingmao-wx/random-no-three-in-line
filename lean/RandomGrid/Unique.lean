import RandomGrid.AxesSpan
import RandomGrid.StrictDensity
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

/-! Characteristic functions determine the measure on the square. -/
namespace RandomGrid.Directions
open MeasureTheory Real
noncomputable section

def toPlane (x : Box) : ℂ := ⟨x.val.1,x.val.2⟩

theorem plane_continuous : Continuous toPlane := by
  have he : toPlane = fun x : Box => (x.val.1:ℂ) + (x.val.2:ℂ)*Complex.I := by
    funext x
    apply Complex.ext <;> simp [toPlane]
  rw [he]
  fun_prop

theorem plane_embedding : MeasurableEmbedding toPlane := by
  apply Topology.IsClosedEmbedding.measurableEmbedding
  apply plane_continuous.isClosedEmbedding
  intro x y h
  exact Subtype.ext (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))

theorem plane_inner (t : ℂ) (x : Box) :
    @inner ℝ ℂ _ (toPlane x) t = linear t.re t.im x.val := by
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  change (t * (starRingEnd ℂ) (toPlane x)).re = _
  simp [linear,toPlane]

variable {μ ν : Measure Box} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem plane_char (μ : Measure Box) (t : ℂ) :
    charFun (μ.map toPlane) t =
      ∫ x : Box, Complex.exp ((linear t.re t.im x:ℂ)*Complex.I) ∂μ := by
  rw [charFun_apply,integral_map plane_continuous.measurable.aemeasurable
    (by fun_prop : Measurable (fun z : ℂ => Complex.exp ((@inner ℝ ℂ _ z t:ℂ)*Complex.I))).aestronglyMeasurable]
  simp_rw [plane_inner]

theorem rho_injective (h : rho μ = rho ν) : μ = ν := by
  have he : charFun (μ.map toPlane) = charFun (ν.map toPlane) := by
    funext t
    rw [plane_char,plane_char]
    let f : ℝ → ℂ := fun u => Complex.exp (u*Complex.I)
    have hc : Continuous f := by unfold f; fun_prop
    have hi (σ : Measure Box) [IsProbabilityMeasure σ] :
        Integrable (fun x : Box => f (linear t.re t.im x)) σ := by
      apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      unfold linear
      fun_prop
    apply Complex.ext
    · change RCLike.re (∫ x : Box, f (linear t.re t.im x) ∂μ) =
        RCLike.re (∫ x : Box, f (linear t.re t.im x) ∂ν)
      rw [← integral_re (hi μ),← integral_re (hi ν)]
      exact linear_integrals h t.re t.im (g := fun u => (f u).re) (by fun_prop)
    · change RCLike.im (∫ x : Box, f (linear t.re t.im x) ∂μ) =
        RCLike.im (∫ x : Box, f (linear t.re t.im x) ∂ν)
      rw [← integral_im (hi μ),← integral_im (hi ν)]
      exact linear_integrals h t.re t.im (g := fun u => (f u).im) (by fun_prop)
  have hm := Measure.ext_of_charFun he
  exact (plane_embedding.comap_map μ).symm.trans
    ((congrArg (Measure.comap toPlane) hm).trans (plane_embedding.comap_map ν))

theorem unique_minimizer :
    ∃! μ : Measure Box, IsProbabilityMeasure μ ∧ J μ = minimumEnergy := by
  obtain ⟨μ,hμ,_,hm,_⟩ := energy_minimizer
  refine ⟨μ,⟨hμ,hm⟩,?_⟩
  rintro ν ⟨hν,hv⟩
  exact rho_injective (minimizer_projection hv hm)

end
end RandomGrid.Directions
