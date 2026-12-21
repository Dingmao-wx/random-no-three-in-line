import RandomGrid.ProjectionLaw

/-! Equality of the labelled joint laws implies equality on every axis,
including endpoints of the parameter interval. -/
namespace RandomGrid.Directions
open Real MeasureTheory Finset
noncomputable section

theorem angle_positive {f : Axis → ℝ} (hf : Continuous f) (hn : ∀ a, 0 ≤ f a)
    {a : Axis} (hp : 0 < f a) : 0 < ∫ l, f l ∂angles := by
  let F : LabelField := fun l y => f (l,Set.projIcc 0 (1/2) (by norm_num) y)
  have hc (l : Label) : Continuous (F l) :=
    hf.comp (continuous_const.prodMk continuous_projIcc)
  have he : (fun a : Axis => F a.1 a.2.val) = f := by
    funext z
    rw [show F z.1 z.2.val = f (z.1,Set.projIcc 0 (1/2) (by norm_num) z.2.val) from rfl,
      Set.projIcc_of_mem _ z.2.property]
  have hg : Continuous (fun a : Axis => F a.1 a.2.val) := by rw [he]; exact hf
  have hi := angle_integral F hg
  rw [he] at hi
  rw [hi,average]
  apply div_pos _ (by norm_num)
  apply sum_pos' (fun l _ => intervalIntegral.integral_nonneg (by norm_num)
    (fun _ _ => hn _))
  refine ⟨a.1,mem_univ _,intervalIntegral.integral_pos (by norm_num) (hc _).continuousOn
    (fun _ _ => hn _) ⟨a.2.val,a.2.property,?_⟩⟩
  change 0 < (fun b : Axis => F b.1 b.2.val) a
  rwa [he]

def expectation (μ : Measure Box) (f : Height → ℝ) (a : Axis) :=
  ∫ x, f (project (a,x)).2 ∂μ

variable {μ ν : Measure Box} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem expectation_continuous (μ : Measure Box) [IsProbabilityMeasure μ]
    {f : Height → ℝ} (hf : Continuous f) : Continuous (expectation μ f) := by
  have hh := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun (a : Axis) (x : Box) => f (project (a,x)).2)
    (hf.comp project_continuous.snd) isCompact_univ
  simpa only [Measure.restrict_univ] using hh

theorem expectation_pairing (μ : Measure Box) [IsProbabilityMeasure μ]
    {f : Height → ℝ} (hf : Continuous f) {g : Axis → ℝ} (hg : Continuous g) :
    (∫ s, g s.1*f s.2 ∂rho μ) = ∫ a, g a * expectation μ f a ∂angles := by
  have hc : Continuous (fun s : Screen => g s.1 * f s.2) :=
    (hg.comp continuous_fst).mul (hf.comp continuous_snd)
  rw [rho,integral_map project_continuous.measurable.aemeasurable hc.aestronglyMeasurable,
    integral_prod (fun x => g (project x).1 * f (project x).2)
      ((hc.comp project_continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun a => integral_const_mul (g a)
    (fun x => f (project (a,x)).2))

theorem all_axes (he : rho μ = rho ν) {f : Height → ℝ} (hf : Continuous f) (a : Axis) :
    expectation μ f a = expectation ν f a := by
  let g := fun l => expectation μ f l - expectation ν f l
  have h₁ := expectation_continuous μ hf
  have h₂ := expectation_continuous ν hf
  have hg : Continuous g := h₁.sub h₂
  have hh := expectation_pairing μ hf hg
  rw [he,expectation_pairing ν hf hg] at hh
  by_contra h
  have hp := angle_positive (hg.mul hg) (fun l => mul_self_nonneg _)
    (a := a) (mul_self_pos.mpr (sub_ne_zero.mpr h))
  have heq : (fun l => g l*g l) =
      fun l => g l * expectation μ f l - g l * expectation ν f l := by
    funext l
    rw [← mul_sub]
  rw [heq,integral_sub
    ((hg.mul h₁).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hg.mul h₂).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at hp
  linarith only [hp,hh]

end
end RandomGrid.Directions
