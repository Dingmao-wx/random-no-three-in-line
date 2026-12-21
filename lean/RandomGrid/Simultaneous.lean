import RandomGrid.ProjectionLaw
import RandomGrid.LipEnvelope

/-! Simultaneous L¹ approximation for the two measures of the dual formula. -/
namespace RandomGrid.Directions
open Approximation Real MeasureTheory Filter Set
noncomputable section

def extendTest (g : Screen → ℝ) : Test := fun l y z =>
  g ((l,projIcc 0 (1/2) (by norm_num) y),projIcc (-1) 1 (by norm_num) z)

theorem evaluate_extend (g : Screen → ℝ) : evaluate (extendTest g) = g := by
  funext s
  rw [evaluate,extendTest,projIcc_of_mem _ s.1.2.property,projIcc_of_mem _ s.2.property]

theorem bounded_integrable {μ : Measure Screen} [IsFiniteMeasure μ] {f : Screen → ℝ}
    {B : ℝ} (hf : Measurable f) (hr : ∀ s, f s ∈ Icc 0 B) : Integrable f μ := by
  apply (integrable_const B).mono' hf.aestronglyMeasurable
  exact Eventually.of_forall (fun s => by rw [Real.norm_eq_abs,abs_of_nonneg (hr s).1]; exact (hr s).2)

theorem simultaneous {μ ν : Measure Screen} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Screen → ℝ} {B ε : ℝ} (hb : 0 ≤ B) (hf : Measurable f)
    (hr : ∀ s, f s ∈ Icc 0 B) (he : 0 < ε) :
    ∃ (T : Test) (K : ℝ), Admissible T B K ∧
      (∫ s, |f s - evaluate T s| ∂μ) ≤ ε ∧ (∫ s, |f s - evaluate T s| ∂ν) ≤ ε := by
  letI : MetricSpace Bool := TopologicalSpace.metrizableSpaceMetric Bool
  letI : Nonempty Screen := ⟨(((false,false),⟨0,by norm_num⟩),⟨0,by norm_num⟩)⟩
  have hi : Integrable f (μ+ν) := bounded_integrable hf hr
  obtain ⟨g,hg,hi'⟩ := hi.exists_boundedContinuous_integral_sub_le (by positivity : 0 < ε/2)
  let v := fun s => max 0 (min (g s) B)
  have hv : Continuous v := continuous_const.max (g.continuous.min continuous_const)
  have hv' : ∀ s, v s ∈ Icc 0 B := fun s =>
    ⟨le_max_left _ _,max_le hb (min_le_right _ _)⟩
  obtain ⟨u,K,hk,hu,hd,hl⟩ := lip_envelope hv hv' (by positivity : 0 < ε/2)
  have ht : Admissible (extendTest u) B K := by
    refine ⟨hb,hk,fun _ _ _ _ _ => hu _,?_⟩
    intro l y hy z hz r hs w hw
    unfold extendTest
    rw [projIcc_of_mem _ hy,projIcc_of_mem _ hz,projIcc_of_mem _ hs,
      projIcc_of_mem _ hw]
    refine (hl _ _).trans (mul_le_mul_of_nonneg_left ?_ hk)
    simp only [Prod.dist_eq,dist_self,Subtype.dist_eq,Real.dist_eq]
    refine max_le (max_le (by positivity) (le_add_of_nonneg_right (abs_nonneg _)))
      (le_add_of_nonneg_left (abs_nonneg _))
  have hu' : Measurable u := by
    rw [← evaluate_extend u]
    exact ht.continuous_eval.measurable
  have hh (σ : Measure Screen) [IsProbabilityMeasure σ] (hs : σ ≤ μ+ν) :
      (∫ s, |f s-u s| ∂σ) ≤ ε := by
    have hj : Integrable (fun s => ‖f s - g s‖) σ := ((hi.sub hi').norm).mono_measure hs
    have h₁ : (∫ s, ‖f s - g s‖ ∂σ) ≤ ε/2 :=
      (integral_mono_measure hs (Eventually.of_forall (fun _ => norm_nonneg _))
        ((hi.sub hi').norm)).trans hg
    have h₂ : (∫ s, |f s-u s| ∂σ) ≤ ∫ s, ‖f s-g s‖ + ε/2 ∂σ := by
      refine integral_mono (((hi.mono_measure hs).sub (bounded_integrable hu' hu)).abs)
        (hj.add (integrable_const _)) ?_
      intro s
      change |f s-u s| ≤ ‖f s-g s‖ + ε/2
      rw [Real.norm_eq_abs]
      exact (abs_sub_le _ (v s) _).trans (add_le_add (clip_error (hr s)) (hd s))
    rw [integral_add hj (integrable_const _)] at h₂
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at h₂
    linarith only [h₁,h₂]
  refine ⟨extendTest u,K,ht,?_⟩
  rw [evaluate_extend]
  exact ⟨hh μ (Measure.le_add_right le_rfl),hh ν (Measure.le_add_left le_rfl)⟩

end
end RandomGrid.Directions
