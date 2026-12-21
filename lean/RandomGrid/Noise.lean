import RandomGrid.Perturb
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Smooth compactly supported probability kernels on the ambient plane. -/
namespace RandomGrid.Directions
open MeasureTheory Real Metric
open scoped ContDiff Convolution
noncomputable section

abbrev Plane := ℝ × ℝ

structure Kernel (r : ℝ) where
  f : Plane → ℝ
  nn : ∀ x, 0 ≤ f x
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  radius : ∀ x, f x ≠ 0 → ‖x‖ ≤ (1-r)/2
  mass : (∫ x, f x) = 1

variable {r : ℝ}

def bumpKernel (hr : r < 1) : Kernel r := by
  let b : ContDiffBump (0 : Plane) := ⟨(1-r)/4,(1-r)/2,by linarith,by linarith⟩
  refine ⟨b.normed volume,b.nonneg_normed,b.contDiff_normed,b.hasCompactSupport_normed,?_,
    b.integral_normed⟩
  intro x hx
  have he : x ∈ Function.support (b.normed volume) := hx
  rw [b.support_normed_eq,mem_ball,dist_zero_right] at he
  exact he.le

def Kernel.law (κ : Kernel r) : Measure Plane :=
  volume.withDensity (fun y => ENNReal.ofReal (κ.f y))

instance Kernel.prob (κ : Kernel r) : IsProbabilityMeasure κ.law := by
  constructor
  have hi := κ.smooth.continuous.integrable_of_hasCompactSupport (μ := volume) κ.compact
  rw [Kernel.law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall κ.nn),κ.mass,
    ENNReal.ofReal_one]

def clamp (r : ℝ) (w : Plane) : Box :=
  ⟨((Set.projIcc (-1) 1 (by norm_num) (w.1/(1-r))).val,
    (Set.projIcc (-1) 1 (by norm_num) (w.2/(1-r))).val),
    (Set.projIcc (-1:ℝ) 1 (by norm_num) _).property,(Set.projIcc (-1:ℝ) 1 (by norm_num) _).property⟩

theorem continuous_clamp (r : ℝ) : Continuous (clamp r) := by
  unfold clamp
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact continuous_subtype_val.comp (continuous_projIcc.comp (continuous_fst.div_const _))
  · exact continuous_subtype_val.comp (continuous_projIcc.comp (continuous_snd.div_const _))

def Kernel.noise (κ : Kernel r) : Measure Box := κ.law.map (clamp r)
instance Kernel.noise_prob (κ : Kernel r) : IsProbabilityMeasure κ.noise :=
  isProbabilityMeasure_map (continuous_clamp r).measurable.aemeasurable

def dilation (r : ℝ) (x : Box) : Plane := r • x.val

theorem continuous_dilation (r : ℝ) : Continuous (dilation r) := by unfold dilation; fun_prop

theorem Kernel.translate (κ : Kernel r) (hr : r ∈ Set.Ioc (0:ℝ) 1) (hu : r < 1)
    {w : Plane} (hw : κ.f w ≠ 0) (x : Box) :
    (blend hr (clamp r w) x).val = w + dilation r x := by
  have hp := sub_pos.mpr hu
  have he (t : ℝ) (ht : |t| ≤ ‖w‖) : t/(1-r) ∈ Set.Icc (-1:ℝ) 1 := by
    have h := abs_le.mp (ht.trans (κ.radius w hw))
    exact ⟨(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith)⟩
  have h₁ := he w.1 (by rw [Prod.norm_def,Real.norm_eq_abs]; exact le_max_left _ _)
  have h₂ := he w.2 (by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]; exact le_max_right _ _)
  ext
  · change r*x.val.1+(1-r)*(Set.projIcc (-1) 1 (by norm_num) (w.1/(1-r))).val = w.1 + r*x.val.1
    rw [Set.projIcc_of_mem _ h₁]
    simp [mul_div_cancel₀ _ hp.ne',add_comm]
  · change r*x.val.2+(1-r)*(Set.projIcc (-1) 1 (by norm_num) (w.2/(1-r))).val = w.2 + r*x.val.2
    rw [Set.projIcc_of_mem _ h₂]
    simp [mul_div_cancel₀ _ hp.ne',add_comm]

end
end RandomGrid.Directions
