import RandomGrid.Noise

/-! Smoothness and support of the density of a perturbed law. -/
namespace RandomGrid.Directions
open MeasureTheory Real Metric
open scoped ContDiff Convolution
noncomputable section

variable {r : ℝ} (κ : Kernel r) (μ : Measure Box)

def Kernel.averageAt (κ : Kernel r) (μ : Measure Box) (y : Plane) :=
  ∫ x, κ.f (y - dilation r x) ∂μ

theorem Kernel.average_nonneg (y : Plane) : 0 ≤ κ.averageAt μ y :=
  integral_nonneg (fun _ => κ.nn _)

theorem Kernel.average_integrable [IsProbabilityMeasure μ] (y : Plane) :
    Integrable (fun x => κ.f (y - dilation r x)) μ :=
  (κ.smooth.continuous.comp (continuous_const.sub (continuous_dilation r))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem Kernel.average_smooth [IsProbabilityMeasure μ] : ContDiff ℝ ∞ (κ.averageAt μ) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let σ := μ.map (dilation r)
  have he : κ.averageAt μ = convolution (fun _ => (1:ℝ)) κ.f L σ := by
    funext y
    unfold convolution σ
    rw [integral_map (continuous_dilation r).measurable.aemeasurable]
    · apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      change κ.f (y-dilation r x) = (1:ℝ) • κ.f (y-dilation r x)
      rw [one_smul]
    · exact (show Continuous (fun t => L 1 (κ.f (y-t))) from
        (L 1).continuous.comp (κ.smooth.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  rw [he]
  exact κ.compact.contDiff_convolution_right L (integrable_const _).locallyIntegrable κ.smooth

theorem dilation_bound (hr : r ∈ Set.Ioc (0:ℝ) 1) (x : Box) : ‖dilation r x‖ ≤ r := by
  rw [dilation,norm_smul,Real.norm_eq_abs,abs_of_pos hr.1]
  apply mul_le_of_le_one_right hr.1.le
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (abs_le.mpr x.property.1) (abs_le.mpr x.property.2)

theorem Kernel.average_support (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    Function.support (κ.averageAt μ) ⊆ closedBall (0:Plane) ((1+r)/2) := by
  intro y hy
  rw [mem_closedBall,dist_zero_right]
  by_contra! h
  apply hy
  unfold Kernel.averageAt
  rw [integral_eq_zero_of_ae]
  apply Filter.Eventually.of_forall
  intro x
  change κ.f (y - dilation r x) = 0
  by_contra hx
  linarith [κ.radius _ hx,dilation_bound hr x,norm_sub_norm_le y (dilation r x)]

theorem Kernel.average_compact (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    HasCompactSupport (κ.averageAt μ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (κ.average_support μ hr)

theorem Kernel.average_interior (hr : r ∈ Set.Ioc (0:ℝ) 1) (hu : r < 1) :
    tsupport (κ.averageAt μ) ⊆ ball (0:Plane) 1 :=
  (closure_minimal (κ.average_support μ hr) isClosed_closedBall).trans
    (closedBall_subset_ball (by linarith))

end
end RandomGrid.Directions
