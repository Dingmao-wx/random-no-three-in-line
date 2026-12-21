import RandomGrid.KernelAverage

/-! Identification of the ambient density by Tonelli and translation. -/
namespace RandomGrid.Directions
open MeasureTheory Filter
noncomputable section

variable {r : ℝ} (κ : Kernel r) (hr : r ∈ Set.Ioc (0:ℝ) 1) (hu : r < 1)

include hu in
theorem Kernel.translate_integral {g : Plane → ENNReal} (hg : Measurable g) (x : Box) :
    (∫⁻ z, g (blend hr z x).val ∂κ.noise) =
      ∫⁻ y, ENNReal.ofReal (κ.f (y-dilation r x)) * g y := by
  letI : (volume : Measure Plane).IsAddRightInvariant := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddRightInvariant
    infer_instance
  have hb : Measurable (fun z => g (blend hr z x).val) :=
    hg.comp (continuous_subtype_val.comp ((blend_continuous hr).comp
      (show Continuous (fun z : Box => (z,x)) by fun_prop))).measurable
  rw [Kernel.noise,lintegral_map hb (continuous_clamp r).measurable,Kernel.law,
    lintegral_withDensity_eq_lintegral_mul _ κ.smooth.continuous.measurable.ennreal_ofReal
      (show Measurable (fun w => g (blend hr (clamp r w) x).val) from hb.comp (continuous_clamp r).measurable)]
  rw [← lintegral_add_right_eq_self (μ := (volume : Measure Plane))
    (fun y => ENNReal.ofReal (κ.f (y-dilation r x))*g y) (dilation r x)]
  apply lintegral_congr_ae
  apply Eventually.of_forall
  intro w
  simp only [Pi.mul_apply,Function.comp_apply,add_sub_cancel_right]
  by_cases h : κ.f w = 0
  · simp [h]
  rw [κ.translate hr hu h x]

variable (μ : Measure Box) [IsProbabilityMeasure μ]

theorem Kernel.tonelli {g : Plane → ENNReal} (hg : Measurable g) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (κ.f (y-dilation r x))*g y ∂volume ∂μ) =
      ∫⁻ y, ENNReal.ofReal (κ.averageAt μ y) * g y := by
  have hm : Measurable (fun p : Box × Plane => ENNReal.ofReal (κ.f (p.2-dilation r p.1))*g p.2) :=
    ((κ.smooth.continuous.comp (continuous_snd.sub
      ((continuous_dilation r).comp continuous_fst))).measurable.ennreal_ofReal).mul
        (hg.comp measurable_snd)
  rw [lintegral_lintegral_swap (f := fun x y => ENNReal.ofReal (κ.f (y-dilation r x))*g y)
    hm.aemeasurable]
  apply lintegral_congr_ae
  apply Eventually.of_forall
  intro y
  have he : Measurable (fun x => ENNReal.ofReal (κ.f (y-dilation r x))) :=
    (κ.smooth.continuous.comp (continuous_const.sub (continuous_dilation r))).measurable.ennreal_ofReal
  dsimp only
  rw [lintegral_mul_const _ he,Kernel.averageAt,
    ofReal_integral_eq_lintegral_ofReal (κ.average_integrable μ y)
      (Eventually.of_forall (fun _ => κ.nn _))]

include hu in
theorem Kernel.density_integral {g : Plane → ENNReal} (hg : Measurable g) :
    (∫⁻ y, g y ∂(perturb hr μ κ.noise).map Subtype.val) =
      ∫⁻ y, g y ∂volume.withDensity (fun y => ENNReal.ofReal (κ.averageAt μ y)) := by
  rw [lintegral_map hg measurable_subtype_coe,perturb,
    lintegral_map (show Measurable (fun x : Box => g x.val) from hg.comp measurable_subtype_coe) (blend_continuous hr).measurable,
    lintegral_prod_symm (fun p : Box × Box => g (blend hr p.1 p.2).val) (((hg.comp measurable_subtype_coe).comp
      (blend_continuous hr).measurable).aemeasurable),
    lintegral_withDensity_eq_lintegral_mul _ (κ.average_smooth μ).continuous.measurable.ennreal_ofReal hg]
  simp only [Function.comp_apply,Pi.mul_apply]
  simp_rw [κ.translate_integral hr hu hg]
  exact κ.tonelli μ hg

include hu in
theorem Kernel.density_eq :
    (perturb hr μ κ.noise).map Subtype.val =
      volume.withDensity (fun y => ENNReal.ofReal (κ.averageAt μ y)) := by
  ext s hs
  rw [← lintegral_indicator_one hs,← lintegral_indicator_one hs]
  exact κ.density_integral hr hu μ (measurable_const.indicator hs)

end
end RandomGrid.Directions
