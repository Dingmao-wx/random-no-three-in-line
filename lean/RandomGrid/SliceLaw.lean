import RandomGrid.SliceMass

/-! The labelled Radon--Nikodym derivative for a square density. -/
namespace RandomGrid.Directions
open Real MeasureTheory Set Filter
noncomputable section

variable {μ : Measure Box} {f : Plane → ℝ}

theorem PlaneLaw.axis (hf : PlaneLaw μ f) (a : Axis) {g : ℝ → ENNReal}
    (hg : Measurable g) :
    (∫⁻ x, g (ray a.1 x.val a.2) ∂μ) = ∫⁻ z, sliceMass f (a,z)*g z.val ∂heights := by
  let c := ENNReal.ofReal (1/2)
  let F := fun z : ℝ => c * ∫⁻ w, ENNReal.ofReal (slice f a.1 a.2 z w)
  have hs : ∀ z, F z * g z ≠ 0 → z ∈ Icc (-1:ℝ) 1 := by
    intro z h
    by_contra hz
    have he : ∀ w, ENNReal.ofReal (slice f a.1 a.2 z w) = 0 := fun _ =>
      Classical.byContradiction (fun hh => hz (hf.support a hh).1)
    simp [F,he] at h
  have hm : Measurable (fun x : Plane => g (ray a.1 x a.2)) := by
    apply hg.comp
    unfold ray form
    fun_prop
  simp_rw [hf.mass]
  rw [height_lintegral (fun z => F z*g z) hs,← lintegral_map hm measurable_subtype_coe,
    hf.law,lintegral_withDensity_eq_lintegral_mul _ hf.meas.ennreal_ofReal hm]
  simp only [Pi.mul_apply]
  rw [section_lintegral a.1 a.2.property (hf.meas.ennreal_ofReal.mul hm),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  have hw : Measurable (fun w => ENNReal.ofReal (slice f a.1 a.2 z w)) := by
    have hc : Measurable (fun w => sectionPoint a.1 a.2 z w) :=
      ((section_continuous a.1 a.2).comp (continuous_const.prodMk continuous_id)).measurable
    exact (measurable_const.mul (hf.meas.comp hc) |>.div measurable_const).ennreal_ofReal
  dsimp only [F,c]
  rw [← mul_assoc,← mul_assoc,← lintegral_const_mul' _ _ (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),← lintegral_mul_const _ (measurable_const.mul hw)]
  apply lintegral_congr
  intro w
  simp only [ray_section a.1 a.2.property]
  rw [mul_assoc (ENNReal.ofReal (1/2)) (ENNReal.ofReal (1/2)),slice_jacobian,mul_assoc]

theorem PlaneLaw.height (hf : PlaneLaw μ f) (a : Axis) {g : Height → ENNReal}
    (hg : Measurable g) :
    (∫⁻ x, g (project (a,x)).2 ∂μ) = ∫⁻ z, sliceMass f (a,z)*g z ∂heights := by
  have h := hf.axis a (hg.comp (continuous_projIcc
    (a := (-1:ℝ)) (b := 1) (h := by norm_num)).measurable)
  have he : ∀ x : Box, projIcc (-1:ℝ) 1 (by norm_num) (ray a.1 x a.2) = (project (a,x)).2 :=
    fun x => projIcc_of_mem _ (ray_mem x.property a.1 a.2.property)
  simpa only [Function.comp_apply,he,
    projIcc_of_mem _ (Subtype.property _),Subtype.coe_eta] using h

theorem PlaneLaw.projection [IsProbabilityMeasure μ] (hf : PlaneLaw μ f) :
    rho μ = xi.withDensity (sliceMass f) := by
  have hh : ∀ g : Screen → ENNReal, Measurable g →
      (∫⁻ s, g s ∂rho μ) = ∫⁻ s, g s ∂xi.withDensity (sliceMass f) := by
    intro g hg
    have hm := sliceMass_measurable hf.meas
    rw [rho,lintegral_map hg project_continuous.measurable,
      lintegral_prod (fun p => g (project p)) (hg.comp project_continuous.measurable).aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hm hg,xi,
      lintegral_prod (fun p => (sliceMass f * g) p) (hm.mul hg).aemeasurable]
    exact lintegral_congr (fun a => hf.height a (hg.comp (measurable_const.prodMk measurable_id)))
  ext s hs
  rw [← lintegral_indicator_one hs,← lintegral_indicator_one hs]
  exact hh _ (measurable_const.indicator hs)

theorem PlaneLaw.derivative [IsProbabilityMeasure μ] (hf : PlaneLaw μ f) :
    (rho μ).rnDeriv xi =ᵐ[xi] sliceMass f := by
  rw [hf.projection]
  exact Measure.rnDeriv_withDensity xi (sliceMass_measurable hf.meas)

end
end RandomGrid.Directions
