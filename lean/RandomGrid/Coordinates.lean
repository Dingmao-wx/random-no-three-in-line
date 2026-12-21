import RandomGrid.Slice

/-! A change of variables on the whole plane. Nonnegative tests permit
Tonelli before any integrability or boundedness estimate. -/
namespace RandomGrid.Directions
open Real MeasureTheory Set Filter
noncomputable section

theorem affine_lintegral {a : ℝ} (ha : a ≠ 0) (b : ℝ) {g : ℝ → ENNReal}
    (hg : Measurable g) :
    (∫⁻ t, g (a*t+b)) = ∫⁻ z, ENNReal.ofReal |a⁻¹| * g z := by
  have hm : Measurable (fun t => g (t+b)) := hg.comp (measurable_id.add measurable_const)
  rw [← lintegral_map hm (measurable_const.mul measurable_id : Measurable (fun t => a*t)),
    Real.map_volume_mul_left ha,lintegral_smul_measure,lintegral_add_right_eq_self,
    lintegral_const_mul _ hg]
  rfl

variable (l : Label) {y : ℝ}

theorem section_continuous (y : ℝ) :
    Continuous (fun p : Plane => sectionPoint l y p.1 p.2) := by
  rcases l with ⟨s,m⟩
  cases s <;> cases m <;> simp [sectionPoint,place,shift] <;> constructor <;> fun_prop

theorem place_lintegral {g : Plane → ENNReal} (hg : Measurable g) :
    (∫⁻ p, g p) = ∫⁻ w, ∫⁻ t, g (place l t w) := by
  change (∫⁻ p, g p ∂(volume : Measure ℝ).prod volume) = _
  unfold place
  split
  · exact lintegral_prod _ hg.aemeasurable
  · exact lintegral_prod_symm _ hg.aemeasurable

theorem section_lintegral (hy : y ∈ Icc (0:ℝ) (1/2))
    {g : Plane → ENNReal} (hg : Measurable g) :
    (∫⁻ p, g p) = ∫⁻ z, ∫⁻ w, ENNReal.ofReal (1-y)⁻¹ * g (sectionPoint l y z w) := by
  have hm : Measurable (fun p : Plane =>
      ENNReal.ofReal (1-y)⁻¹ * g (sectionPoint l y p.1 p.2)) :=
    measurable_const.mul (hg.comp (section_continuous l y).measurable)
  rw [place_lintegral l hg,lintegral_lintegral_swap
    (f := fun z w => ENNReal.ofReal (1-y)⁻¹ * g (sectionPoint l y z w)) hm.aemeasurable]
  apply lintegral_congr_ae
  apply Eventually.of_forall
  intro w
  have hc : Measurable (fun z => g (sectionPoint l y z w)) :=
    hg.comp ((section_continuous l y).comp (continuous_id.prodMk continuous_const)).measurable
  have hh := affine_lintegral (slope_ne l hy) (shift l y w) hc
  simp only [sectionPoint,add_sub_cancel_right,mul_div_cancel_left₀ _ (slope_ne l hy),
    abs_inv,slope_abs l hy] at hh
  exact hh

theorem supported_lintegral {g : ℝ → ENNReal}
    (hg : ∀ z, g z ≠ 0 → z ∈ Icc (-1:ℝ) 1) :
    (∫⁻ z, g z) = ∫⁻ z in Icc (-1:ℝ) 1, g z := by
  rw [← lintegral_indicator measurableSet_Icc]
  congr 1
  exact (indicator_eq_self.2 (fun z hz => hg z hz)).symm

end
end RandomGrid.Directions
