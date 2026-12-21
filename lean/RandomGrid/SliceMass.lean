import RandomGrid.Coordinates

/-! Projection density by disintegration, valid even for nonsmooth
densities that vanish outside the square. -/
namespace RandomGrid.Directions
open Real MeasureTheory Set Filter
noncomputable section

def sliceMass (f : Plane → ℝ) (s : Screen) :=
  ∫⁻ w, ENNReal.ofReal (slice f s.1.1 s.1.2 s.2 w.val) ∂heights

variable {μ : Measure Box} {f : Plane → ℝ}

theorem sliceMass_measurable (hf : Measurable f) : Measurable (sliceMass f) := by
  have hc : Continuous (fun p : Label × (Angle × Height × Height) =>
      sectionPoint p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    rw [continuous_prod_of_discrete_left]
    rintro ⟨s,m⟩
    have hn : ∀ x : Angle × Height × Height, 1-x.1.val ≠ 0 := fun x => by linarith [x.1.property.2]
    have hh : ∀ x : Angle × Height × Height, x.1.val-1 ≠ 0 := fun x => by linarith [x.1.property.2]
    cases s <;> cases m <;> simp [sectionPoint,place,slope,shift] <;> constructor <;>
      fun_prop (disch := assumption)
  have hm : Measurable (fun p : Label × (Angle × Height × Height) =>
      slice f p.1 p.2.1 p.2.2.1 p.2.2.2) :=
    (measurable_const.mul (hf.comp hc.measurable)).div (by fun_prop)
  exact (hm.comp (show Measurable (fun p : Screen × Height =>
    (p.1.1.1,p.1.1.2,p.1.2,p.2)) by fun_prop)).ennreal_ofReal.lintegral_prod_right'

theorem height_lintegral (g : ℝ → ENNReal)
    (hg : ∀ z, g z ≠ 0 → z ∈ Icc (-1:ℝ) 1) :
    (∫⁻ z, g z.val ∂heights) = ENNReal.ofReal (1/2) * ∫⁻ z, g z := by
  rw [heights,segment,lintegral_smul_measure,lintegral_subtype_comap measurableSet_Icc,
    supported_lintegral hg]
  rfl

structure PlaneLaw (μ : Measure Box) (f : Plane → ℝ) : Prop where
  meas : Measurable f
  inside : ∀ {x}, f x ≠ 0 → x ∈ square
  law : μ.map Subtype.val = volume.withDensity (fun x => ENNReal.ofReal (f x))

theorem Interior.planeLaw (hf : Interior μ f) : PlaneLaw μ f :=
  ⟨hf.smooth.continuous.measurable,fun h => hf.mem_square h,hf.law⟩

theorem PlaneLaw.support (hf : PlaneLaw μ f) (a : Axis) {z w : ℝ}
    (h : ENNReal.ofReal (slice f a.1 a.2 z w) ≠ 0) :
    (z,w) ∈ square := by
  have hx := hf.inside (x := sectionPoint a.1 a.2 z w) (by
    intro he
    simp [slice,he] at h)
  have hz := ray_mem hx a.1 a.2.property
  rw [ray_section a.1 a.2.property] at hz
  have hw : free a.1 (sectionPoint a.1 a.2 z w) ∈ Icc (-1:ℝ) 1 := by
    unfold free
    split
    · exact hx.1
    · exact hx.2
  rw [free_section] at hw
  exact ⟨hz,hw⟩

theorem PlaneLaw.mass (hf : PlaneLaw μ f) (a : Axis) (z : Height) :
    sliceMass f (a,z) = ENNReal.ofReal (1/2) *
      ∫⁻ w, ENNReal.ofReal (slice f a.1 a.2 z w) :=
  height_lintegral _ (fun _ h => (hf.support a h).2)

theorem slice_jacobian (f : Plane → ℝ) (a : Axis) (z w : ℝ) :
    ENNReal.ofReal (1/2) * (ENNReal.ofReal (1/2) * ENNReal.ofReal (slice f a.1 a.2 z w)) =
    ENNReal.ofReal (1-a.2.val)⁻¹ * ENNReal.ofReal (f (sectionPoint a.1 a.2 z w)) := by
  have hn : 0 ≤ 1-a.2.val := by linarith [a.2.property.2]
  rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hn)]
  unfold slice
  congr 1
  ring

end
end RandomGrid.Directions
