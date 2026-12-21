import RandomGrid.SliceLaw

/-! The uniform square law has projection density bounded by two,
including the diagonal parameters. -/
namespace RandomGrid.Directions
open Real MeasureTheory Set Filter
noncomputable section

def uniformBox : Measure Box :=
  ENNReal.ofReal (1/4) • Measure.comap Subtype.val (volume : Measure Plane)

def flat : Plane → ℝ := square.indicator (fun _ => (1:ℝ)/4)

theorem measurable_square : MeasurableSet square :=
  measurableSet_Icc.prod measurableSet_Icc

theorem uniformBox_map :
    uniformBox.map Subtype.val = ENNReal.ofReal (1/4) • volume.restrict square := by
  rw [uniformBox,Measure.map_smul,(MeasurableEmbedding.subtype_coe measurable_square).map_comap,
    Subtype.range_coe]

instance uniformBox_prob : IsProbabilityMeasure uniformBox := by
  constructor
  have hm := congrArg (fun m : Measure Plane => m univ) uniformBox_map
  simp only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ] at hm
  rw [hm]
  change ENNReal.ofReal (1/4) * ((volume : Measure ℝ).prod volume) square = 1
  rw [square,Measure.prod_prod,volume_Icc,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem uniformBox_law : PlaneLaw uniformBox flat := by
  refine ⟨measurable_const.indicator measurable_square,?_,?_⟩
  · intro x hx
    exact Classical.byContradiction (fun hn => hx (indicator_of_not_mem hn _))
  · have he : (fun x => ENNReal.ofReal (flat x)) =
        square.indicator (fun _ => ENNReal.ofReal (1/4)) := by
      funext x
      by_cases hx : x ∈ square <;> simp [flat,hx]
    rw [uniformBox_map,he,withDensity_indicator measurable_square,withDensity_const]

theorem flat_bound (s : Screen) : sliceMass flat s ≤ ENNReal.ofReal 2 := by
  have hh : ∀ w : Height, slice flat s.1.1 s.1.2 s.2 w ≤ 2 := by
    intro w
    have hy := s.1.2.property.2
    rw [slice,div_le_iff₀ (by linarith)]
    unfold flat
    by_cases h : sectionPoint s.1.1 s.1.2 s.2 w ∈ square
    · rw [indicator_of_mem h]
      linarith
    · rw [indicator_of_not_mem h]
      linarith
  refine (lintegral_mono (μ := heights) (g := fun _ => ENNReal.ofReal 2)
    (fun w => ENNReal.ofReal_le_ofReal (hh w))).trans ?_
  rw [lintegral_const,measure_univ,mul_one]

theorem uniformBox_bound : ∀ᵐ s ∂xi, density uniformBox s ≤ 2 := by
  filter_upwards [uniformBox_law.derivative] with s hs
  rw [density,hs]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (flat_bound s)).trans_eq
    (ENNReal.toReal_ofReal (by norm_num))

theorem uniformBox_finite : J uniformBox ≠ ⊤ := by
  refine J_finite.mpr ⟨?_,?_⟩
  · rw [uniformBox_law.projection]
    exact withDensity_absolutelyContinuous _ _
  · apply (integrable_const ((2:ℝ)^3)).mono'
      ((density_measurable _).pow_const 3).aestronglyMeasurable
    filter_upwards [uniformBox_bound] with s hs
    rw [Real.norm_eq_abs,abs_pow,abs_of_nonneg (density_nn _ _)]
    exact pow_le_pow_left₀ (density_nn _ _) hs _

end
end RandomGrid.Directions
