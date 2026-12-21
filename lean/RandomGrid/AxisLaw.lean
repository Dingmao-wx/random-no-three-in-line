import RandomGrid.EnergyGame
import Mathlib.MeasureTheory.Integral.Prod

/-! Probability measures on the angular parameter and the projection interval. -/
namespace RandomGrid.Directions
open Real Set MeasureTheory
noncomputable section

abbrev Angle := ↥(Set.Icc (0:ℝ) (1/2))
abbrev Height := ↥(Set.Icc (-1:ℝ) 1)
abbrev Axis := Label × Angle
abbrev Screen := Axis × Height

def segment (a b : ℝ) : Measure ↥(Set.Icc a b) := Measure.comap Subtype.val volume

instance finiteSegment (a b : ℝ) : IsFiniteMeasure (segment a b) := by
  constructor
  rw [segment,(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    Set.image_univ,Subtype.range_coe,Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

theorem segment_integral {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x, f x.val ∂segment a b) = ∫ x in a..b, f x := by
  rw [segment,integral_subtype_comap measurableSet_Icc,intervalIntegral.integral_of_le hab,
    integral_Icc_eq_integral_Ioc]

def angles : Measure Axis :=
  ENNReal.ofReal (1/2) • (Measure.count.prod (segment 0 (1/2)))

def heights : Measure Height := ENNReal.ofReal (1/2) • segment (-1) 1

def xi : Measure Screen := angles.prod heights

theorem height_integral (g : ℝ → ℝ) :
    (∫ z, g z.val ∂heights) = (∫ t in (-1:ℝ)..1, g t)/2 := by
  rw [heights,integral_smul_measure,segment_integral (by norm_num),
    ENNReal.toReal_ofReal (by norm_num),smul_eq_mul]
  ring

theorem angle_integral (F : LabelField)
    (hf : Continuous (fun a : Axis => F a.1 a.2.val)) :
    (∫ a, F a.1 a.2.val ∂angles) = average F := by
  rw [angles,integral_smul_measure,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul,
    integral_prod _ (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_count]
  simp_rw [segment_integral (by norm_num : (0:ℝ) ≤ 1/2)]
  unfold average integral
  ring

theorem prob_of_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (h : (∫ _x, (1:ℝ) ∂μ) = 1) : IsProbabilityMeasure μ := by
  constructor
  simp only [integral_const,smul_eq_mul,mul_one,Measure.real] at h
  exact (ENNReal.toReal_eq_one_iff _).mp h

instance angles_prob : IsProbabilityMeasure angles := by
  apply prob_of_one
  have hh := angle_integral (fun _ _ => 1) continuous_const
  rw [hh]
  unfold average integral
  simp only [intervalIntegral.integral_const,smul_eq_mul,Finset.sum_const,nsmul_eq_mul,
    show (Finset.univ : Finset Label).card = 4 by decide]
  norm_num

instance heights_prob : IsProbabilityMeasure heights := by
  apply prob_of_one
  rw [height_integral (fun _ => 1),intervalIntegral.integral_const,smul_eq_mul]
  norm_num

instance xi_prob : IsProbabilityMeasure xi := by unfold xi; infer_instance

end
end RandomGrid.Directions
