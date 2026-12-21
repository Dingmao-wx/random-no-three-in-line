import RandomGrid.ScaleTest
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Formula (1) for every finite positive measure and lower
semicontinuity for weak convergence on the compact square. -/
namespace RandomGrid.Directions
open MeasureTheory Real Filter Topology
open scoped NNReal ENNReal
noncomputable section

theorem normalize_positive (μ : Measure Box) [IsFiniteMeasure μ] (hn : μ ≠ 0) :
    ∃ (ν : Measure Box) (a : ℝ≥0), IsProbabilityMeasure ν ∧ a ≠ 0 ∧ μ = a • ν := by
  haveI : NeZero μ := ⟨hn⟩
  have hp : μ Set.univ ≠ 0 := by simpa using hn
  have hf := measure_ne_top μ Set.univ
  refine ⟨(μ Set.univ)⁻¹ • μ,(μ Set.univ).toNNReal,isProbabilityMeasureSMul,?_,?_⟩
  · exact (ENNReal.toNNReal_pos hp hf).ne'
  · rw [ENNReal.smul_def,ENNReal.coe_toNNReal hf,smul_smul,ENNReal.mul_inv_cancel hp hf,one_smul]

theorem zero_dual (c : ℝ) :
    (∀ T B K, Admissible T B K → functional 0 T ≤ c) ↔ J 0 ≠ ⊤ ∧ (J 0).toReal ≤ c := by
  have hr : rho 0 = 0 := by simp [rho]
  have hj : J 0 = 0 := by
    rw [J,hr,if_pos (Measure.AbsolutelyContinuous.zero xi)]
    have he := Measure.rnDeriv_smul_left xi xi 0
    rw [zero_smul,zero_smul] at he
    refine le_antisymm ?_ bot_le
    refine le_trans (lintegral_mono_ae (g := fun _ => (0:ℝ≥0∞)) ?_) (by simp)
    filter_upwards [he] with z hz
    simp [density,hr,hz]
  rw [hj]
  simp only [ENNReal.zero_ne_top,ne_eq,not_false_eq_true,ENNReal.toReal_zero,true_and]
  constructor
  · intro h
    have ht : Admissible (fun _ _ _ => 0) 0 0 := by
      constructor <;> intros <;> simp
    simpa [functional,evaluate] using h _ _ _ ht
  · intro hc T B K ht
    have hh := integral_nonneg (μ := xi) (fun s => pow_nonneg (ht.eval_range s).1 3)
    rw [functional,hr,integral_zero_measure]
    linarith

theorem finite_dual_formula (μ : Measure Box) [IsFiniteMeasure μ] (c : ℝ) :
    (∀ T B K, Admissible T B K → functional μ T ≤ c) ↔ J μ ≠ ⊤ ∧ (J μ).toReal ≤ c := by
  by_cases hn : μ = 0
  · rw [hn]; exact zero_dual c
  obtain ⟨ν,a,hν,ha,rfl⟩ := normalize_positive μ hn
  exact scaled_dual ν a ha c

theorem continuous_functional {T : Test} {B K : ℝ} (ht : Admissible T B K) :
    Continuous (fun μ : FiniteMeasure Box => functional μ T) := by
  let f : C(Box,ℝ) := ⟨fun x => potential T x,ht.continuous_potential⟩
  have hh := FiniteMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact f)
  have he : (fun μ : FiniteMeasure Box => functional μ T) =
      fun μ : FiniteMeasure Box => (∫ x, f x ∂(μ : Measure Box))/constant -
        2*(∫ s, evaluate T s ^ 3 ∂xi) := by
    funext μ
    rw [functional,ht.square_integral]
    change _ = (∫ x : Box, 3*constant*average (traceSq T x) ∂(μ : Measure Box))/constant - _
    rw [integral_const_mul]
    have hc := constant_pos
    field_simp
    ring
  rw [he]
  exact (hh.div_const constant).sub continuous_const

theorem energy_lsc : LowerSemicontinuous (fun μ : FiniteMeasure Box => J μ) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro b
  by_cases hb : b = ⊤
  · simp [hb]
  rw [isClosed_iff_frequently]
  intro μ hμ
  change J (μ:Measure Box) ≤ b
  have hh : J (μ:Measure Box) ≠ ⊤ ∧ (J (μ:Measure Box)).toReal ≤ b.toReal := by
    apply (finite_dual_formula μ b.toReal).mp
    intro T B K ht
    by_contra! hu
    obtain ⟨ν,hν,hv⟩ := (hμ.and_eventually
      ((continuous_functional ht).continuousAt.tendsto.eventually_const_lt hu)).exists
    change J (ν:Measure Box) ≤ b at hν
    have hf := ne_top_of_le_ne_top hb hν
    exact (not_le_of_gt hv) ((finite_dual_formula ν b.toReal).mpr
      ⟨hf,(ENNReal.toReal_le_toReal hf hb).mpr hν⟩ T B K ht)
  exact (ENNReal.toReal_le_toReal hh.1 hb).mp hh.2

end
end RandomGrid.Directions
