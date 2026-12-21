import RandomGrid.PrimalMinimum

/-! Strict convexity at the level of projected densities. -/
namespace RandomGrid.Directions
open Real MeasureTheory Filter
noncomputable section

def mid (μ ν : Measure Box) (s : Screen) := (density μ s + density ν s)/2

variable {μ ν : Measure Box} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem mid_nn (μ ν : Measure Box) (s : Screen) : 0 ≤ mid μ ν s :=
  div_nonneg (add_nonneg (density_nn _ _) (density_nn _ _)) (by norm_num)

theorem mid_le (μ ν : Measure Box) (s : Screen) :
    mid μ ν s ^ 3 ≤ (density μ s ^ 3 + density ν s ^ 3)/2 := by
  unfold mid
  linarith only [mul_nonneg (add_nonneg (density_nn μ s) (density_nn ν s))
    (sq_nonneg (density μ s-density ν s))]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem mid_integrable (hu : J μ ≠ ⊤) (hv : J ν ≠ ⊤) :
    Integrable (fun s => mid μ ν s ^ 3) xi := by
  exact integrable_of_le_of_le
    ((((density_measurable μ).add (density_measurable ν)).div_const 2).pow_const 3).aestronglyMeasurable
    (Eventually.of_forall (fun s => pow_nonneg (mid_nn μ ν s) 3))
    (Eventually.of_forall (mid_le μ ν)) (integrable_const (0:ℝ))
    (((J_finite.mp hu).2.add (J_finite.mp hv).2).div_const 2)

theorem mid_test (hu : J μ ≠ ⊤) (hv : J ν ≠ ⊤) {T : Test} {B K : ℝ} (ht : Admissible T B K) :
    ((∫ x, payoff T x ∂μ) + ∫ x, payoff T x ∂ν)/2 ≤
      constant * ∫ s, mid μ ν s ^ 3 ∂xi := by
  let f := evaluate T
  have hm : Measurable f := ht.continuous_eval.measurable
  have ha := (J_finite.mp hu).1
  have hb := (J_finite.mp hv).1
  have hi := density_mul ha (bounded_power hm ht.eval_range 2)
  have hj := density_mul hb (bounded_power hm ht.eval_range 2)
  have hk := bounded_power (μ := xi) hm ht.eval_range 3
  have he : (∫ s, 3*((density μ s*f s^2+density ν s*f s^2)/2)-2*f s^3 ∂xi) ≤
      ∫ s, mid μ ν s ^ 3 ∂xi := by
    apply integral_mono ((((hi.add hj).div_const 2).const_mul 3).sub (hk.const_mul 2))
      (mid_integrable hu hv)
    intro s
    change 3*((density μ s*f s^2+density ν s*f s^2)/2)-2*f s^3 ≤ mid μ ν s ^ 3
    refine le_trans (le_of_eq ?_) (cubic_tangent (mid_nn μ ν s) (ht.eval_range s).1)
    unfold f mid
    ring
  have hadd : Integrable (fun s => density μ s*f s^2+density ν s*f s^2) xi := hi.add hj
  rw [integral_sub ((hadd.div_const 2).const_mul 3) (hk.const_mul 2),integral_const_mul,
    integral_const_mul,integral_div,integral_add hi hj] at he
  rw [ht.pairing,ht.pairing,density_integral ha,density_integral hb]
  unfold f at he
  linarith only [mul_le_mul_of_nonneg_left he constant_pos.le]

theorem mid_lower (hu : J μ ≠ ⊤) (hv : J ν ≠ ⊤) :
    gamma ≤ constant * ∫ s, mid μ ν s ^ 3 ∂xi := by
  by_contra! hlt
  let ε := (gamma - constant * ∫ s, mid μ ν s ^ 3 ∂xi)/2
  obtain ⟨T,B,K,ht,hl⟩ := gamma_dual ε (by unfold ε; linarith)
  have h (σ : Measure Box) [IsProbabilityMeasure σ] :
      gamma-ε ≤ ∫ x, payoff T x ∂σ := by
    have hh : (∫ _ : Box, gamma-ε ∂σ) ≤ ∫ x, payoff T x ∂σ :=
      integral_mono (integrable_const _) (ht.continuous_payoff.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (fun x => hl _ x.property)
    simpa [integral_const,Measure.real] using hh
  have hh := add_le_add (h μ) (h ν)
  unfold ε at hh
  linarith only [hlt,hh,mid_test hu hv ht]

end
end RandomGrid.Directions
