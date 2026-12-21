import RandomGrid.Simultaneous

/-! The energy inequality extends to bounded measurable nonnegative tests. -/
namespace RandomGrid.Directions
open Approximation Real MeasureTheory Filter Set
noncomputable section

variable {B : ℝ} {f g : Screen → ℝ}

theorem Admissible.eval_range {T : Test} {K : ℝ} (h : Admissible T B K)
    (s : Screen) : evaluate T s ∈ Icc 0 B :=
  h.range s.1.1 _ s.1.2.property _ s.2.property

theorem bounded_power {μ : Measure Screen} [IsFiniteMeasure μ]
    (hf : Measurable f) (hr : ∀ s, f s ∈ Icc 0 B) (k : ℕ) :
    Integrable (fun s => (f s)^k) μ :=
  bounded_integrable (hf.pow_const _) (fun s => ⟨pow_nonneg (hr s).1 k,
    pow_le_pow_left₀ (hr s).1 (hr s).2 k⟩)

theorem power_diff {μ : Measure Screen} [IsFiniteMeasure μ] {C ε : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hr : ∀ s, f s ∈ Icc 0 B) (hs : ∀ s, g s ∈ Icc 0 B) (k : ℕ)
    (hc : 0 ≤ C) (hl : ∀ s, |f s^k-g s^k| ≤ C*|f s-g s|)
    (he : (∫ s, |f s-g s| ∂μ) ≤ ε) :
    |(∫ s, f s^k ∂μ) - ∫ s, g s^k ∂μ| ≤ C*ε := by
  have h₁ := bounded_power (μ := μ) hf hr k
  have h₂ := bounded_power (μ := μ) hg hs k
  have h₃ := (bounded_integrable (μ := μ) hf hr).sub (bounded_integrable hg hs)
  rw [← integral_sub h₁ h₂,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans (integral_mono (h₁.sub h₂).norm (h₃.abs.const_mul C)
    (fun s => by simpa only [Pi.sub_apply,Real.norm_eq_abs] using hl s)) ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he hc

def dualValue (μ : Measure Box) (f : Screen → ℝ) :=
  constant * (3*(∫ s, f s^2 ∂rho μ) - 2*(∫ s, f s^3 ∂xi))

theorem EnergyLE.measurable {μ : Measure Box} [IsProbabilityMeasure μ] {c : ℝ}
    (h : EnergyLE μ c) (hb : 0 ≤ B) (hf : Measurable f) (hr : ∀ s, f s ∈ Icc 0 B) :
    dualValue μ f ≤ c := by
  by_contra! hn
  have ha : 0 < constant := by unfold constant; positivity
  let D := constant*(6*B+6*B^2)
  let ε := (dualValue μ f-c)/(D+1)
  have hd : 0 ≤ D := by unfold D; positivity
  have he : 0 < ε := div_pos (sub_pos.mpr hn) (by positivity)
  obtain ⟨T,K,ht,hρ,hξ⟩ := simultaneous (μ := rho μ) (ν := xi) hb hf hr he
  have h₂ := power_diff hf ht.continuous_eval.measurable hr ht.eval_range 2
    (by positivity : 0 ≤ 2*B) (by
      intro s
      obtain ⟨hu,hu'⟩ := hr s
      obtain ⟨hv,hv'⟩ := ht.eval_range s
      rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hu hv)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) hρ
  have h₃ := power_diff hf ht.continuous_eval.measurable hr ht.eval_range 3
    (by positivity : 0 ≤ 3*B^2) (fun s => cube_diff (hr s) (ht.eval_range s)) hξ
  have hu := h T B K ht
  rw [ht.pairing] at hu
  have ht' : ε*(D+1) = dualValue μ f-c := div_mul_cancel₀ _ (by positivity)
  unfold D dualValue at ht'
  linarith only [hu,ht',he,mul_le_mul_of_nonneg_left (abs_le.mp h₂).2 ha.le,
    mul_le_mul_of_nonneg_left (abs_le.mp h₃).1 ha.le]

end
end RandomGrid.Directions
