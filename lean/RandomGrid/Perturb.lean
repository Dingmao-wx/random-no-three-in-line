import RandomGrid.ShrinkPenalty

/-! Shrink and add independent noise in the square. The energy
bound is valid for any noise law, even a singular one. -/
namespace RandomGrid.Directions
open Real MeasureTheory Filter Topology
noncomputable section

variable {r B K c : ℝ} {T : Test} {μ ν : Measure Box}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def perturb (hr : r ∈ Set.Ioc (0:ℝ) 1) (μ ν : Measure Box) : Measure Box :=
  (ν.prod μ).map (fun p => blend hr p.1 p.2)

instance perturb_prob (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    IsProbabilityMeasure (perturb hr μ ν) :=
  isProbabilityMeasure_map (blend_continuous hr).measurable.aemeasurable

theorem EnergyLE.shrink_at (h : EnergyLE μ c) (ht : Admissible T B K)
    (hr : r ∈ Set.Ioc (0:ℝ) 1) (z : Box) :
    (∫ x, payoff T (blend hr z x) ∂μ) ≤ c/r^2 := by
  have hc := (blend_continuous hr).comp
    (show Continuous (fun x : Box => (z,x)) by fun_prop)
  have hi : Integrable (fun x => payoff T (blend hr z x)) μ :=
    (ht.continuous_payoff.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj := (ht.shrink hr z).continuous_payoff.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  rw [le_div_iff₀ (pow_pos hr.1 _),mul_comm,← integral_const_mul]
  exact (integral_mono (hi.const_mul _) hj (ht.shrink_payoff hr z)).trans
    (h _ _ _ (ht.shrink hr z))

theorem EnergyLE.perturb (h : EnergyLE μ c) (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (ν : Measure Box) [IsProbabilityMeasure ν] :
    EnergyLE (Directions.perturb hr μ ν) (c/r^2) := by
  intro T B K ht
  have hi : Integrable (fun p : Box × Box => payoff T (blend hr p.1 p.2)) (ν.prod μ) :=
    (ht.continuous_payoff.comp (blend_continuous hr)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Directions.perturb,integral_map (blend_continuous hr).measurable.aemeasurable
    ht.continuous_payoff.aestronglyMeasurable,integral_prod _ hi]
  have hh : (∫ z, ∫ x, payoff T (blend hr z x) ∂μ ∂ν) ≤ ∫ _ : Box, c/r^2 ∂ν :=
    integral_mono hi.integral_prod_left (integrable_const _) (h.shrink_at ht hr)
  simpa [integral_const,Measure.real] using hh

theorem perturb_energy (hr : r ∈ Set.Ioc (0:ℝ) 1) (hf : J μ ≠ ⊤)
    (ν : Measure Box) [IsProbabilityMeasure ν] :
    J (perturb hr μ ν) ≠ ⊤ ∧ (J (perturb hr μ ν)).toReal ≤ (J μ).toReal / r^2 := by
  obtain ⟨hf',hh⟩ := energy_iff.mp ((primal_upper hf).perturb hr ν)
  rw [mul_div_assoc] at hh
  exact ⟨hf',le_of_mul_le_mul_left hh constant_pos⟩

theorem perturb_near_minimum (hm : J μ = minimumEnergy) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, ∃ hr : r ∈ Set.Ioc (0:ℝ) 1, r < 1 ∧
      ∀ ν : Measure Box, IsProbabilityMeasure ν →
        J (perturb hr μ ν) ≠ ⊤ ∧ (J (perturb hr μ ν)).toReal < minimumEnergy.toReal + ε := by
  have ht : ContinuousAt (fun t : ℝ => (J μ).toReal/(1-t)^2) 0 := by fun_prop (disch := norm_num)
  have hh := ht.tendsto.eventually_lt_const (show (J μ).toReal/(1-0)^2 < minimumEnergy.toReal + ε by
    simpa only [hm,sub_zero,one_pow,div_one] using lt_add_of_pos_right minimumEnergy.toReal he)
  have hh' : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 ∧ (J μ).toReal/(1-t)^2 < minimumEnergy.toReal + ε := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))),hh.filter_mono nhdsWithin_le_nhds] with t ha hb hc
    exact ⟨ha,hb,hc⟩
  obtain ⟨t,ha,hb,hc⟩ := hh'.exists
  have hr : 1-t ∈ Set.Ioc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  refine ⟨1-t,hr,by linarith,fun ν hν => ?_⟩
  obtain ⟨hn,hl⟩ := perturb_energy hr (hm.trans_ne (by
    obtain ⟨_,_,hf,hm',_⟩ := energy_minimizer
    rwa [← hm'])) ν
  exact ⟨hn,hl.trans_lt hc⟩

end
end RandomGrid.Directions
