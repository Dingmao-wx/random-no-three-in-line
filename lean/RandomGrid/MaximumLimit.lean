import RandomGrid.Typical

/-! Almost sure limit for the maximum over the random grid. -/
namespace RandomGrid
open Filter Finset Topology Real Coupling MeasureTheory
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {R : (n : ℕ) → Ω → Finset (Point n)}
    {γ s : ℝ}

theorem CountInputs.ae_maximum (H : CountInputs γ) (hg : 0 < γ) (h : Regime p)
    (law : BernLaw μ p R) (hs : 0 < s) (hcrit : γ*s^2 = 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (M (R n ω) : ℝ) / scale p n) atTop (𝓝 s) := by
  apply ae_tendsto_real (f := fun ω n => (M (R n ω) : ℝ) / scale p n)
  · intro a ha
    obtain ⟨y,hy,hy'⟩ := exists_between (max_lt ha hs)
    have hy0 := (le_max_right _ _).trans_lt hy
    have hay := (le_max_left _ _).trans_lt hy
    have hsub : γ*y^2 < 1 := by
      rw [← hcrit]
      exact mul_lt_mul_of_pos_left (by nlinarith) hg
    have hk := h.round_layer hy0
    filter_upwards [H.ae_count hg.le h law hy0 hsub hk] with ω hω
    filter_upwards [hω.1, hk.eventually_const_lt hay, h.scale_top.eventually_gt_atTop 0]
      with n hz hn hm
    refine lt_of_lt_of_le hn (div_le_div_of_nonneg_right ?_ hm.le)
    exact_mod_cast (hit_iff _ _).mp hz
  · intro a ha
    obtain ⟨y,hy,hy'⟩ := exists_between ha
    have hy0 := hs.trans hy
    have hab : 1 < γ*y^2 := by
      rw [← hcrit]
      exact mul_lt_mul_of_pos_left (by nlinarith) hg
    have hneg : rate γ y < 0 := by
      unfold rate
      nlinarith [mul_lt_mul_of_pos_right hab hy0]
    have hk := h.round_layer hy0
    filter_upwards [H.ae_upper h law hy0 hk hneg] with ω hω
    filter_upwards [hω, hk.eventually_lt_const hy', h.scale_top.eventually_gt_atTop 0]
      with n hz hn hm
    rw [zero_mul, exp_zero] at hz
    have hz' : Z (R n ω) ⌈y * scale p n⌉₊ < 1 := by exact_mod_cast hz
    have hh : M (R n ω) < ⌈y * scale p n⌉₊ := by
      rw [← not_le, ← hit_iff]
      omega
    refine lt_trans (div_lt_div_of_pos_right ?_ hm) hn
    exact_mod_cast hh

def threshold (γ : ℝ) := (√γ)⁻¹

theorem threshold_spec (hg : 0 < γ) : 0 < threshold γ ∧ γ * threshold γ ^ 2 = 1 := by
  unfold threshold
  exact ⟨by positivity, by rw [inv_pow, sq_sqrt hg.le, mul_inv_cancel₀ hg.ne']⟩

theorem CountInputs.ae_threshold (H : CountInputs γ) (hg : 0 < γ) (h : Regime p)
    (law : BernLaw μ p R) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (M (R n ω) : ℝ) / scale p n) atTop (𝓝 (threshold γ)) :=
  H.ae_maximum hg h law (threshold_spec hg).1 (threshold_spec hg).2

end
end RandomGrid
