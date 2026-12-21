import RandomGrid.FixedTypical

/-! The introductory example b = n. -/
namespace RandomGrid
open Filter Real Topology MeasureTheory Coupling
noncomputable section

def sampleDensity (n : ℕ) := (n:ℝ)⁻¹

theorem sample_fixed : FixedSize sampleDensity id := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  refine ⟨hn,?_,?_⟩
  · have hN : (n:ℝ) ≤ (grid n).card := by
      rw [grid_size,pow_two]
      exact le_mul_of_one_le_right hp.le (by exact_mod_cast hn)
    exact_mod_cast hN
  · rw [grid_size,sampleDensity,id_eq]; field_simp; ring

theorem sample_depth :
    ∀ᶠ n in atTop, depth sampleDensity n = log (logN n)/2 := by
  filter_upwards [eventually_gt_atTop (0:ℕ),logN_top.eventually_gt_atTop 0] with n hn hl
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [depth,sampleDensity,mul_right_comm,mul_inv_cancel₀ hp.ne',one_mul,log_sqrt hl.le]

theorem sample_regime : Regime sampleDensity := by
  have hg := tendsto_log_atTop.comp logN_top
  constructor
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨inv_pos.mpr (zero_lt_one.trans_le hh),inv_le_one_of_one_le₀ hh⟩
  · exact (hg.atTop_div_const (by norm_num : (0:ℝ)<2)).congr'
      (sample_depth.mono fun _ h => h.symm)
  · have ht := ((tendsto_exp_div_pow_atTop 1).comp hg).inv_tendsto_atTop
    have hu := ht.div_const 2
    rw [zero_div] at hu
    refine hu.congr' ?_
    filter_upwards [sample_depth,logN_top.eventually_gt_atTop 0] with n hd hl
    simp only [Pi.inv_apply,Function.comp_apply,exp_log hl,pow_one,inv_div,hd]
    ring

theorem sample_scale :
    ∀ᶠ n in atTop, scale sampleDensity n = n * √(log (logN n)/(2*logN n)) := by
  filter_upwards [sample_depth] with n hn
  rw [scale, hn, div_mul_eq_div_div]

theorem CountInputs.sample_n {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {R : (n : ℕ) → Ω → Finset (Point n)}
    {γ : ℝ} (H : CountInputs γ) (hg : 0 < γ) (law : FixedLaw μ id R) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (M (R n ω) : ℝ) /
      (n * √(log (log n)/(2*log n)))) atTop (𝓝 (threshold γ)) := by
  filter_upwards [H.fixed_ae_threshold hg sample_regime sample_fixed law] with ω hω
  refine hω.congr' ?_
  filter_upwards [sample_scale] with n hn
  rw [hn]
  rfl

end
end RandomGrid
