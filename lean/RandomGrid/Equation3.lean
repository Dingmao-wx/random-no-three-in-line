import RandomGrid.TripleWeight

/-! Equation (3) and the near-minimal grid weights used by the scan. -/
namespace RandomGrid.Directions
open Real MeasureTheory Filter Topology
noncomputable section

variable {μ : Measure Box} [IsProbabilityMeasure μ] {f : Plane → ℝ}

theorem Interior.equation3 (hf : Interior μ f) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * tripleWeight (n := n) (weight f) / logN n)
      atTop (𝓝 (constant*(J μ).toReal)) := by
  obtain ⟨C,hC⟩ := hf.triple_error
  have ht := (tendsto_const_nhds (x := C)).div_atTop logN_top
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hC,logN_top.eventually_gt_atTop 0,ht.eventually_lt_const hε] with n hn hp hu
  rw [Real.dist_eq,div_sub' hp.ne',← mul_assoc,abs_div,abs_of_pos hp]
  exact (div_le_div_of_nonneg_right hn hp.le).trans_lt hu

def gridRate (w : ∀ n, Point n → ℝ) (n : ℕ) :=
  (n:ℝ)^2 * tripleWeight (w n) / logN n

structure ScanWeights (w : ∀ n, Point n → ℝ) (C : ℝ) : Prop where
  pos : 0 < C
  nn : ∀ n x, 0 ≤ w n x
  mass : ∀ᶠ n in atTop, ∑ x, w n x = 1
  bound : ∀ᶠ n in atTop, ∀ x, w n x ≤ C/(n:ℝ)^2

theorem Interior.scan_weights (hf : Interior μ f) :
    ∃ C, ScanWeights (fun _ => weight f) C := by
  obtain ⟨C,hc,h⟩ := hf.weight_cap
  exact ⟨C,hc,fun _ x => hf.weight_nonneg x,hf.weight_sum,h⟩

theorem near_minimum_weights {ε : ℝ} (he : 0 < ε) :
    ∃ (w : ∀ n, Point n → ℝ) (C b : ℝ), ScanWeights w C ∧
      b < gamma+ε ∧ Tendsto (gridRate w) atTop (𝓝 b) := by
  obtain ⟨σ,g,hσ,hg,_,h⟩ := interior_approximation (div_pos he constant_pos)
  obtain ⟨C,hC⟩ := hg.scan_weights
  refine ⟨_,C,_,hC,?_,hg.equation3⟩
  have hh := mul_lt_mul_of_pos_left h constant_pos
  rw [mul_add,mul_div_cancel₀ _ constant_pos.ne'] at hh
  exact hh

end
end RandomGrid.Directions
