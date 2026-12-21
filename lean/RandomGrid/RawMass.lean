import RandomGrid.Row

/-! The grid quadrature estimate for one projection line with raw
weights (before normalizing by the total grid mass). -/
namespace RandomGrid.Directions
open Real MeasureTheory Finset
noncomputable section

variable {n : ℕ} {δ : ℝ} {μ : Measure Box} {f : Plane → ℝ}

def rawWeight (f : Plane → ℝ) (x : Point n) := 4*f (embed x)/(n:ℝ)^2

def levelMass (w : Point n → ℝ) (d : Normal n δ) (k : ℕ) :=
  ∑ x ∈ lineSites d k, w x

def idealMass (f : Plane → ℝ) (d : Normal n δ) (k : ℕ) :=
  profile f d.1 (slopeY d) (location d k) / count d

theorem location_mem (hn : 0 < n) (d : Normal n δ) {k : ℕ} (hk : k < count d) :
    location d k ∈ Set.Icc (-1:ℝ) 1 :=
  Set.Ico_subset_Icc_self (node_range hn (high_pos d) _ _ hk)

theorem mass_difference (f : Plane → ℝ) (d : Normal n δ) (k : ℕ) (hn : 0 < n) :
    levelMass (rawWeight f) d k - idealMass f d k =
      ((∑ x ∈ lineSites d k, 4*f (embed x)/(1-slopeY d)) -
        ((n:ℝ)/high d)*profile f d.1 (slopeY d) (location d k)) *
        (1-slopeY d)/(n:ℝ)^2 := by
  have hh := high_pos d
  have hy : 1-slopeY d ≠ 0 := by linarith [(slope_range d).2]
  rw [levelMass,rawWeight_sum_aux,idealMass,← sum_div,sub_mul,div_mul_cancel₀ _ hy,sub_div]
  congr 1
  rw [count,slopeY,normalY,Nat.cast_mul,Nat.cast_add]
  field_simp
  ring
where
  rawWeight_sum_aux : (∑ x ∈ lineSites d k, rawWeight f x) =
      (∑ x ∈ lineSites d k, 4*f (embed x))/(n:ℝ)^2 := by
    simp only [rawWeight,sum_div]

theorem Interior.raw_estimate (hf : Interior μ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} {δ : ℝ} (d : Normal n δ), high d ≤ n →
      ∀ k < count d, |levelMass (rawWeight f) d k - idealMass f d k| ≤ C/(n:ℝ)^2 := by
  obtain ⟨C,hc,hq⟩ := hf.strand_sum
  refine ⟨C,hc,?_⟩
  intro n δ d hh k hk
  have hn := (high_pos d).trans_le hh
  obtain ⟨r,hr,h⟩ := line_residue d k
  have hu := hq n _ r hr hh d.1 _ (slope_range d) _ (location_mem hn d hk)
  rw [mass_difference f d k hn,hf.row_sum hr hh h,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (n:ℝ))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hy : |1-slopeY d| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(slope_range d).1,(slope_range d).2]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hu

theorem mass_sum (w : Point n → ℝ) (d : Normal n δ) :
    ∑ k ∈ range (count d), levelMass w d k = ∑ x, w x := by
  simp only [levelMass,lineSites,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  obtain ⟨i,hi,ht,_⟩ := site_index d x
  change (∑ k ∈ range (count d), if (base d).value x = start d+k then w x else 0) = w x
  simp [← ht,hi]

end
end RandomGrid.Directions
