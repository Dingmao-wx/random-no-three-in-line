import RandomGrid.Models

/-! Exact first moments for both models, and the finite moment sandwich.
In the order-zero convention the random variable is the hit indicator. -/
namespace RandomGrid
open Finset
noncomputable section

theorem bern_first (n k : ℕ) (p : ℝ) :
    (∑ R ∈ (univ : Finset (Point n)).powerset, bern univ p R * (Z R k : ℝ)) =
    (Z (univ : Finset (Point n)) k : ℝ) * p ^ k := by
  unfold Z
  have hh := inside_first_moment ((univ : Finset (Point n)).powerset)
    (layer univ k) (bern univ p)
  simp_rw [inside_grid] at hh
  rw [hh]
  have he (Y : Finset (Point n)) (hy : Y ∈ layer univ k) :
      (∑ R ∈ covers univ.powerset Y, bern univ p R) = p ^ k := by
    rw [bern_contains p (subset_univ Y), (mem_layer.mp hy).1.2]
  exact (sum_congr rfl he).trans (by rw [sum_const, nsmul_eq_mul])

theorem fixed_first (n k b : ℕ) (hb : b ≤ (univ : Finset (Point n)).card) (hk : k ≤ b) :
    (∑ R ∈ (univ : Finset (Point n)).powersetCard b, fixed univ b R * (Z R k : ℝ)) =
    (Z (univ : Finset (Point n)) k : ℝ) *
      ((b.choose k : ℝ) / (univ : Finset (Point n)).card.choose k) := by
  unfold Z
  have he (Y : Finset (Point n)) (hy : Y ∈ layer univ k) :
      (∑ R ∈ covers (univ.powersetCard b) Y, fixed univ b R) =
      ((b.choose k : ℝ) / (univ : Finset (Point n)).card.choose k) := by
    have hyk := (mem_layer.mp hy).1.2
    rw [fixed_contains hb (subset_univ Y) (hyk.trans_le hk), hyk]
  have hh := inside_first_moment ((univ : Finset (Point n)).powersetCard b)
    (layer univ k) (fixed univ b)
  simp_rw [inside_grid] at hh
  exact hh.trans ((sum_congr rfl he).trans (by rw [sum_const, nsmul_eq_mul]))

def momentValue (j : ℕ) (q : ℝ) : ℝ := if j = 0 then 0 else (j : ℝ) ^ q

@[simp] theorem momentValue_zero (j : ℕ) :
    momentValue j 0 = if 0 < j then 1 else 0 := by
  cases j <;> simp [momentValue]

theorem momentValue_pos (j : ℕ) {q : ℝ} (hq : 0 < q) :
    momentValue j q = (j : ℝ) ^ q := by
  by_cases h : j = 0
  · simp [h, momentValue, Real.zero_rpow hq.ne']
  · simp [momentValue, h]

theorem hit_moment {n : ℕ} (R : Finset (Point n)) (k : ℕ) :
    momentValue (Z R k) 0 = if k ≤ M R then 1 else 0 := by
  simp [hit_iff]

variable {ι : Type*}

theorem small_moments (s : Finset ι) (w : ι → ℝ) (z : ι → ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1) :
    (∑ i ∈ s, w i * momentValue (z i) 0) ≤ (∑ i ∈ s, w i * momentValue (z i) q) ∧
    (∑ i ∈ s, w i * momentValue (z i) q) ≤
      min ((∑ i ∈ s, w i * (z i : ℝ)) ^ q) (∑ i ∈ s, w i * (z i : ℝ)) := by
  refine ⟨sum_le_sum ?_, le_min ?_ (sum_le_sum ?_)⟩
  · intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    by_cases h : z i = 0
    · simp [momentValue, h]
    · have hz : (1:ℝ) ≤ z i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      simpa [momentValue, h] using Real.one_le_rpow hz hq
  · rcases hq.eq_or_lt with h | h
    · rw [← h, Real.rpow_zero, ← hs]
      have h0 : ∀ i ∈ s, w i * momentValue (z i) 0 ≤ w i := by
        intro i hi
        rw [momentValue_zero]
        split <;> simp [hw i hi]
      exact sum_le_sum h0
    · simp_rw [momentValue_pos _ h]
      exact fractional_jensen s w (fun i => (z i : ℝ)) hw hs (fun i _ => Nat.cast_nonneg _) h h1
  · intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    by_cases h : z i = 0
    · simp [momentValue, h]
    · have hz : (1:ℝ) ≤ z i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      simpa [momentValue, h] using Real.rpow_le_rpow_of_exponent_le hz h1

theorem large_moments (s : Finset ι) (w : ι → ℝ) (z : ι → ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    {q : ℝ} (hq : 1 ≤ q) :
    max ((∑ i ∈ s, w i * (z i : ℝ)) ^ q) (∑ i ∈ s, w i * (z i : ℝ)) ≤
      ∑ i ∈ s, w i * momentValue (z i) q := by
  simp_rw [momentValue_pos _ (zero_lt_one.trans_le hq)]
  apply max_le
  · exact Real.rpow_arith_mean_le_arith_mean_rpow s w (fun i => (z i : ℝ)) hw hs
      (fun i _ => Nat.cast_nonneg _) hq
  · apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    by_cases h : z i = 0
    · simp [h, Real.zero_rpow (zero_lt_one.trans_le hq).ne']
    · have hz : (1:ℝ) ≤ z i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      simpa using Real.rpow_le_rpow_of_exponent_le hz hq

end
end RandomGrid
