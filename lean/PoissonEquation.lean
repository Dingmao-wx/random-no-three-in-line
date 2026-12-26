import PoissonFlux

/-! A bounded solution of the Poisson Stein equation, for every positive mean. -/
namespace Conditioning.Stein
open Finset Real Filter Topology
noncomputable section
variable {μ : ℝ} {k j : ℕ}

variable {h : ℕ → ℝ}

def mean (μ : ℝ) (h : ℕ → ℝ) := ∑' j, poissonMass μ j * h j
def centered (μ : ℝ) (h : ℕ → ℝ) (j : ℕ) := poissonMass μ j * (h j - mean μ h)

theorem mean_sum (hm : 0 < μ) (hh : ∀ j, |h j| ≤ 1) :
    HasSum (fun j => poissonMass μ j * h j) (mean μ h) := by
  refine (Summable.of_norm_bounded _ (poisson_total μ).summable ?_).hasSum
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pm_pos hm _)]
  exact mul_le_of_le_one_right (pm_pos hm _).le (hh _)

theorem mean_le (hm : 0 < μ) (hh : ∀ j, |h j| ≤ 1) : |mean μ h| ≤ 1 := by
  refine abs_le.mpr ⟨hasSum_le ?_ (poisson_total μ).neg (mean_sum hm hh),
    hasSum_le ?_ (mean_sum hm hh) (poisson_total μ)⟩
  · intro j
    have hl := mul_le_mul_of_nonneg_left (abs_le.mp (hh j)).1 (pm_pos hm j).le
    simpa using hl
  · exact fun j => mul_le_of_le_one_right (pm_pos hm _).le (abs_le.mp (hh _)).2

theorem center_sum (hm : 0 < μ) (hh : ∀ j, |h j| ≤ 1) :
    HasSum (centered μ h) 0 := by
  have he := (mean_sum hm hh).sub ((poisson_total μ).mul_right (mean μ h))
  unfold centered
  simpa only [one_mul,sub_self,mul_sub] using he

theorem center_le (hm : 0 < μ) (hh : ∀ j, |h j| ≤ 1) (j : ℕ) :
    |centered μ h j| ≤ 2 * poissonMass μ j := by
  rw [centered,abs_mul,abs_of_pos (pm_pos hm _),mul_comm 2]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (pm_pos hm _).le
  linarith [mean_le hm hh, hh j]

theorem center_tail (hm : 0 < μ) (hh : ∀ j, |h j| ≤ 1) (k : ℕ) :
    |∑ i ∈ range (k+1), centered μ h i| ≤ 2 * (1-∑ i ∈ range (k+1), poissonMass μ i) := by
  have hc := (hasSum_nat_add_iff' (k+1)).mpr (center_sum hm hh)
  rw [zero_sub] at hc
  have hp := ((hasSum_nat_add_iff' (k+1)).mpr (poisson_total μ)).mul_left 2
  rw [← abs_neg]
  refine abs_le.mpr ⟨hasSum_le ?_ hp.neg hc,hasSum_le ?_ hc hp⟩
  · exact fun j => (abs_le.mp (center_le hm hh (j+(k+1)))).1
  · exact fun j => (abs_le.mp (center_le hm hh (j+(k+1)))).2

theorem center_flux (hm : 0 < μ) (hh : ∀ j, |h j| ≤ 1) (k : ℕ) :
    √μ * |∑ i ∈ range (k+1), centered μ h i| ≤ 6 * (μ * poissonMass μ k) := by
  have hz := Real.sqrt_nonneg μ
  by_cases hk : μ ≤ k
  · have hu := mul_le_mul_of_nonneg_left (center_tail hm hh k) hz
    linarith only [hu,right_flux hm hk]
  have hk' : (k:ℝ) ≤ μ := (lt_of_not_ge hk).le
  by_cases h₁ : 1 ≤ μ
  · have hl := (abs_sum_le_sum_abs (centered μ h) (range (k+1))).trans
      (sum_le_sum fun i _ => center_le hm hh i)
    rw [← mul_sum] at hl
    linarith only [mul_le_mul_of_nonneg_left hl hz,left_flux h₁ hk']
  have he : k = 0 := by
    by_contra hn
    exact h₁ ((show (1:ℝ) ≤ k by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn).trans hk')
  subst k
  have ht := center_tail hm hh 0
  rw [sum_range_one (poissonMass μ)] at ht
  have hp : 1 - poissonMass μ 0 ≤ μ := by
    simp [poissonMass]; linarith [Real.add_one_le_exp (-μ)]
  have hlow : 1 ≤ 3 * poissonMass μ 0 := by
    simp only [poissonMass,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one,Real.exp_neg]
    rw [← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),one_mul]
    exact (Real.exp_le_exp.mpr (le_of_not_ge h₁)).trans (by linarith [Real.exp_one_lt_d9])
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr (le_of_not_ge h₁))).trans ?_
  linarith [mul_le_mul_of_nonneg_left hlow hm.le]

def solution (μ : ℝ) (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => (∑ j ∈ range (k+1), centered μ h j) / (μ * poissonMass μ k)

theorem solution_bound (hm : 0 < μ) (hh : ∀ j, |h j| ≤ 1) (k : ℕ) :
    |solution μ h k| ≤ 6 / √μ := by
  cases k with
  | zero => rw [solution,abs_zero]; positivity
  | succ k =>
    have hp := mul_pos hm (pm_pos hm k)
    rw [solution,abs_div,abs_of_pos hp,div_le_div_iff₀ hp (Real.sqrt_pos.mpr hm),mul_comm]
    exact center_flux hm hh k

theorem stein_equation (hm : 0 < μ) (h : ℕ → ℝ) (k : ℕ) :
    μ * solution μ h (k+1) - k * solution μ h k = h k - mean μ h := by
  have h₁ (i : ℕ) : μ * solution μ h (i+1) * poissonMass μ i =
      ∑ j ∈ range (i+1), centered μ h j := by
    rw [solution,mul_right_comm,mul_div_cancel₀ _ (mul_pos hm (pm_pos hm i)).ne']
  apply mul_right_cancel₀ (pm_pos hm k).ne'
  rw [sub_mul,h₁,sum_range_succ]
  have he : (k:ℝ) * solution μ h k * poissonMass μ k = ∑ j ∈ range k, centered μ h j := by
    cases k with
    | zero => simp
    | succ k => rw [mul_right_comm,pm_step,← h₁,mul_right_comm]
  rw [he,add_sub_cancel_left,centered,mul_comm]

end
end Conditioning.Stein
