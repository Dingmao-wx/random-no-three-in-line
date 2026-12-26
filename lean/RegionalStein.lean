import PotentialVariance

/-! An explicit uniform error for replacing a regional isolate count by a Poisson variable. -/
namespace Conditioning.Square
open Finset Real Filter Topology RandomGrid RandomGrid.Scan Decouple Stein
noncomputable section
open scoped Classical
variable {n : ℕ} {p c C d μ : ℝ} {x y : Point n}

theorem mean_zero (h : ℕ → ℝ) : Stein.mean 0 h = h 0 := by
  rw [Stein.mean,tsum_eq_single 0]
  · simp [poissonMass]
  · intro j hj
    simp [poissonMass,zero_pow hj]

theorem mean_unit (hm : 0 ≤ μ) {h : ℕ → ℝ} (hh : ∀ j, |h j| ≤ 1) :
    |Stein.mean μ h| ≤ 1 := by
  rcases hm.eq_or_lt with h|h
  · rw [← h,mean_zero]; exact hh _
  · exact Stein.mean_le h hh

def steinRate (n : ℕ) (c C : ℝ) :=
  6 * (√(C/n + varRate n c C) + 2*√(C^3/n))

theorem stein_rate_zero (hc : 0 < c) (C : ℝ) :
    Tendsto (fun n => steinRate n c C) atTop (𝓝 0) := by
  have ht (x : ℝ) : Tendsto (fun n : ℕ => x/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [zero_add,Real.sqrt_zero,mul_zero] using
    ((((ht C).add (var_rate_zero hc C)).sqrt).add ((ht (C^3)).sqrt.const_mul 2)).const_mul 6

theorem rate_conversion (hn : 0 < n) (hd : 0 < d) (hC : d ≤ C)
    (hm : 0 < μ) (hμ : μ ≤ (n:ℝ)^2*(d/n)) :
    6/√μ * (√(μ * (d/n + varRate n c C)) + 2*(d/n)*μ) ≤ steinRate n c C := by
  have h₁ : d/n * √μ ≤ √(C^3/n) := by
    have h := hd.trans_le hC
    rw [Real.le_sqrt (by positivity) (by positivity),mul_pow,Real.sq_sqrt hm.le]
    refine (mul_le_mul_of_nonneg_left hμ (sq_nonneg _)).trans ?_
    rw [show (d/n)^2*((n:ℝ)^2*(d/n)) = d^3/n by field_simp; ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hd.le hC 3) (by positivity)
  have h₂ := Real.sqrt_le_sqrt (add_le_add (div_le_div_of_nonneg_right hC
    (Nat.cast_nonneg (α := ℝ) n)) (le_refl (varRate n c C)))
  rw [Real.sqrt_mul hm.le,steinRate]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add h₂ (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)))
      (by norm_num : (0:ℝ) ≤ 6))
  apply le_of_eq
  rw [div_mul_eq_mul_div,div_eq_iff (Real.sqrt_pos.mpr hm).ne']
  linear_combination -12 * (d/n) * Real.sq_sqrt hm.le

theorem regional_stein (R : Finset (Point n)) (hn : 0 < n)
    (hc : 0 < c) (hd : c ≤ d) (hC : d ≤ C) (hu : d/n ≤ 1/2)
    {β : Type*} {L : Finset (Point n) → β} (hl : Invariant (triples n) R L)
    {h : β → ℕ → ℝ} (hh : ∀ b j, |h b j| ≤ 1) :
    |jointGap (triples n) R (d/n) (regionMean R (d/n)) L h| ≤ steinRate n c C := by
  have hp := hc.trans_le hd
  have ht : 0 < d/n := by positivity
  have ht' : d/n ≤ 1 := by linarith
  rcases R.eq_empty_or_nonempty with rfl|hr
  · have he : regionMean (∅ : Finset (Point n)) (d/n) = 0 := by simp [region_mean]
    simp only [jointGap,he,mean_zero,number,empty_inter,card_empty,sub_self,abs_zero]
    unfold steinRate
    positivity
  have hm := region_positive hr ht hu
  refine (core_comparison (triples n) R ht.le ht' hm (number_mean R _) hl hh).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt
    (potential_uniform R hn hc hd hC hu)) le_rfl) (by positivity : 0 ≤ 6/√(regionMean R (d/n)))).trans
    (rate_conversion hn hp hC hm (region_ceiling R ht.le ht'))

theorem uniform_regional_stein (hc : 0 < c) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ Set.Icc c C, ∀ R : Finset (Point n),
      ∀ h : Finset (Point n) → ℕ → ℝ, (∀ b j, |h b j| ≤ 1) →
      |jointGap (triples n) R (d/n) (regionMean R (d/n))
        (remainder (triples n) R) h| < ε := by
  have ht : Tendsto (fun n : ℕ => C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
    (stein_rate_zero hc C).eventually_lt_const he] with n hn hu hr d hd R h hh
  exact (regional_stein R hn hc hd.1 hd.2 ((div_le_div_of_nonneg_right hd.2
    (Nat.cast_nonneg n)).trans hu.le) (remainder_invariant _ _) hh).trans_lt hr

end
end Conditioning.Square
