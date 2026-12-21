import RandomGrid.Amplification
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Error scales in the transfer step in §5. -/
namespace RandomGrid.Coupling
open Real Filter Topology Finset

/-- Estimate the coefficient of one term of (1 + exp(-d))^N. -/
theorem choose_exp (N r : ℕ) (d : ℝ) :
    (N.choose r : ℝ) ≤ exp (r*d + N*exp (-d)) := by
  by_cases hr : r ≤ N
  · have h₁ : exp (-d)^r * 1^(N-r) * (N.choose r : ℝ) ≤ (exp (-d)+1)^N := by
      rw [add_pow]
      exact single_le_sum (f := fun l => exp (-d)^l * (1:ℝ)^(N-l) * (N.choose l : ℝ))
        (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hr))
    have h₂ := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (exp (-d))) N
    simp only [one_pow, mul_one] at h₁
    have he := h₁.trans h₂
    rw [← exp_nat_mul, ← exp_nat_mul, mul_neg, exp_neg, inv_mul_eq_div] at he
    rw [exp_add, mul_comm]
    exact (div_le_iff₀ (exp_pos _)).mp he
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hr), Nat.cast_zero]
    exact (exp_pos _).le

/-- At speed m*d, any fixed slack in the exponent absorbs the
description length of the extra j-k sites. -/
theorem multiplicity_slack {m d : ℕ → ℝ} {j k N : ℕ → ℕ} {x y C a b : ℝ}
    (hm : ∀ᶠ n in atTop, 0 < m n)
    (hd : Tendsto d atTop atTop)
    (hj : Tendsto (fun n => (j n : ℝ) / m n) atTop (𝓝 y))
    (hk : Tendsto (fun n => (k n : ℝ) / m n) atTop (𝓝 x))
    (hxy : x < y)
    (hN : ∀ᶠ n in atTop, (N n : ℝ) ≤ C * m n * exp (d n))
    (hab : b + (y-x) < a) :
    ∀ᶠ n in atTop, exp (b * (m n * d n)) * ((N n).choose (j n - k n) : ℝ) <
      exp (a * (m n * d n)) := by
  let ε := (a-b-(y-x))/2
  have he : 0 < ε := by unfold ε; linarith
  have hc := (hd.const_mul_atTop he).eventually_gt_atTop C
  filter_upwards [hm, hd.eventually_gt_atTop 0, hc, hN, hk.eventually_lt hj hxy,
    (hj.sub hk).eventually_lt_const (show y-x < y-x+ε by linarith)] with n hm' hd' hc' hn hkj hdiff
  have hkn : k n ≤ j n := by
    have hh : (k n : ℝ) / m n < j n / m n := hkj
    exact_mod_cast ((div_lt_div_iff_of_pos_right hm').mp hh).le
  have hδ : ((j n - k n : ℕ) : ℝ) < (y-x+ε) * m n := by
    rw [Nat.cast_sub hkn, ← div_lt_iff₀ hm', sub_div]
    exact hdiff
  have hcost : (N n : ℝ) * exp (-d n) ≤ C * m n := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    exact hn
  have hh : C < ε * d n := hc'
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (choose_exp (N n) (j n-k n) (d n))
    (exp_pos (b * (m n * d n))).le) ?_
  rw [← exp_add, exp_lt_exp]
  have heq : a = b+(y-x)+2*ε := by unfold ε; ring
  rw [heq]
  linarith [mul_lt_mul_of_pos_right hδ hd', mul_lt_mul_of_pos_right hh hm']

/-- Explicit slack for the cost of conditioning. -/
theorem coupling_slack {m d : ℕ → ℝ} {j k : ℕ → ℕ} {x y c : ℝ}
    (hm : ∀ᶠ n in atTop, 0 < m n) (hd : Tendsto d atTop atTop)
    (hj : Tendsto (fun n => (j n : ℝ) / m n) atTop (𝓝 y))
    (hk : Tendsto (fun n => (k n : ℝ) / m n) atTop (𝓝 x))
    (hxy : x < y) (hc : 0 < c) (K : ℝ) :
    ∀ᶠ n in atTop, 2 ≤ c*d n ∧
      (k n : ℝ) + ((y-x)*c/8 * (m n*d n) / (c*d n-1) +
           3 * exp (-(c*d n)) * (K * (m n*d n))) < j n := by
  have ht : Tendsto (fun n => 3*K * (d n * exp (-(c*d n)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_one, neg_mul, mul_zero] using
      (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).comp hd).const_mul (3*K))
  have hpos : 0 < (y-x)/4 := by linarith
  filter_upwards [hm, (hd.const_mul_atTop hc).eventually_ge_atTop 2,
    ht.eventually_lt_const hpos, (hj.sub hk).eventually_const_lt (show (y-x)/2 < y-x by linarith)]
    with n hn hu he hjk
  have hu' : 2 ≤ c*d n := hu
  have hdiff : (y-x)/2 < (j n : ℝ)/m n - (k n : ℝ)/m n := hjk
  rw [← sub_div, lt_div_iff₀ hn] at hdiff
  have h₁ : (y-x)*c/8 * (m n*d n) / (c*d n-1) ≤ (y-x)/4*m n := by
    rw [div_le_iff₀ (by linarith : 0 < c*d n-1)]
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy.le) hn.le)
      (sub_nonneg.mpr hu')]
  have h₂ : 3*K * (d n * exp (-(c*d n))) < (y-x)/4 := he
  exact ⟨hu', by linarith [mul_lt_mul_of_pos_right h₂ hn]⟩

end RandomGrid.Coupling
