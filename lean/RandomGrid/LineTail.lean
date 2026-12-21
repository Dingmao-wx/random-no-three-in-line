import RandomGrid.ScanMarkov

/-! Explicit powers of log n in the one-line stopping estimate. -/
namespace RandomGrid.Scan
open Filter Real Finset
noncomputable section

def degree (L : ℝ) := ⌈L^14⌉₊

theorem degree_small {L : ℝ} (hl : 4 ≤ L) :
    (degree L:ℝ)*(1/L^32) ≤ (1/L^12)/2 := by
  have hp : 0 < L := by linarith
  have hu : (degree L:ℝ) ≤ 2*L^14 := by
    have h : 1 ≤ L^14 := one_le_pow₀ (by linarith)
    unfold degree
    linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ L^14))]
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1/L^32)).trans ?_
  have hh : 4 ≤ L^6 := hl.trans (le_self_pow₀ (by linarith) (by decide))
  rw [mul_one_div,← div_mul_eq_div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hh (pow_nonneg hp.le 26)]

theorem degree_cost {L : ℝ} (hl : 4 ≤ L) :
    4*(degree L:ℝ)^2*(1/L^30)-(degree L:ℝ)*(1/L^12) ≤ -(L^2)/2 := by
  have hp : 0 < L := by linarith
  have hu : (degree L:ℝ) ≤ 2*L^14 := by
    have h : 1 ≤ L^14 := one_le_pow₀ (by linarith)
    unfold degree
    linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ L^14))]
  have h₁ : 4*(degree L:ℝ)^2*(1/L^30) ≤ 16/L^2 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hu 2) (by norm_num : (0:ℝ) ≤ 4))
      (by positivity : 0 ≤ 1/L^30)).trans_eq ?_
    field_simp
    ring
  have h₂ : L^2 ≤ (degree L:ℝ)*(1/L^12) := by
    rw [mul_one_div,le_div_iff₀ (by positivity),← pow_add]
    exact Nat.le_ceil _
  have hh : 16 ≤ L^2 := by nlinarith
  have ht : 16/L^2 ≤ 1 := (div_le_one (by positivity)).mpr hh
  linarith

theorem Params.line_tail {n : ℕ} (c : Params n)
    (hl : 4 ≤ logN n) (hβ : c.β = 1/logN n^32) (hτ : c.τ = 1/logN n^12)
    (hρ : c.ρ = 1/logN n^30) (d : Dir n) (x : Point n) :
    c.chance (c.lineFailure d x) ≤ exp (-(logN n^2)/2) := by
  have hp : 0 < logN n := by linarith
  refine (c.S_tail d x (degree (logN n)) (by rw [hτ]; positivity)
    (by rw [hβ,hτ]; exact degree_small hl)).trans (exp_le_exp.mpr ?_)
  rw [hτ,hρ]
  exact degree_cost hl

end
end RandomGrid.Scan
