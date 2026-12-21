import RandomGrid.Extension

/-! Choosing a cut at the cube root of n gives a uniform inverse
cube-root saving for each step of the two-pencil expansion. -/
namespace RandomGrid.Scan
open Real Filter
noncomputable section
variable {n : ℕ}

def root3 (n : ℕ) := exp (logN n / 3)

theorem root3_cube (hn : 0 < n) : root3 n ^ 3 = (n:ℝ) := by
  rw [root3,← exp_nat_mul,show (↑(3:ℕ):ℝ)*(logN n/3) = logN n by norm_num; ring,
    logN,exp_log (by positivity)]

theorem root3_ge (hn : 0 < n) : 1 ≤ root3 n :=
  one_le_exp_iff.mpr (div_nonneg (Directions.logN_nn hn) (by norm_num))

theorem ceil_twice {a : ℝ} (h : 1 ≤ a) : (⌈a⌉₊:ℝ) ≤ 2*a := by
  linarith [Nat.ceil_lt_add_one (show 0 ≤ a by linarith)]

theorem extension_estimate (hn : 0 < n) (hl : 1 ≤ logN n) :
    extension n ⌈root3 n⌉₊ (9*(⌈logN n ^ 3⌉₊:ℝ)^2+108) ≤
      30000 * logN n ^ 12 * root3 n ^ 2 := by
  let L := logN n
  let R := root3 n
  let H := ⌈R⌉₊
  let B : ℝ := 9*(⌈L^3⌉₊:ℝ)^2+108
  have hr : 1 ≤ R := root3_ge hn
  have hp : 0 < R := exp_pos _
  have hc : R ≤ (H:ℝ) := Nat.le_ceil _
  have h₁ : 1 ≤ L^6 := one_le_pow₀ hl
  have h₂ : L ≤ L^6 := le_self_pow₀ hl (by decide)
  have hb : B ≤ 144 * L^6 := by
    unfold B
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) (ceil_twice (one_le_pow₀ (n := 3) hl)) 2]
  have hs : B+9*H ≤ 162 * L^6 * R := by
    have hu : (H:ℝ) ≤ 2*R := ceil_twice hr
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ L^6) hr,le_mul_of_one_le_left hp.le h₁]
  have ht : B+9*(L+1) ≤ 162 * L^6 := by linarith
  have hv : 4*n/(H:ℝ) ≤ 4*R^2 := by
    rw [div_le_iff₀ (hp.trans_le hc)]
    have he : R^3 = n := root3_cube hn
    linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg R)]
  change (B+9*H)^2 + 4*n/(H:ℝ)*(B+9*(L+1)) ≤ 30000*L^12*R^2
  have hL : 0 ≤ L := by exact zero_le_one.trans hl
  have hB : 0 ≤ B := by unfold B; positivity
  refine (add_le_add (pow_le_pow_left₀ (by positivity) hs 2)
    (mul_le_mul hv ht (by positivity) (by positivity))).trans ?_
  linarith [mul_le_mul_of_nonneg_right (le_self_pow₀ h₁ (by decide : 2 ≠ 0)) (sq_nonneg R),
    mul_nonneg (pow_nonneg hL 12) (sq_nonneg R)]

end
end RandomGrid.Scan
