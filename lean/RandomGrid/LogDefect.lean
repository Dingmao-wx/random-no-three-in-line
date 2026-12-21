import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Real.Pi.Bounds
import RandomGrid.Scales

/-! Uniform logarithmic error in the integer dilation sum. -/
namespace RandomGrid.Directions
open Finset Real
noncomputable section

def defect : ℝ := (π^2/6) + 2 * ∑' r : ℕ, 1 / (r:ℝ)^((3:ℝ)/2)

theorem zeta_contract (s : Finset ℕ) (h : 1 ∈ s) :
    ∑ r ∈ s \ {1}, 1/(r:ℝ)^2 ≤ 3/4 := by
  have ht := hasSum_zeta_two.summable.sum_le_tsum s (fun i _ => by positivity)
  rw [hasSum_zeta_two.tsum_eq,sum_eq_sum_diff_singleton_add h] at ht
  norm_num at ht ⊢
  nlinarith [pi_pos,pi_lt_d2]

theorem log_div_bound {H r : ℕ} (hh : 0 < H) (hr : 0 < r) :
    |logN H - logN (H/r)| ≤ 1 + logN r := by
  have hl (k : ℕ) (hk : 0 < k) : 0 ≤ logN k :=
    log_nonneg (by exact_mod_cast hk)
  by_cases h : r ≤ H
  · have hq := Nat.div_pos h hr
    have hq' : (0:ℝ) < ↑(H/r) := by positivity
    have h₀ : (H:ℝ) ≤ 2*r*↑(H/r) := by
      have : H ≤ 2*r*(H/r) := by
        refine (Nat.lt_mul_div_succ H hr).le.trans ?_
        rw [mul_assoc]
        exact (show r*(H/r+1) ≤ r*(2*(H/r)) from Nat.mul_le_mul_left _ (by omega)).trans_eq
          (by ring)
      exact_mod_cast this
    have h₁ : logN (H/r) ≤ logN H := log_le_log hq' (by exact_mod_cast Nat.div_le_self H r)
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    have h₂ := log_le_log (show (0:ℝ) < H by positivity) h₀
    rw [log_mul (by positivity) hq'.ne', log_mul (by norm_num) (by positivity)] at h₂
    unfold logN
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  · rw [Nat.div_eq_of_lt (by omega : H < r),show logN 0 = 0 by simp [logN],
      sub_zero,abs_of_nonneg (hl H hh)]
    have h₁ : logN H ≤ logN r := log_le_log (by positivity) (by exact_mod_cast le_of_not_ge h)
    linarith

theorem log_weight {r : ℕ} (hr : 0 < r) :
    logN r * (1/(r:ℝ)^2) ≤ 2 * (1/(r:ℝ)^((3:ℝ)/2)) := by
  have hp : (0:ℝ) < r := by positivity
  have he : (r:ℝ)^2 = (r:ℝ)^((1:ℝ)/2) * (r:ℝ)^((3:ℝ)/2) := by
    rw [← rpow_add hp,show (1:ℝ)/2+3/2=2 by norm_num,rpow_two]
  have hl := log_le_rpow_div hp.le (by norm_num : (0:ℝ)<1/2)
  rw [he,← mul_div_assoc,← mul_div_assoc,mul_one,mul_one,div_le_div_iff₀
    (by positivity) (by positivity)]
  unfold logN
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ (r:ℝ)^((3:ℝ)/2) by positivity)]

theorem log_defect {H : ℕ} (hh : 0 < H) :
    |logN H * (π^2/6) - ∑ r ∈ Icc 1 H, logN (H/r) * (1/(r:ℝ)^2)| ≤ defect := by
  have ht : HasSum (fun r : ℕ => logN (H/r) * (1/(r:ℝ)^2))
      (∑ r ∈ Icc 1 H, logN (H/r) * (1/(r:ℝ)^2)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro r hr
    rw [mem_Icc] at hr
    rcases eq_or_ne r 0 with h|h
    · simp [h]
    rw [Nat.div_eq_of_lt (by omega : H < r)]
    simp [logN]
  have hz := (hasSum_zeta_two.mul_left (logN H)).sub ht
  have hp := (summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<3/2)).hasSum
  rw [← Real.norm_eq_abs]
  refine hz.norm_le_of_bounded (hasSum_zeta_two.add (hp.mul_left 2)) ?_
  intro r
  by_cases h : r = 0
  · simp [h]
  rw [Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(r:ℝ)^2)]
  have hr := Nat.pos_of_ne_zero h
  refine (mul_le_mul_of_nonneg_right (log_div_bound hh hr) (by positivity)).trans ?_
  rw [add_mul,one_mul]
  exact add_le_add_left (log_weight hr) _

end
end RandomGrid.Directions
