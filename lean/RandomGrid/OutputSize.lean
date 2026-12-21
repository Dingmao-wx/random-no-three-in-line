import RandomGrid.SecondMoment
import RandomGrid.ScanWitness

/-! Numeric normalization of the first and second moments. -/
namespace RandomGrid.Scan.Params
open Real Finset
noncomputable section
variable {n k : ℕ} {c : Params n}

def deviationConst := 21+81*varianceConst

theorem inflated_lower (k : ℕ) (hl : 20 ≤ logN n) :
    (k:ℝ) ≤ (1-1/logN n^12)*target n k := by
  have hp : 0 < logN n := by linarith
  have hu := (target_upper n k (by linarith)).2
  have hh : (1/logN n^12)*target n k ≤ 2*((k:ℝ)/logN n^3) := by
    rw [one_div,inv_mul_eq_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have he : 2 ≤ logN n^9 := (by linarith : 2 ≤ logN n).trans
      (le_self_pow₀ (by linarith) (by decide))
    have hb := mul_le_mul_of_nonneg_right he
      (show 0 ≤ (k:ℝ)*logN n^3 by positivity)
    linarith [mul_le_mul_of_nonneg_right hu (pow_nonneg hp.le 3),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (pow_nonneg hp.le 3)]
  rw [sub_mul,one_mul]
  linarith [target_eq n k]

theorem normalized_variance {L W K : ℝ} (hl : 1 ≤ L) (hk : L^13 ≤ K)
    (hw : 0 ≤ W) (hu : W ≤ 3*K) :
    W + varianceConst*((3/L^12)*W^2+9*(L+1)*W) + 2*(1/L^12)*W^2 ≤
      deviationConst*K^2/L^12 := by
  have hp := zero_lt_one.trans_le hl
  have hK := (pow_pos hp 13).trans_le hk
  have he : L*W ≤ 3*K^2/L^12 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hk hw,mul_le_mul_of_nonneg_left hu hK.le]
  have he' : W ≤ 3*K^2/L^12 := (le_mul_of_one_le_left hw hl).trans he
  have hs : W^2/L^12 ≤ 9*K^2/L^12 := div_le_div_of_nonneg_right
    ((pow_le_pow_left₀ hw hu 2).trans_eq (by ring)) (by positivity)
  have hm : (3/L^12)*W^2+9*(L+1)*W ≤ 81*K^2/L^12 := by
    calc
      _ = 3*(W^2/L^12)+9*(L*W+W) := by ring
      _ ≤ 3*(9*K^2/L^12)+9*(3*K^2/L^12+3*K^2/L^12) := by gcongr
      _ = _ := by ring
  calc
    _ = W+varianceConst*((3/L^12)*W^2+9*(L+1)*W)+2*(W^2/L^12) := by ring
    _ ≤ 3*K^2/L^12+varianceConst*(81*K^2/L^12)+2*(9*K^2/L^12) := by
      have := varianceConst_pos
      gcongr
    _ = _ := by unfold deviationConst; ring

theorem Tuning.output_size (h : c.Tuning) (hw : ∑ x, c.u x = target n k)
    (hk : logN n^13 ≤ (k:ℝ)) (hm : (1-1/logN n^12)*target n k ≤ c.output.mean) :
    (k:ℝ) ≤ c.output.mean ∧ c.output.mean ≤ target n k ∧
    c.output.deviation (target n k) ≤ deviationConst*(k:ℝ)^2/logN n^12 := by
  have hl : 1 ≤ logN n := by linarith [h.large]
  have hp : 0 ≤ target n k := by rw [← hw]; exact sum_nonneg fun x _ => c.nonneg x
  exact ⟨(inflated_lower k h.large).trans hm,c.mean_upper.trans_eq hw,
    (h.deviation_bound hw hm).trans (normalized_variance hl hk hp (target_upper n k hl).2)⟩

end
end RandomGrid.Scan.Params
