import RandomGrid.SizeEntropy

/-! Size control using the second moment about a deterministic centre.
The centre can be the trial mass W, so no centring correction is lost. -/
namespace RandomGrid.Scan.Law
open Finset Real
noncomputable section

variable {n : ℕ} {S : Finset (Point n)} (P : Law S)

def second := ∑ X ∈ outputs S, P.p X * (X.card:ℝ)^2
def deviation (W : ℝ) := ∑ X ∈ outputs S, P.p X * ((X.card:ℝ)-W)^2

def outlier (W s : ℝ) := ∑ X ∈ outputs S, if s ≤ |(X.card:ℝ)-W| then P.p X else 0

theorem deviation_eq (W : ℝ) : P.deviation W = P.second - 2*W*P.mean + W^2 := by
  have he (X : Finset (Point n)) :
      P.p X*((X.card:ℝ)-W)^2 =
        P.p X*(X.card:ℝ)^2-2*W*(P.p X*X.card)+P.p X*W^2 := by ring
  simp only [deviation,he,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,
    P.total,one_mul,mean,second]

theorem deviation_upper {W ε D : ℝ} (hp : 0 ≤ W)
    (hl : (1-ε)*W ≤ P.mean) (hu : P.second ≤ W^2+D) :
    P.deviation W ≤ D + 2*ε*W^2 := by
  rw [deviation_eq]
  linarith only [hu,mul_le_mul_of_nonneg_left hl hp]

theorem outlier_le {W s : ℝ} (hs : 0 < s) :
    P.outlier W s ≤ P.deviation W/s^2 := by
  rw [le_div_iff₀ (pow_pos hs 2),outlier,sum_mul]
  apply sum_le_sum
  intro X hx
  split
  next h =>
    apply mul_le_mul_of_nonneg_left _ (P.nn X hx)
    simpa only [sq_abs] using pow_le_pow_left₀ hs.le h 2
  next =>
    rw [zero_mul]
    exact mul_nonneg (P.nn X hx) (sq_nonneg _)

theorem miss_le {k : ℕ} {W s : ℝ} (hs : 0 < s) (h : (k:ℝ)+s ≤ W) :
    P.miss k ≤ P.deviation W/s^2 := by
  refine le_trans ?_ (P.outlier_le (W := W) hs)
  apply sum_le_sum
  intro X hx
  by_cases hk : X.card < k
  · have hu : (X.card:ℝ) < k := by exact_mod_cast hk
    have he : s ≤ |(X.card:ℝ)-W| := (le_trans (by linarith) (neg_le_abs _))
    rw [if_pos hk,if_pos he]
  · rw [if_neg hk]
    split
    · exact P.nn X hx
    · exact le_rfl

end
end RandomGrid.Scan.Law
