import RandomGrid.HeightSum

/-! A bounded set of directions may be charged as if their height
were one. Split the remaining inverse heights at an arbitrary cutoff. -/
namespace RandomGrid.Scan
open Finset Real
noncomputable section
open scoped Classical
variable {n H : ℕ}

def side (F : Finset (Dir n)) (d : Dir n) :=
  (if d ∈ F then (1:ℝ) else 0) + 1/(ht d:ℝ)
def shortSide (F : Finset (Dir n)) (H : ℕ) (d : Dir n) :=
  (if d ∈ F then (1:ℝ) else 0) + if d ∈ shortDirs n H then 1/(ht d:ℝ) else 0

theorem side_nn (F : Finset (Dir n)) (d : Dir n) : 0 ≤ side F d := by
  unfold side
  split <;> positivity

theorem shortSide_nn (F : Finset (Dir n)) (H : ℕ) (d : Dir n) :
    0 ≤ shortSide F H d := by
  unfold shortSide
  split_ifs <;> positivity

theorem side_le (F : Finset (Dir n)) (hp : 0 < H) (d : Dir n) :
    side F d ≤ shortSide F H d + 1/H := by
  unfold side shortSide
  split_ifs with hf he he
  · exact le_add_of_nonneg_right (by positivity)
  · rw [add_zero]
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (not_le.mp (show ¬ ht d ≤ H by simpa [shortDirs] using he)).le))
  · exact le_add_of_nonneg_right (by positivity)
  · rw [add_zero]
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (not_le.mp (show ¬ ht d ≤ H by simpa [shortDirs] using he)).le))

theorem short_sum (F : Finset (Dir n)) (H : ℕ) :
    ∑ d, shortSide F H d ≤ F.card + 9*(H:ℝ) := by
  simp only [shortSide,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,mul_one]
  apply add_le_add le_rfl
  rw [sum_by_height]
  refine (sum_le_card_nsmul _ _ 9 ?_).trans ?_
  · intro h hh
    have hp : 0 < h := (mem_Icc.mp hh).1
    refine (sum_le_card_nsmul _ _ (1/(h:ℝ)) ?_).trans ?_
    · intro d hd
      rw [(mem_filter.mp hd).2]
    · rw [nsmul_eq_mul,mul_one_div,div_le_iff₀ (by positivity)]
      exact_mod_cast shell_card n h
  · rw [Nat.card_Icc,add_tsub_cancel_right,nsmul_eq_mul,mul_comm]

theorem side_sum (hn : 0 < n) (F : Finset (Dir n)) :
    ∑ d, side F d/(ht d:ℝ) ≤ F.card + 9*(logN n+1) := by
  have hh := harmonic_dirs n n hn
  rw [full_short hn] at hh
  simp only [side,add_div]
  have he : ∑ d, (if d ∈ F then (1:ℝ) else 0)/(ht d:ℝ) ≤ F.card := by
    simp only [ite_div,zero_div,← sum_filter,filter_mem_eq_inter,univ_inter]
    refine (sum_le_card_nsmul _ _ 1 ?_).trans ?_
    · intro d _
      have hp : (1:ℝ) ≤ ht d := by exact_mod_cast ht_pos d
      exact div_le_self (by norm_num) hp
    · simp
  rw [sum_add_distrib]
  exact add_le_add he (by simpa only [sq,div_mul_eq_div_div] using hh)

end
end RandomGrid.Scan
