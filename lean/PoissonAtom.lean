import PoissonEquation

/-! For a singleton test the Poisson Stein solution is bounded by 1/μ. -/
namespace Conditioning.Stein
open Finset Real Filter Topology
noncomputable section
variable {μ : ℝ} {k j : ℕ}

def hit (k i : ℕ) : ℝ := if i = k then 1 else 0

theorem hit_bounded (k j : ℕ) : |hit k j| ≤ 1 := by
  unfold hit; split <;> norm_num

theorem hit_mean (μ : ℝ) (k : ℕ) : mean μ (hit k) = poissonMass μ k := by
  rw [mean,tsum_eq_single k]
  · simp [hit]
  · intro i hi; simp [hit,hi]

theorem ratio_order (hm : 0 < μ) (hj : j ≤ k) (d : ℕ) :
    poissonMass μ j * poissonMass μ (k+d) ≤ poissonMass μ k * poissonMass μ (j+d) := by
  induction d with
  | zero => simp [mul_comm]
  | succ d ih =>
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(k+d+1) by positivity)
    rw [← Nat.add_assoc k d 1,← Nat.add_assoc j d 1,mul_left_comm,pm_step]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show (↑(j+d+1):ℝ) ≤ ↑(k+d+1) by exact_mod_cast (show j+d+1 ≤ k+d+1 by omega)) (mul_pos (pm_pos hm _) (pm_pos hm _)).le)
    rw [mul_left_comm (↑(j+d+1):ℝ),pm_step,mul_left_comm,mul_left_comm (poissonMass μ k)]
    exact mul_le_mul_of_nonneg_left ih hm.le

theorem hit_left (hm : 0 < μ) {i : ℕ} (hi : i < k) :
    |∑ j ∈ range (i+1), centered μ (hit k) j| ≤ poissonMass μ i := by
  let d := k-i
  have he : k = i+d := by unfold d; omega
  have ht := (hasSum_nat_add_iff' d).mpr (poisson_total μ)
  have hb : (∑ j ∈ range (i+1), poissonMass μ (j+d)) ≤ 1 := by
    refine (sum_le_hasSum _ (fun _ _ => (pm_pos hm _).le) ht).trans ?_
    exact sub_le_self _ (sum_nonneg fun _ _ => (pm_pos hm _).le)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_of_le_one_right (pm_pos hm i).le hb))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hl := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [centered,hit_mean,hit,if_neg (by omega),zero_sub,mul_neg,abs_neg,
    abs_of_pos (mul_pos (pm_pos hm _) (pm_pos hm _)),he]
  exact ratio_order hm hl d

theorem hit_right (hm : 0 < μ) {i : ℕ} (hi : k ≤ i) :
    |∑ j ∈ range (i+1), centered μ (hit k) j| ≤ poissonMass μ i := by
  have he : (∑ j ∈ range (i+1), centered μ (hit k) j) =
      poissonMass μ k * (1-∑ j ∈ range (i+1), poissonMass μ j) := by
    simp only [centered,hit_mean,hit,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
      sum_ite_eq',if_pos (mem_range.mpr (Nat.lt_succ_of_le hi)),mul_comm (poissonMass μ k),
      sum_mul,sub_mul,one_mul]
  rw [he,abs_of_nonneg (mul_nonneg (pm_pos hm _).le (sub_nonneg.mpr
    (sum_le_hasSum _ (fun _ _ => (pm_pos hm _).le) (poisson_total μ))))]
  refine le_trans ?_ (mul_le_of_le_one_right (pm_pos hm i).le
    (show 1-(∑ j ∈ range (k+1), poissonMass μ j) ≤ 1 from
      sub_le_self _ (sum_nonneg fun _ _ => (pm_pos hm _).le)))
  refine hasSum_le ?_ (((hasSum_nat_add_iff' (i+1)).mpr (poisson_total μ)).mul_left _)
    (((hasSum_nat_add_iff' (k+1)).mpr (poisson_total μ)).mul_left _)
  intro j
  rw [show j+(i+1) = i+(j+1) by omega,show j+(k+1) = k+(j+1) by omega]
  exact ratio_order hm hi _

theorem atom_solution (hm : 0 < μ) (k i : ℕ) : |solution μ (hit k) i| ≤ 1/μ := by
  cases i with
  | zero => rw [solution,abs_zero]; positivity
  | succ i =>
    rw [solution,abs_div,abs_of_pos (mul_pos hm (pm_pos hm _)),div_le_div_iff₀
      (mul_pos hm (pm_pos hm _)) hm,one_mul,mul_comm μ]
    exact mul_le_mul_of_nonneg_right
      (if h : i < k then hit_left hm h else hit_right hm (le_of_not_gt h)) hm.le

end
end Conditioning.Stein
