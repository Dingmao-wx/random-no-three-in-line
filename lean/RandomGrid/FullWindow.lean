import RandomGrid.ProfileOne
import RandomGrid.InverseCount

/-! At cutoff zero the range is exactly all primitive nonexceptional
normal directions up to height n. -/
namespace RandomGrid.Directions
open Real Finset
noncomputable section
variable {n : ℕ} {F : LabelField} {B K : ℝ}

theorem full_primitive (hn : 0 < n) : window n 0 = primitive n := by
  ext ⟨h,j⟩
  rw [full_window hn,mem_primitive]
  tauto

theorem full_high (hn : 0 < n) (d : Normal n 0) : high d ≤ n :=
  ((full_window hn).mp d.2.property).2.2.2

theorem full_labels (hf : ∀ l, Regular (F l) B K) (hn : 0 < n) :
    |total n 0 F - 6*logN n*constant*average F| ≤ 4*directionBound B K := by
  have he : 6*logN n*constant*average F =
      ∑ l : Label, logN n*(6/π^2*integral (F l)) := by
    rw [← mul_sum,← mul_sum,constant,average]
    ring
  rw [he,total,full_primitive hn,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun l _ => (hf l).arithmetic hn)).trans ?_
  rw [sum_const,nsmul_eq_mul,show (univ : Finset Label).card = 4 by decide]
  norm_num

theorem full_inverse (hn : 0 < n) :
    ∑ d : Normal n 0, 1/(count d:ℝ) ≤ 4 := by
  have hw : ∑ z ∈ window n 0, 1/((z.1:ℝ)+z.2) ≤ n := by
    rw [full_primitive hn]
    refine le_trans ?_ (inv_triangle n)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have hs : (∑ d : Normal n 0, 1/(count d:ℝ)) ≤ ∑ _l : Label, (n:ℝ)/n := by
    rw [Fintype.sum_prod_type]
    apply sum_le_sum
    intro l _
    refine le_trans ?_ (div_le_div_of_nonneg_right hw (by positivity : (0:ℝ) ≤ n))
    rw [← sum_attach (window n 0),sum_div]
    apply sum_le_sum
    intro z _
    simp only [count,high,low,Nat.cast_mul,Nat.cast_add,div_eq_mul_inv,mul_inv_rev]
    exact le_of_eq (by ring)
  rw [sum_const,nsmul_eq_mul,show (univ : Finset Label).card = 4 by decide,
    div_self (by positivity : (n:ℝ) ≠ 0)] at hs
  norm_num at hs
  simpa only [one_div] using hs

end
end RandomGrid.Directions
