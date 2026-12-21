import RandomGrid.NormalIndex

/-! Control the sums of inverse projection mesh sizes needed for both
the collision term and the error in cubic quadrature. -/
namespace RandomGrid.Directions
open Finset Real
noncomputable section

variable {n : ℕ} {δ : ℝ}

theorem sum_triangle (f : ℕ × ℕ → ℝ) (H : ℕ) :
    ∑ z ∈ triangle H, f z = ∑ h ∈ Icc 1 H, ∑ j ∈ Ico 1 h, f (h,j) := by
  symm
  rw [sum_sigma']
  refine sum_bij (fun z _ => (z.1,z.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨h,j⟩ hz
    simp only [mem_sigma,mem_Icc,mem_Ico] at hz
    exact mem_triangle.mpr ⟨hz.2.1,hz.2.2,hz.1.2⟩
  · rintro ⟨h,j⟩ _ ⟨u,v⟩ _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    rfl
  · rintro ⟨h,j⟩ hz
    obtain ⟨ha,hb,hc⟩ := mem_triangle.mp hz
    refine ⟨⟨h,j⟩,?_,rfl⟩
    simp only [mem_sigma,mem_Icc,mem_Ico]
    omega


theorem inv_triangle (H : ℕ) :
    ∑ z ∈ triangle H, 1/((z.1:ℝ)+z.2) ≤ H := by
  rw [sum_triangle]
  have he : (∑ _h ∈ Icc 1 H, (1:ℝ)) = H := by simp
  refine le_trans ?_ he.le
  apply sum_le_sum
  intro h hh
  have hp : 0 < h := (mem_Icc.mp hh).1
  have hp' : (0:ℝ) < h := by positivity
  refine le_trans (sum_le_sum (g := fun _ => 1/(h:ℝ))
    (fun j _ => one_div_le_one_div_of_le hp' (by simp))) ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,mul_one_div,div_le_iff₀ hp',one_mul]
  exact_mod_cast Nat.sub_le h 1

theorem count_pos (hn : 0 < n) (d : Normal n δ) : 0 < count d := by
  have hh := high_pos d
  unfold count
  positivity

theorem inv_count (hn : 0 < n) (hd : 0 < δ) :
    (∑ d : Normal n δ, 1/(count d:ℝ)) * exp (δ*logN n) ≤ 4 := by
  let H := height n (1-2*δ)
  have hw : ∑ z ∈ window n δ, 1/((z.1:ℝ)+z.2) ≤ H := by
    refine le_trans ?_ (inv_triangle H)
    exact sum_le_sum_of_subset_of_nonneg
      (fun _ hz => (mem_filter.mp (mem_sdiff.mp hz).1).1) (fun _ _ _ => by positivity)
  have hs : (∑ d : Normal n δ, 1/(count d:ℝ)) ≤ ∑ _l : Label, (H:ℝ)/n := by
    rw [Fintype.sum_prod_type]
    apply sum_le_sum
    intro l _
    refine le_trans ?_ (div_le_div_of_nonneg_right hw (by positivity : (0:ℝ) ≤ n))
    rw [← sum_attach (window n δ),sum_div]
    apply sum_le_sum
    intro z _
    simp only [count,high,low,Nat.cast_mul,Nat.cast_add,div_eq_mul_inv,mul_inv_rev]
    exact le_of_eq (by ring)
  rw [sum_const,nsmul_eq_mul,show (univ : Finset Label).card = 4 by decide] at hs
  push_cast at hs
  refine (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans ?_
  have hh : (H:ℝ) ≤ exp ((1-2*δ)*logN n) := Nat.floor_le (exp_pos _).le
  have he : (H:ℝ)*exp (δ*logN n) ≤ n := by
    refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
    rw [← exp_add]
    refine (exp_le_exp.mpr (show (1-2*δ)*logN n + δ*logN n ≤ logN n by
      nlinarith [mul_nonneg hd.le (logN_nn hn)])).trans_eq (exp_log (by positivity))
  rw [mul_assoc,div_mul_eq_mul_div]
  exact mul_le_of_le_one_right (by norm_num) ((div_le_one (by positivity)).mpr he)

theorem inv_cubes (hn : 0 < n) (hd : 0 < δ) :
    ∑ d : Normal n δ, 1/(count d:ℝ)^3 ≤ 4/(n:ℝ)^2 := by
  have hs : (∑ d : Normal n δ, 1/(count d:ℝ)) ≤ 4 :=
    (le_mul_of_one_le_right (sum_nonneg (fun _ _ => by positivity))
      (one_le_exp (mul_nonneg hd.le (logN_nn hn)))).trans (inv_count hn hd)
  refine le_trans ?_ (div_le_div_of_nonneg_right hs (sq_nonneg _))
  rw [sum_div]
  apply sum_le_sum
  intro d _
  have hp := count_pos hn d
  have hh : (n:ℝ) ≤ count d := by
    exact_mod_cast Nat.le_mul_of_pos_right n ((high_pos d).trans_le (Nat.le_add_right _ _))
  rw [← div_mul_eq_div_div,pow_succ]
  exact one_div_le_one_div_of_le (by positivity) (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2) (by positivity))

end
end RandomGrid.Directions
