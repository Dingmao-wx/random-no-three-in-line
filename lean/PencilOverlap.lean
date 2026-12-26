import PencilJoint
import GridMoment

/-! Geometric reduction of the two-witness error to line populations. -/
namespace Conditioning.Square
open Finset Real RandomGrid RandomGrid.Scan Decouple
noncomputable section
open scoped Classical

variable {n : ℕ} {x y z : Point n} {I : Finset (Point n)} {p C : ℝ}

def lineLoad (x z : Point n) : ℝ := if x = z then 0 else (punctured x z).card

theorem load_nonneg (x z : Point n) : 0 ≤ lineLoad x z := by
  unfold lineLoad
  split <;> positivity

theorem load_bound (x z : Point n) : lineLoad x z ≤ n := by
  unfold lineLoad
  split
  · positivity
  · rename_i h
    obtain ⟨d,hd⟩ := direction_rep x (punctured x z)
      (mem_image_of_mem _ (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩))
    rw [← hd]
    exact (block_length x d).trans (div_le_self (by positivity) (by exact_mod_cast ht_pos d))

theorem adjacent_bound (x z : Point n) : ((adjacent x z).card:ℝ) ≤ lineLoad x z := by
  unfold adjacent lineLoad
  split
  · simp
  · exact_mod_cast card_le_card (erase_subset ..)

theorem shared_line {u : Point n}
    (hu : u ∈ adjacent x z ∩ adjacent y z) :
    z ∈ punctured x y ∧ u ∈ punctured x y := by
  obtain ⟨hx,hy⟩ := mem_inter.mp hu
  obtain ⟨hzx,hux,huz,h₁⟩ := adjacent_iff.mp hx
  obtain ⟨_,_,_,h₂⟩ := adjacent_iff.mp hy
  have h₃ : det z u x = 0 := by unfold det at *; linear_combination h₁
  have h₄ : det z u y = 0 := by unfold det at *; linear_combination h₂
  have h₅ := same_direction huz h₃ h₄
  have h₆ : det x y z = 0 := by unfold det at *; linear_combination h₅
  exact ⟨on_line.mpr ⟨hzx,h₆⟩,on_line.mpr ⟨hux,same_direction hzx
    (by unfold det at *; linear_combination -h₆) h₁⟩⟩

theorem shared_sum (hxy : x ≠ y) :
    (∑ z : Point n, ((adjacent x z ∩ adjacent y z).card:ℝ)) ≤ (lineLoad x y)^2 := by
  calc
    _ ≤ ∑ z : Point n, if z ∈ punctured x y then ((punctured x y).card:ℝ) else 0 := by
      apply sum_le_sum
      intro z _
      split
      · exact_mod_cast card_le_card (show adjacent x z ∩ adjacent y z ⊆ punctured x y from
          fun _ hu => (shared_line hu).2)
      · rename_i hz
        have he : adjacent x z ∩ adjacent y z = ∅ :=
          eq_empty_of_forall_not_mem fun _ hu => hz (shared_line hu).1
        simp [he]
    _ = _ := by
      rw [← sum_filter,show univ.filter (fun z => z ∈ punctured x y) = punctured x y by ext; simp,
        sum_const,nsmul_eq_mul,lineLoad,if_neg hxy,sq]

theorem singleton_cost {α : Type*} [DecidableEq α] (S T : Finset α) (p : ℝ) :
    loadAt p (S.image fun z => ({z} : Finset α)) (T.image fun z => ({z} : Finset α)) ≤
      p^2 * (S.card:ℝ) * T.card + p * (S ∩ T).card := by
  have hi (U : Finset α) : Set.InjOn (fun z => ({z} : Finset α)) ↑U :=
    fun _ _ _ _ h => by simpa using h
  rw [loadAt,sum_image (hi S)]
  calc
    _ ≤ ∑ u ∈ S, ((T.card:ℝ)*p^2 + if u ∈ T then p else 0) := by
      apply sum_le_sum
      intro u _
      rw [sum_image (hi T)]
      have he : (∑ v ∈ T, (p^2 + if u = v then p else 0)) =
          (T.card:ℝ)*p^2 + if u ∈ T then p else 0 := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq]
      rw [← he]
      apply sum_le_sum
      intro v _
      by_cases h : u = v
      · subst v; simp [show p ≤ p^2+p by linarith [sq_nonneg p]]
      · rw [show ({u} : Finset α) ∪ {v} = insert u {v} by ext; simp,
          card_insert_of_not_mem (by simpa using h),card_singleton,if_neg h,add_zero]
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,
        show S.filter (fun u => u ∈ T) = S ∩ T by ext; simp,sum_const,nsmul_eq_mul]
      ring

def overlapLoad (x y : Point n) := ∑ z : Point n, lineLoad x z * lineLoad y z

theorem overlap_nonneg (x y : Point n) : 0 ≤ overlapLoad x y :=
  sum_nonneg fun _ _ => mul_nonneg (load_nonneg ..) (load_nonneg ..)

theorem anchor_sum (hxy : x ≠ y) (hp : 0 ≤ p) :
    (∑ z : Point n, loadAt p (anchors x z) (anchors y z)) ≤
      p^2 * overlapLoad x y + p * (lineLoad x y)^2 := by
  refine (sum_le_sum (fun z _ => singleton_cost (adjacent x z) (adjacent y z) p)).trans ?_
  rw [sum_add_distrib,← mul_sum _ _ p]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (shared_sum hxy) hp)
  unfold overlapLoad
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (adjacent_bound ..) (adjacent_bound ..)
    (by positivity) (load_nonneg ..)) (sq_nonneg _)

def pairError (p : ℝ) (x y : Point n) := p * lineLoad x y + p^3 * overlapLoad x y

theorem anchor_bound (hxy : x ≠ y) (hp : 0 ≤ p) (hu : p ≤ 1/2) (hc : p*n ≤ C) :
    budget p univ (anchors x) (anchors y) ≤ 2*(1+C) * pairError p x y := by
  have hq : 0 < 1-p := by linarith
  have hC : 0 ≤ C := (mul_nonneg hp (Nat.cast_nonneg _)).trans hc
  have hm := load_nonneg x y
  have ho := overlap_nonneg x y
  have h₁ : p/(1-p) ≤ 2*p := (div_le_iff₀ hq).mpr (by nlinarith)
  have h₂ := mul_le_mul_of_nonneg_left (load_bound x y) hp
  have h₃ := mul_le_mul_of_nonneg_right (h₂.trans hc) (mul_nonneg hp hm)
  rw [budget,← mul_sum]
  refine (mul_le_mul h₁ (anchor_sum hxy hp) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) (by positivity)).trans ?_
  unfold pairError
  linarith [show 0 ≤ C * p^3 * overlapLoad x y by positivity,mul_nonneg hp hm]

theorem pair_error_nonneg (hp : 0 ≤ p) (x y : Point n) : 0 ≤ pairError p x y :=
  add_nonneg (mul_nonneg hp (load_nonneg ..)) (mul_nonneg (by positivity) (overlap_nonneg ..))

theorem total_bound (I : Finset (Point n)) (hp : 0 ≤ p) (hu : p ≤ 1/2) (hc : p*n ≤ C) :
    totalCost p univ I anchors ≤ 2*(1+C) * pairSum I (pairError p) := by
  unfold totalCost pairSum
  rw [← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro x _
  rw [mul_sum]
  exact sum_le_sum fun _ hy => anchor_bound (mem_erase.mp hy).1.symm hp hu hc

theorem joining_bound (I : Finset (Point n)) (hp : 0 ≤ p) :
    p * (joining I).card ≤ 2 * pairSum I (pairError p) := by
  have h₁ : ((joining I).card:ℝ) ≤ ∑ x ∈ I, ∑ y ∈ I.erase x, lineLoad x y := by
    have he (S : Finset (Point n)) : (∑ _ ∈ S, (1:ℝ)) = S.card := by simp
    rw [← he,joining]
    refine (sum_cover _ _ _ (fun _ => zero_le_one)).trans ?_
    apply sum_le_sum
    intro x _
    refine (sum_cover _ _ _ (fun _ => zero_le_one)).trans ?_
    apply sum_le_sum
    intro y _
    rw [he]
    exact adjacent_bound ..
  refine (mul_le_mul_of_nonneg_left h₁ hp).trans ?_
  rw [pairSum,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_sum]
  exact sum_le_sum fun y _ => le_add_of_nonneg_right
    (mul_nonneg (pow_nonneg hp 3) (overlap_nonneg x y))

theorem separate_pos (I : Finset (Point n)) (hp : 0 < p) (hu : p ≤ 1/2) :
    0 < separateMass I p :=
  mul_pos (pow_pos hp _) (prod_pos fun _ _ => product_pos hp.le hu _)

theorem log_clear_cost (hp : 0 ≤ p) (hu : p ≤ 1/2) : -(2*p) ≤ log (1-p) := by
  have hq : 0 < 1-p := by linarith
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [Real.log_inv] at hh
  have hi : (1-p)⁻¹ ≤ 1+2*p := (inv_le_iff_one_le_mul₀ hq).mpr (by nlinarith)
  linarith

/-- The comparison for a specified legal set, with an explicit constant and no restriction
on the cardinality of the set. Positivity is included since Real.log is total in Lean. -/
theorem pencil_log_compare (hI : RandomGrid.Legal I) (hp : 0 < p) (hu : p ≤ 1/2)
    (hc : p*n ≤ C) :
    0 < jointMass I p ∧
    |log (jointMass I p / separateMass I p)| ≤ 4*(1+C) * pairSum I (pairError p) := by
  have hq : 0 < 1-p := by linarith
  have hs := separate_pos I hp hu
  obtain ⟨hl,hr⟩ := joint_compare hI hp (by linarith)
  have hj := lt_of_lt_of_le (mul_pos (pow_pos hq _) hs) hl
  have hC := (mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) n)).trans hc
  have he : 0 ≤ pairSum I (pairError p) := div_nonneg
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => pair_error_nonneg hp.le ..) (by norm_num)
  refine ⟨hj,abs_le.mpr ⟨?_,?_⟩⟩
  · have h := log_le_log (pow_pos hq _) ((le_div_iff₀ hs).mpr hl)
    rw [log_pow] at h
    linarith only [h,mul_le_mul_of_nonneg_left (log_clear_cost hp.le hu)
      (Nat.cast_nonneg (α := ℝ) (joining I).card),joining_bound I hp.le,mul_nonneg hC he]
  · have h := log_le_log (div_pos hj hs) ((div_le_iff₀ hs).mpr hr)
    rw [Real.log_exp] at h
    linarith only [h,total_bound I hp.le hu hc,he,mul_nonneg hC he]

end
end Conditioning.Square
