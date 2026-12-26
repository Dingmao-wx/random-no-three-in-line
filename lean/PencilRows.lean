import PencilOverlap

/-! Uniform and averaged estimates for the dependence between two pencils. -/
namespace Conditioning.Square
open Finset Real RandomGrid RandomGrid.Scan Decouple
noncomputable section
open scoped Classical

variable {n : ℕ} {x y z : Point n} {I : Finset (Point n)} {p C : ℝ}

theorem lineLoad_symm (x y : Point n) : lineLoad x y = lineLoad y x := by
  by_cases h : x = y
  · rw [h]
  have he : insert x (punctured x y) = insert y (punctured y x) := by
    ext z
    by_cases hx : z = x
    · subst z; simp [through h]
    by_cases hy : z = y
    · subst z; simp [through (Ne.symm h)]
    simp only [mem_insert,hx,hy,on_line,ne_eq,not_false_eq_true,true_and,false_or]
    constructor <;> intro hd <;> unfold det at * <;> linear_combination -hd
  have hc := congrArg Finset.card he
  rw [card_insert_of_not_mem (by simp),card_insert_of_not_mem (by simp)] at hc
  rw [lineLoad,lineLoad,if_neg h,if_neg (Ne.symm h),Nat.add_right_cancel hc]

theorem load_power (x : Point n) {k : ℕ} (hk : k ≠ 0) :
    (∑ z : Point n, (lineLoad x z)^k) = ∑ L ∈ linesAt x, (L.card:ℝ)^(k+1) := by
  obtain ⟨he,hd⟩ := partition x
  rw [← add_sum_erase _ _ (mem_univ x),← he,sum_biUnion (by
    intro A ha B hb hne; exact hd A ha B hb hne)]
  rw [show lineLoad x x = 0 by simp [lineLoad],zero_pow hk,zero_add]
  apply sum_congr rfl
  intro L hl
  change (∑ z ∈ L, (lineLoad x z)^k) = _
  calc
    _ = ∑ _z ∈ L, (L.card:ℝ)^k := by
      apply sum_congr rfl
      intro z hz
      have hh := line_unique hl hz
      have hn : z ≠ x := (on_line.mp (show z ∈ punctured x z by rwa [← hh])).1
      rw [lineLoad,if_neg hn.symm,← hh]
    _ = _ := by rw [sum_const,nsmul_eq_mul,pow_succ']

def rowBound (n : ℕ) := 9*(log (n:ℝ)+1)*(n:ℝ)^2

theorem load_row (x : Point n) : (∑ z : Point n, lineLoad x z) ≤ rowBound n := by
  have h := load_power x (by decide : 1 ≠ 0)
  simp only [pow_one] at h
  rw [h]
  exact grid_second x

theorem load_square (x : Point n) : (∑ z : Point n, (lineLoad x z)^2) ≤ 18*(n:ℝ)^3 := by
  rw [load_power x (by decide : 2 ≠ 0)]
  exact grid_third x

theorem overlap_bound (x y : Point n) : overlapLoad x y ≤ 18*(n:ℝ)^3 := by
  have he : (∑ z : Point n, lineLoad x z * lineLoad y z) ≤
      ∑ z : Point n, ((lineLoad x z)^2 + (lineLoad y z)^2)/2 := by
    apply sum_le_sum
    intro z _
    nlinarith [sq_nonneg (lineLoad x z - lineLoad y z)]
  rw [← sum_div,sum_add_distrib] at he
  unfold overlapLoad
  linarith [load_square x,load_square y]

theorem overlap_row (x : Point n) : (∑ y : Point n, overlapLoad x y) ≤ (rowBound n)^2 := by
  have hp : 0 ≤ rowBound n := (sum_nonneg fun _ _ => load_nonneg ..).trans (load_row x)
  unfold overlapLoad
  rw [sum_comm,sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (load_row x) hp)
  rw [sum_mul]
  apply sum_le_sum
  intro z _
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (load_nonneg ..)
  simp_rw [lineLoad_symm _ z]
  exact load_row z

theorem pair_error_symm (p : ℝ) (x y : Point n) : pairError p x y = pairError p y x := by
  rw [pairError,pairError,lineLoad_symm x y]
  unfold overlapLoad
  simp only [mul_comm (lineLoad x _)]

theorem pair_error_max (x y : Point n) (hp : 0 ≤ p) (hc : p*n ≤ C) :
    pairError p x y ≤ C + 18*C^3 := by
  apply add_le_add ((mul_le_mul_of_nonneg_left (load_bound x y) hp).trans hc)
  refine (mul_le_mul_of_nonneg_left (overlap_bound x y) (pow_nonneg hp 3)).trans ?_
  rw [show p^3*(18*(n:ℝ)^3) = 18*(p*n)^3 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 3) (by norm_num)

def errorRow (n : ℕ) (p : ℝ) := p * rowBound n + p^3 * (rowBound n)^2

theorem pair_error_row (x : Point n) (hp : 0 ≤ p) :
    (∑ y : Point n, pairError p x y) ≤ errorRow n p := by
  unfold pairError errorRow
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (load_row x) hp)
    (mul_le_mul_of_nonneg_left (overlap_row x) (pow_nonneg hp 3))

theorem weighted_error (hp : 0 ≤ p) {q : Point n → ℝ} {B : ℝ}
    (hq : ∀ x, 0 ≤ q x) (hb : ∀ x, q x ≤ B) (ht : ∑ x, q x = 1) :
    (∑ x, ∑ y, q x * q y * pairError p x y) ≤ B * errorRow n p := by
  have hB : 0 ≤ B := by
    by_contra! h
    have h₀ := sum_nonpos (s := (univ : Finset (Point n))) (fun x _ => (hb x).trans h.le)
    linarith
  calc
    _ ≤ ∑ x, q x * (B * errorRow n p) := by
      apply sum_le_sum
      intro x _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pair_error_row x hp) hB) (hq x))
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro y _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb y)
        (pair_error_nonneg hp ..)) (hq x)
    _ = _ := by rw [← sum_mul,ht,one_mul]

end
end Conditioning.Square
