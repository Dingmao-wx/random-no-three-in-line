import RandomGrid.DirectionCube

/-! Ordered triples of distinct sites. Repeated indices are controlled
by three pair coincidences without any lower bound on the line mass. -/
namespace RandomGrid.Directions
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]

def orderedTerm (w : α → ℝ) (x y z : α) :=
  if x ≠ y ∧ x ≠ z ∧ y ≠ z then w x*w y*w z else 0

def distinctMass (w : α → ℝ) (S : Finset α) :=
  ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, orderedTerm w x y z

variable {w : α → ℝ} {C : ℝ}

theorem repeat_bound (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, w x ≤ C) (x y z : α) :
    0 ≤ w x*w y*w z - orderedTerm w x y z ∧
    w x*w y*w z - orderedTerm w x y z ≤
      (if x = y then C*w y*w z else 0) + (if x = z then C*w y*w z else 0) +
        (if y = z then C*w x*w z else 0) := by
  have hx := hw x
  have hy := hw y
  have hz := hw z
  have h := hx.trans (hc x)
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc x) hy) hz
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc y) hx) hz
  rw [mul_comm (w x) C] at hb
  unfold orderedTerm
  have h₁ := mul_nonneg (mul_nonneg hx hy) hz
  have h₂ := mul_nonneg (mul_nonneg h hy) hz
  have h₃ := mul_nonneg (mul_nonneg h hx) hz
  split_ifs <;> first | (constructor <;> linarith) | tauto

theorem repeat_cost (hw : ∀ x, 0 ≤ w x) (hc : ∀ x, w x ≤ C) (S : Finset α) :
    |(∑ x ∈ S, w x)^3 - distinctMass w S| ≤ 3*C*(∑ x ∈ S, w x)^2 := by
  have he : (∑ x ∈ S, w x)^3 =
      ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, w x*w y*w z := by
    simp only [← mul_sum,← sum_mul]
    ring
  rw [he,distinctMass,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  have hn : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, (w x*w y*w z-orderedTerm w x y z) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ => (repeat_bound hw hc x y z).1
  rw [abs_of_nonneg hn]
  refine (sum_le_sum (fun x _ => sum_le_sum (fun y _ => sum_le_sum
    (fun z _ => (repeat_bound hw hc x y z).2)))).trans ?_
  simp only [sum_add_distrib]
  have h₁ : (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, if x = y then C*w y*w z else 0) =
      C*(∑ x ∈ S, w x)^2 := by
    simp_rw [← ite_sum_zero]
    simp [sum_ite_eq,← mul_sum,← sum_mul]
    ring
  have h₂ : (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, if x = z then C*w y*w z else 0) =
      C*(∑ x ∈ S, w x)^2 := by
    simp [sum_ite_eq,← mul_sum,← sum_mul]
    ring
  have h₃ : (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, if y = z then C*w x*w z else 0) =
      C*(∑ x ∈ S, w x)^2 := by
    simp [sum_ite_eq,← mul_sum,← sum_mul]
    ring
  rw [h₁,h₂,h₃]
  exact le_of_eq (by ring)

end
end RandomGrid.Directions
