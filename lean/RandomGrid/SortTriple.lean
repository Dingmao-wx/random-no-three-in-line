import RandomGrid.Equation3

/-! Sorting the six permutations by an arbitrary injective numbering.
This makes the division by six agree with the scan's definition of R. -/
namespace RandomGrid.Directions
open Finset
noncomputable section

variable {n : ℕ}

theorem col_swap (w : Point n → ℝ) (x y z : Point n) :
    colTerm w y x z = colTerm w x y z := by
  have he : det y x z = -det x y z := by unfold det; ring
  have hd : y ≠ x ∧ y ≠ z ∧ x ≠ z ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    rw [ne_comm (a := y) (b := x),and_comm (a := y ≠ z)]
  simp only [colTerm,he,neg_eq_zero,orderedTerm,hd,mul_comm (w y) (w x)]

theorem col_rotate (w : Point n → ℝ) (x y z : Point n) :
    colTerm w y z x = colTerm w x y z := by
  have he : det y z x = det x y z := by unfold det; ring
  have hd : y ≠ z ∧ y ≠ x ∧ z ≠ x ↔ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    rw [ne_comm (a := y) (b := x),ne_comm (a := z) (b := x)]
    tauto
  simp only [colTerm,he,orderedTerm,hd,show w y*w z*w x = w x*w y*w z by ring]

def earlier (r : Point n → ℕ) (w : Point n → ℝ) (x y z : Point n) :=
  if r x < r y ∧ r y < r z then colTerm w x y z else 0

theorem earlier_add (r : Point n → ℕ) (w : Point n → ℝ) (x y z : Point n) :
    earlier r w x y z + earlier r w y x z =
      if r x < r z ∧ r y < r z ∧ r x ≠ r y then colTerm w x y z else 0 := by
  unfold earlier
  rw [col_swap w x y z]
  split_ifs <;> first | omega | simp_all

theorem six_orders {r : Point n → ℕ} (hr : Function.Injective r) (w : Point n → ℝ)
    (x y z : Point n) :
    (earlier r w x y z + earlier r w y x z) +
    (earlier r w y z x + earlier r w z y x) +
    (earlier r w z x y + earlier r w x z y) = colTerm w x y z := by
  rw [earlier_add,earlier_add,earlier_add,col_rotate w y z x,col_rotate w x y z]
  have he : r x = r y ∨ r x = r z ∨ r y = r z → colTerm w x y z = 0 := by
    rintro (h|h|h) <;> simp [colTerm,orderedTerm,hr h]
  split_ifs <;> first | (simp only [add_zero,zero_add]; done) |
    (rw [he (by omega)]; simp)

theorem rotate_sum (g : Point n → Point n → Point n → ℝ) :
    (∑ x, ∑ y, ∑ z, g y z x) = ∑ x, ∑ y, ∑ z, g x y z := by
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem earlier_sum {r : Point n → ℕ} (hr : Function.Injective r) (w : Point n → ℝ) :
    (∑ x, ∑ y, ∑ z, earlier r w x y z) = tripleWeight w := by
  let g := fun x y z => earlier r w x y z + earlier r w y x z
  have h₁ : (∑ x, ∑ y, ∑ z, g z x y) = ∑ x, ∑ y, ∑ z, g y z x :=
    rotate_sum (fun x y z => g y z x)
  have h₂ : (∑ x, ∑ y, ∑ z, earlier r w y x z) = ∑ x, ∑ y, ∑ z, earlier r w x y z := sum_comm
  have h₃ (x y z : Point n) : colTerm w x y z = g x y z + g y z x + g z x y :=
    (six_orders hr w x y z).symm
  rw [tripleWeight]
  simp only [h₃,sum_add_distrib,h₁,rotate_sum g]
  simp only [g,sum_add_distrib,h₂]
  ring

end
end RandomGrid.Directions
