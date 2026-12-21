import RandomGrid.HeightWindow

/-! Four labels with mass 1/4 each and uniform y on [0,1/2]. -/
namespace RandomGrid.Directions
open Finset Real
noncomputable section

abbrev Label := Bool × Bool
abbrev LabelField := Label → ℝ → ℝ
def average (F : LabelField) : ℝ := (∑ l : Label, integral (F l)) / 2
def constant : ℝ := 2/π^2
def total (n : ℕ) (δ : ℝ) (F : LabelField) :=
  ∑ l : Label, ∑ z ∈ window n δ, term (F l) z

variable {n : ℕ} {δ B K : ℝ} {F : LabelField}

theorem four_labels (hf : ∀ l, Regular (F l) B K)
    (hn : 0 < n) (hd : 0 < δ) (hu : δ < 1/4) :
    |total n δ F - 6*logN n*(1-3*δ)*constant*average F| ≤
      8*(directionBound B K + 6/π^2*B) := by
  have he : 6*logN n*(1-3*δ)*constant*average F =
      ∑ l : Label, (1-3*δ)*logN n*(6/π^2*integral (F l)) := by
    rw [← mul_sum,← mul_sum,constant,average]
    ring
  rw [he,total,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun l _ => (hf l).window_sum hn hd hu)).trans ?_
  rw [sum_const,nsmul_eq_mul,show (univ : Finset Label).card = 4 by decide]
  push_cast
  exact le_of_eq (by ring)

theorem average_bound (hf : ∀ l, Regular (F l) B K) : |average F| ≤ B := by
  have hh : |∑ l : Label, integral (F l)| ≤ ∑ _l : Label, B/2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro l _
    rw [integral,← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans ?_
    · intro x hx
      rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
      rw [Real.norm_eq_abs]
      exact (hf l).norm x ⟨hx.1.le,hx.2⟩
    · rw [sub_zero,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      exact le_of_eq (by ring)
  rw [sum_const,nsmul_eq_mul,show (univ : Finset Label).card = 4 by decide] at hh
  push_cast at hh
  rw [average,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

end
end RandomGrid.Directions
