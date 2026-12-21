import RandomGrid.Covered
import RandomGrid.Exceptional

/-! Comparison with the full ordered collinear triple sum, including
the four exceptional directions. -/
namespace RandomGrid.Directions
open Finset Real MeasureTheory Filter
noncomputable section
open scoped Classical

variable {n : ℕ} {w : Point n → ℝ}

def colTerm (w : Point n → ℝ) (x y z : Point n) :=
  if det x y z = 0 then orderedTerm w x y z else 0

def tripleWeight (w : Point n → ℝ) := (∑ x, ∑ y, ∑ z, colTerm w x y z)/6

theorem missed_bound (hw : ∀ x, 0 ≤ w x) (x y z : Point n) :
    |colTerm w x y z - covered w x y z| ≤ omitted w x y z := by
  have hp := mul_nonneg (mul_nonneg (hw x) (hw y)) (hw z)
  have ho : 0 ≤ omitted w x y z := by
    unfold omitted
    split_ifs <;> first | exact hp | exact le_rfl
  by_cases h : ∃ i ∈ indices n 0, shared x y z i
  · obtain ⟨i,hi,hh⟩ := h
    rw [colTerm,if_pos (shared_collinear hh),covered_eq w hi hh,sub_self,abs_zero]
    exact ho
  have he : covered w x y z = 0 := by
    refine sum_eq_zero ?_
    intro i hi
    exact if_neg (fun hh => h ⟨i,hi,hh⟩)
  rw [he,sub_zero,colTerm]
  by_cases hd : det x y z = 0
  · have hxy : exceptional x y := Classical.byContradiction (fun hn => h (ordinary_line hn hd))
    have hxz : exceptional x z := by
      by_contra hn
      have hd' : det x z y = 0 := by unfold det at hd ⊢; linarith
      obtain ⟨i,hi,hx,hz,hy⟩ := ordinary_line hn hd'
      exact h ⟨i,hi,hx,hy,hz⟩
    rw [if_pos hd,omitted,if_pos hxy,if_pos hxz,orderedTerm]
    split
    · exact (abs_of_nonneg hp).le
    · rwa [abs_zero]
  · rw [if_neg hd,abs_zero]
    exact ho

theorem all_triples {C : ℝ} (hn : 0 < n) (hc : 0 < C)
    (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1) (hC : ∀ x, w x ≤ C/(n:ℝ)^2) :
    |6*tripleWeight w - ∑ d : Normal n 0, orderedRowSum w d| ≤ (4*C/(n:ℝ))^2 := by
  rw [tripleWeight,mul_div_cancel₀ _ (by norm_num : (6:ℝ) ≠ 0),← covered_sum]
  simp_rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (omitted_cost hn hc hw hs hC))
  apply sum_le_sum
  intro x _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro y _
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun z _ => missed_bound hw x y z))

variable {μ : Measure Box} [IsProbabilityMeasure μ] {f : Plane → ℝ}

theorem Interior.triple_error (hf : Interior μ f) :
    ∃ C : ℝ, ∀ᶠ (n : ℕ) in atTop,
      |(n:ℝ)^2 * tripleWeight (n := n) (weight f) - logN n*constant*(J μ).toReal| ≤ C := by
  obtain ⟨A,ha⟩ := hf.distinct_directions
  obtain ⟨B,hb,hB⟩ := hf.weight_cap
  refine ⟨((4*B)^2+A)/6,?_⟩
  filter_upwards [ha,hB,hf.weight_sum,eventually_gt_atTop 0] with n hu hv hs hn
  have hm := mul_le_mul_of_nonneg_left (all_triples hn hb hf.weight_nonneg hs hv) (sq_nonneg (n:ℝ))
  rw [show (n:ℝ)^2*(4*B/n)^2 = (4*B)^2 by field_simp,
    ← abs_of_nonneg (sq_nonneg (n:ℝ)),← abs_mul,mul_sub] at hm
  have ht := (abs_sub_le _ _ _).trans (add_le_add hm hu)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 6),← abs_of_pos (by norm_num : (0:ℝ)<6),← abs_mul]
  convert ht using 2
  ring

end
end RandomGrid.Directions
