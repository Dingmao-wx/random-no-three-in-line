import RandomGrid.SortTriple

/-! The baseline collision risk in Section 3. The rank map may be
any injective numbering of the grid. -/
namespace RandomGrid.Scan
open Directions Finset
noncomputable section
variable {n : ℕ} {r : Point n → ℕ}

def pairRisk (r : Point n → ℕ) (u : Point n → ℝ) (x j i : Point n) :=
  if r j < r i ∧ r i < r x ∧ det j i x = 0 then u j*u i else 0

def risk (r : Point n → ℕ) (u : Point n → ℝ) (x : Point n) :=
  ∑ j, ∑ i, pairRisk r u x j i

theorem risk_nn (r : Point n → ℕ) {u : Point n → ℝ} (hu : ∀ x, 0 ≤ u x) (x : Point n) :
    0 ≤ risk r u x := by
  apply sum_nonneg
  intro j _
  apply sum_nonneg
  intro i _
  unfold pairRisk
  split
  · exact mul_nonneg (hu j) (hu i)
  · exact le_rfl

theorem weighted_pair (r : Point n → ℕ) (u : Point n → ℝ) (x j i : Point n) :
    u x * pairRisk r u x j i = earlier r u j i x := by
  by_cases h : r j < r i ∧ r i < r x
  · have h₁ : j ≠ i := fun he => h.1.ne (congrArg r he)
    have h₂ : i ≠ x := fun he => h.2.ne (congrArg r he)
    have h₃ : j ≠ x := fun he => (h.1.trans h.2).ne (congrArg r he)
    simp [pairRisk,earlier,h,h.1,h.2,colTerm,orderedTerm,h₁,h₂,h₃,mul_ite,mul_comm (u x)]
  · have hn : ¬ (r j < r i ∧ r i < r x ∧ det j i x = 0) := fun ht => h ⟨ht.1,ht.2.1⟩
    rw [pairRisk,if_neg hn,earlier,if_neg h,mul_zero]

theorem risk_total (hr : Function.Injective r) (u : Point n → ℝ) :
    ∑ x, u x*risk r u x = tripleWeight u := by
  simp only [risk,mul_sum,weighted_pair]
  exact (rotate_sum (earlier r u)).trans (earlier_sum hr u)

theorem triple_scale (W : ℝ) (w : Point n → ℝ) :
    tripleWeight (fun x => W*w x) = W^3*tripleWeight w := by
  have he (x y z : Point n) :
      colTerm (fun x => W*w x) x y z = W^3*colTerm w x y z := by
    unfold colTerm orderedTerm
    split_ifs <;> ring
  simp only [tripleWeight,he,← mul_sum,mul_div_assoc]

theorem risk_scaled (hr : Function.Injective r) (W : ℝ) (w : Point n → ℝ) :
    ∑ x, (W*w x)*risk r (fun y => W*w y) x = W^3*tripleWeight w :=
  (risk_total hr (fun x => W*w x)).trans (triple_scale W w)

end
end RandomGrid.Scan
