import RandomGrid.ProductStep

/-! The product charge is exactly four times the trial probability
per simultaneously updating unordered pair. -/
namespace RandomGrid.Scan
open Real Finset
noncomputable section
open scoped Classical

variable {α : Type*} {p : ℝ} {S : Finset α}

theorem charge_pairs (p : ℝ) (S : Finset α) (U : α → Prop) :
    charge p (countOn S U) =
      ∑ x ∈ S, ∑ y ∈ S, if U x ∧ U y ∧ x ≠ y then 2*p else 0 := by
  let T := S.filter U
  have he (x : α) :
      (∑ y ∈ S, if U x ∧ U y ∧ x ≠ y then 2*p else 0) =
      if U x then ∑ _y ∈ T.erase x, 2*p else 0 := by
    by_cases hx : U x
    · rw [if_pos hx,← sum_filter]
      have hh : S.filter (fun y => U x ∧ U y ∧ x ≠ y) = T.erase x := by
        ext y
        simp only [T,mem_filter,mem_erase,hx,true_and,ne_comm (a := x)]
        tauto
      rw [hh]
    · simp [hx]
  simp_rw [he]
  rw [← sum_filter]
  have hh : (∑ x ∈ T, ∑ _y ∈ T.erase x, 2*p) =
      ∑ _x ∈ T, ((T.card:ℝ)-1)*(2*p) := by
    refine sum_congr rfl ?_
    intro x hx
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hx,
      Nat.cast_sub (card_pos.mpr ⟨x,hx⟩),Nat.cast_one]
  change charge p T.card = ∑ x ∈ T, ∑ _y ∈ T.erase x, 2*p
  rw [hh,sum_const,nsmul_eq_mul,charge]
  ring

theorem charge_spend {U : α → Prop} {B B' : α → α → ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      B' x y + (if U x ∧ U y then p else 0) ≤ B x y) :
    (∑ x ∈ S, ∑ y ∈ S, if x ≠ y then 2*B' x y else 0) + charge p (countOn S U) ≤
       ∑ x ∈ S, ∑ y ∈ S, if x ≠ y then 2*B x y else 0 := by
  rw [charge_pairs,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  by_cases he : x = y
  · simp [he]
  have hu := h x hx y hy he
  rw [if_pos he,if_pos he]
  by_cases ha : U x ∧ U y
  · rw [if_pos ⟨ha.1,ha.2,he⟩]
    rw [if_pos ha] at hu
    linarith
  · rw [if_neg (fun hx => ha ⟨hx.1,hx.2.1⟩)]
    rw [if_neg ha] at hu
    linarith

end
end RandomGrid.Scan
