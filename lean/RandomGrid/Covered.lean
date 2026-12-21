import RandomGrid.DistinctDirections
import RandomGrid.PairNormal

/-! The distinct terms are counted at most once. Sum by ordered triples
instead of summing by projection level. -/
namespace RandomGrid.Directions
open Finset
noncomputable section
variable {n : ℕ}

def shared (x y z : Point n) (i : Index n 0) : Prop :=
  x ∈ lineSites i.1 i.2 ∧ y ∈ lineSites i.1 i.2 ∧ z ∈ lineSites i.1 i.2

open scoped Classical

def covered (w : Point n → ℝ) (x y z : Point n) :=
  ∑ i ∈ indices n 0, if shared x y z i then orderedTerm w x y z else 0

theorem shared_collinear {x y z : Point n} {i : Index n 0} (h : shared x y z i) :
    det x y z = 0 :=
  (encode i).collinear (mem_filter.mp h.1).2 (mem_filter.mp h.2.1).2 (mem_filter.mp h.2.2).2

theorem shared_unique {x y z : Point n} {i j : Index n 0} (hxy : x ≠ y)
    (hi : shared x y z i) (hj : shared x y z j) : i = j :=
  encode_injective ((encode i).unique (encode j) hxy (mem_filter.mp hi.1).2
    (mem_filter.mp hi.2.1).2 (mem_filter.mp hj.1).2 (mem_filter.mp hj.2.1).2)

theorem covered_eq (w : Point n → ℝ) {x y z : Point n} {i : Index n 0}
    (hi : i ∈ indices n 0) (h : shared x y z i) :
    covered w x y z = orderedTerm w x y z := by
  by_cases hn : x = y
  · simp [covered,orderedTerm,hn]
  rw [covered,sum_eq_single_of_mem i hi,if_pos h]
  intro j _ hj
  exact if_neg (fun hh => hj (shared_unique hn hh h))

theorem sum_occupied (w : Point n → ℝ) (i : Index n 0) :
    (∑ x, ∑ y, ∑ z, if shared x y z i then orderedTerm w x y z else 0) =
      distinctMass w (lineSites i.1 i.2) := by
  let S := lineSites i.1 i.2
  have he : ∀ g : Point n → ℝ, (∑ x ∈ S, g x) = ∑ x, if x ∈ S then g x else 0 := by
    intro g
    rw [← sum_filter]
    simp
  change _ = ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, orderedTerm w x y z
  simp_rw [he]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ S
  · rw [if_pos hx]
    apply sum_congr rfl
    intro y _
    by_cases hy : y ∈ S <;> simp [shared,← show S = lineSites i.1 i.2 from rfl,hx,hy]
  · simp [shared,← show S = lineSites i.1 i.2 from rfl,hx]

theorem covered_sum (w : Point n → ℝ) :
    (∑ x, ∑ y, ∑ z, covered w x y z) = ∑ d : Normal n 0, orderedRowSum w d := by
  let g := fun x y z (i : Index n 0) => if shared x y z i then orderedTerm w x y z else 0
  have h₁ (x y : Point n) :
      (∑ z, covered w x y z) = ∑ i ∈ indices n 0, ∑ z, g x y z i := sum_comm
  have h₂ (x : Point n) :
      (∑ y, ∑ z, covered w x y z) = ∑ i ∈ indices n 0, ∑ y, ∑ z, g x y z i := by
    simp_rw [h₁]
    rw [sum_comm]
  simp_rw [h₂]
  rw [sum_comm]
  unfold g
  simp_rw [sum_occupied]
  exact indices_sum _

end
end RandomGrid.Directions
