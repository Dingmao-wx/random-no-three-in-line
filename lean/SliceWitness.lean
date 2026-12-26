import ThreeMarks
import WitnessMoment

/-! A square-load estimate on a uniform sample. Repeated marks are allowed. -/
namespace Conditioning.Bridges
open Finset Real Decouple Stein Slices
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α] {p : ℝ}

variable {m K : ℕ} (G : Links α K) (w : Score α)

theorem square_three (u : α → Score α) :
    Three (fun s => ∑ y ∈ s, ((u y).incoming s)^2) := by
  let f := fun (y z r : α) (s : Finset α) => (u y).val z s * (u y).val r s
  have he : (fun s => ∑ y ∈ s, ((u y).incoming s)^2) =
      fun s => ∑ y, ∑ z, ∑ r, mark {y,z,r} (f y z r) s := by
    funext s
    have ha (y z r : α) : mark {y,z,r} (f y z r) s =
        if y ∈ s then (if z ∈ s then (if r ∈ s then f y z r s else 0) else 0) else 0 := by
      by_cases hy : y ∈ s <;> by_cases hz : z ∈ s <;> simp [mark,insert_subset_iff,hy,hz]
    have hb (y z : α) : (∑ r, mark {y,z,r} (f y z r) s) =
        if y ∈ s then (if z ∈ s then ∑ r ∈ s, f y z r s else 0) else 0 := by
      by_cases hy : y ∈ s <;> by_cases hz : z ∈ s <;> simp [ha,hy,hz,← sum_filter]
    have hc (y : α) : (∑ z, ∑ r, mark {y,z,r} (f y z r) s) =
        if y ∈ s then ((u y).incoming s)^2 else 0 := by
      by_cases hy : y ∈ s <;> simp [hb,hy,← sum_filter,Score.incoming,sq,sum_mul,mul_sum,f]
      exact sum_comm
    simp [hc,← sum_filter]
  rw [he]
  refine three_sum univ (fun y s => ∑ z, ∑ r, mark {y,z,r} (f y z r) s) fun y _ => ?_
  refine three_sum univ (fun z s => ∑ r, mark {y,z,r} (f y z r) s) fun z _ => ?_
  refine three_sum univ (fun r => mark {y,z,r} (f y z r)) fun r _ => ?_
  refine three_mark ?_ (fun _ => mul_nonneg ((u y).pos ..) ((u y).pos ..)) ?_
  · have h₁ := card_insert_le y ({z,r} : Finset α)
    have h₂ := card_insert_le z ({r} : Finset α)
    rw [card_singleton] at h₂
    omega
  intro s t hs
  exact mul_le_mul ((u y).anti z hs) ((u y).anti r hs) ((u y).pos ..) ((u y).pos ..)

theorem slice_witness (h : Central α p m) :
    slice univ m (loadSum G w) ≤ 27648*((Fintype.card α:ℝ) * (p * secondBudget w p)) := by
  exact (three_slice h (square_three (witnessScore G w))).trans
    (mul_le_mul_of_nonneg_left (witness_average G w h.hp (by linarith [h.hu])) (by norm_num))

end
end Conditioning.Bridges
