import RandomGrid.Factors

/-! When its own trial arrives a factor is finalized. A success
request can contribute only on the success branch. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n} {i : Point n} {b : Bool}

theorem tracker_here (hs : c.Reached s) (hi : i ∉ s.past)
    (hb : b = true → 0 < c.probability i s) (m : Mode n) :
    c.tracker (c.next i s b) i m = c.tracker s i m * c.action i s b i m := by
  have hno : i ∉ s.wins := fun hh => hi (hs.wins_past hh)
  have h₀ : ¬ c.changes s i i := fun h => h.1 rfl
  have hx : i ∈ (c.next i s b).past := mem_insert_self _ _
  rw [tracker,if_pos hx,tracker,if_neg hi]
  cases m with
  | frozen => simp [actual,next,pending,action,updating,h₀]
  | trial =>
    by_cases h : c.live s i
    · simp [actual,next,pending,action,updating,h₀,probability,h,
        mul_div_cancel_left₀ _ h.2.2.1.ne']
    · simp [actual,next,pending,action,updating,h₀,probability,h]
  | without d =>
    by_cases h : c.live s i
    · simp only [actual,next,pending,action,updating,h₀,probability,h,if_true,if_false,
        false_and,ne_eq,not_false_eq_true,reduceCtorEq,true_and,mul_one]
      rw [div_right_comm,mul_div_cancel_left₀ _ h.2.2.1.ne']
    · simp [actual,next,pending,action,updating,h₀,probability,h]
  | success =>
    cases b
    · simp [actual,next,pending,action,updating,h₀,hno,request]
    · have h := (c.probability_pos i s).mp (hb rfl)
      have hu := h.2.2.1.ne'
      have hz := h.2.2.2.1.ne'
      simp [actual,next,pending,action,updating,h₀,request,probability,h]
      field_simp

end
end RandomGrid.Scan.Params
