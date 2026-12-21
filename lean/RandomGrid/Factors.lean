import RandomGrid.Caps

/-! Running factors in the mixed moment estimate. An omitted line
uses the reciprocal multiplier only while the site is live. -/
namespace RandomGrid.Scan
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ}

inductive Mode (n : ℕ) where
  | frozen
  | trial
  | success
  | without (d : Dir n)

namespace Params
variable (c : Params n)

def actual (s : State n) (x : Point n) (m : Mode n) : ℝ :=
  match m with
  | .frozen => s.Z x
  | .trial => s.trial x / c.u x
  | .success => (if x ∈ s.wins then 1 else 0) / c.u x
  | .without d => s.reduced x d / c.u x

def pending (s : State n) (x : Point n) (m : Mode n) : ℝ :=
  match m with
  | .frozen => s.Z x
  | .trial | .success => if c.live s x then s.Z x else 0
  | .without d => if c.live s x then s.Z x/s.F d x else 0

def tracker (s : State n) (x : Point n) (m : Mode n) :=
  if x ∈ s.past then c.actual s x m else c.pending s x m

def updating (i : Point n) (s : State n) (x : Point n) (m : Mode n) : Prop :=
  c.changes s i x ∧ m ≠ .without (joinDir x i)

def action (i : Point n) (s : State n) (b : Bool) (x : Point n) (m : Mode n) :=
  (if c.updating i s x m then update (c.probability i s) b else 1) *
    (if x = i ∧ m = .success then request (c.probability i s) b else 1)

variable {c} {s : State n} {x i : Point n} {b : Bool}

theorem Reached.record_nn (h : c.Reached s) (x : Point n) (d : Dir n) :
    0 ≤ s.trial x ∧ 0 ≤ s.reduced x d := by
  induction h with
  | start => exact ⟨le_rfl,le_rfl⟩
  | @advance s i b h _ _ ih =>
    by_cases he : x = i
    · simp only [next,if_pos he]
      exact ⟨(c.probability_cap i s).1,div_nonneg (c.probability_cap i s).1 (h.F_nn d i)⟩
    · simpa only [next,if_neg he] using ih

theorem Reached.actual_nn (h : c.Reached s) (x : Point n) (m : Mode n) :
    0 ≤ c.actual s x m := by
  cases m with
  | frozen => exact (h.weight_bounds x).1
  | trial => exact div_nonneg (h.record_nn x none).1 (c.nonneg x)
  | success =>
    rw [actual]
    exact div_nonneg (by split <;> norm_num) (c.nonneg x)
  | without d => exact div_nonneg (h.record_nn x d).2 (c.nonneg x)

theorem Reached.pending_nn (h : c.Reached s) (x : Point n) (m : Mode n) :
    0 ≤ c.pending s x m := by
  cases m <;> simp only [pending] <;> (try split_ifs) <;>
    first | exact le_rfl | exact (h.weight_bounds x).1 |
      exact div_nonneg (h.weight_bounds x).1 (h.F_nn _ _)

theorem Reached.tracker_nn (h : c.Reached s) (x : Point n) (m : Mode n) :
    0 ≤ c.tracker s x m := by
  unfold tracker
  split
  · exact h.actual_nn x m
  · exact h.pending_nn x m

theorem tracker_initial (c : Params n) (x : Point n) (m : Mode n) :
    c.tracker (initial n) x m ≤ 1 := by
  cases m <;> simp only [tracker,initial,pending,Finset.not_mem_empty,if_false,div_one] <;>
    (try split_ifs) <;> norm_num

theorem action_nn (c : Params n) (i : Point n) (s : State n) (b : Bool) (x : Point n)
    (m : Mode n) : 0 ≤ c.action i s b x m := by
  have hp := c.probability_small i s
  exact mul_nonneg (by split; exact update_nn hp b; exact zero_le_one)
    (by split; exact request_nn hp.1 b; exact zero_le_one)

theorem tracker_past (hx : x ∈ s.past) (hi : i ∉ s.past) (m : Mode n) :
    c.tracker (c.next i s b) x m = c.tracker s x m * c.action i s b x m := by
  have he : x ≠ i := fun hh => hi (hh ▸ hx)
  have hu : ¬ c.changes s i x := fun h => h.2.1.1 hx
  cases b <;> cases m <;> simp [tracker,hx,next,actual,action,updating,hu,he]

end Params
end
end RandomGrid.Scan
