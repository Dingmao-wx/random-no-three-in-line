import RandomGrid.LineMoment

/-! Markov bounds for arbitrary events on the final state. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} (c : Params n)

def chance (A : State n → Prop) := c.expect (fun t => if A t then 1 else 0)

theorem markov (A : State n → Prop) (V : State n → ℝ) {r : ℝ} (hr : 0 < r)
    (hn : ∀ s, c.Reached s → 0 ≤ V s) (h : ∀ s, c.Reached s → A s → r ≤ V s) :
    c.chance A ≤ c.expect V/r := by
  rw [le_div_iff₀ hr,mul_comm,chance,expect,← Process.run_mul]
  apply Process.run_mono
  intro s hs
  have ht := c.reached_final hs
  split
  next ha => rw [mul_one]; exact h s ht ha
  next => rw [mul_zero]; exact hn s ht

theorem union_bound {α : Type*} (J : Finset α) (A : α → State n → Prop)
    (B : State n → Prop) (h : ∀ s, c.Reached s → B s → ∃ i ∈ J, A i s) :
    c.chance B ≤ ∑ i ∈ J, c.chance (A i) := by
  unfold chance expect
  rw [← Process.run_sum _ _ _ _ (fun i s => if A i s then 1 else 0)]
  apply Process.run_mono
  intro t ht
  have hp (i : α) (_ : i ∈ J) : (0:ℝ) ≤ if A i t then 1 else 0 := by split <;> norm_num
  by_cases hb : B t
  · obtain ⟨i,hi,ha⟩ := h t (c.reached_final ht) hb
    rw [if_pos hb]
    exact le_trans (by rw [if_pos ha]) (single_le_sum hp hi)
  · rw [if_neg hb]
    exact sum_nonneg hp

def lineFailure (d : Dir n) (x : Point n) (s : State n) :=
  lineLoad c.u d x + c.τ < s.S d x

theorem S_tail (d : Dir n) (x : Point n) (l : ℕ)
    (hτ : 0 < c.τ) (hb : l*c.β ≤ c.τ/2) :
    c.chance (c.lineFailure d x) ≤ exp (4*(l:ℝ)^2*c.ρ-l*c.τ) := by
  let A := lineLoad c.u d x
  have ha : 0 ≤ A := load_nn c.nonneg d x
  have hp : 0 < A+c.τ := by positivity
  have hh := c.markov (c.lineFailure d x) (fun t => t.S d x ^ l) (pow_pos hp l)
    (fun s hs => pow_nonneg (hs.S_nonneg d x) l)
    (fun s _ h => pow_le_pow_left₀ hp.le (le_of_lt h) l)
  refine hh.trans ((div_le_div_of_nonneg_right (c.S_moment d x l) (pow_pos hp l).le).trans ?_)
  have he : (A+l*c.β)/(A+c.τ) ≤ exp (-c.τ) := by
    refine le_trans ?_ (add_one_le_exp _)
    rw [div_le_iff₀ hp]
    have hl : A+c.τ ≤ 1/2 := c.load d x
    linarith [mul_le_mul_of_nonneg_left hl hτ.le]
  have hn := c.beta.1
  rw [mul_div_assoc,← div_pow,sub_eq_add_neg,exp_add,← mul_neg,exp_nat_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (add_nonneg ha (by positivity)) hp.le) he l) (exp_pos _).le

end
end RandomGrid.Scan.Params
