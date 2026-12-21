import RandomGrid.CurrentFactor
import RandomGrid.FutureFactor
import RandomGrid.PairCredit

/-! Equation (5) for the actual adaptive scanner. The exponent is a
sum over ordered pairs with coefficient two. This gives coefficient
four per unordered pair, including when one joining line is omitted. -/
namespace RandomGrid.Scan.Params
open Finset Real
noncomputable section
open scoped Classical
variable {n : ℕ} (c : Params n) (S : Finset (Point n)) (m : Point n → Mode n)

theorem tracks :
    Tracks c.process c.Ready S (fun _ s x => c.tracker s x (m x)) (c.credit m)
      (fun i s x => c.updating i s x (m x)) (fun i _ x => x = i ∧ m x = .success) := by
  refine ⟨c.stable,fun i _ t _ => (c.probability_small i t).2,?_,?_,?_,?_,?_⟩
  · intro i _ _ _
    rw [countOn,card_le_one]
    intro x hx y hy
    simp only [mem_filter] at hx hy
    exact hx.2.1.trans hy.2.1.symm
  · exact fun _ _ h x _ => h.state.tracker_nn x (m x)
  · exact fun _ h x _ y _ _ => h.state.credit_nn m x y
  · intro i l t h b hb x _
    have he : multiplier (c.process.prob i t) b (fun x => c.updating i t x (m x))
        (fun x => x = i ∧ m x = .success) x = c.action i t b x (m x) := by
      simp only [multiplier,action,process]
    rw [he]
    change c.tracker (c.next i t b) x (m x) ≤ c.tracker t x (m x)*c.action i t b x (m x)
    by_cases hx : x ∈ t.past
    · exact (tracker_past hx h.fresh _).le
    by_cases hi : x = i
    · subst x
      exact (tracker_here h.state h.fresh hb _).le
    exact tracker_future h.state hx hi _
  · exact fun i _ _ h b _ _ _ _ _ he => h.state.spending m i b he

def cost (x y : Point n) :=
  2*c.ρ + if both m x y then c.limit (joinDir x y) x else 0

theorem mixed :
    c.expect (fun t => ∏ x ∈ S, c.actual t x (m x)) ≤ exp (pairBudget S (c.cost m)) := by
  let V := fun (_ : List (Point n)) t =>
    compensated S (fun x => c.tracker t x (m x)) (pairBudget S (c.credit m t))
  have ha : V (order n) (initial n) ≤ exp (pairBudget S (c.cost m)) := by
    have he : c.credit m (initial n) = c.cost m := by
      funext x y
      simp [credit,cost,initial]
    unfold V compensated
    rw [he]
    exact mul_le_of_le_one_left (exp_pos _).le (prod_le_one
      (fun x _ => Reached.tracker_nn (c := c) .start x (m x))
      (fun x _ => c.tracker_initial x (m x)))
  refine le_trans (c.stable.upper V c.ready (c.tracks S m).local_bound ?_) ha
  intro t ht
  have he (x : Point n) : c.tracker t x (m x) = c.actual t x (m x) := if_pos (ht.all_past x)
  unfold V compensated
  simp_rw [he]
  refine le_mul_of_one_le_right (prod_nonneg (fun x _ => ht.state.actual_nn x (m x)))
    (one_le_exp ?_)
  apply sum_nonneg
  intro x _
  apply sum_nonneg
  intro y _
  split
  · exact mul_nonneg (by norm_num) (ht.state.credit_nn _ _ _)
  · exact le_rfl

end
end RandomGrid.Scan.Params
