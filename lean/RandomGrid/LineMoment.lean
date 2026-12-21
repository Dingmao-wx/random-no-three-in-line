import RandomGrid.ScanMixed
import RandomGrid.Recorded
import RandomGrid.MixedPower

/-! High moments of the stopped sum on one line. -/
namespace RandomGrid.Scan
open Finset Real
noncomputable section
open scoped Classical

theorem budget_le {α : Type*} {S : Finset α} {D : ℝ} {B : α → α → ℝ}
    (hd : 0 ≤ D) (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → B x y ≤ D) :
    pairBudget S B ≤ 2*D*(S.card:ℝ)^2 := by
  refine le_trans (sum_le_sum (g := fun _ => ∑ _y ∈ S, 2*D) ?_) ?_
  · intro x hx
    apply sum_le_sum
    intro y hy
    split
    next he => exact mul_le_mul_of_nonneg_left (h x hx y hy he) (by norm_num)
    next => positivity
  · simp only [sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)

namespace Params
variable {n : ℕ} (c : Params n)

theorem reached_final {s : State n}
    (hs : c.process.Reach (order n) (initial n) s) : c.Reached s :=
  (c.stable.terminal c.ready hs).state

theorem reduced_mixed (d : Dir n) (x : Point n) (l : ℕ)
    (S : Finset (Point n)) (hs : S ⊆ through d x) (hl : S.card ≤ l) :
    c.expect (fun t => ∏ i ∈ S, t.reduced i d) ≤
      exp (4*(l:ℝ)^2*c.ρ)*(∏ i ∈ S, c.u i) := by
  let m : Point n → Mode n := fun _ => .without d
  have hp := c.beta.1.trans c.rho
  have he : pairBudget S (c.cost m) ≤ 4*(l:ℝ)^2*c.ρ := by
    refine (budget_le (by positivity : 0 ≤ 2*c.ρ) ?_).trans ?_
    · intro i hi j hj hne
      have hu := join_eq hne ((mem_through.mp (hs hi)).trans (mem_through.mp (hs hj)).symm)
      simp [cost,both,hu,m]
    · have hu : (S.card:ℝ)^2 ≤ (l:ℝ)^2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl) 2
      linarith [mul_le_mul_of_nonneg_left hu hp]
  have hm := (c.mixed S m).trans (exp_le_exp.mpr he)
  have ht := mul_le_mul_of_nonneg_left hm (prod_nonneg (s := S) (fun i _ => c.nonneg i))
  unfold expect at ht ⊢
  rw [← Process.run_mul,mul_comm (∏ i ∈ S, c.u i) (exp _)] at ht
  refine le_trans (le_of_eq (Process.run_congr ?_)) ht
  intro t h
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  change t.reduced i d = c.u i*(t.reduced i d/c.u i)
  by_cases hz : c.u i = 0
  · rw [hz,zero_mul]
    exact ((c.reached_final h).record_zero hz d).2.1
  · rw [mul_div_cancel₀ _ hz]

theorem S_moment (d : Dir n) (x : Point n) (l : ℕ) :
    c.expect (fun t => t.S d x ^ l) ≤ exp (4*(l:ℝ)^2*c.ρ) *
      (lineLoad c.u d x + l*c.β)^l := by
  have hh := Process.power_bound (P := c.process) (l := order n) (s := initial n)
    (g := fun i t => t.reduced i d) (fun i _ => c.nonneg i) c.beta.1
    (exp_pos _).le (fun t h i _ => ⟨((c.reached_final h).record_nn i d).2,
      ((c.reached_final h).record_cap i d).2⟩) (c.reduced_mixed d x l)
  refine le_trans (le_of_eq (Process.run_congr ?_)) hh
  intro t ht
  simp only [((c.reached_final ht).line_sums d x).2]

end Params
end
end RandomGrid.Scan
