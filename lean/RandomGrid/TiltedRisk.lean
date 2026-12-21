import RandomGrid.Equation6
import RandomGrid.MixedSplit

/-! A uniform three-site estimate under the tilted measure. -/
namespace RandomGrid.Scan.Params
open Real Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {a : ℝ} {x : Point n} {e : Edge n}

def chargeBound (c : Params n) (a : ℝ) := 2*c.ρ + 2*(a+c.τ+c.β)
def riskFactor (c : Params n) (a : ℝ) := (1+2*c.β)*exp (2*c.chargeBound a*3^2)

theorem charge_nn (c : Params n) (ha : 0 ≤ a) : 0 ≤ c.chargeBound a := by
  have := c.beta.1
  have := c.beta.1.trans c.rho
  have := c.tau
  unfold chargeBound
  positivity

theorem cost_bound (c : Params n) (S : Finset (Point n))
    (hu : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → lineLoad c.u (joinDir i j) i ≤ a) :
    c.MaxCost S (c.chargeBound a) := by
  intro m i hi j hj hij
  have hh := hu i hi j hj hij
  unfold cost chargeBound limit
  split <;> linarith [c.beta.1,c.tau,load_nn c.nonneg (joinDir i j) i]

theorem prior.ne {x j i : Point n} (h : prior x j i) :
    j ≠ i ∧ x ≠ j ∧ x ≠ i :=
  ⟨fun he => h.1.ne (congrArg scanRank he),
    fun he => (h.1.trans h.2.1).ne (congrArg scanRank he.symm),
    fun he => h.2.1.ne (congrArg scanRank he.symm)⟩

theorem tilted_pair (ha : 0 ≤ a) (hu : ∀ d i, lineLoad c.u d i ≤ a)
    (he : e ∈ pairs x) :
    c.expect (fun s => s.Z x * paid s e) ≤
      exp (2*c.chargeBound a*3^2)*(c.u e.1*c.u e.2) := by
  obtain ⟨hj,hx,hx'⟩ := ((mem_filter.mp he).2 : prior x e.1 e.2).ne
  have ht := mixed_split (A := {e.1}) (B := {e.2}) (F := {x}) (l := 3)
    (by simp [hj,hj.symm]) (by simp [hx,hx',hx.symm,hx'.symm]) (c.charge_nn ha)
    (c.cost_bound _ (fun i _ j _ _ => hu _ _))
    (by
      refine (card_union_le _ _).trans ((Nat.add_le_add_left (card_union_le _ _) _).trans ?_)
      simp only [card_singleton]; decide)
  simpa only [paid,prod_singleton,Nat.cast_ofNat,mul_assoc] using ht

theorem edge_risk (x : Point n) (u : Point n → ℝ) :
    ∑ e ∈ pairs x, u e.1*u e.2 = risk scanRank u x := by
  rw [pairs,sum_filter,Fintype.sum_prod_type]
  simp [risk,pairRisk,prior]

theorem tilted_log (ha : 0 ≤ a) (hu : ∀ d i, lineLoad c.u d i ≤ a) (x : Point n) :
    c.expect (fun s => s.Z x*log (s.Z x)) ≤ c.riskFactor a * risk scanRank c.u x := by
  have hs := sum_le_sum (s := pairs x) (fun e he => tilted_pair ha hu he)
  unfold expect at hs ⊢
  rw [← Process.run_sum,← mul_sum,edge_risk] at hs
  rw [riskFactor,mul_assoc]
  have ht := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1+2*c.β by linarith [c.beta.1])
  rw [← Process.run_mul] at ht
  refine le_trans (Process.run_mono ?_) ht
  intro t h
  dsimp only
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (c.equation6 x h).2 ((c.reached_final h).weight_bounds x).1

end
end RandomGrid.Scan.Params
