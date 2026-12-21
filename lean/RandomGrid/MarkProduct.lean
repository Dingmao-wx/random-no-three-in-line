import RandomGrid.ScanMarkov

/-! A trial or a witness at a specified site. Expanding the product
costs at most a factor of two per site, with no dependence on n. -/
namespace RandomGrid.Scan.Params
open Real Finset
noncomputable section
open scoped Classical
variable {n : ℕ} (c : Params n)

def hit (s : State n) (i : Point n) : ℝ := if i ∈ s.wins then 1 else 0
def markWeight (s : State n) (i : Point n) := s.trial i + hit s i
def productCost (l : ℕ) := (2:ℝ)^l*exp (8*(l:ℝ)^2)

theorem mark_nn {s : State n} (hs : c.Reached s) (i : Point n) : 0 ≤ markWeight s i :=
  add_nonneg (hs.record_nn i none).1 (by unfold hit; split <;> norm_num)

theorem cost_le (hr : c.ρ ≤ 1) (m : Point n → Mode n) (x y : Point n) :
    c.cost m x y ≤ 4 := by
  have hh : c.limit (joinDir x y) x ≤ 2 := by
    unfold limit
    linarith [c.load (joinDir x y) x,c.beta.2]
  unfold cost
  split <;> linarith

theorem marked_subset (hr : c.ρ ≤ 1) {S T : Finset (Point n)} (ht : T ⊆ S)
    {l : ℕ} (hl : S.card ≤ l) :
    c.expect (fun s => (∏ i ∈ T, s.trial i)*(∏ i ∈ S \ T, hit s i)) ≤
      exp (8*(l:ℝ)^2)*(∏ i ∈ S, c.u i) := by
  let m : Point n → Mode n := fun i => if i ∈ T then .trial else .success
  have hb : pairBudget S (c.cost m) ≤ 8*(l:ℝ)^2 := by
    refine (budget_le (by norm_num : (0:ℝ) ≤ 4) (fun x _ y _ _ => c.cost_le hr m x y)).trans ?_
    have hu : (S.card:ℝ)^2 ≤ (l:ℝ)^2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl) 2
    linarith
  have h := (c.mixed S m).trans (exp_le_exp.mpr hb)
  have hh := mul_le_mul_of_nonneg_left h (prod_nonneg (s := S) (fun i _ => c.nonneg i))
  unfold expect at hh ⊢
  rw [← Process.run_mul,mul_comm (∏ i ∈ S, c.u i) (exp _)] at hh
  refine le_trans (le_of_eq (Process.run_congr ?_)) hh
  intro s hs
  have he (i : Point n) :
      c.u i * c.actual s i (m i) = if i ∈ T then s.trial i else hit s i := by
    by_cases hu : c.u i = 0
    · obtain ⟨ha,_,hw⟩ := (c.reached_final hs).record_zero hu none
      simp [hit,hw,ha,hu]
    · by_cases hi : i ∈ T <;> simp [m,hi,actual,hit,mul_div_cancel₀ _ hu]
  rw [← prod_mul_distrib]
  simp_rw [he]
  have he' : S.filter (fun i => i ∉ T) = S \ T := by ext; simp
  rw [prod_ite (fun i => s.trial i) (hit s),filter_mem_eq_inter,inter_eq_right.mpr ht,he']

theorem mark_product (hr : c.ρ ≤ 1) {l : ℕ} (S : Finset (Point n)) (hl : S.card ≤ l) :
    c.expect (fun s => ∏ i ∈ S, markWeight s i) ≤ productCost l * (∏ i ∈ S, c.u i) := by
  simp only [expect,markWeight,prod_add]
  rw [← show _ = _ from (c.process.run_sum (order n) (initial n) S.powerset
    (fun T s => (∏ i ∈ T, s.trial i)*(∏ i ∈ S \ T, hit s i))).symm]
  refine (sum_le_card_nsmul _ _ _ (fun T hT => c.marked_subset hr (mem_powerset.mp hT) hl)).trans ?_
  rw [card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,productCost,mul_assoc]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl)
    (mul_nonneg (exp_pos _).le (prod_nonneg fun i _ => c.nonneg i))

end
end RandomGrid.Scan.Params
