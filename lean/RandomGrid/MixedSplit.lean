import RandomGrid.MarkProduct

/-! Convert (5) into a moment bound for disjoint sets of frozen
weights, successes, and recorded trial probabilities. -/
namespace RandomGrid.Scan.Params
open Real Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {c : Params n} {s : State n}
  {A B F : Finset (Point n)} {D : ℝ}

theorem Reached.cancel_hit (h : c.Reached s) (i : Point n) :
    c.u i * c.actual s i .success = hit s i := by
  by_cases he : c.u i = 0
  · simp [he,hit,(h.record_zero he none).2.2]
  · exact mul_div_cancel₀ _ he

theorem Reached.cancel_trial (h : c.Reached s) (i : Point n) :
    c.u i * c.actual s i .trial = s.trial i := by
  by_cases he : c.u i = 0
  · simp [he,(h.record_zero he none).1]
  · exact mul_div_cancel₀ _ he

def MaxCost (c : Params n) (S : Finset (Point n)) (D : ℝ) :=
  ∀ m : Point n → Mode n, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c.cost m i j ≤ D

theorem mixed_split (hab : Disjoint A B) (hf : Disjoint F (A ∪ B))
    (hd : 0 ≤ D) (hc : c.MaxCost (F ∪ (A ∪ B)) D) {l : ℕ}
    (hl : (F ∪ (A ∪ B)).card ≤ l) :
    c.expect (fun s => (∏ i ∈ F, s.Z i) * (∏ i ∈ A, hit s i) * (∏ i ∈ B, s.trial i)) ≤
      exp (2*D*(l:ℝ)^2) * (∏ i ∈ A, c.u i) * (∏ i ∈ B, c.u i) := by
  let m : Point n → Mode n := fun i =>
    if i ∈ F then .frozen else if i ∈ A then .success else .trial
  have hb := (budget_le hd (hc m)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hl : ((F ∪ (A ∪ B)).card:ℝ) ≤ l) 2)
    (by positivity : 0 ≤ 2*D))
  have hm := (c.mixed _ m).trans (exp_le_exp.mpr hb)
  have hu (S : Finset (Point n)) := prod_nonneg (s := S) (fun i _ => c.nonneg i)
  have he := mul_le_mul_of_nonneg_left hm (mul_nonneg (hu A) (hu B))
  unfold expect at he ⊢
  rw [← Process.run_mul,mul_comm _ (exp _),← mul_assoc] at he
  refine le_trans (le_of_eq (Process.run_congr ?_)) he
  intro t ht
  have hs := c.reached_final ht
  have hz : (∏ i ∈ F, c.actual t i (m i)) = ∏ i ∈ F, t.Z i :=
    prod_congr rfl fun i hi => by simp [m,hi,actual]
  have ha : (∏ i ∈ A, c.u i) * (∏ i ∈ A, c.actual t i (m i)) = ∏ i ∈ A, hit t i := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have hi' : i ∉ F := fun h => disjoint_left.mp hf h (mem_union_left _ hi)
    simpa only [m,if_neg hi',if_pos hi] using hs.cancel_hit i
  have ht' : (∏ i ∈ B, c.u i) * (∏ i ∈ B, c.actual t i (m i)) = ∏ i ∈ B, t.trial i := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have hi' : i ∉ F := fun h => disjoint_left.mp hf h (mem_union_right _ hi)
    have hi'' : i ∉ A := fun h => disjoint_left.mp hab h hi
    simpa only [m,if_neg hi',if_neg hi''] using hs.cancel_trial i
  rw [prod_union hf,prod_union hab,hz,← ha,← ht']
  ring

end
end RandomGrid.Scan.Params
