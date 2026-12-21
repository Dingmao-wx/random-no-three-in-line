import RandomGrid.Tuning

/-! Count the line tests with multiplicity and allow even diagonal
pair indices. The final bad event has probability at most 10/n^6. -/
namespace RandomGrid.Scan.Params
open Real Filter Finset
noncomputable section
open scoped Classical
variable {n : ℕ} (c : Params n)

abbrev TestIndex (n : ℕ) := (Dir n × Point n) ⊕ (Point n × Point n)

def failed : TestIndex n → State n → Prop
  | .inl (d,x) => c.lineFailure d x
  | .inr (x,y) => c.violation x y

theorem test_count (hn : 0 < n) : Fintype.card (TestIndex n) ≤ 10*n^4 := by
  have he : Fintype.card (Point n) = n^2 := by simp [Point,sq]
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod (Point n) (Point n),he]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right (n^2) (all_card hn)) _).trans_eq (by ring)

theorem global_stop :
    ∀ᶠ n : ℕ in atTop, ∀ c : Params n, c.Tuning →
      c.chance (fun s => ¬c.safe s) ≤ 10/(n:ℝ)^6 := by
  filter_upwards [root_decay (productCost 108)] with n hd
  intro c h
  have hn := h.pos
  have he (s : State n) (_ : c.Reached s) (hs : ¬ c.safe s) :
      ∃ j ∈ (univ : Finset (TestIndex n)), c.failed j s := by
    by_contra! hall
    exact hs ⟨fun d x => le_of_not_gt (hall (.inl (d,x)) (mem_univ _)),
      fun x y => le_of_not_gt (hall (.inr (x,y)) (mem_univ _))⟩
  have hb (j : TestIndex n) (_ : j ∈ univ) : c.chance (c.failed j) ≤ 1/(n:ℝ)^10 := by
    rcases j with ⟨d,x⟩|⟨x,y⟩
    · exact h.single_line d x
    · exact h.single_pair hd x y
  refine (c.union_bound _ c.failed _ he).trans ((sum_le_card_nsmul _ _ _ hb).trans ?_)
  rw [nsmul_eq_mul,card_univ]
  refine (mul_le_mul_of_nonneg_right (show (Fintype.card (TestIndex n):ℝ) ≤ 10*(n:ℝ)^4 by
    exact_mod_cast test_count hn) (by positivity : 0 ≤ 1/(n:ℝ)^10)).trans_eq ?_
  field_simp
  ring

end
end RandomGrid.Scan.Params
