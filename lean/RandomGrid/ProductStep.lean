import RandomGrid.Multiplier

/-! A single adaptive trial acting on any finite list of distinct
factors. The direction to omit is encoded by the update predicate. -/
namespace RandomGrid.Scan
open Real Finset
noncomputable section
open scoped Classical

variable {α : Type*}

def multiplier (p : ℝ) (b : Bool) (U A : α → Prop) (x : α) :=
  (if U x then update p b else 1)*(if A x then request p b else 1)

def countOn (S : Finset α) (U : α → Prop) := (S.filter U).card

theorem product_multiplier (p : ℝ) (b : Bool) (U A : α → Prop) (S : Finset α) :
    ∏ x ∈ S, multiplier p b U A x = joint p (countOn S U) (countOn S A) b := by
  rw [joint,countOn,countOn]
  simp only [multiplier,prod_mul_distrib,← prod_filter,prod_const]

variable {p : ℝ} {S : Finset α} {U A : α → Prop} {F : α → ℝ} {G : Bool → α → ℝ}

theorem product_step (b : Bool) (h₁ : ∀ x ∈ S, 0 ≤ G b x)
    (h₂ : ∀ x ∈ S, G b x ≤ F x * multiplier p b U A x) :
    ∏ x ∈ S, G b x ≤ (∏ x ∈ S, F x) * joint p (countOn S U) (countOn S A) b := by
  rw [← product_multiplier,← prod_mul_distrib]
  exact prod_le_prod h₁ h₂

theorem product_mean (hp : p ∈ Set.Icc (0:ℝ) (1/2))
    (ha : countOn S A ≤ 1) (h₀ : ∀ x ∈ S, 0 ≤ F x)
    (h₁ : ∀ x ∈ S, 0 ≤ G false x)
    (hf : ∀ x ∈ S, G false x ≤ F x * multiplier p false U A x)
    (h₂ : 0 < p → ∀ x ∈ S, 0 ≤ G true x)
    (ht : 0 < p → ∀ x ∈ S, G true x ≤ F x * multiplier p true U A x) :
    (1-p)*(∏ x ∈ S, G false x) + p*(∏ x ∈ S, G true x) ≤
      (∏ x ∈ S, F x)*exp (charge p (countOn S U)) := by
  have hF : 0 ≤ ∏ x ∈ S, F x := prod_nonneg h₀
  have hG : p*(∏ x ∈ S, G true x) ≤
      p*((∏ x ∈ S, F x)*joint p (countOn S U) (countOn S A) true) := by
    rcases hp.1.eq_or_lt with he|he
    · rw [← he,zero_mul,zero_mul]
    · exact mul_le_mul_of_nonneg_left (product_step true (h₂ he) (ht he)) hp.1
  refine (add_le_add (mul_le_mul_of_nonneg_left (product_step false h₁ hf)
    (by linarith [hp.2] : 0 ≤ 1-p)) hG).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (joint_bound hp _ ha) hF)
  ring

end
end RandomGrid.Scan
