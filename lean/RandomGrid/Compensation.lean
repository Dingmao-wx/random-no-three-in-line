import RandomGrid.ProductStep

/-! A compensated one-step inequality. The remaining budget may
depend on the branch, as long as either branch pays the full charge. -/
namespace RandomGrid.Scan
open Real Finset
noncomputable section
open scoped Classical
variable {α : Type*}

def compensated (S : Finset α) (F : α → ℝ) (b : ℝ) := (∏ x ∈ S, F x) * exp b

theorem compensated_step {p c : ℝ} {S : Finset α} {U A : α → Prop} {F : α → ℝ}
    {G : Bool → α → ℝ} {b : Bool → ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) (1/2))
    (ha : countOn S A ≤ 1) (h₀ : ∀ x ∈ S, 0 ≤ F x)
    (h₁ : ∀ x ∈ S, 0 ≤ G false x)
    (hf : ∀ x ∈ S, G false x ≤ F x * multiplier p false U A x)
    (cf : b false+charge p (countOn S U) ≤ c)
    (h₂ : 0 < p → ∀ x ∈ S, 0 ≤ G true x)
    (ht : 0 < p → ∀ x ∈ S, G true x ≤ F x * multiplier p true U A x)
    (ct : 0 < p → b true+charge p (countOn S U) ≤ c) :
    (1-p)*compensated S (G false) (b false) + p*compensated S (G true) (b true) ≤
      compensated S F c := by
  let d := charge p (countOn S U)
  have he (i : Bool) (a : ℝ) (h : 0 < a → ∀ x ∈ S, 0 ≤ G i x)
      (hc : 0 < a → b i+d ≤ c) (hn : 0 ≤ a) :
      a*compensated S (G i) (b i) ≤ (a*(∏ x ∈ S, G i x))*exp (c-d) := by
    rcases hn.eq_or_lt with hz|hz
    · rw [← hz,zero_mul,zero_mul,zero_mul]
    rw [compensated,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (le_sub_iff_add_le.mpr (hc hz)))
      (mul_nonneg hn (prod_nonneg (h hz)))
  have hh := add_le_add (he false (1-p) (fun _ => h₁) (fun _ => cf) (by linarith [hp.2]))
    (he true p h₂ ct hp.1)
  rw [← add_mul] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right (product_mean hp ha h₀ h₁ hf h₂ ht)
    (exp_pos _).le).trans_eq ?_)
  rw [compensated,mul_assoc,← exp_add,show charge p (countOn S U) + (c-d) = c by unfold d; ring]

end
end RandomGrid.Scan
