import RandomGrid.SpatialTest

/-! Test a tagged initial law against a prescribed limiting payoff. -/
namespace RandomGrid.Directions
open Real Finset Tagged Coupling Filter Topology
noncomputable section
variable {δ B K : ℝ} {T : Test}

def spatialBound (T : Test) (δ γ D U : ℝ) (n : ℕ) :=
  ∀ w : Letter n → ℝ, (∀ x, 0 ≤ w x) → (∑ x ∈ alphabet (grid n), w x) ≤ 1 →
    (∑ x ∈ alphabet (grid n), w x)*(γ-δ/4) ≤ tally w (payoff T) →
    ∃ (I : Finset PrimitiveLine) (u : PrimitiveLine → ℝ),
      (∀ d ∈ I, u d ∈ Set.Icc (0:ℝ) (U*(n:ℝ)^(-(1:ℝ)-δ))) ∧
      (∀ x ∈ alphabet (grid n), coefficient I (PrimitiveLine.sites n) u x ≤ unitCost n * D) ∧
      unitCost n * ((1-3*δ)*γ*(∑ x ∈ alphabet (grid n), w x)^3 - δ) ≤
        testSum I (PrimitiveLine.sites n) u (exp (δ*logN n)/(grid n).card) w

theorem Admissible.spatial (ht : Admissible T B K) (hd : 0 < δ) (hu : δ < 1/4) (γ : ℝ) :
    ∃ D U : ℝ, 0 < D ∧ 0 ≤ U ∧ ∀ᶠ n : ℕ in atTop, spatialBound T δ γ D U n := by
  have hc := constant_pos
  refine ⟨3*constant*B^2+δ/8,B,by positivity,ht.bound,?_⟩
  filter_upwards [ht.site_payoff hd hu,small_term (1152*B^2) (by positivity : 0 < δ/2),
    eventually_gt_atTop (0:ℕ)] with n hsite herr hn
  intro w hw hsum hpay
  let a := ∑ x ∈ alphabet (grid n), w x
  let I := family n δ
  let u := assign n δ T
  have ha : 0 ≤ a := sum_nonneg fun x _ => hw x
  have ha2 : a^2 ≤ 1 := pow_le_one₀ ha hsum
  have ha3 : a^3 ≤ 1 := pow_le_one₀ ha hsum
  have hunit : 0 ≤ unitCost n := by have := logN_nn hn; unfold unitCost; positivity
  refine ⟨I,fun d => a*u d,?_,?_,?_⟩
  · intro d hm
    have hd' := ht.assigned hn d hm
    exact ⟨mul_nonneg ha hd'.1,(mul_le_of_le_one_left hd'.1 hsum).trans hd'.2⟩
  · intro x hx
    refine le_trans ?_ (hsite x hx).2
    apply sum_le_sum
    intro d _
    split
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) ha2) (by norm_num)
    · exact le_rfl
  · rw [test_scaled (PrimitiveLine.family n I)]
    have he := average_site hw (rfl : (∑ x ∈ alphabet (grid n), w x) = a)
      (mul_nonneg hunit (by linarith : 0 ≤ 1-3*δ)) (fun x hx => (hsite x hx).1) hpay
    have hz : 0 ≤ unitCost n * (δ/2) := by positivity
    have h₁ := mul_le_mul_of_nonneg_left he (sq_nonneg a)
    have h₂ := (mul_le_mul_of_nonneg_left ((ht.collision_error hn hd).trans herr)
      (sq_nonneg a)).trans (mul_le_of_le_one_left hz ha2)
    have h₃ := mul_le_of_le_one_left hz ha3
    have h₄ : 0 ≤ a^3*unitCost n*δ^2 := by positivity
    change unitCost n * ((1-3*δ)*γ*a^3 - δ) ≤ _
    unfold I u
    linarith only [h₁,h₂,h₃,h₄]

end
end RandomGrid.Directions
