import RandomGrid.TestLimit

/-! It suffices to test one potential pointwise. No limiting measure
of the tilted law needs to be chosen. -/
namespace RandomGrid
open Finset Real Filter Topology Tagged Coupling
noncomputable section

def collision {α : Type*} (I : Finset α) (u : α → ℝ) (P : ℝ) :=
  ∑ d ∈ I, 288*P*(u d)^2

theorem test_scaled {α : Type*} {n : ℕ} {I : Finset α}
    {lines : α → Finset (Letter n)} {s : Finset (Letter n)}
    (H : LineFamily I lines s) (u : α → ℝ) (P : ℝ)
    (w : Letter n → ℝ) (a : ℝ) :
    testSum I lines (fun d => a*u d) P w =
      a^2 * (∑ x ∈ s, w x * coefficient I lines u x) -
      (a^3 * offset I u 0 + a^2 * collision I u P) := by
  have hc (x : Letter n) : coefficient I lines (fun d => a*u d) x =
      a^2 * coefficient I lines u x := by
    rw [coefficient,coefficient,mul_sum]
    apply sum_congr rfl
    intro d _
    split <;> ring
  rw [H.test_linear]
  congr 1
  · rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [hc,mul_left_comm]
  · rw [offset,offset,collision,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    ring

def PointwiseTest (γ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/4 → ∃ B U : ℝ, 0 < B ∧ 0 ≤ U ∧
    ∀ᶠ n : ℕ in atTop, ∃ (I : Finset PrimitiveLine) (u : PrimitiveLine → ℝ),
      (∀ d ∈ I, u d ∈ Set.Icc (0:ℝ) (U*(n:ℝ)^(-(1:ℝ)-δ))) ∧
      (∀ x ∈ alphabet (grid n), coefficient I (PrimitiveLine.sites n) u x ≤ unitCost n * B) ∧
      (∀ x ∈ alphabet (grid n), unitCost n * ((1-3*δ)*γ - δ/2) + offset I u 0 ≤
        coefficient I (PrimitiveLine.sites n) u x) ∧
      collision I u (exp (δ*logN n)/(grid n).card) ≤ unitCost n * (δ/2)

theorem PointwiseTest.bound {γ : ℝ} (H : PointwiseTest γ) : TestBound γ := by
  intro δ hd hu
  obtain ⟨B,U,hB,hU,ht⟩ := H δ hd hu
  refine ⟨B,U,hB,hU,?_⟩
  filter_upwards [ht,logN_top.eventually_gt_atTop 0] with n hn hn'
  obtain ⟨I,u,ht',hc,hl,he⟩ := hn
  intro w hw hsum
  let a := ∑ x ∈ alphabet (grid n), w x
  have ha : 0 ≤ a := sum_nonneg (fun x _ => hw x)
  have ha2 : a^2 ≤ 1 := pow_le_one₀ ha hsum
  have ha3 : a^3 ≤ 1 := pow_le_one₀ ha hsum
  have hunit : 0 ≤ unitCost n := by unfold unitCost; positivity
  refine ⟨I,fun d => a*u d,?_,?_,?_⟩
  · intro d hd'
    exact ⟨mul_nonneg ha (ht' d hd').1,
      (mul_le_of_le_one_left (ht' d hd').1 hsum).trans (ht' d hd').2⟩
  · intro x hx
    refine le_trans ?_ (hc x hx)
    apply sum_le_sum
    intro d _
    split
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) ha2) (by norm_num)
    · exact le_rfl
  · rw [test_scaled (PrimitiveLine.family n I)]
    have hb : a * (unitCost n * ((1-3*δ)*γ - δ/2) + offset I u 0) ≤
        ∑ x ∈ alphabet (grid n), w x * coefficient I (PrimitiveLine.sites n) u x := by
      unfold a
      rw [sum_mul]
      exact sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hl x hx) (hw x))
    have hz : 0 ≤ unitCost n * (δ/2) := by positivity
    have h₁ := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
    have h₂ := (mul_le_mul_of_nonneg_left he (sq_nonneg a)).trans
      (mul_le_of_le_one_left hz ha2)
    have h₃ := mul_le_of_le_one_left hz ha3
    change unitCost n * ((1-3*δ)*γ*a^3 - δ) ≤ _
    linarith only [h₁,h₂,h₃]

end
end RandomGrid
