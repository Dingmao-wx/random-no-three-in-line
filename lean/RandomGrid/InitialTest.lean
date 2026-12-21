import RandomGrid.TotalCost

/-! Replace predictable retained masses by the initial one-site law.
The lost term is controlled by the maximum linear coefficient times
the expected heavy mass. -/
namespace RandomGrid.Tagged
open Finset Real Coupling
noncomputable section

variable {α : Type*} {n k r i : ℕ} {I : Finset α} {lines : α → Finset (Letter n)}
    {q P B : ℝ} {s : Finset (Letter n)}

def coefficient (I : Finset α) (lines : α → Finset (Letter n)) (u : α → ℝ)
    (x : Letter n) :=
  ∑ d ∈ I, if x ∈ lines d then 3*(u d)^2 else 0

def offset (I : Finset α) (u : α → ℝ) (P : ℝ) :=
  ∑ d ∈ I, (2*(u d)^3 + 288*P*(u d)^2)

theorem coefficient_nn (I : Finset α) (lines : α → Finset (Letter n)) (u : α → ℝ)
    (x : Letter n) : 0 ≤ coefficient I lines u x := by
  apply sum_nonneg
  intro d _
  split <;> positivity

theorem LineFamily.test_linear (L : LineFamily I lines s) (u : α → ℝ) (P : ℝ)
    (w : Letter n → ℝ) :
    testSum I lines u P w =
      (∑ x ∈ s, w x * coefficient I lines u x) - offset I u P := by
  unfold testSum coefficient offset
  simp only [mul_sum]
  conv_rhs => lhs; rw [sum_comm]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have he : (∑ x ∈ s, w x * (if x ∈ lines d then 3*(u d)^2 else 0)) =
      ∑ x ∈ lines d, 3*(u d)^2*w x := by
    simp only [mul_ite,mul_zero]
    rw [← sum_filter]
    have hh : s.filter (fun x => x ∈ lines d) = lines d := by
      ext x
      exact mem_filter.trans ⟨And.right,fun hx => ⟨L.sub _ hd hx,hx⟩⟩
    rw [hh]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [he]
  ring

theorem test_loss (L : LineFamily I lines s) (u : α → ℝ) (hq : 1 < q)
    (hB : ∀ x ∈ s, coefficient I lines u x ≤ B)
    (p : Letter n → ℝ) (hp : ∀ x, 0 ≤ p x) (P : ℝ) :
    testSum I lines u P (fun x => p x * factor q x) - B * heavy s p P ≤
      testSum I lines u P (retain p q P) := by
  rw [L.test_linear,L.test_linear,sub_right_comm,sub_le_sub_iff_right,heavy,mul_sum,
    ← sum_sub_distrib]
  apply sum_le_sum
  intro x hx
  rcases le_or_gt (p x) P with h|h
  · simp [retain,h,not_lt.mpr h]
  · rw [retain,if_neg (not_le.mpr h),if_pos h,zero_mul,sub_nonpos]
    rw [mul_comm B]
    exact mul_le_mul (mul_le_of_le_one_right (hp _) (factor_range hq x).2)
      (hB x hx) (coefficient_nn _ _ _ x) (hp x)

def initial (L : PrefixLaw (alphabet (grid n)) k) (q : ℝ) (x : Letter n) :=
  L.mass [x] * factor q x

theorem initial_test (H : LineFamily I lines (alphabet (grid n))) (u : α → ℝ)
    (L : PrefixLaw (alphabet (grid n)) k) (hi : i < k) (q P : ℝ) :
    L.expect i (fun a => testSum I lines u P (fun x => L.nextProb a x * factor q x)) =
      testSum I lines u P (initial L q) := by
  simp_rw [H.test_linear,mul_assoc]
  unfold initial
  simp only [mul_assoc]
  rw [L.expect_sub, L.expect_const hi.le,
    L.expected_linear hi (fun x => factor q x * coefficient I lines u x)]

theorem retained_test (H : LineFamily I lines (alphabet (grid n))) (u : α → ℝ)
    (hB : ∀ x ∈ alphabet (grid n), coefficient I lines u x ≤ B)
    (L : PrefixLaw (alphabet (grid n)) k) (hi : i < k) (hq : 1 < q) (P : ℝ) :
    testSum I lines u P (initial L q) - B * L.expect i
      (fun a => heavy (alphabet (grid n)) (L.nextProb a) P) ≤
    L.expect i (fun a => testSum I lines u P (retain (L.nextProb a) q P)) := by
  rw [← initial_test H u L hi q P]
  have hh := L.expect_mono i
    (f := fun a => testSum I lines u P (fun x => L.nextProb a x * factor q x) -
      B * heavy (alphabet (grid n)) (L.nextProb a) P)
    (g := fun a => testSum I lines u P (retain (L.nextProb a) q P))
    (fun a _ _ => test_loss H u hq hB _ (L.next_nn a) P)
  simp only [PrefixLaw.expect,mul_sub,sum_sub_distrib,mul_left_comm _ B,← mul_sum] at hh ⊢
  exact hh

end
end RandomGrid.Tagged
