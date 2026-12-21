import RandomGrid.Prefix

/-! Entropy and cross-entropy chain rules for a finite reveal. -/
namespace RandomGrid.Tagged.PrefixLaw
open Finset Real
noncomputable section
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {k : ℕ} (L : PrefixLaw s k)

def entropy (i : ℕ) := ∑ a ∈ words s i, entropyTerm (L.mass a)

def expect (i : ℕ) (f : List ι → ℝ) := ∑ a ∈ words s i, L.mass a * f a

theorem expect_next {i : ℕ} (hi : i < k) (f : List ι → ℝ) :
    L.expect (i+1) f =
      L.expect i (fun a => ∑ x ∈ s, L.nextProb a x * f (x::a)) := by
  unfold expect
  rw [word_sum]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [← mul_assoc,L.mass_next hi ha hx]

theorem expect_const {i : ℕ} (hi : i ≤ k) (c : ℝ) : L.expect i (fun _ => c) = c := by
  rw [expect, ← sum_mul, L.normalized i hi,one_mul]

theorem expect_sub (i : ℕ) (f g : List ι → ℝ) :
    L.expect i (fun a => f a - g a) = L.expect i f - L.expect i g := by
  simp only [expect,mul_sub,sum_sub_distrib]

theorem expect_mono (i : ℕ) {f g : List ι → ℝ}
    (h : ∀ a ∈ words s i, 0 < L.mass a → f a ≤ g a) :
    L.expect i f ≤ L.expect i g := by
  apply sum_le_sum
  intro a ha
  rcases (L.nn a).eq_or_lt with ht|ht
  · simp only [← ht,zero_mul,le_refl]
  exact mul_le_mul_of_nonneg_left (h a ha ht) ht.le

theorem expect_parent {i : ℕ} (hi : i < k) (f : List ι → ℝ) :
    L.expect (i+1) (fun a => f a.tail) = L.expect i f := by
  unfold expect
  rw [word_sum]
  apply sum_congr rfl
  intro a ha
  simp only [List.tail_cons,← sum_mul,L.children i hi a ha]

theorem cost_step {i : ℕ} (hi : i < k) (f : List ι → ℝ) :
    L.expect (i+1) f - L.expect i f =
      L.expect i (fun a => ∑ x ∈ s, L.nextProb a x * (f (x::a) - f a)) := by
  rw [← L.expect_parent hi f, ← L.expect_sub, L.expect_next hi]
  simp only [List.tail_cons]

theorem chain_step {i : ℕ} (hi : i < k) :
    L.entropy (i+1) - L.entropy i =
      L.expect i (fun a => ∑ x ∈ s, entropyTerm (L.nextProb a x)) := by
  let f := fun a => -log (L.mass a)
  have he (n : ℕ) : L.entropy n = L.expect n f := by
    simp only [entropy,entropyTerm,expect,f,mul_neg]
  rw [he,he,L.cost_step hi]
  unfold expect
  apply sum_congr rfl
  intro a ha
  rcases (L.nn a).eq_or_lt with h|h
  · simp only [← h,zero_mul]
  congr 1
  apply sum_congr rfl
  intro x _
  rcases (L.nn (x::a)).eq_or_lt with hz|hz
  · simp [nextProb,entropyTerm,← hz]
  unfold f entropyTerm nextProb
  rw [log_div hz.ne' h.ne']
  ring

theorem chain :
    (∑ i ∈ range k, L.expect i (fun a => ∑ x ∈ s, entropyTerm (L.nextProb a x))) =
      L.entropy k := by
  have hh := sum_congr (s₁ := range k) rfl (fun i hi => L.chain_step (mem_range.mp hi))
  rw [sum_range_sub] at hh
  have h₀ : L.entropy 0 = 0 := by simp [entropy,words,L.root,entropyTerm]
  rw [h₀,sub_zero] at hh
  exact hh.symm

theorem marginal_next {i : ℕ} (hi : i+1 < k) {j : ι} (hj : j ∈ s) :
    L.expect (i+1) (fun a => L.nextProb a j) = L.expect i (fun a => L.nextProb a j) := by
  rw [L.expect_next (show i < k by omega)]
  unfold expect
  apply sum_congr rfl
  intro a ha
  rcases (L.nn a).eq_or_lt with hz|hz
  · simp only [← hz,zero_mul]
  exact congrArg (fun v => L.mass a * v) ((L.step hi ha hz).mean j hj)

theorem marginal {i : ℕ} (hi : i < k) {j : ι} (hj : j ∈ s) :
    L.expect i (fun a => L.nextProb a j) = L.mass [j] := by
  induction i with
  | zero => simp [expect,words,nextProb,L.root]
  | succ i ih => exact (L.marginal_next hi hj).trans (ih (by omega))

end
end RandomGrid.Tagged.PrefixLaw
